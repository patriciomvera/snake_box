import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s39073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8455913483) (lf 122058139484182) (lf 57349)) (node (lf 8338730055520019054755) (lf 123155772080156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886822541) (lf 1035927976699183158) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507124990128) (lf 1103500668712976446) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1138699) (lf 16107044871) (lf 7010555471708161441828) (lf 1138699)) (node (lf 1062946280693907620) (lf 105561572507688) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9002984002601856041108) (lf 963886876946251860) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3318163) (lf 7453178234893030866952) (lf 3318163) (lf 3318163))) (node (node (lf 10403094675) (lf 1035951068658057312) (lf 999917876880851032) (lf 10403094675)) (node (lf 136352328261814) (lf 819749698637578284) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 1026943868799320160) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211569) (lf 6493920523659648335884) (lf 3211569) (lf 3211569))) (node (node (lf 121506840682645) (lf 16643981336) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111747289283) (lf 13691240524) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118569510) (lf 134700107366420) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3359079) (lf 7305631310497920057364) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597573) (lf 117656804573224) (lf 6051252716781923729434) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 8486421093999130017820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966972615) (lf 9150503900445091135552) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 1103512765085892696) (lf 1859763) (lf 1859763))) (node (node (lf 95118293082253) (lf 1035927978913873974) (lf 7305703377987562766374) (lf 95118293082253)) (node (lf 62125695672361) (lf 117653784674344) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804653068487) (lf 1035944469642133588) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293453) (lf 8191093033839028895752) (lf 3293453) (lf 3293453))) (node (node (lf 116558232961156) (lf 131949851967499) (lf 1071975465952804952) (lf 116558232961156)) (node (lf 11732417495893667069982) (lf 8265105209906579554348) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122609909481630) (lf 9150666050922397696102) (lf 122609909481630) (lf 122609909481630)) (node (lf 3227973) (lf 828747003226963980) (lf 3227973) (lf 3227973))) (node (node (lf 4228112407) (lf 1117009263874179096) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 136353804124246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 1103473178908606496) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375473) (lf 747678908983590932) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630585349) (lf 11543830572) (lf 7969732118148251156512) (lf 4630585349)) (node (lf 57727112241161) (lf 9150611967044938924060) (lf 57727112241161) (lf 57727112241161)) (node (lf 1843345) (lf 9150666030031676768320) (lf 1843345) (lf 1843345)) (node (lf 7986667575) (lf 5682263782215928414216) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187979) (lf 112156226453515) (lf 891803992664358950) (lf 1187979)) (node (lf 1466419) (lf 1080987063388209192) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 8486511197877514797142) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293463) (lf 828759097586614280) (lf 3293463) (lf 3293463))) (node (node (lf 18143619751945) (lf 112155286634520) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288670369) (lf 105565330604086) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 1103492968507588616) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 747674510937079820) (lf 3490125) (lf 3490125))) (node (node (lf 53330676293657) (lf 1035951066443415576) (lf 53330676293657) (lf 53330676293657)) (node (lf 14564237449) (lf 15301689444) (lf 14564237449) (lf 14564237449)) (node (lf 1630363545428901930) (lf 1103492970386636836) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506553) (lf 999880488116797460) (lf 3506553) (lf 3506553)))) (node (node (node (lf 7231862348606289805445) (lf 14362435670) (lf 855771897110446112) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 15033172008) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 1008918475173527628) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 765686706262425608) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288604689) (lf 1026938369496236043) (lf 972874283515314224) (lf 3288604689)) (node (lf 11437512784544503480342) (lf 136347898544168) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1117015867454570708) (lf 1035951066443415642) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227941) (lf 7969885227341442498568) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236565) (lf 1026915279751708696) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 123158187999296) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339044) (lf 1103492968776024076) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391835) (lf 747678904554274836) (lf 3391835) (lf 3391835))) (node (node (lf 1008911880453079184) (lf 1008892084880736284) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 182524098199620) (lf 7896071254737473241142) (lf 182524098199620) (lf 182524098199620)) (node (lf 110620845065368920025317422) (lf 134701583761450) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1105944) (lf 90166933094422) (lf 1105944) (lf 1105944))))) (node (node (node (node (lf 548869) (lf 963856091224653852) (lf 999903577189629974) (lf 548869)) (node (lf 10773096719422698307588) (lf 131951865233436) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6375989323) (lf 8412724203990356328502) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 134703328591940) (lf 811091) (lf 811091))) (node (node (lf 614411) (lf 16644104312) (lf 8191147092427720228900) (lf 614411)) (node (lf 3288719403) (lf 1080976068271767592) (lf 3288719403) (lf 3288719403)) (node (lf 48934106587207) (lf 1080980466318393428) (lf 48934106587207) (lf 48934106587207)) (node (lf 3514795) (lf 6493974564656153624584) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 123153758814219) (lf 130854232637544) (lf 14161240211)) (node (lf 12752142506) (lf 8855301941074556616748) (lf 12752142506) (lf 12752142506)) (node (lf 69825498701903) (lf 9150666047623862812768) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309875) (lf 7305577262904345001996) (lf 3309875) (lf 3309875))) (node (node (lf 990879889489084564) (lf 963875879145439256) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15369674949) (lf 125358553464916) (lf 15369674949) (lf 15369674949)) (node (lf 135805726941351) (lf 134701985955862) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211625) (lf 720657311219318804) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1597575) (lf 125353386082344) (lf 7453205266386399789082) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 8412670146501176623132) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101190349) (lf 8265105220901695832128) (lf 15101190349) (lf 15101190349)) (node (lf 2007269) (lf 630578716099051528) (lf 2007269) (lf 2007269))) (node (node (lf 6346382602072256233604) (lf 918839886160166976) (lf 8781442903887011250214) (lf 6346382602072256233604)) (node (lf 91880723694654925561987088) (lf 1080981565829988392) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108004270019068102) (lf 1080980466318524500) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3260687) (lf 6494001586253917896712) (lf 3260687) (lf 3260687))) (node (node (lf 47832447000599) (lf 10469212184) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953575583) (lf 963864886713696300) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457315872) (lf 136347898544234) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227975) (lf 6051252709085342334988) (lf 3227975) (lf 3227975))) (node (node (lf 12819112095) (lf 1026938369496236056) (lf 12819112095) (lf 12819112095)) (node (lf 15503843527) (lf 15435874394) (lf 15503843527) (lf 15503843527)) (node (lf 62129454227497) (lf 1103489671583268896) (lf 62129454227497) (lf 62129454227497)) (node (lf 3482023) (lf 792714905257377812) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 12886007872) (lf 7969741125347505913888) (lf 4630683653)) (node (lf 57727649128457) (lf 864785690750451752) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 8855392030659290234956) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 6493920521460625080328) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302667) (lf 1080976068271767563) (lf 999890383721447462) (lf 1302667)) (node (lf 1499315) (lf 1080989262411497512) (lf 1499315) (lf 1499315)) (node (lf 12691900407449987498008) (lf 8486529212276024311894) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3162395) (lf 792708308187611144) (lf 3162395) (lf 3162395))) (node (node (lf 10330573015638421454868) (lf 123151745089560) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115221553312) (lf 12214550582) (lf 106115221553312) (lf 106115221553312)) (node (lf 6778806307) (lf 1103512759717183496) (lf 6778806307) (lf 6778806307)) (node (lf 3473749) (lf 792710507210866700) (lf 3473749) (lf 3473749))) (node (node (lf 87046201075363972919787536) (lf 1035953265466703896) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 50033081294923) (lf 15435907174) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177933) (lf 1103512761596231716) (lf 16175177933) (lf 16175177933)) (node (lf 3359103) (lf 999883785980035094) (lf 3359103) (lf 3359103)))) (node (node (node (lf 581639) (lf 15033491552) (lf 972865487422292000) (lf 581639)) (node (lf 26941055082509) (lf 16107044904) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522516036) (lf 8855473095452583051340) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1941725) (lf 882780298318888968) (lf 1941725) (lf 1941725))) (node (node (lf 1187981) (lf 1080981565829988363) (lf 999903583229689918) (lf 1187981)) (node (lf 105015642841255) (lf 116559775957036) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224209946) (lf 1035953265466703962) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260711) (lf 7969903241739952013320) (lf 3260711) (lf 3260711))) (node (node (lf 18143888187405) (lf 94566456066072) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412128323) (lf 131954281152576) (lf 46734412128323) (lf 46734412128323)) (node (lf 1099008066820260036) (lf 1103512759985618956) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244383) (lf 999880487445118996) (lf 3244383) (lf 3244383))) (node (node (lf 2885984291) (lf 94568469331996) (lf 2885984291) (lf 2885984291)) (node (lf 13758980293) (lf 8486367065097252634678) (lf 13758980293) (lf 13758980293)) (node (lf 16108085454) (lf 1103490772168654896) (lf 16108085454) (lf 16108085454)) (node (lf 105557411430411) (lf 972868784883023894) (lf 105557411430411) (lf 105557411430411))))) (node (node (node (node (lf 286739) (lf 1105960) (lf 972888576092618774) (lf 286739)) (node (lf 94569074278532) (lf 7896026204447548293148) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449862223) (lf 1026920779055136822) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 1103503967784779846) (lf 2023669) (lf 2023669))) (node (node (lf 1663115) (lf 1106046) (lf 101166076461092) (lf 1663115)) (node (lf 3154468903) (lf 116554273030184) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 8855446078252865290324) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 8191075019440519381000) (lf 3227913) (lf 3227913))) (node (node (lf 10182728842672787832836) (lf 125352782102539) (lf 972886378143219782) (lf 10182728842672787832836)) (node (lf 104465551409306) (lf 918828890439909420) (lf 104465551409306) (lf 104465551409306)) (node (lf 105784551419033653416149022) (lf 9150621013826612281444) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244351) (lf 666609717644263436) (lf 3244351) (lf 3244351))) (node (node (lf 1302559) (lf 105561572507672) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 136353669906516) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846502) (lf 134704670638102) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391851) (lf 7305649324896429572116) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335443) (lf 131950455947304) (lf 7453250302382673575962) (lf 1335443)) (node (lf 1035927981061849222) (lf 8486466129995403804700) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16175079631) (lf 9150548936441364922432) (lf 16175079631) (lf 16175079631)) (node (lf 8121147495) (lf 6124949611188743929864) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046286980775231620) (lf 105559156588555) (lf 909828290939273254) (lf 7527046286980775231620)) (node (lf 132504104607917) (lf 126450683035688) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348821) (lf 1080980467258097748) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195157) (lf 7969741112153366380552) (lf 3195157) (lf 3195157))) (node (node (lf 84023517546408279848181766) (lf 1026906483658555416) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1581121) (lf 1080958476085837868) (lf 1581121) (lf 1581121)) (node (lf 123710025212065) (lf 134699301388296) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162443) (lf 7453205258689818394636) (lf 3162443) (lf 3162443))) (node (node (lf 14966841503) (lf 1117010363385823256) (lf 14966841503) (lf 14966841503)) (node (lf 1630405) (lf 1032282) (lf 1630405) (lf 1630405)) (node (lf 13282160193960349040680) (lf 134700912672800) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424627) (lf 7969849205141493235732) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074084997) (lf 13690830859) (lf 8191147090228696973344) (lf 11074084997)) (node (lf 1400875) (lf 1026915279751708712) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 8412679180088710447180) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264484952) (lf 7453151213295266594824) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1695903) (lf 1026937269984591883) (lf 101166479114282) (lf 1695903)) (node (lf 1466515) (lf 1080990361923141672) (lf 1466515) (lf 1466515)) (node (lf 136903762043093) (lf 9150621006130030886998) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293467) (lf 972878683709308936) (lf 3293467) (lf 3293467))) (node (node (lf 85232590831888008332066826) (lf 131948911853592) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 12214681654) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 1103472078054785036) (lf 15369789603) (lf 15369789603)) (node (lf 3408215) (lf 8191264172823892541452) (lf 3408215) (lf 3408215))) (node (node (lf 123708011454623) (lf 1117019159478976536) (lf 123708011454623) (lf 123708011454623)) (node (lf 99740291233317385788735498) (lf 16107044970) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906480301) (lf 1103490771497566246) (lf 15906480301) (lf 15906480301)) (node (lf 3473791) (lf 891800691847462934) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1122313) (lf 15301640203) (lf 828753601907441700) (lf 1122313)) (node (lf 95119232770189) (lf 1008906378532012072) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522401300) (lf 1117004866230616140) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1720444884563640382) (lf 999873890375352328) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11879587985) (lf 117656200593419) (lf 107764488405060) (lf 11879587985)) (node (lf 1107986675685277862) (lf 125355869110316) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101305037) (lf 136347495776346) (lf 15101305037) (lf 15101305037)) (node (lf 3408169) (lf 999873891047030792) (lf 3408169) (lf 3408169))) (node (node (lf 10477894764999764770828) (lf 14227767320) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 46734412128261) (lf 117661435084876) (lf 46734412128261) (lf 46734412128261)) (node (lf 1099008066820014244) (lf 1103473178103300116) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440993) (lf 6493947549655459119124) (lf 3440993) (lf 3440993))) (node (node (lf 11476967587) (lf 8412490002516081475612) (lf 11476967587) (lf 11476967587)) (node (lf 130305886871749) (lf 8486457137089800208438) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856913457) (lf 134701986414640) (lf 62129856913457) (lf 62129856913457)) (node (lf 125353654517784) (lf 972870983906312214) (lf 125353654517784) (lf 125353654517784))))) (node (node (node (node (lf 1106053) (lf 100064886702120) (lf 118754235842582) (lf 1106053)) (node (lf 1026915284114751620) (lf 8412580074508629049372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1958095) (lf 1080963974583681078) (lf 1958095) (lf 1958095)) (node (lf 2023651) (lf 134703731245130) (lf 2023651) (lf 2023651))) (node (node (lf 42334217805837) (lf 954863185621057590) (lf 8781650068370359042084) (lf 42334217805837)) (node (lf 7449468967) (lf 116555346772008) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215052822) (lf 1026937270387376212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178765) (lf 828752500516749320) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670533) (lf 131948912394251) (lf 999910174930747466) (lf 117108525670533)) (node (lf 173727132516380) (lf 8855392013067104190508) (lf 173727132516380) (lf 173727132516380)) (node (lf 1008928926440472734) (lf 125352782151780) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3506497) (lf 972854491231731724) (lf 3506497) (lf 3506497))) (node (node (lf 6375612447) (lf 1026937269984591896) (lf 6375612447) (lf 6375612447)) (node (lf 12027664488512300269574) (lf 125358687682646) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870067985174806694) (lf 1103489671180615706) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244399) (lf 828753600833699860) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1089541) (lf 136348770959400) (lf 101165405372442) (lf 1089541)) (node (lf 22542605918217) (lf 8412724189696705167388) (lf 22542605918217) (lf 22542605918217)) (node (lf 16175079629) (lf 8486529200181396406336) (lf 16175079629) (lf 16175079629)) (node (lf 8523800663) (lf 7969624018563054534664) (lf 8523800663) (lf 8523800663))) (node (node (lf 385055) (lf 1080969472745799744) (lf 1071957877524906022) (lf 385055)) (node (lf 131954281685164) (lf 8456454184) (lf 131954281685164) (lf 131954281685164)) (node (lf 53332287348761) (lf 117654858448982) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162391) (lf 7305676339897124077576) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346069) (lf 85770362912792) (lf 48929945346069) (lf 48929945346069)) (node (lf 1441187619047604256) (lf 1035922479409578028) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709890961569) (lf 134702523547656) (lf 123709890961569) (lf 123709890961569)) (node (lf 3342667) (lf 828752500785184780) (lf 3342667) (lf 3342667))) (node (node (lf 35736342732825) (lf 131948912263192) (lf 35736342732825) (lf 35736342732825)) (node (lf 1630345) (lf 131956428636256) (lf 1630345) (lf 1630345)) (node (lf 61030076604459) (lf 1103478676735262756) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408249) (lf 8191264177221939052564) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221601413) (lf 14228217940) (lf 909828290536620064) (lf 13221601413)) (node (lf 94569476931722) (lf 13690830888) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916691) (lf 963882478899740748) (lf 14295916691) (lf 14295916691)) (node (lf 136905775325369) (lf 693629111150755848) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214731789) (lf 1117009265149542484) (lf 972878686393663536) (lf 2214731789)) (node (lf 34638307581975) (lf 136347495776296) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 9150666042126304673878) (lf 15101272277) (lf 15101272277)) (node (lf 3244321) (lf 7453340364479616499720) (lf 3244321) (lf 3244321))) (node (node (lf 10537361555) (lf 918828887084204056) (lf 10537361555) (lf 10537361555)) (node (lf 15235326147) (lf 112163071557696) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 134702523580428) (lf 1876069) (lf 1876069)) (node (lf 3227993) (lf 1071933684510949388) (lf 3227993) (lf 3227993))) (node (node (lf 123708011454609) (lf 1117024657037197336) (lf 123708011454609) (lf 123708011454609)) (node (lf 112163810721930) (lf 16107159664) (lf 112163810721930) (lf 112163810721930)) (node (lf 69826572574827) (lf 1103512761730449446) (lf 69826572574827) (lf 69826572574827)) (node (lf 85771235328024) (lf 747687700647411734) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 9740061023700435124228) (lf 868359) (lf 8781397866791225835556) (lf 9740061023700435124228)) (node (lf 130304007577765) (lf 1008911876090232872) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307415701) (lf 8486466160781729382484) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195139) (lf 6272586614173472079880) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 131948912263179) (lf 1071965575314260038) (lf 1543675923)) (node (lf 12886417590) (lf 136350985551916) (lf 12886417590) (lf 12886417590)) (node (lf 14832738461) (lf 8486529217773582450784) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 5903624713299868942348) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 15301640216) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940561512599404548) (lf 126457528238156) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731273252903) (lf 1103489670777962516) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391845) (lf 7969687075554907602964) (lf 3391845) (lf 3391845))) (node (node (lf 12013854883) (lf 112160655638556) (lf 12013854883) (lf 12013854883)) (node (lf 15906480325) (lf 8265105215404137693238) (lf 15906480325) (lf 15906480325)) (node (lf 202317723664432) (lf 134704671424600) (lf 202317723664432) (lf 202317723664432)) (node (lf 9329000472) (lf 104465953177622) (lf 9329000472) (lf 9329000472)))))) (node (node (node (node (node (lf 90117) (lf 10470088732) (lf 12348882966) (lf 90117)) (node (lf 1351717) (lf 125354795368476) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 100062672404534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 134702925938750) (lf 974947) (lf 974947))) (node (node (lf 106507) (lf 16107233392) (lf 7305703376888051138596) (lf 106507)) (node (lf 1062946280693907596) (lf 954875276826345512) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002017000365523092) (lf 1008922871206723668) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3350935) (lf 8191047997842755108872) (lf 3350935) (lf 3350935))) (node (node (lf 12013707411) (lf 123152416636939) (lf 118759604682840) (lf 12013707411)) (node (lf 16644571321) (lf 7896071249239915102252) (lf 16644571321) (lf 16644571321)) (node (lf 53332690034719) (lf 8855473106447699329120) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244337) (lf 828743704692031500) (lf 3244337) (lf 3244337))) (node (node (lf 121506840682637) (lf 1032216) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377182403) (lf 117661971955796) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563297027211302) (lf 1103512760522489876) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408231) (lf 7453205263087864905748) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1138823) (lf 117657073008680) (lf 6125039693076896153626) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 9150503880653881835548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714439) (lf 7896161332227578953792) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 134705073422430) (lf 1728691) (lf 1728691))) (node (node (lf 95118293049477) (lf 1035927979182309430) (lf 7969786164642314584102) (lf 95118293049477)) (node (lf 62126769446957) (lf 1008923970718318632) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571270) (lf 8855473099850629562452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162383) (lf 738665112659066888) (lf 3162383) (lf 3162383))) (node (node (lf 954848892909928580) (lf 136348502573176) (lf 1071978764487688286) (lf 954848892909928580)) (node (lf 96114251527134608588390430) (lf 8412679162496524402732) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843297) (lf 1117019159881777254) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 7305604284502109274124) (lf 3342661) (lf 3342661))) (node (node (lf 6375596055) (lf 116556688949272) (lf 6375596055) (lf 6375596055)) (node (lf 14430036163) (lf 14362329174) (lf 14430036163) (lf 14430036163)) (node (lf 62129454243881) (lf 1103475377931894816) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408241) (lf 7969759133148945661972) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409392645) (lf 11543085067) (lf 738678306798600224) (lf 1409392645)) (node (lf 26940786647049) (lf 9150620974244193681436) (lf 26940786647049) (lf 26940786647049)) (node (lf 1974417) (lf 7896161338824648720460) (lf 1974417) (lf 1974417)) (node (lf 16712130791) (lf 5903624711100845686792) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 1008918473160097803) (lf 8191327237512327004198) (lf 1187975)) (node (lf 3691405347) (lf 1117015860944044072) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769369) (lf 8855446079352376918102) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326231) (lf 7305703361494888349704) (lf 3326231) (lf 3326231))) (node (node (lf 48930482233365) (lf 116553870016536) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115624272048) (lf 112162400469046) (lf 106115624272048) (lf 106115624272048)) (node (lf 6913040483) (lf 1103500665089097736) (lf 6913040483) (lf 6913040483)) (node (lf 3375445) (lf 7453250294686092181516) (lf 3375445) (lf 3375445))) (node (node (lf 87045020344130017658339344) (lf 1080987063388209176) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1777801) (lf 131956697071716) (lf 1777801) (lf 1777801)) (node (lf 1630361895557480490) (lf 1103500666968145956) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3187075) (lf 1071938082557460500) (lf 3187075) (lf 3187075)))) (node (node (node (lf 73735) (lf 1106010) (lf 882793494874718240) (lf 73735)) (node (lf 3020251173) (lf 15301640232) (lf 3020251173) (lf 3020251173)) (node (lf 48933972369477) (lf 8855464088253328293964) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905573990584) (lf 792708304429301768) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 9731940489) (lf 1035945571099918422) (lf 1071953475720249392) (lf 9731940489)) (node (lf 101717107957927) (lf 100067101294636) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 123152416637018) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 8191246156226359771144) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236557) (lf 1035922479140667416) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 125357211287616) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 1103500665357533196) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440987) (lf 792714901499068436) (lf 3440987) (lf 3440987))) (node (node (lf 1008911880453062800) (lf 1035913683047612444) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 182524098199564) (lf 864791190053584950) (lf 182524098199564) (lf 182524098199564)) (node (lf 110621361578709332299202606) (lf 134702523875376) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 1138712) (lf 792724797103849494) (lf 1138712) (lf 1138712))))) (node (node (node (node (lf 155659) (lf 1026906486276390940) (lf 972885277557686294) (lf 155659)) (node (lf 88255274378863047984037892) (lf 136349911810076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449731147) (lf 8486511180285328752694) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 1103512763743715396) (lf 811059) (lf 811059))) (node (node (lf 1155211) (lf 16643981323) (lf 792723701350400036) (lf 1155211)) (node (lf 3288719399) (lf 1117004865827602472) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 1117009263874228308) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 828750301493461000) (lf 3383707) (lf 3383707))) (node (node (lf 945853788618653843) (lf 1080989262411497483) (lf 8781650085962545086532) (lf 945853788618653843)) (node (lf 12752142490) (lf 9150449846254446313516) (lf 12752142490) (lf 12752142490)) (node (lf 69825498701855) (lf 1080987064327864416) (lf 69825498701855) (lf 69825498701855)) (node (lf 3359031) (lf 7453151215494289850380) (lf 3359031) (lf 3359031))) (node (node (lf 990879889489084556) (lf 1026926274868150296) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14295801989) (lf 126458065109076) (lf 14295801989) (lf 14295801989)) (node (lf 131407143297191) (lf 16443179030) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309929) (lf 6125057704176870785044) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1204363) (lf 125353654517800) (lf 7969714100451206758426) (lf 1204363)) (node (lf 127005875298467) (lf 963856088204754972) (lf 127005875298467) (lf 127005875298467)) (node (lf 16174932173) (lf 8412679173491640680512) (lf 16174932173) (lf 16174932173)) (node (lf 2007253) (lf 5682227753418909384712) (lf 2007253) (lf 2007253))) (node (node (lf 7526974222789667537028) (lf 954868683179196480) (lf 855785095410728998) (lf 7526974222789667537028)) (node (lf 91882494582086001678942224) (lf 1117010363385823272) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108007568621101254) (lf 1117009263874359380) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3293455) (lf 828753600028393480) (lf 3293455) (lf 3293455))) (node (node (lf 84022336846697872777953286) (lf 918820090991050776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691372703) (lf 1008900880974168108) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315872) (lf 1117024657439916144) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260743) (lf 6125039685380314759180) (lf 3260743) (lf 3260743))) (node (node (lf 14966595743) (lf 1035945568885194776) (lf 14966595743) (lf 14966595743)) (node (lf 15503909063) (lf 868442) (lf 15503909063) (lf 15503909063)) (node (lf 66527500738601) (lf 1103490771094913056) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506545) (lf 972878684514615316) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4630814725) (lf 12885426187) (lf 8191102054232423186464) (lf 4630814725)) (node (lf 10920940892388331929636) (lf 918828887084204072) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5839167571) (lf 9150539935839179931724) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 828743704423596040) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 1117004867103031372) (lf 8781650069469870669862) (lf 1695883)) (node (lf 12282388643) (lf 1117018059967332392) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987481624) (lf 1026938369899003990) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3195163) (lf 8781442887394336833544) (lf 3195163) (lf 3195163))) (node (node (lf 10330573015638421438472) (lf 125351036780568) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1597507) (lf 123157516910646) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 1103463281961631756) (lf 7181492323) (lf 7181492323)) (node (lf 3490133) (lf 999900281742016524) (lf 3490133) (lf 3490133))) (node (node (lf 87046201075363972785569808) (lf 1080989262411497496) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 58829979623499) (lf 131956831289446) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177901) (lf 1103475378334548006) (lf 16175177901) (lf 16175177901)) (node (lf 3383707) (lf 738678302235164694) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122439) (lf 15033171979) (lf 999887085186564128) (lf 1122439)) (node (lf 97318390292645) (lf 16643981352) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522515988) (lf 1080976068272013388) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16376496348) (lf 891787497707847688) (lf 16376496348) (lf 16376496348))) (node (node (lf 10805715081) (lf 1117010364392734806) (lf 909834889216999492) (lf 10805715081)) (node (lf 855785096552530086) (lf 117659287601196) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1558295504352788506) (lf 1117018059967332442) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309863) (lf 8191264170624869285896) (lf 3309863) (lf 3309863))) (node (node (lf 2214830101) (lf 12214255640) (lf 2214830101) (lf 2214830101)) (node (lf 55530505150531) (lf 136352327729216) (lf 55530505150531) (lf 55530505150531)) (node (lf 1099008066820260004) (lf 134700106694676) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3318163) (lf 81370839957524) (lf 3318163) (lf 3318163))) (node (node (lf 2886000675) (lf 7527046286976412385308) (lf 2886000675) (lf 2886000675)) (node (lf 14832738507) (lf 864791191127326774) (lf 14832738507) (lf 14832738507)) (node (lf 131957436235982) (lf 1103492971191943216) (lf 131957436235982) (lf 131957436235982)) (node (lf 116557292929048) (lf 999890383049900054) (lf 116557292929048) (lf 116557292929048))))) (node (node (node (node (lf 548883) (lf 1138728) (lf 999910174259494934) (lf 548883)) (node (lf 125355869642914) (lf 8264961085922410414108) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695947) (lf 1035927978309894198) (lf 1695947) (lf 1695947)) (node (lf 2007267) (lf 134703462809670) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 1032203) (lf 8191264186018032074788) (lf 1155085)) (node (lf 4228243499) (lf 1008922871206674472) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151174) (lf 9150593983432754987092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260681) (lf 720650714149552136) (lf 3260681) (lf 3260681))) (node (node (lf 83418980732527781374738436) (lf 126452897759334) (lf 8781623065464292442182) (lf 83418980732527781374738436)) (node (lf 532525) (lf 7896161321232462676012) (lf 532525) (lf 532525)) (node (lf 123710025162959) (lf 1035953267077333092) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277119) (lf 8781316788803793485836) (lf 3277119) (lf 3277119))) (node (node (lf 2214846491) (lf 1117004865827602456) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 14228111444) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071983720075411622) (lf 16442523670) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3441003) (lf 7969732111551181389844) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597587) (lf 131948911853579) (lf 882806692369694746) (lf 1597587)) (node (lf 126456052375686) (lf 963856090620674076) (lf 126456052375686) (lf 126456052375686)) (node (lf 1843405) (lf 8412724209487914467392) (lf 1843405) (lf 1843405)) (node (lf 8121147479) (lf 6493884492663606050824) (lf 8121147479) (lf 8121147479))) (node (node (lf 253969) (lf 1008911876090232843) (lf 972878685722574886) (lf 253969)) (node (lf 132503030833297) (lf 7114276904) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882133) (lf 1008923970718351446) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227925) (lf 8191102041038283653128) (lf 3227925) (lf 3227925))) (node (node (lf 84023517546408279781031942) (lf 85769020735512) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362592305) (lf 94566456442924) (lf 4362592305) (lf 4362592305)) (node (lf 15101321433) (lf 1103469878763061256) (lf 15101321433) (lf 15101321433)) (node (lf 3195211) (lf 7969714092754625363980) (lf 3195211) (lf 3195211))) (node (node (lf 999903581619609754) (lf 117656200593432) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 14564253893) (lf 125359358771296) (lf 14564253893) (lf 14564253893)) (node (lf 13282196222757368004648) (lf 1103512761327796256) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506547) (lf 7969885233938512265236) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221568645) (lf 13691347020) (lf 792721502327144480) (lf 13221568645)) (node (lf 10994466657705893576714) (lf 1116987273641295912) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107586579) (lf 963882477557563468) (lf 6107586579) (lf 6107586579)) (node (lf 206716307161192) (lf 7969660047360073564168) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 927828394321723526) (lf 1035944471588290644) (lf 909820590197129258) (lf 927828394321723526)) (node (lf 1499191) (lf 1117019159478976552) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 1035945570495938646) (lf 15101272279) (lf 15101272279)) (node (lf 3391773) (lf 999900281473581064) (lf 3391773) (lf 3391773))) (node (node (lf 10404368998033204142090) (lf 8456044568) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 13356277955) (lf 131953610063926) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 1103473177566429196) (lf 15504007363) (lf 15504007363)) (node (lf 3424599) (lf 909804097522712588) (lf 3424599) (lf 3424599))) (node (node (lf 106113677893777) (lf 126452293746712) (lf 106113677893777) (lf 106113677893777)) (node (lf 927853687049044106) (lf 16643981418) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1080994217999302828) (lf 1103492970520854566) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3506559) (lf 972865486348091414) (lf 3506559) (lf 3506559)))) (node (node (node (lf 22541666164741) (lf 15436144742) (lf 7305658340891777351716) (lf 22541666164741)) (node (lf 130303739125925) (lf 1026920777309929512) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307530437) (lf 963886874530332756) (lf 119311307530437) (lf 119311307530437)) (node (lf 1720444884563509310) (lf 74773770190856) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1319057) (lf 123151745499147) (lf 972886383511928902) (lf 1319057)) (node (lf 1107989974287311014) (lf 126455380754476) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 15101304989) (lf 8456585306) (lf 15101304989) (lf 15101304989)) (node (lf 3457321) (lf 1071931485487693832) (lf 3457321) (lf 3457321))) (node (node (lf 88521223397525) (lf 14362001432) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042021381) (lf 13690945612) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 1103478675661520916) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 828747003763834900) (lf 3490145) (lf 3490145))) (node (node (lf 12013838499) (lf 8855211860285916020764) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 8855392018564662329398) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723713640) (lf 134702926594110) (lf 202317723713640) (lf 202317723713640)) (node (lf 126452897726488) (lf 101166881308694) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 1138821) (lf 105562176487464) (lf 1071975465952673814) (lf 1138821)) (node (lf 125355869642884) (lf 8855301932278463594524) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198023) (lf 1116992771602710582) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 1103512764146368586) (lf 2023635) (lf 2023635))) (node (node (lf 80999653353768227677749252) (lf 963870384875814966) (lf 1071946878650482724) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 1080980466318344232) (lf 7449600047) (lf 7449600047)) (node (lf 119311441748167) (lf 8855464092651374805076) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195149) (lf 7305649318299359805448) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 136348502524010) (lf 1071967769371410506) (lf 85771907383428)) (node (lf 1564735) (lf 9150539918246993887276) (lf 1564735) (lf 1564735)) (node (lf 123160269340830) (lf 9150666049822886068324) (lf 123160269340830) (lf 123160269340830)) (node (lf 3547567) (lf 76972793446412) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 1035944469373550616) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106338197510) (lf 126458199326806) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454243941) (lf 1103500666297057306) (lf 62129454243941) (lf 62129454243941)) (node (lf 3285391) (lf 7010510426915794632724) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 9060728872) (lf 8191210137324945391642) (lf 872488965)) (node (lf 57727112241189) (lf 9150593952646429409308) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101173905) (lf 1026926275271098432) (lf 15101173905) (lf 15101173905)) (node (lf 8523800631) (lf 8190984947447971807240) (lf 8523800631) (lf 8523800631))) (node (node (lf 647199) (lf 1080969471201902603) (lf 882796793409601574) (lf 647199)) (node (lf 131953275011216) (lf 1026943867054456872) (lf 131953275011216) (lf 131953275011216)) (node (lf 66526426882073) (lf 1080981565830021206) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211543) (lf 7453250292487068925960) (lf 3211543) (lf 3211543))) (node (node (lf 18143619768329) (lf 94560953106456) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691389105) (lf 1080958476085968940) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101304993) (lf 1103486371437723656) (lf 15101304993) (lf 15101304993)) (node (lf 3375437) (lf 738667311682322444) (lf 3375437) (lf 3375437))) (node (node (lf 53328528777241) (lf 136347495645208) (lf 53328528777241) (lf 53328528777241)) (node (lf 14564253833) (lf 136354475212896) (lf 14564253833) (lf 14564253833)) (node (lf 58830516477995) (lf 134702523777060) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424633) (lf 8191327227616722354196) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074183301) (lf 14362001415) (lf 972878685319921696) (lf 11074183301)) (node (lf 1417261) (lf 14227767336) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 1008918473831350348) (lf 14430134467) (lf 14430134467)) (node (lf 136905708437720) (lf 720650709317632008) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3288473613) (lf 116556688949259) (lf 101166881767472) (lf 3288473613)) (node (lf 11437260579116744491030) (lf 8456585256) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136904298930389) (lf 1080981566769725526) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277089) (lf 8191210127429340741640) (lf 3277089) (lf 3277089))) (node (node (lf 10671579283) (lf 954857684640038936) (lf 10671579283) (lf 10671579283)) (node (lf 13624729795) (lf 116561118134336) (lf 13624729795) (lf 13624729795)) (node (lf 55531981545509) (lf 1103486371706159116) (lf 55531981545509) (lf 55531981545509)) (node (lf 3277145) (lf 693635708220522516) (lf 3277145) (lf 3277145))) (node (node (lf 864779649745649808) (lf 774704900767809564) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 113263322349706) (lf 16644030584) (lf 113263322349706) (lf 113263322349706)) (node (lf 69826572574823) (lf 1103478677137915946) (lf 69826572574823) (lf 69826572574823)) (node (lf 9060024344) (lf 792723697592205334) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 9740061028098481635332) (lf 1106026) (lf 6494019616045590200356) (lf 9740061028098481635332)) (node (lf 130304007577741) (lf 1026926274868150312) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 963886875604074580) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227907) (lf 6493947543058389352456) (lf 3227907) (lf 3227907))) (node (node (lf 1812111379) (lf 136348770959450) (lf 972888582535184458) (lf 1812111379)) (node (lf 136352328261814) (lf 11543756844) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008927826794610844) (lf 1026943867457142880) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3260715) (lf 6051198665889813790732) (lf 3260715) (lf 3260715))) (node (node (lf 121506572230805) (lf 15435874328) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940565910645915652) (lf 13691076684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029808136231) (lf 1103490770289606676) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424613) (lf 6051252713483388846100) (lf 3424613) (lf 3424613))) (node (node (lf 15235080355) (lf 116558702215196) (lf 15235080355) (lf 15235080355)) (node (lf 13758931085) (lf 8855401025763917086774) (lf 13758931085) (lf 13758931085)) (node (lf 16175194349) (lf 134705074077790) (lf 16175194349) (lf 16175194349)) (node (lf 131950455947288) (lf 108863999754262) (lf 131950455947288) (lf 131950455947288)))))) (node (node (node (node (node (lf 155653) (lf 10469212171) (lf 891817184522125334) (lf 155653)) (node (lf 55528088969251) (lf 126454307012636) (lf 55528088969251) (lf 55528088969251)) (node (lf 1695823) (lf 1080963973643976758) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1103500669115629636) (lf 974931) (lf 974931))) (node (node (lf 221195) (lf 16107044875) (lf 7453277329477995986980) (lf 221195)) (node (lf 1062944631225090188) (lf 1035940071326973992) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834291348) (lf 1035944469373599828) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3449251) (lf 6051252706886319079432) (lf 3449251) (lf 3449251))) (node (node (lf 14161191059) (lf 1080987063388209163) (lf 1071975470918910040) (lf 14161191059)) (node (lf 12819259563) (lf 8265006130714777223212) (lf 12819259563) (lf 12819259563)) (node (lf 53332690001999) (lf 1035951068054077536) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260721) (lf 7010429357724455305228) (lf 3260721) (lf 3260721))) (node (node (lf 121506572181645) (lf 1008906378532012056) (lf 121506572181645) (lf 121506572181645)) (node (lf 14295867589) (lf 14227816532) (lf 14295867589) (lf 14295867589)) (node (lf 131407143526567) (lf 134701180551190) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424615) (lf 7969714097152671875092) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1204359) (lf 123154362794024) (lf 828750302701420570) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 7896161312436369653788) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040845519) (lf 9150539929242110165056) (lf 16040845519) (lf 16040845519)) (node (lf 1108019663920054450) (lf 134706147213416) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 112710479093893) (lf 1080963973643681803) (lf 8191147093527231856678) (lf 112710479093893)) (node (lf 62126769446953) (lf 1026938369496236072) (lf 62126769446953) (lf 62126769446953)) (node (lf 999917878962176198) (lf 9150621005030519259220) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3211535) (lf 8781388844198808289288) (lf 3211535) (lf 3211535))) (node (node (lf 116558702747780) (lf 85764591550488) (lf 116558702747780) (lf 116558702747780)) (node (lf 11732696719070564040734) (lf 8855401020266358947884) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690018337) (lf 1117024657037197418) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162439) (lf 7453178237092054122508) (lf 3162439) (lf 3162439))) (node (node (lf 6375858207) (lf 117653784674328) (lf 6375858207) (lf 6375858207)) (node (lf 15503777987) (lf 15033172058) (lf 15503777987) (lf 15503777987)) (node (lf 66527500754985) (lf 1103478676466827296) (lf 66527500754985) (lf 66527500754985)) (node (lf 3441009) (lf 828759098391920660) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2483134469) (lf 1116987274916986924) (lf 6494001599448057430048) (lf 2483134469)) (node (lf 57727649128485) (lf 1035913684658733084) (lf 57727649128485) (lf 57727649128485)) (node (lf 16175079569) (lf 8265096220299510841420) (lf 16175079569) (lf 16175079569)) (node (lf 16712130775) (lf 6051198663690790535176) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302673) (lf 1026932871938015243) (lf 972868785957175334) (lf 1302673)) (node (lf 3691405331) (lf 123153758814248) (lf 3691405331) (lf 3691405331)) (node (lf 12691792317210438565912) (lf 9150593984532266614870) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3490073) (lf 7969786148149640167432) (lf 3490073) (lf 3490073))) (node (node (lf 48929945329673) (lf 117653515862040) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115624272032) (lf 116560447045686) (lf 106115624272032) (lf 106115624272032)) (node (lf 7181475939) (lf 1103503963624030216) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 765688909446594572) (lf 3391829) (lf 3391829))) (node (node (lf 87046200935750735069642768) (lf 1117015860944044056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 118760544960648) (lf 136354743648356) (lf 118760544960648) (lf 118760544960648)) (node (lf 13355938164155175485482) (lf 1103503965503078436) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3219847) (lf 855768595756695574) (lf 3219847) (lf 3219847)))) (node (node (node (lf 188423) (lf 737291) (lf 8191264183819008819232) (lf 188423)) (node (lf 24741897609229) (lf 15435874344) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369429) (lf 9150611993433217990732) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007277) (lf 101164196741128) (lf 2007277) (lf 2007277))) (node (node (lf 10805715085) (lf 1035945571368353878) (lf 891817192172601406) (lf 10805715085)) (node (lf 105015777091751) (lf 105564659515436) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 1080987063388209242) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211559) (lf 891787499989942280) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 1080958476085461016) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 126456722931776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603338648727093284) (lf 1103503963892465676) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3473755) (lf 101165002047508) (lf 3473755) (lf 3473755))) (node (node (lf 1335331) (lf 1116978477548240924) (lf 1335331) (lf 1335331)) (node (lf 1495237412451287052) (lf 8265006136212335362102) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16108085478) (lf 1103486374122078256) (lf 16108085478) (lf 16108085478)) (node (lf 100064618266648) (lf 101166210138134) (lf 100064618266648) (lf 100064618266648))))) (node (node (node (node (lf 286731) (lf 1035913685531148316) (lf 107759119400982) (lf 286731)) (node (lf 125905692565667) (lf 10470015004) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 8855446061760190873654) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 1103492972668338246) (lf 679987) (lf 679987))) (node (node (lf 1269899) (lf 16644137080) (lf 8781442902787499622436) (lf 1269899)) (node (lf 4228259887) (lf 112158642372648) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 8412724220483030745172) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 7305631303900850290696) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 1080989264223535204) (lf 1071964470836527172) (lf 1220629)) (node (lf 12752076954) (lf 918828888023990316) (lf 12752076954) (lf 12752076954)) (node (lf 69825364451415) (lf 1117015861346893920) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424567) (lf 7969660049559096819724) (lf 3424567) (lf 3424567))) (node (node (lf 990878240020267148) (lf 1080969471201902616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369543813) (lf 14227947604) (lf 15369543813) (lf 15369543813)) (node (lf 135805189808295) (lf 134703328296982) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342697) (lf 6493992585651732906004) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1335435) (lf 126452897726504) (lf 6493992588950267789338) (lf 1335435)) (node (lf 100066766635142) (lf 8265105201110486532124) (lf 100066766635142) (lf 100066766635142)) (node (lf 1843407) (lf 8486466149786613104704) (lf 1843407) (lf 1843407)) (node (lf 2023543) (lf 5903588682303826657288) (lf 2023543) (lf 2023543))) (node (node (lf 7527046280383705464964) (lf 963875882433953856) (lf 882806693175001126) (lf 7527046280383705464964)) (node (lf 91882494649641645491159056) (lf 117656200593448) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1108007568553951430) (lf 116556689129556) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326223) (lf 7305658325498614562824) (lf 3326223) (lf 3326223))) (node (node (lf 84023517438318590189256710) (lf 963856087935844376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819292319) (lf 1026915279752085548) (lf 12819292319) (lf 12819292319)) (node (lf 193520556769312) (lf 1103458883646619656) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293511) (lf 828750301761896460) (lf 3293511) (lf 3293511))) (node (node (lf 12819095707) (lf 117654858416152) (lf 12819095707) (lf 12819095707)) (node (lf 127008023044291) (lf 16107044954) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642281) (lf 1103492970118201376) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359091) (lf 999900282278887444) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9463472261) (lf 13690830855) (lf 747685506053357600) (lf 9463472261)) (node (lf 10920940888539839889416) (lf 954857684640038952) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 6107603027) (lf 954875279644983372) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 7010429355525432049672) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302663) (lf 112158642372619) (lf 1071947978162110502) (lf 1302663)) (node (lf 12282388627) (lf 125352782102568) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509781) (lf 9150611998930776129622) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244315) (lf 855785093397463048) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 126450682626072) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 125356540198966) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 1103466580496564236) (lf 15504023779) (lf 15504023779)) (node (lf 3539285) (lf 101164465848332) (lf 3539285) (lf 3539285))) (node (node (lf 106113677910173) (lf 1117018059967332376) (lf 106113677910173) (lf 106113677910173)) (node (lf 99739700883462732043010058) (lf 136354877866086) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 134702523793446) (lf 15906676941) (lf 15906676941)) (node (lf 3408255) (lf 747685501624123414) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1368199) (lf 15033524320) (lf 1071944679627227168) (lf 1368199)) (node (lf 97318390292621) (lf 1032232) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544182333624451366932) (lf 1117004865827848268) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826438225983) (lf 909801896485765128) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456905) (lf 1117010364661170262) (lf 972885284000301124) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 11543461932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287405265141786) (lf 125352782102618) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326247) (lf 8191327221019652587528) (lf 3326247) (lf 3326247))) (node (node (lf 2214830093) (lf 12885426200) (lf 2214830093) (lf 2214830093)) (node (lf 55531042021443) (lf 12885934144) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099004218327990436) (lf 1103469879568367636) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375457) (lf 6051225691885624573972) (lf 3375457) (lf 3375457))) (node (node (lf 3422904355) (lf 7822194192156302082076) (lf 3422904355) (lf 3422904355)) (node (lf 15906480331) (lf 864791192469504054) (lf 15906480331) (lf 15906480331)) (node (lf 16040902862) (lf 1103500667773452336) (lf 16040902862) (lf 16040902862)) (node (lf 117656804573208) (lf 91266444738582) (lf 117656804573208) (lf 117656804573208))))) (node (node (node (node (lf 548899) (lf 100064618266664) (lf 111057654333462) (lf 548899)) (node (lf 1026915284114751620) (lf 8412535038512355262492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695943) (lf 1080963973644107830) (lf 1695943) (lf 1695943)) (node (lf 2007251) (lf 1103512763877933126) (lf 2007251) (lf 2007251))) (node (node (lf 24740957921293) (lf 1138814) (lf 8191327236412815376420) (lf 24740957921293)) (node (lf 7449468971) (lf 1026937269984591912) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 1008922873220038740) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293449) (lf 6125057697579801018376) (lf 3293449) (lf 3293449))) (node (node (lf 10182981046451145187332) (lf 126453166194790) (lf 999907975907491910) (lf 10182981046451145187332)) (node (lf 532509) (lf 954857685043019820) (lf 532509) (lf 532509)) (node (lf 123710025162911) (lf 1080989262411546724) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309887) (lf 747674506507763724) (lf 3309887) (lf 3309887))) (node (node (lf 2214846487) (lf 963886874261880856) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172895966150788) (lf 14362034262) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108012517094375590) (lf 1103478676064174106) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457387) (lf 738671709728833556) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597603) (lf 131950724382760) (lf 972878684917268506) (lf 1597603)) (node (lf 1035927981061849222) (lf 1008892084881145884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1974477) (lf 9150593972437638709312) (lf 1974477) (lf 1974477)) (node (lf 8121147447) (lf 7305541231908302716936) (lf 8121147447) (lf 8121147447))) (node (node (lf 385041) (lf 1026926277217255488) (lf 999900283486847014) (lf 385041)) (node (lf 132504104607889) (lf 131948912263208) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106603545) (lf 1026938369496268886) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277077) (lf 747672311913824264) (lf 3277077) (lf 3277077))) (node (node (lf 18143619768341) (lf 1080949679992307736) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362592289) (lf 9150593961442522431532) (lf 4362592289) (lf 4362592289)) (node (lf 123710025179297) (lf 1103472077786349576) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260747) (lf 6125057699778824273932) (lf 3260747) (lf 3260747))) (node (node (lf 1318945) (lf 123151745499160) (lf 1318945) (lf 1318945)) (node (lf 13356277897) (lf 126458870415456) (lf 13356277897) (lf 13356277897)) (node (lf 13282196226605860044840) (lf 1103473179177041956) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3252619) (lf 8191246162823429537812) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 14228185172) (lf 882806692772347936) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 12214255656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430150867) (lf 8855401037858544992332) (lf 14430150867) (lf 14430150867)) (node (lf 206716307161176) (lf 8191020976244990836744) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187857) (lf 116555346771979) (lf 999892582744703018) (lf 1187857)) (node (lf 34638307680295) (lf 126452293746728) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930391) (lf 1080981565830152278) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178785) (lf 101164197412872) (lf 3178785) (lf 3178785))) (node (node (lf 10404368998033136959498) (lf 11543085080) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624713411) (lf 136351656640566) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 1103475376589717516) (lf 15504007331) (lf 15504007331)) (node (lf 3490135) (lf 8781559983183671934988) (lf 3490135) (lf 3490135))) (node (node (lf 123705863938193) (lf 136347495776280) (lf 123705863938193) (lf 123705863938193)) (node (lf 927853687049044106) (lf 1032298) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 1103500667102363686) (lf 1957999) (lf 1957999)) (node (lf 85771235328007) (lf 999887084514967574) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 79790579942186610048679940) (lf 15435874315) (lf 7969741127546529169444) (lf 79790579942186610048679940)) (node (lf 130303739125901) (lf 1035927976698888232) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530389) (lf 8265105231896812109908) (lf 119311307530389) (lf 119311307530389)) (node (lf 1720444884026638398) (lf 1071931485487022088) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1450129) (lf 125351037190155) (lf 999907981276201030) (lf 1450129)) (node (lf 1107989974220161190) (lf 11543593004) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832804045) (lf 131949851967578) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 666609712141336588) (lf 3162411) (lf 3162411))) (node (node (lf 88521223397517) (lf 737304) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953940565911115702338) (lf 123158993305676) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 61029942616135) (lf 134702523645972) (lf 61029942616135) (lf 61029942616135)) (node (lf 3514795) (lf 7305604288900155785236) (lf 3514795) (lf 3514795))) (node (node (lf 15235063971) (lf 100066027552796) (lf 15235063971) (lf 15235063971)) (node (lf 121509793849485) (lf 954863185017077814) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657386792662138928) (lf 134703329247300) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 126453166161944) (lf 972874282441244694) (lf 126453166161944) (lf 126453166161944))))) (node (node (node (node (lf 1204357) (lf 105562444922920) (lf 122052770775062) (lf 1204357)) (node (lf 1368103) (lf 9150449837458353291292) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 918839884214009920) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 1103503968992739416) (lf 2023603) (lf 2023603))) (node (node (lf 81000833945388945089052676) (lf 1008906381149601846) (lf 828755801064947750) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 1117009263874179112) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 9150611997831264501844) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244301) (lf 7453223270889304653832) (lf 3244301) (lf 3244301))) (node (node (lf 954848892909928580) (lf 136348770959466) (lf 999917871512141912) (lf 954848892909928580)) (node (lf 69823350956087) (lf 954857687458938924) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269275294) (lf 1117018060370149476) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178821) (lf 6051225687487578062860) (lf 3178821) (lf 3178821))) (node (node (lf 4228112411) (lf 116555346771992) (lf 4228112411) (lf 4228112411)) (node (lf 12027736550504384708614) (lf 14362165334) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500755045) (lf 134700510019610) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309935) (lf 7969741118750436147220) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1409359877) (lf 8456044555) (lf 6125057710773940551712) (lf 1409359877)) (node (lf 26940786663433) (lf 1008892086894460956) (lf 26940786663433) (lf 26940786663433)) (node (lf 16174915729) (lf 8855464081656258527296) (lf 16174915729) (lf 16174915729)) (node (lf 7986798679) (lf 630578721601978376) (lf 7986798679) (lf 7986798679))) (node (node (lf 647215) (lf 1116998269764829248) (lf 7969885243834116915238) (lf 647215)) (node (lf 1080969475564863632) (lf 1035951066443415592) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526963769429) (lf 1117010363385856086) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227927) (lf 7969759126551875895304) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233367) (lf 327704) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691389089) (lf 1116987273641803820) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101272225) (lf 1103489669972656136) (lf 15101272225) (lf 15101272225)) (node (lf 3391821) (lf 6494001588452941152268) (lf 3391821) (lf 3391821))) (node (node (lf 53330676293661) (lf 8456454168) (lf 53330676293661) (lf 53330676293661)) (node (lf 1777861) (lf 15033417824) (lf 1777861) (lf 1777861)) (node (lf 1630363545429098570) (lf 1103489671851704356) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3449251) (lf 972858890352525332) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 14362402902) (lf 999900283084193824) (lf 13221666949)) (node (lf 26941055131685) (lf 14362001448) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 8855446073854818779212) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437688) (lf 738665108095549448) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2214731785) (lf 117656804606038) (lf 1071957878195994672) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 1117024657037197352) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885013) (lf 1117010363788755030) (lf 16711885013) (lf 16711885013)) (node (lf 3293473) (lf 882780300735184904) (lf 3293473) (lf 3293473))) (node (node (lf 711654513434574986) (lf 963864884028997656) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161600707) (lf 117660629778496) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 1103489670241091596) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342681) (lf 720657306387398676) (lf 3342681) (lf 3342681))) (node (node (lf 1008894837821505680) (lf 10469310492) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1679437) (lf 7527136373262611120182) (lf 1679437) (lf 1679437)) (node (lf 69826572574799) (lf 134702523826218) (lf 69826572574799) (lf 69826572574799)) (node (lf 9328459800) (lf 972867685371379734) (lf 9328459800) (lf 9328459800)))) (node (node (node (lf 9740061028098951421958) (lf 868363) (lf 765702103586127908) (lf 9740061028098951421958)) (node (lf 130303739076749) (lf 1035933474257109032) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 8855401042256591503444) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3252619) (lf 7010456377123196321800) (lf 3252619) (lf 3252619))) (node (node (lf 1812127763) (lf 9060728922) (lf 999910180299456586) (lf 1812127763)) (node (lf 136352328261814) (lf 819749697295401004) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 8855464099248444571744) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 6124985642184786214924) (lf 3309867) (lf 3309867))) (node (node (lf 121506572230797) (lf 868376) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295802051) (lf 131955086458956) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563847118798918) (lf 1103500665894404116) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457381) (lf 6125039689778361270292) (lf 3457381) (lf 3457381))) (node (node (lf 12013887651) (lf 117658213859356) (lf 12013887651) (lf 12013887651)) (node (lf 14832738445) (lf 9150548930943806783542) (lf 14832738445) (lf 14832738445)) (node (lf 16175194289) (lf 16443179112) (lf 16175194289) (lf 16175194289)) (node (lf 136348502523928) (lf 111063023042582) (lf 136348502523928) (lf 136348502523928)))))) (node (node (node (node (node (lf 286725) (lf 10470121500) (lf 972881979022753814) (lf 286725)) (node (lf 55528357437477) (lf 10469851164) (lf 55528357437477) (lf 55528357437477)) (node (lf 5302214727) (lf 100064014581814) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 1103503967650562116) (lf 974899) (lf 974899))) (node (node (lf 352267) (lf 16107266160) (lf 7969786163542802956324) (lf 352267)) (node (lf 1062946280693858444) (lf 112157300195368) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 116555346821204) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 6125039683181291503624) (lf 3482023) (lf 3482023))) (node (node (lf 12013756563) (lf 123154363039840) (lf 122058139566174) (lf 12013756563)) (node (lf 12819194011) (lf 864785693569187884) (lf 12819194011) (lf 12819194011)) (node (lf 69825498701911) (lf 123153758896224) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309873) (lf 7231790286609372577804) (lf 3309873) (lf 3309873))) (node (node (lf 720662262378037388) (lf 954868679756480536) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369609413) (lf 123159530176596) (lf 15369609413) (lf 15369609413)) (node (lf 127008828350631) (lf 134701314785302) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457383) (lf 8191075026037589147668) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335431) (lf 123154631229480) (lf 7305631313796454940698) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 954848888949997596) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695949) (lf 963875879414054976) (lf 1695949) (lf 1695949)) (node (lf 2040053) (lf 5460866824533992112136) (lf 2040053) (lf 2040053))) (node (node (lf 112711552966797) (lf 100064618856502) (lf 792724800862027814) (lf 112711552966797)) (node (lf 62125695639569) (lf 1035945568885194792) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108007568621101266) (lf 1035944470984310868) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3244303) (lf 6272640657369000624136) (lf 3244303) (lf 3244303))) (node (node (lf 30238650343447) (lf 774704900767711256) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953575607) (lf 9150548925446248644652) (lf 12953575607) (lf 12953575607)) (node (lf 193520556818520) (lf 131949851967594) (lf 193520556818520) (lf 193520556818520)) (node (lf 3211591) (lf 7969687071156861091852) (lf 3211591) (lf 3211591))) (node (node (lf 10805829787) (lf 1008923970718318616) (lf 10805829787) (lf 10805829787)) (node (lf 14430101703) (lf 15301640282) (lf 14430101703) (lf 14430101703)) (node (lf 66528037642341) (lf 134702523744288) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457393) (lf 7969786154746709934100) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630618117) (lf 12214919222) (lf 828753601639006240) (lf 4630618117)) (node (lf 57727112224777) (lf 11543085096) (lf 57727112224777) (lf 57727112224777)) (node (lf 1080987069697327248) (lf 8412670172889455689804) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16712130743) (lf 6124985639985762959368) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695889) (lf 112157300195339) (lf 8781623047872106397734) (lf 1695889)) (node (lf 1378131176212152338) (lf 1035953265466703912) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 12691900403601495457816) (lf 1008923972731666518) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3522841) (lf 8191147077034557440008) (lf 3522841) (lf 3522841))) (node (node (lf 48930482233353) (lf 6040125464) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115624206496) (lf 117659958689846) (lf 106115624206496) (lf 106115624206496)) (node (lf 6778806339) (lf 134699302060040) (lf 6778806339) (lf 6778806339)) (node (lf 3424597) (lf 7453277316283856453644) (lf 3424597) (lf 3424597))) (node (node (lf 87046201075363972919820304) (lf 123153758814232) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1663051) (lf 15301853284) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 134701181108260) (lf 16175177957) (lf 16175177957)) (node (lf 3416479) (lf 972862187813158934) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 1138778) (lf 8191327234213792120864) (lf 319495)) (node (lf 3288703013) (lf 868392) (lf 3288703013) (lf 3288703013)) (node (lf 48933972254741) (lf 1026932873683042380) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007261) (lf 855758700152012808) (lf 2007261) (lf 2007261))) (node (node (lf 11879456909) (lf 117654858416139) (lf 972881985465417790) (lf 11879456909)) (node (lf 135802102669479) (lf 112161729380396) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224275482) (lf 1117015860944044122) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227943) (lf 8781541966586139164680) (lf 3227943) (lf 3227943))) (node (node (lf 1946378261) (lf 1116987273641295896) (lf 1946378261) (lf 1946378261)) (node (lf 1613893) (lf 12885770304) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 134699570495500) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490139) (lf 972858889278242836) (lf 3490139) (lf 3490139))) (node (node (lf 2617548835) (lf 85770363011100) (lf 2617548835) (lf 2617548835)) (node (lf 182524098150412) (lf 8412580088802280210486) (lf 182524098150412) (lf 182524098150412)) (node (lf 131957436235982) (lf 1103489672657010736) (lf 131957436235982) (lf 131957436235982)) (node (lf 105562176487448) (lf 891803990382395414) (lf 105562176487448) (lf 105562176487448))))) (node (node (node (node (lf 548875) (lf 94567328481320) (lf 972886377069330454) (lf 548875)) (node (lf 125905692565637) (lf 7822239228152575868956) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 1008906380545622070) (lf 7449731143) (lf 7449731143)) (node (lf 1666396739890462770) (lf 1103500669249847366) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1400971) (lf 1032199) (lf 972878685588357156) (lf 1400971)) (node (lf 7449485359) (lf 963886874261880872) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 8486511196778003169364) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 7969714090555602108424) (lf 3211529) (lf 3211529))) (node (node (lf 46731190542357) (lf 1117018061242564708) (lf 8191327255104513048646) (lf 46731190542357)) (node (lf 11946770586) (lf 8855355984270085161004) (lf 11946770586) (lf 11946770586)) (node (lf 69825364418591) (lf 8855473108646722584676) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309885) (lf 8191020978444014092300) (lf 3309885) (lf 3309885))) (node (node (lf 990879889489035404) (lf 1116998268757737496) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377247941) (lf 131955623329876) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 134703462531094) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359083) (lf 7010501419716539875348) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597579) (lf 126453166161960) (lf 828753601236353050) (lf 1597579)) (node (lf 126455045701766) (lf 8412679153700431380508) (lf 126455045701766) (lf 126455045701766)) (node (lf 1974479) (lf 8855401031261475225664) (lf 1974479) (lf 1974479)) (node (lf 8523817079) (lf 6051162634893771505672) (lf 8523817079) (lf 8523817079))) (node (node (lf 7527046286980976582794) (lf 105562176700480) (lf 891813892429758502) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 125351037190184) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 9150666041026793046100) (lf 1777753) (lf 1777753)) (node (lf 3178773) (lf 7453232278088559411208) (lf 3178773) (lf 3178773))) (node (node (lf 84023517546404981246148614) (lf 85767946993688) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105565935550622) (lf 1035922479141044268) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101321437) (lf 1103463281693196296) (lf 15101321437) (lf 15101321437)) (node (lf 3342663) (lf 7305631306099873546252) (lf 3342663) (lf 3342663))) (node (node (lf 14966579355) (lf 1080981565829988376) (lf 14966579355) (lf 14966579355)) (node (lf 8486466157489704943750) (lf 16643981402) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 1103500666699710496) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391859) (lf 101165002719252) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000343173) (lf 13691314252) (lf 7969786161343779700768) (lf 10000343173)) (node (lf 10920940892388331929608) (lf 963864884028997672) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5704933443) (lf 8265105227498765598796) (lf 5704933443) (lf 5704933443)) (node (lf 2039929) (lf 7305577260705321746440) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 963886877550231636) (lf 792726999885283370) (lf 1695879)) (node (lf 1466531) (lf 126450951569448) (lf 1466531) (lf 1466531)) (node (lf 14564384981) (lf 1026938371241181270) (lf 14564384981) (lf 14564384981)) (node (lf 3277083) (lf 891813890416492552) (lf 3277083) (lf 3277083))) (node (node (lf 10404098780955983101962) (lf 7113867288) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5033730115) (lf 126456051843126) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 1103469879031496716) (lf 15369789635) (lf 15369789635)) (node (lf 3359063) (lf 7453340366678639755276) (lf 3359063) (lf 3359063))) (node (node (lf 123705863954589) (lf 1080990361923141656) (lf 123705863954589) (lf 123705863954589)) (node (lf 99740291179273090748661770) (lf 15436071014) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 1103489671985922086) (lf 15906676909) (lf 15906676909)) (node (lf 3441023) (lf 101165807435798) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1630343) (lf 15301927012) (lf 6494001601647080685604) (lf 1630343)) (node (lf 130304007577771) (lf 954863182198259752) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531270608053633044) (lf 9150666036628746534988) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640414) (lf 972852292208476168) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187977) (lf 117656804900950) (lf 999906881764573252) (lf 1187977)) (node (lf 1107989974287311026) (lf 123156845821996) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15101305045) (lf 126452293746778) (lf 15101305045) (lf 15101305045)) (node (lf 3375401) (lf 972852293282758664) (lf 3375401) (lf 3375401))) (node (node (lf 1946329101) (lf 13690830872) (lf 1946329101) (lf 1946329101)) (node (lf 55531042086981) (lf 116561923440716) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 1103472078591655956) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408225) (lf 6125012668180596998164) (lf 3408225) (lf 3408225))) (node (node (lf 11208532131) (lf 8264916049926136627228) (lf 11208532131) (lf 11208532131)) (node (lf 13758980237) (lf 8855355989767643299894) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 1103503966308384816) (lf 1974385) (lf 1974385)) (node (lf 125353386082328) (lf 1071947978161569814) (lf 125353386082328) (lf 125353386082328))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100059182333963) (lf 999917870841004054) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 8265006121918684200988) (lf 125355399856260) (lf 125355399856260)) (node (lf 1827023) (lf 100064014712886) (lf 1827023) (lf 1827023)) (node (lf 2007219) (lf 1103500669518282826) (lf 2007219) (lf 2007219))) (node (node (lf 42334217674757) (lf 864791193073483830) (lf 972867686445547556) (lf 42334217674757)) (node (lf 4228243495) (lf 1035944469373550632) (lf 4228243495) (lf 4228243495)) (node (lf 103367511405016791359471638) (lf 8486529211176512684116) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326217) (lf 6493992579054663139336) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670547) (lf 1117019160754192486) (lf 8781650087062056714310) (lf 117108525670547)) (node (lf 368669) (lf 8265096202707324796972) (lf 368669) (lf 368669)) (node (lf 123160269340878) (lf 1117018059967381604) (lf 123160269340878) (lf 123160269340878)) (node (lf 3350935) (lf 909804095509020684) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 1008922871206674456) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 123159664394326) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 134702523695130) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506539) (lf 6494001592850987663380) (lf 3506539) (lf 3506539)))) (node (node (node (lf 7158066364012550996100) (lf 136348502523944) (lf 999900282681540634) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 85770363420700) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679505) (lf 1008911878103760960) (lf 1679505) (lf 1679505)) (node (lf 8523800679) (lf 7453115184498247565320) (lf 8523800679) (lf 8523800679))) (node (node (lf 647185) (lf 1035933476472012864) (lf 101166210678822) (lf 647185)) (node (lf 105564995944592) (lf 136347495645224) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769431) (lf 1035945568885227606) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326229) (lf 8781397851398063046664) (lf 3326229) (lf 3326229))) (node (node (lf 13745439023113) (lf 1116978477548142616) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356162593) (lf 1008900882987483180) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321377) (lf 1103478674856214536) (lf 15101321377) (lf 15101321377)) (node (lf 3293515) (lf 6493992581253686394892) (lf 3293515) (lf 3293515))) (node (node (lf 53328528793625) (lf 7114276888) (lf 53328528793625) (lf 53328528793625)) (node (lf 1777863) (lf 15033253984) (lf 1777863) (lf 1777863)) (node (lf 61030076801099) (lf 1103475378200330276) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375481) (lf 891794097059708948) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074117765) (lf 14227767307) (lf 891813892027105312) (lf 11074117765)) (node (lf 11611234467) (lf 12885426216) (lf 11611234467) (lf 11611234467)) (node (lf 14295916739) (lf 9150548943038434689100) (lf 14295916739) (lf 14295916739)) (node (lf 206716307046488) (lf 666607518621007880) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1140957193) (lf 1080980466318344203) (lf 891813893100847152) (lf 1140957193)) (node (lf 34638307680279) (lf 131948912394280) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711885015) (lf 1117010363385987158) (lf 16711885015) (lf 16711885015)) (node (lf 3211553) (lf 1071957875511640072) (lf 3211553) (lf 3211553))) (node (node (lf 10671595675) (lf 864785690750451736) (lf 10671595675) (lf 10671595675)) (node (lf 14161584323) (lf 12214845494) (lf 14161584323) (lf 14161584323)) (node (lf 1035953273856082082) (lf 1103478675124649996) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178841) (lf 972854492306014220) (lf 3178841) (lf 3178841))) (node (node (lf 123708011454621) (lf 8456585240) (lf 123708011454621) (lf 123708011454621)) (node (lf 113263389532298) (lf 136355548954736) (lf 113263389532298) (lf 113263389532298)) (node (lf 62129856929895) (lf 134701315325990) (lf 62129856929895) (lf 62129856929895)) (node (lf 85770966892568) (lf 87967909806102) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 9739988966106397196292) (lf 15436177510) (lf 747687705076613156) (lf 9739988966106397196292)) (node (lf 97318390243469) (lf 963875879145439272) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 8412679184486756958292) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 5903651732698609958920) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 7114276875) (lf 108864000032838) (lf 1204243)) (node (lf 136902151184567) (lf 131952938975276) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 136347898544218) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 5682263784414951669772) (lf 3195179) (lf 3195179))) (node (node (lf 121506840682651) (lf 15033171992) (lf 121506840682651) (lf 121506840682651)) (node (lf 11953868503918561476612) (lf 125358016593996) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029942616103) (lf 1103486372243030036) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375461) (lf 7453178241490100633620) (lf 3375461) (lf 3375461))) (node (node (lf 11476983971) (lf 105563585773596) (lf 11476983971) (lf 11476983971)) (node (lf 130305886871693) (lf 963870381855916086) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317723713584) (lf 134703731900490) (lf 202317723713584) (lf 202317723713584)) (node (lf 9060565016) (lf 96764002959382) (lf 9060565016) (lf 9060565016))))) (node (node (node (node (lf 1335429) (lf 116557292929064) (lf 130849266532374) (lf 1335429)) (node (lf 56628540153895) (lf 864776898818342940) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714443) (lf 8855355995265201438784) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 134704670769240) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017446539126980612) (lf 1008906378532012043) (lf 828759099599880230) (lf 81000834017446539126980612)) (node (lf 35737416605737) (lf 116556688949288) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976631495) (lf 1026937271729553492) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260685) (lf 7969732104954111623176) (lf 3260685) (lf 3260685))) (node (node (lf 116558702747794) (lf 8456585227) (lf 8781650096957661364312) (lf 116558702747794)) (node (lf 69823350956063) (lf 963864884297777196) (lf 69823350956063) (lf 69823350956063)) (node (lf 1008928926440472734) (lf 1117019159479009382) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195205) (lf 6125012663782550487052) (lf 3195205) (lf 3195205))) (node (node (lf 6375596059) (lf 1080980466318344216) (lf 6375596059) (lf 6375596059)) (node (lf 12027736550504854511622) (lf 131955757547606) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 57731273498665) (lf 1103472079396962336) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342703) (lf 8191102047635353419796) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483101701) (lf 11543085063) (lf 828752502127362080) (lf 2483101701)) (node (lf 57727649128487) (lf 8486529180390187106332) (lf 57727649128487) (lf 57727649128487)) (node (lf 1974497) (lf 9150611986836148224064) (lf 1974497) (lf 1974497)) (node (lf 7986798647) (lf 666607513118081032) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 105562176995392) (lf 8191246172719034187814) (lf 81605370723245044590002182)) (node (lf 131954281685136) (lf 123152416636968) (lf 131954281685136) (lf 131954281685136)) (node (lf 53332287332377) (lf 8412724221582542372950) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277079) (lf 8191120055436793167880) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346057) (lf 105557411561496) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691323553) (lf 9150666019036560490540) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714764448) (lf 1103490769484300296) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457357) (lf 828753600296828940) (lf 3457357) (lf 3457357))) (node (node (lf 53328528744465) (lf 1026943867054456856) (lf 53328528744465) (lf 53328528744465)) (node (lf 1613961) (lf 126459138850916) (lf 1613961) (lf 1613961)) (node (lf 1630363545429098538) (lf 1103490771363348516) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473785) (lf 8781623037976501747732) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221798021) (lf 14362001419) (lf 101165808025632) (lf 13221798021)) (node (lf 3288703019) (lf 737320) (lf 3288703019) (lf 3288703019)) (node (lf 963886882651390098) (lf 9150593979034708475980) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1121531563521802424) (lf 747672307484508168) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288473609) (lf 1026938371845161046) (lf 8191327243009885143088) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 131949851967528) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950553) (lf 1026943867054456922) (lf 16711950553) (lf 16711950553)) (node (lf 3195173) (lf 7453376393276635529224) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 1008900880973791256) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 12885639232) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727339076) (lf 1103490769752735756) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359067) (lf 738671705165316116) (lf 3359067) (lf 3359067))) (node (node (lf 1008911880453079196) (lf 864776894657396764) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 42336231399437) (lf 7822284278442500816950) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 1103500667370799146) (lf 69826438324327) (lf 69826438324327)) (node (lf 196615) (lf 999889283538255894) (lf 196615) (lf 196615)))) (node (node (node (lf 79174032212100) (lf 1138794) (lf 828759099465662500) (lf 79174032212100)) (node (lf 792728653582860428) (lf 1116998268757737512) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406036) (lf 9150548947436481200212) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260675) (lf 7305604282303086018568) (lf 3260675) (lf 3260675))) (node (node (lf 3422773267) (lf 8456454155) (lf 111063023288394) (lf 3422773267)) (node (lf 16644513974) (lf 8855256905078282829868) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034775) (lf 9150612004428334268512) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 6272559594774731063308) (lf 3178801) (lf 3178801))) (node (node (lf 88521223348365) (lf 16107044888) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369543875) (lf 136353133035596) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 1103503964429336596) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506533) (lf 828750302298767380) (lf 3506533) (lf 3506533))) (node (node (lf 15235113123) (lf 10469720092) (lf 15235113123) (lf 15235113123)) (node (lf 15906480269) (lf 1026920777310224438) (lf 15906480269) (lf 15906480269)) (node (lf 16175177905) (lf 1103489673596534846) (lf 16175177905) (lf 16175177905)) (node (lf 9060728856) (lf 118759604551702) (lf 9060728856) (lf 9060728856)))))))
set_option maxRecDepth 524288 in
private def p39073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34a94fc4170a414a7616c86eaa53710dc06952998076027a94bc6910df14a3e06f8407251d4a5606f840d0af24a3a356c6ad017d0c963368324a527018c09d812c87a316e41e8529185a608b2947c2490cfb018c33e528d89221034340839ea5171a8c05f5289817e1a8c3e1868d00f1086e10d82228f5f1f1c3d7860ea50f04ec06e807d80c601f24dec4ff0a0e26f2942c05b02354a0e0318239007e01d2940c6910e0549fe8ea807ca4fb04ec06e823d05161baa93dc06300ed49e6031804100ed49de19b82aca3db0644062866d0bc60c8c2f78331057d1bae03192150ed61bac1108011000e47b290ac0630d2a1b0490a5205a40a089a389c79b0e2549d690486cc8dfb1dac37e5271833a021493847218f6a1c82939c1f105051cbe38b872ea4e30c840a787150ed61b42371c6e3017d49be02b827124db07c4108526b8d4a02fa934c3410605499e91681c2a4cb0cec17a526385ca0d1a8fdc1ef23f548c602d9230a4c3193c17f525f80c6035c04d807724bb1a4434e525b81fa04aa92cc45109fe139a92bc4ff1a011bce226846884a7021c129424b84961bcc3df5255a4121b628e4c06b009e47228bbc06b009e45da350c6fd0ed61a82929c0e704ee0ada054c08b01ce09dc05446f38f521bca928c5fd0bd1493e1d584aca37f113426091be8d131a243a5524da30e14a2925c62f0ca549263e687618f8e1d82923c529248b461c32a47bb8f7a1eea355c6ab017d490e3aa87750fa51d163e38744a48316442ca84230bd148fe0eb8346a47b18e42838672a47716748a351d381ca474a3e4c7cb0f9246e2358c6b10f8a1a3a917c051245d48e620c85eca46f006c91752358832034a919c04f245d48c60f78210a3eb095405f91f50ded1bd63e186f4a45f01ac91746e78f6a1b9a917c0ef00fd48b636c86918f6a1a42915c065017e481c099522981e614f40f0469b8f8a1a6a8ebd1d70555489e89a8776a3c3183c8f087768153015c05452258dca488e3e286f6a40b4814373521983ae0d22900c0672431477e0c98163017e0274371c6a30f861a62341c41323bd1a0639780bf0d061ab233bc6e30dd619dc340868d0e5a4802910c6a7017d19f605f86a30d4e19dc33e868d0e5248069008078a43f02fc1cd86a7243b1ed4394521b8dd61dac396521983d6088a8efc08b23bd485e1a884910741485603a80050255484e04d82a90d3648463e28700a41f0244906c41301a5482e90380bea407480c05f52098f6a1af2903c6bd240b1ed435352038d52459c09547078d021c1a900c0090735474e045817f23a51ae63e186b8a3ff019401f80dd027647f603a91d5817e475434651fb80da0b9411646cf8f361b3a8f4d1e90dc547e60cd812aa3ef1f0c37146cb8f8a1b2a392c7c30e4947d63e286a4a3e703840e180bf23aa1b528f8c0c5056d47be071807e8d7f1afc3cd86e8a3db04ac03a91eb8d7247a63e1868ca3cf1b5c8f2c7c50d61478e1dc84a2a3c31f2c3d651df87de0f5a8eec6810dd5476e3e687918f8e1e4210dc6eb017e1a0435542138426007c10d51d983d608828ebc0bf0dfe47563e186a2a3a7015405451d180da07bc11647a780da07bc11746878d0e1e9a8e7c62f0ce2473689b8650a397008401a8210a39303ac03f51c7876212a289dc62f227547162578654a38718ac1c284f508f947060fc81fb0c49196e31384dd0cb546fe23591bd8e961954344c6890f811a2e34587c8a37706ec29451b98c5e19ca345c68b0f6e19528dbc6470c4e0bdc32f51b58c5e19528d9c1f5006d46c6294844b0ee21d1c23551af8c7619ca385c7cb0e1546b629391ab8e8a1f1c3b751a988a2139a8d3c44d08d546962259192a347191431384d70cb51ec63d8860e8e8f1ef43a351a181e60d22362c6890d89467e3a1875f8f961d7a8cec75f0f961eda342c6270cb50b7e342870d05bd466e30787630f7a1ec23a7c7cb0e9d4666185830d059e096215ac2b501a5465e01880330aad46560ff8258a327190425c9191825212528c7c6132295463633785f30f921f2c3d0518b8ca2462629391878f761ef43b851858c5215a4334847ca30718ec18e82dca303112c234517f83e607c4187517d861e45ee04781f104b145e6035917781da01fa8bac4ef03be07740d48342a2e7040c08d43d386b60f4a8b8c09108360d6c1ed516f823600c410b516d85561b8c3e186fea2d7031c06881dca2d31cac8b3c79b0d7d459606580cf006d07d60f981f50c49458e3228516a2c301bc32d86430c8a0eba8afc42501a5457620b915a9f6b3eec7b4848f1f69456e0d585188cc3190c330515981d6078e035807e83bf078c06281de8cc7137c33151578c4e198a255c341057d0f4e048841b07a51296255861b0949455629d866aa2a714bc335514f8762129228dc09106aa453a28bc51b01a2145a8a8c1ab0a6e105c28e514f87d2104c1e9514d8c6a130c32a514b89f219aa8a4c3cb0b81451e3298561228b1ee43bcc7c70ef1450e278866aa283188c30d81ad05dd44fe1e584eaa27b10b422080d2a277194c89cc671226f1edc89ac7cb0f9144ce31984bb0ca944c6084815ca25f187c30d822d0b2944b68968c910966330a896c4b7097a31f2895c6350ca92c2618a8317161127ce50d831313e544a622b8459006d08d60fb8234a24f13fc892c45109c9) (ReplayFast.packedGroup 6 0x40ee00e8210a01301640554fc980b6085a7e2cfc5033640227e2cfc91f8a068c81d4fc9834206740d28fc8a013067c0ce9008a6ab09249a9c35126a30e6c9a7d2b100f14d360d580f30dc54d2e03284910f7a45a409946998d721a629a4c16901350c86146833706414d1e3148216a68b010406f824900f14d0e14683370d561c54190534181b60f7c023809ea67f13cc0c7533d80820e6c99dd2b124f54ce6278815d003a02aa99bc04d01554cd62fe93338832179a998c5d108054cbe06385e8a4cf0cdc0cb9266a65b14e4335532b807e01e2994c5fd057d4c9e2ab8624a3a703c48e9817f00aa09ec0558125264b13d4991c62b0cd54c86045818ca63f13dc335435f86be0d74312531da3d2088a92dc2d924b61afc110531b88aa11f294bc27b252d4a4e02680a904ee4a4a98cc44d09c94a0e0f3928323d2088290dd21b04494c5e21083aea62b058c0e153138a6e0782988d27b261f497404e45ff8bfe19aa986c2790cd54c2e14a9220a61317243355307865e4c16164830ea6070afc2e58284a6030ca406952ff83624a4297ec1b122bd4bee267845523854be61a68398a5ef071404e869b0dad4bd600a839aa5e710942f5521ba4360e7a978c6b30d391a8601d80d70d414bbe0969167002d4bb6074818507fa02aa975c5670cd54ba639886ad0d1a1cbc03c800907314b9e313866aa2db0a2c2bb85f122da088a372c2230dca1bb4384872f0ed60dec1ce84b30b654b962488132a5c7157410552e188ce044a96fd17f04214b7635a8016a5b709f433551d9a3d2476296cc05103c54b5e16982f8a5ab15e41a6839aa56b10541d75299867a0be294bc3ff01594a5621180d2a52702b427c8188843300c410c518f870e17348c78568a51f1ae48fc528b81d20fec05646a181361a8412a435986b200da93ec0f303b949de94b80788307060c335435786b20d5c312525f80ea47ac8fc5217809e078a909c7730a4d4816145823723d947fe09084f7031547b606d804504d24582179c13b23f10bae175861d05e5477e1139175a4360e6a37dc6fb0e260c82353c06d0d4d45be20891eca2c3020c90946bd81061af210dc06704352c26033920493e703648ef47cb81124a3a3e3c28b252919de03486768f8b06548ff47c3851a49da1e8c08907a11ef620492168f6b020c92f47b38c4e45823d8c4f722e91eb602d916e8f5301bc95a479f832a4a4a3cec19524f91e6e04192988f2b016c10846638c4e198a03cc06300f101d6031807480f7018c03d414f810a053a110c0670441027e041809e84ab021c12a4151810a05420aac08502a90e76034839c873701a41cd409b8106026a1e7c089079d0e660348398874301a41d0439f80d20e7a0a9c08502a5089603382248453019c114422380ce088a113c067044d04ce0328132825b0194096412f80ca04ba098c065026104ae032812a879b02241e6409d810602723c7cb0913e51e163de87b08ef71ef43c247538f7a1d4a386c7bd0e191dd63de877a8e7b1f1c39e46d38f8e1b4a33dc7b50cf51d663da87588dc31ed437046b38f6a1aca398c7c325151c6e3e187308d8f1c6c36347738eea1dca3b3c7750ecd1d563ba87548e971dd43a547418eea1d023c6c7a90f291e1e3d487868e7f1ea439f477d8f521df233fc7cb0cfd1e2e3e5878e8f031f2c3c047178e2e1e7a3b5c7170f191d7638b875c8e471c5c39143198ed60c62163c76b058d1d6e3b5879c8e3f1dac3c5470f8f361d6a36dc79b0db519e63e286788e131f1438f46df8f8a1b7a307c7b30c1d19fe3d6860e86331c3c18c42c78e120b1a00bc67f002d19ee33d80168cf319e400b526781ba018c93351d980ce47628fcc0fd00ca47e2966c19325994b4e321865aa32b023c8ca46618c4e19828b9c05b22e502c604580b0815b022c056456b8c5215aa116c06d04590f5604883d487b302441ec423180da08c2117c06d045d08ce036823284b3023c12c447f8c5611fa055c08b015502be04580ae8ad318a42b445718c5215c22b6c6290ad915be314856e890b18ac24244818c56120223ec62b08f9120e31584828cbb189c32e465f8c4e197a898c08d22610576046815ca5a3190c342423580da08d2967c1470389499e93380749ca339440b28e36a59b021407d8161029d4b2e1ff91549f073e0c0b181611e153e0e79881651f05484614680e1066e0aa237bd2110ded496e0ce806705b2496a964c53722b94b1e02a811aa58b06ac29a81dc875f01bc1d74711a4121c42961d2150e2b1dac38a4b1f8a0e2c7a39cc7170e711b263e186c8a583020c06d8269008a026a95fc03307294af601a83948d530eac25440bf8d5202fa95dc04d22b147be026806b23dd4ae60289158a2f301448bc52b7809a45e295ac0f5082a034a948c0f50dc7105c069407f804e007c03f46bd8dc6027a35ac79b0d691a9e03180bf00c61a9c3da86bd252204aa959c33703854ac6392868ca55f1b2c39352ad81e6034a955c4190bd11a9605f87330d49495692a81c887a30d441e85205a40a02fa8ecc29123b11cce3e28732a553023c06943d781220f5a351c063017e1a8c3e1868d00f2001c10d52a78566034a903c33b05e11ca605f9207025901de05f86a30d4e1f0c3da868d0e5201dc004839887b702441ed52a595a22b5c2ef8adea54701b406952a181ea)) (q (ReplayFast.packedGroup 6 0x3340618025003204dc09d950b03c204847c3550b804a006417b8815024209047e04f9f80da01ac01280191d663fac09b81211f3d5426067806f00da15cc2f590cba22e432485f85752195445ea8491150aee445aa84c5790af6448a453c06f00da227444d88a7114218e42cb95078a4e17549e9d3d30ed954169098672aa0719bc909d2130fa5540611b8ec8a9ff22740e08896a9fb53a48c9506185b24182a7dc5791c8d53e610f87f2a0d73a1c11f8e88a08b09041249044a09701b4035904b1d22090483554f7a9761f82a7ac06d00d63e247be82411c85415e7d48e4904823e5a767c06f00d63fec767813b20ad20563ed882102522052a79c23d047241faa78c5cf0ae153be037806d29db15342ca50d780de01ac767823d21ad53ae00c8027042d53a63a7876ca1d3206c4108825019e033432e8647102a20ec197851f063a43a2a73c1e329cb007c1164321832e0c82a71c28b043519de33b8222a9c30b2418554df83ce537614c8222a9b7048408d94d989ee11f2a6bc021005200bc01a912909015356829823d2099534e06880c703c1534606385eca99f0d541ea54cda38208b2a65c3cf0bc21d6c39b415589c60552192c1a505360c92a64c19b01fa04caa63c3630c49531600f811aa987068409954c189a60b8489e54bf8f1a1d92a5ec9791406043c5c454bb9006043c42a4f919f223e4c2478f5ea9731ee43bc855ea96f18c432854b588aa193431252b5a56a0f12a59c4dd238552c62a2855ea95f06a495454ab8a0252ac3048605295b16f48ed866ea95714049f394a0a95318bc32854a78cd2062c0c48055015952962a68568a94715149da85bca9431404272549f8bae152c2de549d86fe0e3401b52bf803a4afa058c059016143a628390e8a937427485885b9217152663ba87a4a92f087c85b54958b5a204a98ed31d00f1524e8688f4d04c2436aa48c4ff290d523e087945ea91b081c2b2548b89ae5122a44c6430cb9521e0949000a90b00b4116548386de183e30794818e9611a2a3fc08b0056006c0468121031951f61e591269ee73dfc7b981631e0551ee045801b011e00b410b8284a8f3022c047828304fe173ca28547789b211f2a2ac08b011e0ac4a2a54758cd20a0aa33c08b011a519aa39c6490d5151c627784cd272551be7bd81631df551b6103946b8a8a1582a34c5ad0ca5519e27981d7031551961e585bca8c70f2c2725461900e1f8c08788589f633ec409f82d91f393ec6726813f1f61517e22584b508d551761e585c2a3ff022c015801b011a47fc0c3545b8cd2062aa2cc01b005a0842a2bd347050951562e58282a6a7101c9a95453850a514600d802d042d0b7e16f87cea89f1d2c3e0912aa89b1404273479b807649ec92e879aa8971a2423554498c8a197aa23c7850f9d511606082ba9e670594799544383ee08baa20d279287f47ac095543d80b202b20fec1fd03fe1892a1dc62503fe0c3aa1cc4ff286f1d843b78528a86b021c14486aaa867147c0628446a86314d428f542f81ea111aa16c0f106820adaa15c57b073d50a612490b6a84f0a5c0d29220a84b0154a105423827e04c2a10c0e704da02b2a0fc6370ce15076078941b8352034a1f8c4f107e219aaa0cc1ab01a51f263e487b6a82f15148a35415889a139aa09d1450ca5158e2a28562a8234da42df540f8bea503634387bea8171d1c3c9533ba6760e62a04cf0d027e3bd2a03d24909cd181e17c865e85c301bc25242db85b6181c17052d7867a4b5aa02c4e30799500e02d8120a803162c11853ff833603f40a752e180924b829fec51b1e154fee23384c48d63119c358927aa7f303e407e8ef68d631ac408943ff87fe02b42e584468e53019439453f780be00da9fac1e904ca094a9f9c55327e3192c31246f785120aa437b8252a7df0a240f4825d04a94fb620785750735482e0ca920b02614fae2df93e98636094418453e78ece1f4c3b2878d0bb216f49f2c6030cdd4f8e13d93e181ce02b29efc32727bb0b2418453db89f2029c0c753d9a7b24f6c53585a917894f6e2d685a714c54f665eb8a690b562f0a9ebd2ff06914f569e785070e864f4e89a866ea36312c48d853d18a8615829e7c44b096211aa9e6c57f27971e043bb53c788964f1a9e4c507247a14a43b987d2a78f12c491e846b0e8e1f3a9e2c5ab0ca14f0e277847c824b191c32e411f824a007408f53c18bb219c29dfc38509094ef61b383e4a77715a41b38468a773187c2b453b781d2111a9dac55f27671dd43c953b1a70a0f929d7c0e901594eb634286190ad54eae39f83e4a753140429453a78f7246d29d2c7450ef2157c3048468a7470dbc1f244ed8a1a13b29d0c44b0e8a11a29cfc6290cd54e7632684aca7371934177539988aa12029cbc38909094e563c685c2a727115423f5391871e15ba9c7c791271b1e8c2f9538b8bb217029c4c1d706894e1e18d830aa70b1e2c39d53838ede149a8c2c38923094e0628084e8a6ff1ee432a537d838214b29bdc3670abd4de62a8854f006d4dde0c79375836a14b20eac1d5039e034a9b9c2b1068d4dc639f8764a6df02249b6c08307c54dae044808726bd4da63dd8792a6cf49649b2c76326c71eec32a5361882e1114069535f8a8a170a9aec44d09d54d6e033872d243a4774910800d04454d66044840b0e614d5e04580e501a5) (q (ReplayFast.packedGroup 6 0x4114a6a54978b4a525aa13c067284d4b3e06e92cea7ab18e49ea5433882e50ca9a5c1a32695496e14b925aa2db08fc8b655bf8c420c2a24bc633092d4cde0459336aa9b0114aa6555780ce555aa55c5d9295505560cf8154a96b18aca5a43ff81d20ffaa15c40f285550c60d59430a67313cc99c534980864d22276c45109d956f614982528f8703843e143d1880e0f423dec0690f791ed601d87b4a8ef13bca3b559b83f2566aab9c1af2ae556ee0d7815cab73166c9e855b7863a46baadac1b1065d4a5e0749296aa271344a8955b3835e44c2976c05525d956c62a585c2ab5f15ec33b55ad8c460c3aad5c307068d239e04488e7224e23daad4c29d068d4db69c587970e820f8a435c2c905d9214604480832b52214443587650e7e0f8a435c8652b5621ac9b6885709b2021404484eb09d2112422884fd2786453c42f55a9ab5610cc435536d810a02249ae87650f1a56a4042808926ba1d9439f936cab57219404280892b561d949c08892ab571cfc3c6936f2b5321442e695a790e24dac43e55a5a6ca449aad1c4cf08f9568623e959f8c361a12acec59f040e4f42378c59f040e093612693d10ef21bc299dc031003a085a03bc0770006003c99d559b85c608c2accc1ef0461565e9b48654ab2b18842ca55938276165aac8c5f9281a195aac7c0df0ced563631182f08a5706d4295558b868255b21cec34d0739562607480aea6a3107c2f34677a6a219daac3c4252b0b06c428e558380b6048aac0d0ff221216e4868502b86de158a24bc4b30896125a799c31715f13c9e7938f33205555fe277847eaafb18f431986391a4555ee325854d0b1d4cde03580e322bd27c60f38297044127b6071933693d727ac4f8836f13d955e60f88214aaef18941ab95758aaa00da8e6c62f239a19baaacc1f704b14286850823d2ab155ce20e851caae327744f48207140555be15b85cb057d55b607881db03c20adc15f956b89e654e2ab4c5db0ce21f3c386877b05ba182c2bf53cd8a864f442ed93cc992712d425c84bb192552e631885432972194aa6ec57b29b9559e30a8611095955960ba80aaaac71a2c33752f780864bdaa71c1e729c555862998518a86b094c37e94349e4f05a40b08f26906f08f441b47198ee61c62aafc62305e955760d1955b892204b2aacc2392105555e04381eb0cf14c262789308a5ef05a497b555587be0272797c04301b23cbaaa9c06f00da19242ca5551a81a17caaa7c2d90f395536134809eaa971efc32b554985321af2aa3c1e7044155162ed857caa8701bc30f8619095955062ed831d283d54fe3198654aa7b0a449fa520185224802941c239250554ee3e4924a8e031b7c38055398b9619aaa71c23729c554de32895358cfe1edaa99c72b243a459c910800b025954c6243851eaa5f15342b555018c3e186425452f1aa023ad24f9c08513e5409e9ac868c8b2f0a5c94e45938b2e18642c94f2f82d24bc2791cf23204e05947974f2382d2058479154ef8c9253baa96c62f0cdd54ae19e81e0aa530d441e64e7782c63902716d5291c5a059473b552982d2058471555278ee614a2978c09d25e2044a9a8c015000e4d42a92c5c70ad1548e1bc95218e121a3aa8fc5430abd43a61588348914301ac874481f9142207aa8ec64705ee1972a8dc2172a33173c335551780da04fc0a38fccaa2b123c7ec533d869a4cf2850d07304864282a89c64511a5544611b82391d89543e94082aaaa1b0c6c17a550b9fba3a7c09d9040a9f308f40a28f8ca893398c09c8e48a22b3fa409d9048a09701b4035904b1cbe42fe0a28f60a09701b4035813f0272391a480c13f1fb1234e037845509512286469821f11312096412889d819e033428e489ba346147a412c89b114201bc03684a52892542441290172186240417b889d102924064508825202e5124a8480cd01860784833813b00da430c3ed889d84824472412c8a1289242fc412950900da3fac06680c303c23f540a3904b0fb5209603690bf1fd62284a24889b05ee4b443f284b9113a240410f88248fcb1f6ca7c87e4a17f512424788a12a1204fc3ed806d00de42fc1209114aa1301bc0358eed1ce2123c7715449914201bc252885c91372284a24806f094a01b488090f5200242d4247865f0c86191c410c8e31136087c4105449819e0334a24851ea9ff3b4409e8e64a1d31afc8748e4b00d6445e09a8e64a1d31afc0358e8a8d7f1afc09d81411ec91afe7bf81371f9d04ce11486bf02653e7e012801902413a4609d905c914f01ac73894ff1d2122863f080cf019a030c26b84dd0a3e3e7c4509117114e07841a082f72a1243a4408550980d639c47788ec7047e205288bc0cd019e147c0128019024201ac88b8e7129ff04d472a5117aa1605047b450e99f3e542c825c2412039229e0358e912a163f52450c8a70fc2137406680cf09ae147c7cf862700de0494a4488a1222e17f42fd9509069243a410f94ff2095542603580cd018607743358181290f3b4c80081371f59228606680cf0a3e2282453c7e1019a033c26b851f2a12229c092948911432284a4388e2914f033406784d70a3e1f8426e8f9f00d6229c738901d04822042453c659019a033c26b851f0fc2542426e84af2a16543417b88a702522172a86c0cd019e147c061806b004a00640f08e91026a048472a550b9f3e) (ReplayFast.packedGroup 6 0x59a420141138226479c0e2575d8bb254b2badc629059e154431255a388aa13dcad15759879652aaad0c4dd2b415d5e27f9637224d55de3249576aaa35544a54541f8a96177c9f5941ead9b181418d85bf09ce0944b6657558a0e12dc909952caea71154ad15751a3124532ba7c057015a4f8cba6c1d3068d309e2838c26ae97171c97344738c3611cc3425749864e5d1e16482f4acdf13dc30f85510a9e59bc24156ad8ad25ab42b85745889211f2ba1d40f24955d0622a84d108f95cfe2ed85a10be55cf627b939f8b8e4e7ab9dc2110ad958ee2e6963aae7317341c78568ae6f114428693e709c95cd62ec955124955cce34385f2ae631434337572f829a13aab36c4512cd95cb632382c906125caeaac82f4ae5317642de86030ce15c9e0da8188ae4b4e1c91e5577806e0b3cabb56a1a7be0c9cb5057238a0e46eab90c7630ea6464ab8fc7530ec5305e3178635182d4d8e9b196feae3b1724973568fad1e281a65ac50119695c6e8c98980adb35b645b557198a1a1404662571795f60c5c5065715aab20c229dac5452d2a16749da571384b20c3ab88c5c926495c3e16494b4a38b1eec8e24cbf8a1a32fa799cf3314155c361b39412ae17081c5365709a28a1942b83c5c729495c163248624ae07081c53057018f261dec2bf56ff8a021d8c3e793812c5758ac8dc56fd8bbe5a548ed941eadf7189c16486470c495be65c28b93170e2e2c28096a4adef4624a5456f585920c42b2dd65b0945504ea0994b0ab4b12dcad256a5ad2a476cb715481ad4a2bd23bfd4810efd5a6e2258cbcad175a2cb4d56f386de5842b78c17d05095bbe3ad872caddb2d941898af2add70f6c21583d8add3094418756e7adaa5b5cb0b85012c721d9c5e696e58fa65b8ab6bd6d716c15b8e2ef86370cdd4dfe3d7937eadc30dbc9d256df889a151431796170a021d8c3b287670f0a1e343e982c126be4fa48dc56dd840e451ab6dc43517015b661898af8adaf0c4c57756d596be0c4c57656d395f65b461898b6cad9f1d7cb0b56cd829a0c32b65c10f13055b2630886130b1d5b1e21a96c588260f5ab61c4911e1d5b06574831713f5539e07694e6ad7f09449af470b8e161dfab5ec2c927be0c9c32382f72ab20bb2b5dc31713e95ae61898b58ad6f164c2aa822cad6b141c33756b3862e280ab58c7810f6d48ee2a1863124755abe25e8bb4ad5b18848be56ab85925aa632582f0ad4f191434256a586262d9ab51c31315e15a86aac886aad3f04a43a686c702915a765ed85df17995a16b428b6cad3727a418989f6ad33137c342567d8c6259f2a63c361298d5a5e25984bd197d5a562a585df0b795a4e07a82b6ad170c54b45569185920c9c185568f862e2bd2b46c31315e95a2e18b8ae4ad13015c055568785020a0c02b874aad0b177c5b2474b81d202aa385c74b08e10b7618d870b05b95a0e4fc831516b15a06a4e8568acff1754300567d8b3a194a666ccff09623332b3dc36f230158d6b1a8bd4acf316ac4ee5677978216ac5335675861206b40ae567389ea0fa4209847d08ae0f6ab38c1bd037226fab37c117006d59b628684e4acd7260c8a68b56acd3104c1ed498b93162862b33c0d1065d59962ec850d239932d62838cb4acc718bc9b156618202046ab2fc14d031559763c987bb28d1596e30f858eacb3116c01b5657860636eab2acbd72c5e2eeab29c5d90be5594631d831d0ce14e565e28bdb272a2eeab27c03300420482b26c36307b5592e3b387d30cdd592623796478e961dfab22d4bf09d5590e0ff81f10ad558965c296251719565e3189597293d5906502831516c958fe2d096271aff35fc3e754b78b4252dab1ec6490b1d58ee1c394a4ac7312f428096172c6f1d849c15635863a2d42b19c367294958c6505831516d55896b128b92ac5f2ebca558bdaa72b4e54b0b562d8f72195aa05d40b08d558ae18d9629829a0c2ab0fc54d2c3d589e31b85db0cdd58965c794ab170d588eadc85f5046e15fa650cca11951588607a82beac3f190c2c74ca18bb63282b0ec5d90bbe340a651c5d90bbe328a639c5010a0e31cab0dc3610c8a12b2b0cc5d90bbe2f2ab0bc44d2941585601b82d12c2711743125611889a4d748cf8468ac1f1434660560da74a1ee2b05c5012a75582602f8216ac0f0c5450051bf821e46fab02c021042d580e3af935ca72b15149ca8764ac0346f423855ff8a5a461e8c38656abfb175c65347c98f9219522e2c54b0bbe1712afdc5d90b4e4732afcc5070a5157dea5486510c662e8aafac74b0f8252a28e7c5d9239d57ce504831516d157c65ea923d173957be3c687d10ce157b6506831516d957ae1c88d83841e15ba6bfc7bb249535de6bf8d770cda360aaf4c5db283d579e0d381daabcb069c06955e394020c545b0520b80ca482aaf0d3b30ac1577e3179146abbb1ee4328498b8376262a9b4d3692715576e5b195d9862a280aaebc9fb062a2d6aaeaca07062a2d9aae9c1c1125157461db8592868b0bfc1a255cf8202048a4cac4b7132957360f88216ab972f2c2ef8bd8ab9318bc31a8b56ab8f12f42588ba0ab8b52a48958b56ab870bec6fc55c1834e0772424c803062a2122a65c40b29954d562039354a527039c949516181b64582aa2c41f07b54f362cd93cca9731674a5c52f781b24bdaa2bc66528ad535631b9544a08b)))) (q (q (ReplayFast.packedGroup 6 0xb94184563782425ee2ad6c3cb293d565e197830aa96f1d9cb72544f803e00c4bd753eb871a15b296fd7b10b8e5ab42b5805f25bd4eee2eb8d04a1bb179486e52dd8f461e843c891350cde19d430193eaa38b176431d866ea33710741ea48598bb20a8cba142dda2660b745c28ba5175e5b5425e8bab176221645d685d92eaa2e544478ba90a9a19241d585952c7a55642f4854d075658f421286492faa0c6c8e785ad14bd223eb9f940d296d216625e886710c62eac2e397cf169221645d4970706ce0e341bf97a32eca0c2418d912b0f721edc3a2913508d248f4224979b1729216631785df0a96297c32a85a5043e213e3df87870afd0b7616e8bd3231e2dfc1e58bbb22662e445ed96550a02585cb528765179a1cfcbe6437186262d021b4c54d2f910b768c79133238a56b4b1b8859097a0da41b883cb2ed22f64bab8ba32b2e2f3c1d5864905ba15342ca87632ab21eec9ef966a85bb12f4acb8bcf0c920eacbdd814d2f625a445ab86350b2a0874aac966b061e0c343db82c105b90dc625e844d17022df428085d92eea54b42d087cd0fa62de43a287610ee6153423593bb2f7614a40868669029a5c9a1b4c4bd089a057c2e397cf109e0f2cb1c8891111e224c44a8b572fa218d40a697bb2c221d8c1b3837106d21eec3a3919b229a11ac16282c325ba0442427c4bd10a6213c5a18b812fa214040a6944f2f761bcc3b383670fa65c1cb718b7890b344cc42c8b6f10aa2e4c1e585012df25894b8385c72fa20e341bf814d2eca5e8c9c083090ece0c6c3e991b8ac6f2e3443f887b17aa5e6422684bd2c6e2f44293963f0ede1db45e487450ec244d42a6846b0de64eecbdd91b9021a0d9c334814d063615b4ba7818cac6f12f4be8814d2c6e5eeaad6d18f22664714a4097ab097a56b431096d32d9e0d9ca9296fcad9f1bccb5c874307965b3aad6d133231e5eacad696fdaef25b9eb6997592d7156b62e397b5029a5eec3b187470de65b4cb5c836707965c1cb7351c5a2662e1c2268bb716ea0f2c5de97d32f062ee42ec97292f6256b418d96fd238a2ed4ac397c8ab5b21b48cc51c58c5e2edcb7e8671176a1f3c8e295acae532edc0a697870eca1d9c9f3878d0fa613f4b4a972927162ed418d82510c920eacbeac3090c4612b2be9cbb710d22dd443697d1029a5e1c3b2873f0f1a5a545da97cdaf9a5c1abe8c5c72f6a5ab416782d12939466eb568569029a15048cd913eaf9f5e8c9ef57cd86ce0f8237cc1e90cf61be412957cb8a9a15b2be4c3ab2c7956b6bd883ab0c92165425195592b595f1e2e3952eaf8b171c2b857c38e7e1d22be0c14f0d9e005abdfd1890ca95ef6bd8917d2e2615bc00f86692f715eeea26935d17020f2c5ea57b98312063407280acaf6f113489f57b5af6245f42b553f18c5215349f85769879658e2a26c44d289950462a8854f2ed10e46a088652814b13e42e68021014a0e4420157b385425d0aaf8c2cf061155a631d9568a2cb05640ab808d0aa2153c8b295f12ed15ec631085512e255ebe0909780af5b18c45e757ab95d25ea61898b5aaf4f48f48d78bfcaf4b02340119770af47590c12c57a1aeca0c22bcfc08d005a5c4a609c62f0c6a18c46095133871244cabcec86d10d25da2bcdc5c70c5254bca77864903ea5da2bcccbd52f2f14045d55795975e12dc5ca579389fe5d5c29383cb0ee21d4cb9e5791a4b213fcb1b578f86262b8ab9ecb9d12fa2d44b9e978d88a2464ab5cd6b915cd5e2e2a585d70b7d5e2631a8633168d5e16575831316b95cf65d584ff173952465cf8bad12fe52445a95133a26613dcad0573bacde2ec427f8ba2acdf141c2808b94a26713dcba99132abe31474aa15133a2660464b9d95f0ac5f2e7c5be8bad28fa2f42af8d73d231e44ccbc196552bee5e14b17831b2be216b452f8a5914da5d64533562f8232045c1858309011a59bcb175785973e2df45d68bd117b218e49b1c3cb26c55e0e5d28b9716ea2edc5de8bb92e6f0f2cb9b573b8c420b3cb9d566f8aa2153cb3791652f09599652b8313148d57de9bb897709762e5aaf8d6552cca57dc3dc87b70ec244d4af89783239e2ec45c0947d17455e0e5cf923d17b15de657b831316d158be936856ca6ef130c25b8972a267463c27b84830c4644ccb17814d26ed58beb898189031a007c0e980aca6ef5cf489984f7090a120c30f8449095e463c2b4856d26ee5de4b1784af2bee5e0c2d68a6714be29648f38a5caef32e945cb8b75176e2ef45dc9787079614349f353778f721f043b087732f0e5de418d974f26ed5e1e5d28b75227e2eda899c4f7090a120c311918f2e7a5e040a69132af0b030c2235133acaa112425797730f7257dcbc185ad14ba44cc49e5783973e44cc4bf5781acd20c2cbbfc1a903115df61a3977b81ce0aeabbcc7b7226a1ee43b095f12ef22e5491e8bb0aef3496489f8b70ac5f2f5c5e98baf16fe0f2cb1757778b5a16945e5565597a62ebc5bf83cb2ca959965d28b97176e2ef45dd966517715dd62ec91ccaee71d84bb9831316ce2d6489f8b5eaee72bd4573913f15d95dc6185830d011e5d92bb7c96709722c9abb6c08d011e0c32bb5c0c1019207848ff5769aeca00dcbb3c1592e255d9616782d1006d4c860469320aec7031c15d576182525d7e1e59012acd306240c680e503c1479e1e597568807) (q (ReplayFast.packedGroup 6 0x57841038aeb15ce2b8cbb08954abc32964af0975ea1275af4280964b2d8e084c849973d2e970f2c5b8573d9fbe424c1e58b43025225ba8c7cbd517462e0422883cb05ba463a96ecbf703fe4b745ea96bd0a022e74b9e897d0ea612e4b96c7710a4d4b765fb851703fe025c96e84f92e3a5af4b3484f92e3a592ab34d6690bb25b3657b820714d159a630385010cde1f343e787910ea65e4c1318aeb15c65e344aa421980b60862b25c5012d7a181c1098fdf2bc2489c5cf8b53025225fa913c5d90b5219bc913946aabc324f452a812914b94b7628b81ff012e5cecb5e92dd04263f7cadcd70b15f54b765d18b570252260a5fbc1ff2d7a2ec4b378bab17ee2eb49f292dd15da4b4c5d496e30f9a1de4ace8a5ea5bb4b743a88745172a2e145b9940b896259ea9f2c4f92e392fde5d8966f2d7a17645fb87cd0f9e1de43c887532f264b74576826325a656e45d44bf7a38a2fda96ecbb12cde2e545c28b49234a25d233ad79323b619d265cd3e50b7d07feb5681ff2daa468c65c96b92cd2140418994812f0a0f2cb52912715e61d9c3b092d10fa61dbc257923d066a14a265ccb6d16b2309ea4097850a8a0f2c31c8451224e1d8c3b287670f0a1e343e982c10b864fa491e4401897250dc89342678c0a139a0ffc0972c6e13e4b8e81ff16d213e4b8e831315ed07fe96e8af525ba5b4ca05826709f207fc32286272bc217642a285011972255457181c1097e0b2429484010ede053461355e1a5f62ba2a27c5010a8a176433a96cd0cdd502e57692dd8626099a601c2a51805099e5728b6709f207fcb698b5f0a02099c2a285d919722d0416492dd04be16a4b324cb9889a1184280863b238a1f343b087af289a0b040a6944e84cf4bec5ad425f8a8a17d412f82672bc25e4a613c7612829300e2d485f488035e7c200830f28760434128844928165e4a57ec1371fe907fe0ff814d09f25c74b698c272ef20c4c58f8aed15fa2baa5fbcc0319722fdc2ec972d063619d2601c639247a19bc18d85d92e5a300a613cb69184e2d7cbc294810c7249642ec964aacd30c4c57d4afd8c7249643b387d32b6e48f4337831b0bb25cb457e55ef8c7217649e9d3d30a514d9e28085071975442e67a925919b52c7e2808b1e8c0f18e431d8b4683ff07fc30e82c905a2181a84cc5010a0e2692613c501184d181e84c8606880306242009668a1335dac27c84dd2e964d9c200c1a9233107feb5684f906165c4c18781ff22165becacb81a90316189c0189781003e4264a6d840122955246af79792a13313e41859713061e07fcb8e910b2df6565c0d4818b0c4e50ec321917d0a2e196433584010bca5ceca40949121315e4e2a285bea21713e4bc09713006a00c422f84752b3d426688590990aba448aa48d4912f0f5864bbac5d7179d50eea1d9712aee7081c49e46f1843e1bc2ba7c54b0c7e175c2bfc21f0afd5d2e27c922926cd513ea279712ae3f5c7c24a5721883a1462b67c41f298e0f6a94dc42725355afea5f85bca52b01bc94a446f88de591ca5856ad812e58dab2ec3cb07c158deb518b62ac5f0f2c1b786f32c221d240a6878d2d7e0c3aac8c2f92915540e3af877686bf0d7c1d754fd894e12a4210851ca0272ef45a58b9712ee04a42869012a823007c0189636a7574eac3b253678312062c96fc0550241463e5d1898316ae5cec8c951658ad2017c1085139a3262552899d19312d93fae89c86549f7318cc9b347898c625974a4f43a38b5a0a94ac84365a9fa149a16ed71f224d025e04b864f05b9029622d83a306c9025e04b8bb722ca025c16e8bab22662dec5c694812d7a468c4be8b9d097e5e4a04bc097174a459404b82dd22662e144338bb110c602945d685c72fa2468c0a68b950a2e59bc258844b0b5e1d14bb984692d7a0d9c5a4897514be5c1c2b881292b322ea410f8fea8b5f1dbcba740a58bb25b54b5e91a3169225d4b37863b097e540a04bc0970b5e02943c44aff8bea1e8cbc187a08f1317341c385690aa2153cbce45af812e0b745ba8bbd07965b5cb5e91a3169625dc5cb85170a1a04a4b629012812f463c16e941122665af48d185172e7616bc226809717022e8c5ab898307965dd22d7c5172d7a2dbc5c18b4512e25b14bb04097ae765af422696ad2c5e5b14ba592df02fa05340bb817b2f761d8c3b387530fa65b8c04b8b4312de464c5b840978ab2057c1e58aff22323d448328fb9202616bc04b813501f21e248f28110ad5b52ac1e58b4312de2dc48e29243232558be4bf8b9f16a65c84b175411ad9e45961c380a50b9a0b74b568569011a4594a0896e7ae762092b67d6d305ba44ccbd597870c3a1884b7397790d0a549425783672d9d5e1ebc384b123465e12bc3c5012d9e5e1c1b387cd2dc65b9cb7697072ef15f2620e83d6af7b0a842fc57b588b61892bd8c5ad05425642bd7c5d92e855e8e2d69742af370534bdb5787889a1d143b0846908d651341b3810d029a5ef2bc1c791226a507ab12cb6f170a2e341e59624aeeb5c848934aff889a547428094ab2c2e5a943b187532eea2bfc4b2919316495dd68c7864f0ab25b14ba592df223205f40bd81770b5e3d447dc90650f12036434d93488e8f1d8c3a386f2ae9f141c29357298a0e589a3d5c7730f555c9e02c818cadfb114427f9192adf30d9c37956e58bb25942b2ad5592c7b) (ReplayFast.packedGroup 6 0x7fc0af883f2e765eacb6995fb2ef20db4b5e8c272e3710d4b5c56a58b7a52fc27454ad81fe07fc5d782c916aa2224446971b05ae13dc2a28bdb0a0218ec97d8b7f07965a945e694ad0baa361c16882cf0c42187408c8037075a163ab8dc1ff01fe0b04164854516aa2e843208baf09fe11443d787512e3559b632486252aeb154caba562b8966331aa86d1350a1a543433940ff81fe58ac5db566b8c5e59b2b15c0ff15de58acb35862f2e4b1ad4530571f89822522b8ec50d16415c562868762ae170d9cba257038976271ab35c0ff17792b162d58ac4ac970e04241562b81fe07fc5dd55778c7204a4adb9243a4861252a0ac5a71afe5d729cac4c3096e257233ac3452299098e3b1865481ff19d407f84c312fa4e54131867501fe130c25e84af25ba5e7c8c49376a76b1ad452d425f8bb2097a8c4c9710fc218ac27b845527264bec23e811912de0d9c1be83cb276a55dc4bd42638cea03fc261898281ff4e5433a809701fe462413153c5889a1d8a8c4c50123124676b3b94a88ec71ee43db8761226a58ac273426397aa03fe3b180ff272a19d40ff8afb0c5e1404afd8af704c65c4457383cb2dfe1eec9e28a4684c714043178ae92c965a44131814d278a4674a0a536395ee172457347638ec64e5433a966b0c5e1404afd966914d25c449b18a58adbb1404b6bc62f2d3b0d1432a566b8a8a19d453682070b564d92913cba3130659ac22892268ec74e5433a96630ec5098eb48826314b559a61039668acc7140431797be8d6b151435a564b8a0218bcb258345278a2952b25c50122560d163db87c1226a1dcc8dc8529063606d41a255c78e8a16ba07fc67501fe130c4aa867501fe130c189896cab4b12dcbc2554b897a5ea207fd481272a19d407f8ae512aa070457d862f0a02491a345cae512aa0704571912b0f821dcc294850115f503fe07f868b08aa18ac9ca867503fe5b4428083132b4a1934a1d814d2a9646e418d83031fbd552e3e687612a964e02ad2c96d0a025d445a0554b87964bec5ac468ba72a19d43b1862f0a021a2c1898ae9289f1f2418d830b04c7053413147c98c5e1f22345c5012bf62d6c5b482c7ac5e10d45ac40ffa72a19d434582d30a8a5cecb69862f2f0a513c228815f2bc248f40a687cd0f9e5c4c3d7875303ca03fc24a82c70da24ffa345d3950cea1a2c1b89132a89f0c6c1859139829a3ee2899caeb15c613fc228912b0f6e1d3c89c437186e218acbc4831316ba13fc22895a507965ae42e48b690b4e19443db874f22651a2e9ca867502be1d8cbd5836d2f120c4c5ae97910d160534b925365a6ca15829cac67515da2eac4ba84c314be081c2d59144a38b48f4b3187ce907f12dcae38b828ceb07fc16b862b238a513c22a954b0cea4f7c32681fd04b119d6315845517b614045e98b550c7619d40a6883f04a20c2418d86730f9a1d849c083cb25f62dfa41fcbd30a8a2d54280883f272a2f5c3cb97110ece2dfca5bc3cb270119d65e9830b061e50ec18d82510c925a7433a544fa38a07fcaa5944f27be5a44aac814d2e92192c5ed850117a62e845e694b724b1513e8e282d703fe513cb25814d0a022e84af0925906361d94184878d04a24e52b25c50106160c3c18d82512f4e1f343c8939597a62d542a285c3107e0f2c9ca8bd6a89f07fc5ed5395ae222dfa8e2c1ff175d3ee625b8fb89b0f133c9c9478587965bfa3b1c2d717262f5457d84bd0ec65c2c8a247638b5629b235ac5ab2db90b5e35a81ff1776592c16b82c90c2e0b040ff8bdb03fe2f4c5aa85450c762ebc22685010f0a1d8c3c987cf09ca513c1e58bd70b922dfa16bd54b2c9607fc5e981ff17b6025c2a282d72d2205349ef8251175e4e54a2683cb0eca2dfc3c685bf0bb210d45eb42d783fe2f6c2a281ff012e2d545d7863b089a1404b6b814d289a476c3b1876706361e143e9830905aa0b5c8e282512ab22f5c9ca83cb16fe361c2e456d78a0215141878251272a20fc1e58bd7086a2dfaaa5c1ff2a962be2924c45b27e5476e280944d249246ba41fc5d9238a476c2df46b583fe025c5e2436d897a2bb457a8843107e2b94571844d0a8a18d489587b90f821d143d787730de611ac16182c506da0dcc00b86b526fa044212fc5a704bd5af61898b5eaa970c4c0ff8b6aa6cb1df4aa54263a6ca505212fc25f0f461de43c8946b04c65e4a8a2d1450cad50d61449434957b16742d58abcacdb2984b8196698b565872b25c1ff172154d6a9a912aac3b19448a2d14528d5540e26084b3134d17262e4914aa44f464c3a787b6a31f0f2c87e4563aa06158a809c2510b852fde228971f09cd07fe04b81ff176607fc5db91a317ed3f7e164971510d52fde0ff8bf70a2e463c5de8ba51fbe5b1cb5e8b750796404a7efd6bd1fbd463e5fb96bd03fe13e4b8e8bbd1fbf2e945778b971772489c28685d904c63f7c8c75227972e2ee4303850d244e2982af0c63908a21434a038672a7770f2cb3652dd80625d9a8c7cb4b177a47145dc5093ac3a4eec6854fdfa3b65e4a5fbc1ff2dad1d560a6818883ff468c0ff809717ee2f1c65a8ba72d7a2e645e08b4d12f211448c987510eaa1d843e994a1238a0f2c5e193e516ed2fde0ff96bd012e145c5fb92dd231e424cb5e8501173a2bd45a8897d0252084c53382071fbd424eb5e918f2d7a140484996692d8e))) (q (ReplayFast.packedGroup 6 0x261c4c453779daa436c11e90b6a6c7193422e82cd0c494cc627b9129006e045c23f52dd92ea14344b95099854a2982641cc750a1a320a4d3d099136a14344d35227a13e53cc760407780d201da8e7c05d024146e627992e6a33b040c08286248a9318bc2a451958c86165265cccb9213e0904760519189f24cc28c4c8bd2307206c2d288b6a29b087c8c151338202062a893c63119a535fe329924b2f5932e611f82491d5530c618e91da984b35fca96499d89e619aa4c4c99d1849261e4c384b3130e13044c44c23803200a4035806f072a0f124d6ccb92781259e4b384b3098226b2593c4bb133d261e61184bb130d2c6e65789d9096a33624cecc31096a263a4aec99d096613044ae499d962612ec4ad496798f612ec4ce43ed87da19aa41fcb1b164e12d44b342c789e61fe212fc2c704be18ac41f4cf184a233c22b1c563227d33c61e385c2997703141974b1986060bc243ec5450b7919d631c950c86e30f2c62b425f84be0b1e21f809684bf0b1c1b8825f0cea305c5e885a70ca21ee45c68429274a0dbc5bd45bb8a1a21f21b8c2c919e1097e04b843f012e13cc163825f0c2e19ac16086750ba60dc40eb85bb089a0f742a28b190c5e4dfa307c44d089632ea12fc097087e0b1c04b81d70cea0dc412f860f2c5e10cc573425f86e2025c0eb85bb2c5e2c6412f8b3188662df258cc433170116ee5d685bb17610dc65988b1906e22bea678d2dd012e075c9ef832704b25df4636c01f02424cfa598cc6d171d183e5988b330b77169c8e7891b063656a2163d4812f560b1c1648617058219d42dd85c90a8a33c4b5c836f06262bb4571844d0c6a183a678cb5f16822d642268635290516eebd582c705920b0433a85bb0a8a0c4c5768ae3089a18d4a9a4c2782523ffa2ddd7ab058e0b24160867516be11342a28b691682169c31a9536858f520461397ab058e2bb4b1785bb15cd0b1e1898c272f560b1c5af4cab8756134c1e24c27aef219d4613968d062632aa65cd3e92f2532ae2d38afb239e0ccc48d4c6d84be2e4a613cb6715ca097c5b64bfd8c96164248dc5d9281e52a243ec451232121e61b394b88ceb025c21f86750c2e20fe04b84f308521fe23fbc2f90cb919d633a91a317a619d421491a3107e1fda3fcc5d30cd51fde33a84292346025c2798cab1896322c1e584d3087e10b42e983d71c2e19aa3a1c7792719135632284d50d0919d621487f70ff220fc66b8c6d1a5233c4225836f0a1a11a43a1875f09ce053433a483f96fe58bc5d747f988522e443fbc09709e64b9c3f8c43f0ba51a2e32396988ceb025c27994112e2516ee21c80968b6f18e4921866e8a9318e431d8bfc8a8f190cb4c443b8c72143422894070cdd10a62198096868b031c29042d7889a114463f4263887610a406941ff89ee11fa07fd4bf227d025e07f81ff012e2eca0ffc09701fe2f04131861d0c460b5c07f80970a8e152427b81ff095e130c9c9847d11a61fc408c837d2ec907fe04b834504c60b2416b80ff03fd152604b826305820b5c07f8bc70a922e9c5c48501089a16ea2a3c09704c60b0416b80ff0a8e2e9c5e38b990c5e32d432a84510f721edc3b087910f5e44d42db91268b7718bc32a96390f721edc3c887af226a16de2dd85b71971098e34583450cea4f7c1319195296919d604b82d701fe19d404b80ff05ae0d140ffcba7178e07fcb6e4263812e0b5c07f8547174e2e6431984ff08a2098c5e34547896e151a345c2d701fe025c5e38549174e1404317944f171119d626189788a9312f45c44547898626a21b9c31d2bc10db625b8c76868b03fcb5642d7812e03fc0ff8bc481ff0d145db82d701fe188c27b836d095e11fc08c847d068a0b3c1be979c86e3169cb9a436d86da0d14577966b17790db60ff834517750b5e16b834501fe0b245778b4b0c6a5c921a2c0ff05a20b3c31181ff06da0dc427b8345095e11fc23e811906e6130c1be87f70ff25d921b9c91d123620fa1a2c36d01fe0b240ff809717a62bd45ea979906262d9c1a2919c86e30db416b8371097a2e321b8c0ff05920b5c1b68c170582025c0af887d10f22f545c68bab2f321134b3b95c50f721edc3a287610f5e4e9489a846b289a151c2a48373237203ec0ce97c086db0dc4a5680ff05a20b3c30e86230d160db426187e322650db607f82c9295a0dc41b6868b05a207fc6138aed15f62b8c2808674984f0dc4345836d295a03fc16482d1059e188c0ff8c272dae489a33ac675068a11848a687e3099e462233ac67512e9309e27b92270a02218c43384cf184d1a2ea569363097a1a2c5745363a95a03fc164861705824ddc5768afb15d21404b6f95fb07964d8a9bbc545244e18bcb348a5f14b611343d793a6a4e30a6c07d9270a44f2d5c31a86b514d91a2e5c9862f27690db61b894ad01fe0db4bb582c905a20b3c30e862322665b5434596d10c5e59a41898a56a26713dc25788d3184f11fc23e8119107f0df401b436d81fe52b4164815f107e0db4574483fa95a5af4aa596d30a0257ec1898b6916b65b7c1e5971a86e303fca56854505920b04bc4837115da2bac571937708a254d21b8c0ff06e25cec16494ad2f1207fc41f93772d3a489c5ab483faf125e54b348a5e86e352b407f82c906e22bb457584b722650dc641f94ad01fe0b24b5e95a506e120fea5680ff0592) (q (ReplayFast.packedGroup 6 0x1184291833103961b643598114925b0efc0b680932c7206d449684ef00765b5c1988e4f036a14ccbf68f671eb6051c0c997ac9c9f065409d97ac925b51c40da8fc10a6624b41d88e4e9f8313bcb6b492d9ca638fc09e848f12593ede7e084911f6d5fb627797eca5034a0415457ed8a7e56cc23f57eb848601d2bf4c48f09895f9e1a8840707355f9601d927aafc74aa49ef82fe8def07a412e86f6a4ab065492a812aafc304d478150e5a15e0b6487257df80a2085c10897dd8b9e15a24dec977137a25caa6fc1f7045930de02781208ed733e464b84bd1a21106e20d835b075d16c62bb94df0dda1dac2d84a1fa6b60e6c4c8c00f002a086a49cc939186e26440dd8a1e927324e451e81b9138d24e60e081bd12715bbe1aa919a8bc35bbc2f057db8822149abecc5cb050117762ee85090cdd5f5e14e85f8afab037ca878078afa713fc2944689a3021a24a9f44d18c8a134434257d1845608428e2c4b723895f3e0878470abeb112c25995f508d5511e31885df0cdd2c5ea23867292b72c5c4af84bd12b52c5e26184c1162d20fe4ae883ea93317cca4c855eaebf44ecba1831b2ebd5f36894847caedf1e1c3e846fb88ba12a2129c58b078907b60f686fb04a515862a2877d0f1a5dbc2b051658bb245941a3829d2e854e3e9c785bca76f0fbc9db57c389620f84be19180a74312cc9d057c18af615dc87b558f8516563a8ccc30b0c2e0c34047914b0ba24662906c1a7011a03cc9064017869e012c00b528980c64a22b35c03d01f6058406e81512cd649eabddc1a3091a513abdac40d25f15b9e077806b03621b8aa95c40706a20e62988c3df262154262928199259d4b96055802107a91ac601e86b0a1eb066c0964fd583464b9278dc34d08ce0dda78acf1b1c52090478a492382763f7247ec0cd018654aa46ed0b305b2439a439c0df00f120dea5c886900de01b441b84af2dce2374a9f87b7226a2244283923d19060c6c2ea88fd108e0bd4310859910e65b8c43d48fd90d2033c066851f106e5b9c46e8891095e54fc3db9135124623f27c3c3890b9e52927b4c69324f5248eb7382d324c123f6036850721ea48f246ed6e7106e12bc4778869236a1f043b988dd0a4d229e45388fd1f0e04ec7b448fd826e05047ea42df8c720b7c91e4837906e23bcbda87ff2a1223f4491550991de033c066851f10d254fc3e0877311ba5424bdd9016af6b21a425c87fe906f20dc42e50f5af6a42d241bc8dd2f82033c066851f2a12209443480c300da43d43fe84b92186405c09d906703c20d0441b90dea1eb01bc8009101091e43d2be0c869096e18e4bdf57b390d222f44128645117e3b4e28388ac9d2340047488ed2af3f103c0f39174a97352e4be088692f6618b4bdf54b9af3e5eccbe6886891bf52e446f57cd896e130c3f657c1af3e2372249c44b09255eee09d8528af6b0b6480057b3af3e5b9e43496e711115eb606e81c3245b48b493d48fd904a237643488fd0a0e140446e57a99cca090480157a785a60bfabd2c3892a495e7ebcf80cf019a133cbd25247897a491abcfc0cf019a5e7cbd2c51d05c15e7e3228889095e18b430e886910aa224432a88632f3b14049e248d3899e234abcad40d0ca55e4609b81351d255e3603697818c421864178544ba8961942bbec203228d5dbebc9820304a20a02bb3c5cb056218029d0d1b527421ee2bb0c62105e946562a6806f00da4652bafc29d0685588e2a187cd0f9e1f443bc877b0d0e588aba8c63128d25cfe3df86872e7d5d162d697b2ae7b171cb92c38929495c6e2c5822ea79b18dc9e65719826a5c628c8c0a7232157ae2e895eaa72317349c8533783624cdaaa6c0db2a994d2606c9348ac27173cb09516f853645ba901c06524053ec609b8fb0a687065c9a1553380ca54caa7cc23929f145d62bd917529b95c660ca944eadbf1ba43498075000e088ab6ec99d012d5b5e26c853eada303cc91a56ad9f563b4409b8ffea35f14048d74ec7966e3b1ab4ec61b0c3a042ab4dc08d011e032498397a481c7038c056568d8a9e0e0c2b456858c4218641775677834e0782b35c6cb0d1d59a62c48624ac73075c99f562f8c961652b09c551041a15aa673c18f03160404a014c73ae3231cc67355fb8aa2552aaf0c03702b25dc2abec64d2f69449eabe9126ab8b425c777823921891d1e3a39616a22f297c1e58a58966b5dbc59a46bf8d7e3a2c88b8e4aab4b1924b095563811a023c187554b8b8e15aaa9bc1b1061554d620b851eaa1b030415b54cb86a216e42bd94caa2cb0c6c89d503b80be15a266bc62103e6459265ec03120750dc665e837119ad53ce3af9380a48b18bc92254ada80e3e14729813b1ecd520e0058730a89f03e4096541185620a1aa03ce8f1cde05047e94e8f826a04dc74753e9ad220bfa9dac2ff21d109562dc8254a74f3b4486c823d21650d160628344913b22741704c8b85ae5a6c645537f8c962cdc312528b807a49ea913c5b9299542968528e9929e641c2763c64d2c252cde1658ec6966701649454b29966e2ccc27f8b28a14b4dfc9134ec7859a00da759cec7214a09247594ec7847e09047634feb8c5e3faa641c62f2ac531ce2838cbc97d731cc6414be997d6177c5f4538dad0a2d9a9bfc243046e3aaa887d157120f191c17c48fd920e23f427f88ee9313443c2bc90c2930f) (ReplayFast.packedGroup 6 0x3ab2c1ec82f003600b4c1dc22f1d5a08ecc1cc2171d3560de06592d10bd960d60478eb901223b7c77385b9123a587c48a53bf89ba4efaba2c5d92e8960ce2e68568b063172c9735709ae1252c26c1c5cf0726360ac17c28501ce02aac16c6292a31325e3148c96b0570dbca58580fb01e2e42c0ac1ef2e35603e1b78b7ea997185cab1412f81f204ba112c1e704720892a60c31513f932965308bb3040e2bba64bc27704251aa6392875688cb1aa423281431b6212bc23286a9301e130465284c3192e605407598252996604ca6058258c562e1ac0ac465028a1aa46a3580f828a050c313862b301e6094c0a8b90b04b0434c15580fb04a603ac15c62730560c0c6fe582b83ae58e48f78d3288cb11943138980b05310d41ca44658d5212bc315897112e6119c2328983305225d427e86170ec6492ac14c6110c2a606425152b1a56254aa652c62b194a233ac13c1d70a7d47868f0855ea983530406958258c4e13040878a0aa99718ac4b994cb09822e0ac11c1e70516088ac10c68d00e9607e958807a87e70fcc1ca581d878a606e07483fb201160661d88e08b02f0684a2754cb8c4e2e826d5c5150a7d36866d58db31b463684a658dacb02b189c25f8bbab027184430a81ab094d530628994c0939716844e55811991e130c4cd580f8c4e18ac5c84c97821a199c3158c96a64312f426089c2994b184430a806f09511aa6354980f26423292c07c6270c56603c63f53218c52189c5d085ab135313044d44ca58c4e18ac4a28a8f09822aaa354c4af0c521aa465293210982252c2ce981112994c86652862714d532962578ca50b3e16ac99098118c220eac30a84a8a643189c5e64ca58c52189c5e28ca5095e1aa426085a50c520eac4e44ca58c2a184425784a8992f4c84a3046a98c521844313862b0c2a60443548c9d0b4a325c25446a98c22189c31586150b3e16ac3548ca4b02318a430886270c56185454a8a9d0b3a1aa454b4c978c5218ac1d58c96b01f18a43158c770b562a3a78dc0491e353846247848d1c215a9632582f4ac8b5a941e591490c125912b52c3cb2d4915fe31f857e8723152c2eb85a1072160362eb85f2b0170404add5809853a158298fc62b263d601e1b083dab00b4e94aee580384ae0c3a174c2e9045960062e78286aa6f173c2b552f189ea0e3c23e4ec79d8e00da853c1af2a6d41de83b92f11d4541de83b823d0472422a83bd0770486429a854c29505220a24854470181be0a240f4803f04ba090c154870104115ffe03180df051202fabfec337051a47b27e4c1ef1f914a0605c8243250154b6280952ca31718cc27f918aa487112c31c923d0a0e12c4921411381f2065408957fb89e60572be6c4f72f99038e02680e2aff3015c9d757f78c5e504abfad47109de1334bf9c05d08f95fc62289462ae3317642df4ac98c6a51a2139d71904e62b22bf7c5cd0ae15fb627b8482afd7166c2ed863723195e5604796d0ae3305a45644f1f82d2058478f49d199a2274425a8ca4addf0a5c11351df8af20a5c8ef55af881e56bab6fc48f2e31548e1a09328a2db01041a783df2a46409606b80789f0319bc84890db046e42da337c66f048a08ec84f466fa0fe08fc83842678a0244d43af82670cdd3de627a84849eeb03cc29f4f2189b61a12687cd0f1e113ba65698efc9a233c347bc81631f09343e7c081631ee92b4e7b781631ef92b467838efd1e12103c0f3834d22e92b2679681611e4109ce0b29024839709cc0e58acb15ba166c56947f1840e2f121f8d7950bf109ce13983f11592168456346dd969a081c57143f18b3a169c56842738b4a16ac2d68d0e8397072c68d85a31a21072e2cf85a91a41071ea4280d2822b08f47a040b9807e5faa039c24900f9011601f927a800306d419884ef0a4618ac06c83bf02da045423c853f039653fc33583f10002248c022833b26464b04bf6869f0486091436d81c7032a39ca022c0d9077e045423c81cb09de05b40da862b0cd614fc1f88001124601141fc83310a460d1c2ff838900e6174c12d809b0d3e1b6c0e38197032a399a039c13b2dbd00060da856700020d1c13c8212800353fc0da853f082e03641988523067647ec991807304b6172c1398001038e02e40ca85e90dba00ec0a39161047a3fa236ece611cbe07ac73a916d1ce50006139825b2646036436b869b0002026c144828b00763a9a039c56707f21fc2000c6dd0e0e1b5c34d86d526460364041825b01360aa4000807307623ba409e8e5f047e39ca382c1c70db61c12a7fd4ff028e04ec7ff56df8662051c80c8fff048e0cec03c90070d26065cb775323a646051c09d8ff4a6475b7c7314923a646051c49157ed81b24b048f6869f01725bbe36d81c6adbf04f476253239d3e04f472e4fc1847a5b7a772c233045e0b9c8e049358062046a3f7c03b01351d6607e812c8397146c198852302da03640e586d90d22045423c83bf01260e241d897e508c2148c19881cb0db21d6477281b509de10fc90e853f126a519c0c581af0fde1fec89e47efa8ce11842918ee51f821fbc89e4ee99cde3b847748195080e1cc27e0c5a70b36132c77097e71dd124d649889350b522492772ce731dde5fa47724f5b89de4c8a496c0fd02a104561df81b5125a04540a184d929590fc61f896ee9dc73b8c2718ede822b03640b6892d0086))))) (q (q (q (ReplayFast.packedGroup 6 0x5c09d811f1b4e057ca0e817f05de37cc6ac822d01ae026c6e6869d04720b6437389f0802f03447148d8b0202365c0cd8629267636ec70a806301ee00cc00e8025005600c43158e3b036250746fd811f1b2e021433386290c56057c0c5826d014e37741ca83d503d237d46fb801709c61b3c0a84e3b9b16184430b82ef1be608b46e6823903ce496a714ce150562189c1818e2b0c524cec6dd8e291c6f37e4719c2b10c4e0c0c6fe82471c6638d609b8d8a9c6718a44a5855d077a37d2716c6272b8538ae31383031ae938a670a86292676189c15883031bfa36ec6ba8247028a24f269ccd3908c9385600e82b3056238a269cc6270c5634e425884b7172134e63138d393049384654a8acb1b1f12cc5524cd19b1e383c6bd8e1108c92a9e66885ab154d37466e885770af238526e8cdd90aea3742714c1e31a1d34e62598bba9a2310443e24d0f8c4e0c0c69c4cb987de0f4a603c62705f637f253cc0350042515a4f0c4ff180d24960098398923b245c84890b704723b5248bc917048208ec74c4917a0e2091c7554915861e06b41844115822a2454719823f1c61245612082491e7904567a481151c79243e65c9376921b41148358e9291f75b2c506486784760904752485390ce214a451c8a3207a090474248e59fae418482648a3848e08ec743489ba2a2561c1a3486790ce07040dd89de90cf29e40dc89e090a7252449f81bd12491ce682b87391cae08f47d047398e7208fc72342e9a0ee219c174885320ee219c1748e9690cf41dc122824704763aa2429c23f1d2920e622a9704904f0ec42b448078b9651ea235c44b096611aa011c023100e209a409c44d021e11aa403c81323fe10d4409802b0036046c433880710a621fc1e5883890ef3c9c68848398122022c0468f83107240a40b48f2490730244045808d1f063dda41ac389277251da409c813104e008a417c3892ea520ae27784d9272d209ea4a888690270324060843f03c20774a2a80968047008c44647d986ce5d4a3dec3cb2d7e139239cc24104923e5a011c023019600bc1db87b28d0317448a541c78c3a18842c7409580764582011c09501920304045802b0036023c016808d111a189c01181c71026090434094792ade0a1410b956d23fe046c39c87bd28c23ba47be87d902763d823dec1c70c8e196a39cc0c1057e00b439c822e8d03204c0e3802301820adc123824900c6024404580810036023c016808d04221ef483f9085205a420c79b907b045e0b94203835101ae15cc7ed90810736066c1498680903b51bc7b6480d9e5240840b28f7a838f071c01182f88f7b030400d802d056e084417441c78192008c047808d065e197430e83108047008c06480cb018254740e3801b011e00b4046976d061e187432e833b28f2084440982e984820924123906e812b0ba404a888d0192547432392370d0a48a48ff8877003600ac08d802d045e201c045808d1c5a53ec3ee43d182ca3caa04ac2e9012a0304abd83d10f7a0afca8e888c8f7b0254174957b07a21ce62fe957a87a3022c04783d10b8e5f1c141945887a3032c2f442e98f7a0ba491b808f011a0f44bb6830f06761ce430e865d122d0f4644683d10fed1fd673b8e4285d348dc17447dd9e46343a174c7bd2eda025406580c90116023c046832f061e17b439c861d306a245c174865d067a20bc8ff823f101a38cc73d81631d111ef6016822d011e023439b830e8e73032c2f6802d046260fc2bc82e88e6f1874aca47359df615747834095a46e025437ec08f011a4c1204ac0950fba006c01682e90af2245c45187f5105e085c37e812904763972174c0cb0bda00b411880911d5e023c1748eb70aea245237ec579234623921e8c61d2ac50ba675385b91d6d0256047808d012a18741874095811e023404a8621061d025604a802d0b2a0ba4ab143cd88aa1334254415382c6071204ac7dd00d202440458081011e02344468839106a3f143de8e591c5239847388e6d09c610341a8809507a20f3473a83df306e0ef473440958526138c39b87350e721bf436786ad02aa054c04a80112b791ef641388390ae6022c015808f011a1ef471d8e831d7e0a4c40e872724461b2c9fa93ff1d42057c0b292851ca9207604897e71dd51ef62b98091011e103424887bd1d760a4c1cf808d01223a040478ebb011638dc39392230d964fd49ff8e9d02be1eb472847bd8ae6022c04687bd0e4e1b2c40e882b1c5603f40aa481d811e023473c80fd103920ae2b987bd243a10340d080690196020404682931056488406d8e7b290a49442c948398ae602440468ed91cfa20d4733882b1db520d62a380cb0192226a415c0fd101d209e046808f2de9208e18e8ecc903b023c0468e791cc23afc407c7bd255e05523eec7dd101e24740478eb901223b7c2dc8ee7019623ec40cc43f0bd1203e04580c10036023c01688192a3a085c74d880f260609fa407c08b1c6a023c75c82652a1a203c1228ec2903315cc016822d1d5a006cc1c808f1d7208ec40c9225240120660478eb9011654f471a47ddb07a20e441a882b0b3e468c21f8823103a206473581290fb9207641380c90182547440e87dd03c20704746482b803600b4c1d882a906b24342cf859b1069243648685a3105520e6487859f107123ee06580c90a3a023473f80911dc623eac1fcee70aee) (ReplayFast.packedGroup 6 0x3c341df92b922b21cd400f8ef5091e08bcbe5934d094a2a922d8cf031dea0ee478481e71c763c14788802301d601ac95c9159077e3bec39a801f048a3c04a73952307864d341178f131e1a1294787957b091e19b466741e79dfa3c4407586e51e26079c780917903c63bec029823b07722b420f3c1e71e123c442f8823f25720ed477d87350b611b9677e8e511e020aac0f3cf11047e0f0c78683bf1e0e0d342bc828b01d6078c95c80391df61cd40f386e49ca303ac6a993289c773c0c17294e522b138de2908f0e8267002c00681328dbf38ac0e4420b841603bc713420b83d2080c2c58f091e2215cc06a80c7007e091c03c93530d1e3c2c07a86df1e020974105873506aa0fa41ea4e35a3d201e2719c33b2b6938ae09d8ef49c53124477a4e1580d603b40694dfb832e0a343984df3810e0a4c9104ddd883255826ecc35727ed374e1cd8dcb8af23c426dac1ef1df636d403f4db39dfe3bec780827f04ba36ca6dac1fb03ee3bfc10180ed1e0209fc12e83b51e2215b439a8db3848a29426d4d2fd2d85369e0d4956c9aa70d04781450f883e0f5a18fc6230c36352c2b9857506be3c22156d4df033f0b94781406780ce038495c8ef880cf3c442f88299081e15ec6d18d530f32178c38180ef00d60a7450f82ad03220c7c782850f033e3c3c8ba841706a24aa40338f0a9b4708fc7884d538af6103c90e86e707360054a6e40679e023bfc14880671c4e037cad7406788263c0477f829103d615ec11186e70e061bb438b840f012201ac0778f110be2178c0338f050f8619b40698ef903563c3a033c72f0af6103c0338f0f07863c34245839e80cf104c0d880671aa6356477c4d538e5e354a033c28903d615e411f82230dda1cbc0d880870be2103c03380e1082e3be46a9c5371aa5143e145823f0aee067c11186ed0e5e17c42088da30bc6143c1cf82ab87723c220cfc5f10aee08fc011828b03ca003400381eb1dfe096412d830705563bdc381869100f2389cb738f0f0822067c0334da38be215dc11f80671b43021c0428eff1b2f0c1c77b40678516019c10d91d703ca07ac12d82591dfd3596001800d2639356e77a9409253935660ca8ef49aa754c4a154d4f9e2208ec8bc8efa8e0b484419b81970e09353613b8b329a73532493a93fe893b13042618c8c84e709cc7b9449b893a126c31244a1893e12848e04d0fa0b63a2c09f8fce99e704fc0a281471eb9308e32684a6958f25544f4810f15d129e622887bc82cb04ec0984061869a4fb200bc01700c20ac41e18d0e802f005c15881650c5630dc31383031c5637e421f8d3893e30654247813082cb01841588d0e80c3189c1588303087e059403080170c560ac496f8e2b1a7238da0b2c061007e189c31582b104b605941818c2301ae37f412390250d1e1a6c04d815f023e38ac71981451bf10596313862b05660ac412d830318461ed40af8165023e38aa489ce251c2615ec6eb479b891e11920b2cd590f6a057c0b481651b4e579c6cb46bd80be0e52030c9f10d7a09ac53c86290c56018402f982882a3035c3cd406193e21af41358a7900c22b1c0a896eb1ac105462fe8d6904d6184c6b38d550c52514430885b919e61ea46af858f0aea244c217815099e735a40d381a9035635346ad8d650cda138c6794ac78562005c35e8d4f04b6035c563879a9a9f189c3158303280638d47154ac793e20ac45638c238c4e0c0c6ac4ac787ba27c435e826b14f2189c15883d9158e0f7c1818df4958f189c1818df68247015409143f380b218a431583f280c30ac403080dd01ae367c9298d4e87e70d541f946bd85621af2542c03d239e35ba4f8c2b104ee1af6313965680c3018c3098611056217bc2fe89f100c2367c6d48db324a609ac0208d4f14f2368c14a86bd1b5e10d41db83d90b1e36b43d383df1b411af62fe8db3052a353c6d484af0bfa36cc314862b04b610d421783d9184605446d6819108160f7c35e406193e217f400b86130c220ac42e5825b150a16442c7806d082a054421a83a5076e01846de8e0524a607bc9a381471aba016c3da81691af101860c880630082018413682771b6e37246e182951972051c6e0902724f50186313806103de4d1c02d83d9060638ac6fb8d59028201040b4931080c3032403680710c56096c6e182851aa2051c0fb87b5006e057c08f8060950b018c542806d0f4e08bca21803503ca36dc2fe8dc9052a021c12d8435085e0f640a88dc1032216e420591f4950b27c42fe8a85158e009c00c9346958f17f44f88a8504d60ac49298a7900c6096c2f78435085e0f540a88191158e38247128d671c32375c02083df08165522563c627158e382c6ec8d691c3609048b683df14ca16745454ac7958e29941208dcf1aa6372c6e98295069e0f7c9134ac780c637442bb83b71baa354c6e58dd3028e5f9414a9026950b18a43158dc71b9236d46de857704822b1c54b843506de2a124f8c5fd0c52184c30884350762163c367822f2c12371c6e48dbf1b6a0a6412095ae8d9f18a4315801f2579054631482b30b964a9c954808b28a5005e31382b1060600940158017254e38a46c581011b2e3854314933b1b7600c4333862b05660ac40a88da7027638ec08f818b04da4c1a0a8c43103c1005e70a8629267636ec01f8e291b16009401580310c22185c315825b01a2)) (q (ReplayFast.packedGroup 6 0x1ae405b807f1dfa06440fd8f0502ca3c3c0d58ef50623564c77c41fb835206b40d88ef91dea4fe4787879f0812121c20d8f0a82cb03442048f0b06b60f6a098c0e101be3be40f38e2681db06440d681b11dea4fe4aad8f0e8173069c77a91f91ded01fe05c8ef502623c4c03f8e2702ca07ec41e831080ff03b4784831f00fd03b6788832502623c4c77a80651b6a08bc076864b0b0e3c042f88f031e260a3c0f38ef901c202e40c880d11a960b941718f050c4a1f0c37f93591ce901fe19282d303ce3be40988f131dea01fc0768f0101c21624105c19f1e0905960988f131dea02e40c88e2703f60c4406e81651e1a1c4ca1181f7a2ce1a4c03e41319dea02e4105822d02625c6c1698f09063e389c09d8ef91e06069c0d581a927f23c3c78281f71fa90c7e77a81e71df204f41e18f0c8417031400f81e30416389c77a813b02ca1e6478641f78d761b0c911872f063e07940f781f71df63bfcade825b04ba50b4780431f845e5c6c2b98f09081a12aa188cef903523c140d58f0f034e3bdc05c820b045e08b4098857305a63c4c8fc841105361b0435387150eb6037c18f420b9df206a40d381f903ee0c420b2ce270172037409d85e31e2604c40f78efb007e01d434686b902ca06440d6820b27f204b22f1ce270276178c688803f1df6399c0b24d11827602e441e80dd0322344403a800b287d34460fd80630172064406e883d24be47f477b829b035a3c12389ce271e1a50242468f0f1cda3c42192c22d00ff031403f40b99dea1c4c16983251c4e02e40fd813b1e263be438b81a7035607bc3d393f91e1e5c6c2b98f091faa124420686c30e5e0e7a389c0c5045a007c0f781e30e2e389a192c325018a08ac78880ed1e02091496c8efa864b031403f822e81733c447138d4b1cda091c7878efb1e06474417282e305a60b9c77a8f0501723be40d38ef727f247e435d86c10d961c540aa83251e165b3c7894131845e3c44b8d8f09045a0b4c2b98191018a1c4c6888e6d1e1e103477a8491026139b60d881ab1dea02e477c4d119e22078c1e080512f961cd44a54713ae363c241178f111e1a08b41698573018a34443898f0f03563bd477c80b9091e27c40f186c300a61cbc1ce8f068e275c6c784840d0e263bd2688cf0d03623bd42528f0f091a25123ccce27032207bc77d803f0e2e1e6478281a9035a06c477c8ef527f23c3c06e848d00ea47ac096479983ee07e418d87991df2069c188479986363c4405c8ef48e2f3bec1238f108e2712340c8822f045a5c6c2b982d31e1204c609886c30e5e12aa0fdcf112812178c3898efd03f63bd22f1c40f0bc51c4e2bb82411dea0a640c8813b1df2069c0d581a91dee3c3c782808505b2089c58486e90dda037c3898717063f45bc78041fb82763be40d58f0f08223c0ca048f1103f60c7c3cc921d0956178e1db8f08895712441cf431f83523c1414d81ab1e1e19b420880c503f6178c2f785f109563c020fdc0d11a9615cc2ba822f2b363b9478481fb09360c7a41ec2d3018a08b4a6f81ef1dfe3bec0438295107a344403f8e26907b0b4c116801f018a078c0b2458983220a6c207858909223c3c0d78ef727f202149014589aa66482c0438323801e3bfc1d085732885059678880b99c4e0374782819101723c4c0b282471df647443d3981505a615cc7848e6d1e1e06bc77b93f905e6510436191671e0e1cbc349927b00120e6c20393fc82cb02e47898e2701ba03446a5816505a6474477d803f046608b42b985890b16470478493531ce9059671380dd03220c8c77d803f24be01d477b868d035e1ae478781650922123478487c5876e3c32191c0b91e26389c06e8f05302a3c24736807d1e1e1a340d786b905e63bda0d9ce271e0a0cdc14680dd23a23bec940825b04ba556477f40b99c4e037478281911ce206cc77b81af1e1e19b43e28f010be2092419187c305a61c0c8e8869101723bea3e2ce2701ba06cc77b81af1e1e10447388f050322033406480631a961f141238efb1e0607bc8e88e6d0f4e0b4c17382e31e12161c31281091bb23c1c93c944129061a323e2cf0f082220f416991d11df61f1473bd4df010e3bfa41ecf051e1e19b420880dd0322485438a875b22de15cc3d3883d0f8a3bea191c0dd066e092496183229cdb03740c880c50922103403b829b051a0a4c7898f011dfe12862fe826b057506ce73881911c4e02140d98f090aea103c33e86a7048e07bc77d41b3836a05340d980851ce203447138d4b1cda00d40f784a11df60ebc123858d0f8a47042058e75b00e3c2a736c0fd1c4e39b40c88e2723a20b4ca2083b11e0d1a9e07e808503221a9a738c0d1018a033471380b5052a0a6c77f8f0503ee52bc0d68ef91dea3bdc09d8e671cdb3bec01f824724be39a6169822c9ccf0cb48e84da980de008c0694d11835206c477c8d111e1d082e0fb8eff03de3bec01680271cce162c1058da91e11399e24380351ca23c24248848f1e1e3c346eec1b11bb939862c58e5188460eba71dc28901ea3c02156c0231c763c1472882ad1dfd39660fb80ed29bd38ee146829b1c75394614482951c773c0478980f508324a8a372d4df1dfd03b6076822f03c63bd40298f070ae6079c77c82d307863c3409e83b91e12123c4f89169073916c621185e683cf16c41dc8f0903ce3c44011806b0786) (q (ReplayFast.packedGroup 6 0x3c2477a80f7060e3c1416c8fd506431c44190434582623bd40d181eb1e1212440aa823d1b960c469ad8991074102fe0f58f091dea01940aa8085033602fc7808345026215cc188928d1e1d0c4601580bf1e02009403f81310b1a034c0a68033003a5d9418840bf817e3c4c012802b00fe1e7c950858d817e3c4c77a819b010a07ac784806502aa101420f84250d5a3c2c787872f0d450d1605f8f131dea066c04281eb1e1201940aa8f0102621634356872f068a107c2128f0b1e1e1a8e1a8849107310d1603f80bf1e2600ac01283448b1b02fc7898025005601fc2028345a9a2034a114d5611e1902fe0f58f09017e3bf42bd8ef501ee0094015807f04520354069841708263c3c4078f0a845307ac784840f017e3bf42bd8ef50336021403281550d561ab48ee872f04520d147808da313e253747138015000e0e8409491fc868b3bd405f8efd04523c0c16c8f05068a178a114c1eb1e12103c77a819b02aa021403286ad0e5e1aac8ee80bf1dfa15ec114434583d63c2420780bf1dfa15ec77a819b010a01940aa82d304161aac35691dd0e5e08a697a8228841707ac7848ef501ee0094015807f01aa034c20b84131e1e4d2c78540bf817e082a188c10b08ba0d1205fc031017e067c11640bf9e2205340f58ef5004a00ac03f83110f3e02fc20280d301e61c5407a80ef1df21a347808e270d720bcc09d82d3036502fe0f5814d06221e7c77a819b010a3c24032815501ee01fc05f91671b6a3f54a648f0f090e1086212852086235a740e3858f0c3e042a0fdc107021216320f5c3b91c4e0c442b981fb1dea0554012802b0dfe3bf416c8f050d4602cc0d181950336049c7878ef91dee1084183941d1dfe3c040f5823d044647dc346807c8d473bd40fd86ff1dfa3c0c16c8f0505a601fc35185891e011a8e1dc8e270d820c442b98155026208f46b286a28dff36d40fd46c18d820ee471346c1880a3bd4012802b00fe1bfc360813b255a3be237fc1fb05a600c411686fe8d831b0405b807c8d83101407b80bb1dea1a3435c812d090e01fc1db8f0d091a3c3c36084410a3d1b062028025005601fc06943119dea03dc0198415075e121c1db83b91c4e502436080bb016e04b48f583108d8310541dc8e271dea0094015807f1a223c3c0d186c101aa034a688c41503f63bd4012802b00fe344478092ff01ea3c1495182d91df9344620a83b91c4e3c4477a807f02621b040ca8ef901e636a237fc0ed1df91b060198415075e121c77a815501ee1b040968dd30e511b060fd82d31dea04ec7818ef90d823bf416c92d71e091b060188230863f04ec77c41fb882a07ec8b386930772389c18f8efd0d823c0437f94090766344478346ff826201cc7884311876e0ec418846c1806201fc37f8e14863f0ee471381fb22ce1a4c36091dd02aa0eec18f8f01016e385218fc15501da0c7a188d40906210c7e18f8078877708f4376831f800e08820fdcef500fe07ec0ca8ef901e620f20fdcef501ee04ac0fd831f1c4d07ee0f383bb03f63be270acef502aa03dc012802b00fe034c70a80d501e2389c77c813b032a04ac9018dd3a2ce000c7b446ff8dfe5c6c7894db5806239a2688d3451e21287e1248f1093e304c42bd94e300ce3bea41ecda91e211f163e28f1087b7101c1ed8f0a8f8b01fc11f82411e02385471347c3aa8a3c2a3cfc025005601fc06a92348eb74a6c1e9458d8b0e1634312471581e603d40778ef91e02389c09d8072841700c411741558e2a00c4116871502aa3c4c14d820a82ab1c5407b80310eb6108c212841f1e123c3c785815504620b4c77a84911faa45a4a9541558eb6108c784841f1e160d442128f0f0e2a02f407b8033003a00940158d4b0ae60e6c39386cb2eca05543cc81091ded1d6e01580250e2a00cc00e80311a965d943ad822f0f331614b34475b80661c5407b807f0212117477a83db1dee3c2c2f685730b163c244078e368e2b0094015803100fe3bf414c828b05223c4c7808eff0e2a096495385e88e2b3bf414c8f13083e3c2c2118f0906a2109478782911dfe0a5c78280bd01ee0c1c77b81550d9a48746e9471383463bd237fc40f08163c2478580910f511bb611e88728d4f008c78845e380fe162619d832e895703740a3927a80131bb48fb872f0d1a0e6c004807a84ab0a5412a4311a4f23c1a0fdc13d1e1905960f8826b04b103b61208f1081730f0478892d51e0d01fe05c8e2703ce3be41888f0d02ca1b0c77a82ab027a01fc77e89f101da07ea188c0b90786389a0b2c72f1e2202e4713807f1dfa0f0c1dc83bf1e1a3c247838579073a123c77a40b99e2201fc77e82410622037477c81a703523bd477b8f0505b2059405c925b22ce001c349807a82cb01fc77e81650622037477c8ef503563c3c0d48f0509560c7c78444ab85b209042bc849123be005490d431182ca01fc77e824103220c447848579143e0a5c78284ab03ee03b2255c1a9064b38ac77c4311a2e23c2c044807f1dfa09041888f0f02ca0edc786940900fa1a3434886b9284e3c140d68ef51dee12349fc90f482cb01fc77e8241016e0c44787840d1e120594346807d063f0edca04431180fe3bf40c881b103563bd41888f0483f70b647824165a3ee1ae405e807f1dfa05942b98223044e004477a82d91e0a06a40d88ef91e1e1e7c24687c482cb) (ReplayFast.packedGroup 6 0x3c06a80671c4e079c78080f11df204eca1f927a83cf06cc00582d31dea068400780671c4e03cc77c813b064204aa0d9c2d3001e03540338e2700c603cc07a8ef926863c020aac1ef1bb104c609d807e81db135c18140bf81ea003a03fc0f31df101f60ca8ef8801f003c784841500fe20f2007c00f017601f2007c0671c4e003c09880bf1dfa0a2c11e80ec80fb003c05f8efd0516019c713823d02623bd4781807d0ae605547898f11004619dc2068f0f00ee14dc0d981e71e0a23f497e41e7847a0b64b7786e923ee459c34694c3000a1bb20d9c487259105560338e27001e02fc77e828b047a04c4ad7407d9dea003c05f8efd0516019c713823d0262018c03e8f130af6103c188887504362c2439880070252608203ecef5001e02fc77e828b00ce389c11e813100fe3c442bc88752b1e1f2c3e38f0b1e1e01dc0aa8eff240247dc346807d268a50241de8f0682ab5e549a88029086a466a076cdcb0ced02fe036807f241e3c2c07680bf1e1103b6036807f082a03b205fc06d00fe02fc787841701db1a9c06940bf80da3c4400780671c4e01fc01180d308323c4c2ba828f0e261f2a007cf01001e3c4205ec3512f3d003e0338e270046003c2b981b3017a3bf407687a703ce3bec01f84151e1215d47898079083e10943468f0b1e1e1c94714952a817b003c011807f0aee15e478992951e11003e0338e27001e01b477e8241105a019c713800f00de01b477e82410e6e02f432580bf05e104ce112803f1c6902fe77a80671c4e01fc6a581550fb502f6781800f0bc6019c713806d1dfa090405e8ef500fe3c1414b80bf0342165c7158f031df20d04914400f8046019c713800f00fe352c0998241048e06cc77e8efb1e064a8c8e881ef05ce101417180bd1bb23c1c1d48f09267a38acac58ef8826704cc789802300fe07ac1058efc83d707ac011807f254610141d48f090826105c1568f0b1e1e019c71380890e2602f433e41eb804601fc1148efd01da1e9c77d81e7053207aa155d1c1045d0a660338e27007e10149a980791e161a3420e87251e1e38a41cf422982663c4c011807f0417034c14c802300ce389c03f840503ce19dc0f5c7a91e11079e03380bd1c4d04ce01181328367019c7138241048e3bf43d38efa82ab562c18f406781de3c440338f13004601ac03f9234826701fc05b405380a6078a083c05124d9019e78880670aea0aaa033cf1107720efc0838efd00ce3bec11d8ad080cf0ee4784840f077e3c1c1a6839b0e5a47740838efd01de01ac03f80671e0204cc77f8d4f240104ce954826b085e0aea083c13310ea0ee4784840f1e220efc783834d07361cbc07780690046079c77c807f28863bfc14a8d590d5a04c478092a30f4e10bc11781072c260aea099c3b91e221754011806b001e164c099805103de00dc2a9858f0c964742099c5d50772164c784840f1e220efc783834d07364874077806903ce3be4035807f1df65f2c0838e5925523c0421781310be209144198d59051e4882083cf11077e1cd477d83b91e12103c783834d07361c9c91180ef004601fc77f8db303d24a8c209842f1e160aec12d825481db01fc07a92a2817f3bd40d08d5a817b02f477a802302623c0403f87a91e12037477c80d5017e4c4c0f092291e1e129424887ed227902fe0988f0101ba354c77c40bd81ba3be40988f0100fe50246a9922881733c44011806f00fe1d6a05bc0f5246901de77c8e27027602dc05d80bd00ee01b405c8efd1e0217f478180bf1e0a03b471982d30dd502fe0378f09080e3c2c05b80bd00da3bf406184051a960b649418efb057609e4335915307d6111a03bc6a700fe4a4403b40b9827602dc05d806d1dfa1e74aa7823d05a63c1403e95b50d260cc436d86df0a46561a03bcef91c4e3c0409d80b7017601dc77e80b91e0a0cdc05f82d3020e148c299925503923c3400286d90d2212aa083c40500fe147205fce27027606ca05cd58700fe44f203bc13b016e02ec05e807f0f3a553c1698f052b6a0cc4ac3852326c21b7c97986db0ae63f02007c03303d63c24007840507b5003e0078f0f017207ac7848ef5004a00ac03f934d082e3be4069819501de389c09d8077090e123c114407783d63c240aa807681730094015807f01aa1b8a007c03101723bf473480b91dfa003c77a81a303d63c2424880bf1dee055407b81072456021c1838efe820f00c4083400f81723bf40188133001e041e1058573045d003e782832303d63c2407b8ef502663f54361872f01723bf40d18491017e3bdc0838155006248ac00783a10ae616341188f13273619b4478432383d63c2407b8ef502663f54361872f241202e477e81a3092201940aa8345245637cc1914345817e3bdc0848d4b1dca15cc1054133817236d477e40b99dea04cc16c80b91e0904ce0f58f09068a3c4c2bd8ef5034612440aa80f7041604cc91540b981723c0403f82d30b123c0a1a2c0b91e023bd40d181eb1e12124405f8ef702aa03dc03f879f0b1a48ac1a282d91df23c1419f80f102b2076a2c6c03301121f0a1a2c0b91e021e7c77a81a303d63c24248815501ee1ca491597e105a60b642f18f0481733bd40d181eb1e121244032815501ee04c41a28e2703ce3be42c687290d5a04f439780b91e191636043858d1dfd0c462bd8da30621163605f8ef703d6)))) (q (q (ReplayFast.packedGroup 6 0x352e6a58d598b9e353e314899c9a9710fc5e8888f17a61f642578af52f62299a690c43f17a2223c6d04d1f887e2f444478bd30fb212bc6a74c75814e339c143488f89be1f664be843f1ab22d9c6cb8a070fb22f4c44784ef171a047c0878d1f096a13545ce488f9ab22d9c3ec8bd3236e365c503897d111e2e3408f810f09aa31d268fc5471a3d31d65a8897d173a04a425a8f66911f35645b38bd50fb22f4c8db8b510c76359421f8bd11756223c5ce850d231a176c2a38bc8911f352cba047d99ab22d9c6cb8a071aca25f421f8bd117aa18bc6d48d211792223c2608c7509762e345e08b9d0fb226c2690c97d1ab22d9c6cb8a071aca2f543178da90a7e3dd44098bc11a4236d425d8b9d0756192422a84a29b6b2eac4be8a070c5e36a45e08d2110f621fca548db308fa55fc02e84010d825d94bb8830f085a52ba6d9c62308aa067c5ce4d218c5e281c4be8b8d023e130408794a91afa512c69087b90c122dec3bc858c9b5313bc5c68bab098211346d1c10f2895204e317843f17a218a418b8af50b9e299c335946909de1ee45c68bab0e8a13044094d65887e2f446b28da199c22f4a6cbc4f3304d359621f8bd10d0a356e3218a670b462f22483d157120e1a126acc33110f621fcaea84f30a7e073c89e42638656098a6a9d7d70691353e1d18a669a9711548a74d2b8ba219aa690ca07062e19ac2e88af49a3f2f545e88bc90bca176c7df4d11a3462e72687c5430afd34368d18bd299eb2f44670c5ad14cd336e26c8b8c998b1064a0d4c278976309a65bd14f2785324e1b7967b2c8e157a63ac4c109762e344178b9c96130c54503435986b22e32582caf5062e025c5034ad195a234842ef8d2495a317642ed8d1e958b348c69585d71a51287e21f84e093e30e1ca9247438bb21d0ca5849b18bb608a24d0c4f508f90d66315864d08aa1334b8797f508fa07f41ac49978a9a5c124cac5a32e9d264615582f09273411c47ecfe502763aaa433c2a521b503fe1e580ff0b7920f63d2877b0afd20ce26191b49033084c10b85cb24e5205e21285e8901f04ec09e8e388f9706540e247c7ab0e109440c47c582864b823e1c1412cd51ea631082cd05965274a92479f8802155c8cb94c48eb70e1cbf7474b862e0c545824735940a2e2c087897a815f0394057472d8bb25e4a394c5c72c85041e13581068e2f1034292848b07321aa42624715848e157403d952106f51ac607d86b08e271024a02471180b6015c0c646ff89c625d2375d34f2a551ba6031823d051647f2237c36f08dd1b9608296588dc704040ae46df80aa1d2a360c101034e0572356c0e50d57015405546a79272077c82d46a38a024f4a33ec501286e139a33bcc731a1916de31c96b50b6e4f543e981352a4d0d8e1b183d88bc7178c866909b04723bca2f1c8671d6e091c83c4597a7be0c9ca2182f4849716b4a3482a5049516361b7855e8b1315349f54553875653b2274d5592d491006019802102350f6e5c7810f14110eee5c2810f13fd0c9664983250982130c63a43a1ad5e60421cfc091083a50621a2c4ff0801002e0058f491e7609747a243259926331464984bf18fd0c8e27f8cda864332dc2838ce0863f33949b38cf485cf0b9c4e289a1096226c2188c1af2e410bb6b5682ed1eca051473242ed827e04e472542e785ce540c4cb42e7897a2652156d6950a965c0214cc2b106850a261e593e709d108a62cd8543293108965e485a117a105560368154843753fc687420b870a3de20f5c3890902187ca9241e78b9e15ba0d9c6190c3646120cfc4512e2904c60ac830f04e2061a063c313164102fe1b383c7232102e62d58aa280ff12ccb3d407d8c2219aa03bc367274101d65628d0080e7188430c82ec80cf047c35f400f81ce015c056914b015100360b497fc8017002c86782652115002e134826120f900162fe82bc8007002c16980051dfa000c0078e3b0dc9002e77a80671c4e003477c813b0006003c06a80bf1e020a241468eff1e0a3c4403983070d1a4a3c77b40059e063bd40338e27001a3be409d800f01aa002c77d803f00060a5c782828b1e020cec1488eff000a0be4169925f1b2d002e001828b1e020a440b28efe8007003c079800300163c2c03a80b91e11002e77a80670816102400540759dea003c033840f081a03cc005cf1300ee3c3a002c0671c4e02fc50f8f008007000c0058efd000a067c0338e2723a21c5a002c00b1dfa000c77a80671c4e001409d8f031df20b9494c40059dea001403e800d81e6003a002c00300163bf46d08ef5001e03540338e2700c647f4002803f24063bec16991d080173bd400780671c4e04c40018ef5001e3684005819500fd002e005800f01aa019c713806324fd002e00780c701821f12001c003017e3c02001c00f01aa019c71380631dea3c140d0800324421b9c398868d00163bf416c83ba8017002c0338e27001a00fc8e88efa801b002c77a8f050342019c7138063001e035400187310d1a47440d98efa8007002c7828ef5010e000c0068eff03ce3bec0f881eb00ea1a348fb820b23a23bf2105c2d9044107ae0338e27047a08b477e4075801e03540338e2700ea03cc19241e780163bd478280671c4e090c0f38efd05b2205a0f3ce770017002c78241b380ce389c121800f01aa01e2005c1b30016000c1698ef50342) (q (ReplayFast.packedGroup 6 0x2b468b48758958b2b445624e8da5f20104c0f4e798b9e39e4b09949c8e170dbc385858c9d13187431085909d07116408d4e81a5e2187c9c846738c6e14043394e7f897a469a73ec6310b4a194a73dc13d1c7d39e673c856891f723ec5c94e79a6f2083c2b84e77ac265a0250dce770db1277e4ef85ad14351bde06f86f69cef48243ac4e75833a066c80343bb877625d2738c40b245539b622a93c29cd32604505810f1721399e2ed85f29cb33e24bc88fd69c9718844c84e3b8c420b34b404e39838206ec50c4297852e0a4c84e4e378606264271ac3bd07625402719c5490c82306a67bcc7319ed054e0c98152998b03cc6624597859a165a3e1c1930f8538ae31c96b4907318ac41c4e29810e5ffa12fc55904bd389e11e94289c2b101ca944df384da5dea2d8c58b0b61001607a80049bb313d4b254dd389ea4efa6e5c0d72fc936d615897d89b6700ec8124da988264eda6d0c1392f7535de24597b497a700bc5e94bd18c9e2f426b2c5cb28211ab60bf86ac8d8305cc3604d5b88aa5fd26a5c2cd05e10d6e1ad961a9a2301c47d845bb8c7216ea670c0df26a92f5609c8e8e97a7006cb4d4bd18c5e449a5e4c3892b412f06109821703e251d25dbc0e520112eae072956496f7016c8d9415381b2054a3acc19b0eb1003e13b800e8fdf09843f74b67835a4aa2582c1af020205ec0ae488f8c3656321acc36f097a6012131c4c3230e46ea112c263176e2f54bcb822517a6098c5db888f17aa0d641318bb70a5208949228bd286b30d645b382631ab62eda4bed60d0cad226e1128bd319c225f41128bd304c62edc1ac8b670382130caff449f8f821dcc29642259a22226c5e48bd50c6e127c1ac8b6704c62edc2838225160a2f442f285db2e52447c3e984dd0ee62e342c0897c960b098c5db850711362f2431b83592baa2c1424f93e50b9616bc5bd931f17561d143b08b8d2302502c92c836717820534a8295250c424e1a44dc89b1a95356e0e0897c9a1b141ca824cf58b964c7a5cec681012d21aea59861b0cb5127e4358d1086b3098c5db8d0d173a127c1ac8cf517a50d661ac951d16a10d665ea8d0d173a0d645e88263176e141c293876d226a5ca45e487710ea625f48c9844b1a974b4c5c64cf584c62edc6868b9d096e0d645d58cf5231534361318bb71a1a352c4478bd29a97343425796a69a1b34341318bb71a961f043b997990a4d352e1ac8cf50cad348611787a70aa215aa584d24d2a7d0d661318359173a2edc5848263160a348414c9373036a0d645ce886b176e14a43b887bb0ea654fc5e982f716a225f48c98451175534865d58359173a21ac1318bb709fe149c1ac8b9d04c62edc18d876d226a48f45ea4d1f8a0254121acc263176e468c5e9888f06b1336e2e582b1103250421acd1a317a6098c5828bb717aa18bcbcb83589137226c4be4c758c8653b48e8952e913734441318bb711362c262838bd49137112c1318bb7097e226c5e085270ede1dc43a287532302464c1b38b51294a54742e794809137098c5db84bf11362d9c2c0876f0e8a517cb3d8313021a043c5bd8af5140e13e405393db086e59dc0c6489b8896098c5db84bf2a3a0d945a8487b8ea65cb2435c263176e127e25c897c844b098c11284870a2d0896112897c86b3541cbb34225844a098c1ac849f0562226cbb3449f84c62c121accb9d06b22f048d18b6704c62edc0e08bd517a60c0c26192470f922e3418d963508aa1934164886b27e2510c184435996ce299c5ea91a317a60c0c2d583592a7637f418d96352d0a127a295c52b26e50d663278bd516ce54ec18d96350c9a0b241849443060621aa112cb9d06b22f048d18bd317a22f541318bb710f62f2411285db239a223e261897c90f719241d588178a9a205c2c7449f8c922f4c5ea8b67184a54ec2ea96350b1e127c16486248b03070425f852886b32f441ac85a914cd0d665ce8bd106b22f2443d8b8d17aa16041318bb712fa130c9698bd290ff08ac100487b97aa098c5db8581097e25f22c0c263176e5bdc6864359afd62f52131c35917a65a6421f8bd104c613f41ac8bd317aa190c5e496270f9e1dec2ed85e50c8a2e743238b510c5a21ec26f8a67043e160480f848f224121ee1ac8bd3087e2f446ad83592d322f4a3b1c5db2c46589a3aad3d727110d661ac8bd48b33174498f44e7a81e194a1acc43f17a2338413184fd2a760c6c92584e716ce58d458482c904c613f443d887f09e60c2c18481591756067c3b18b9d089a0d62273c43f17a2098c27e924b0f7e1a1ca9d831b09ce075c2cc4531821a1d52273c43f17a2098c27e8c250bb62f24a9d831b0baa492c5038c750a6214d45d5888f09ce2e3263ac43f17a2492c13184fd0f7e1a1ca9d831b0b3356a42fc44e78f721d84226876309ce188c30b861d0c420b240b394cd2bea16641d58b9c911f21ec5d58db308fe11f420086c100ba5dc2409c6490756596a3ecc5db2275098e5338813178210fc5e88bd51a421f64257888f17a652a43df86870bf20a743dc8d1f16ce5ec457a8cdb16f613c42e891430c56098c0eb8c7499b712bcb708cda84c7281c4478bd312fa204c5e0843f17a22f5469087d9095e52a43df86870be617543dc8d1f16ce21ec43f862b171a047cb70810f16f635d46bb826305fd204e5ea888f17a625f46a58813140d) (ReplayFast.packedGroup 6 0x1ffe08e88468ffb057c08e88470fcf1f9c035806d00ee009400c82eb067e046c35f87e08ff70c5c42047eb80da01ac7c58e45047a3e32227c7f515a608e440642d99f2e392411c8f8c823b5e9c036806b0fd6134c26c87e1089e047447581292f523f9208ec4d909a612bc036806b2256047416c81291fca0904732444f804a006429a812111410b66257912b09b2134c08e81278252400a08ec7c10d8a1ee43a2852300de233c3fd844f024e04747fd82d90ff9049e093900103320522227c07700d6043408786bf03ae202208ec52300ee01ac0128019089e3eb408e8e908ffb01dc7678849067e435a3fdc06f00da01ac7f290af1d5642d40938137089f103422747eb8ffa2bf43fd87eb05c21ffc27e963f17921fca3f5c7fb15921efc34387eb0b5a354c03b47eb8fda1fec2d6807700da01ac0eb88a90fd63b4c77e94eb21493bf63fd86351df70a741f848a980ee01b403593a71ffe0cfc4544ed3804a006408d882a8ffb1ff457ec077003201ac176802515fa086a456c4df236d1fae45687ed09661faa08ec1d70239226640f88cf113201dc0368025003204a47f4904b15fa01b403581292a2e397a57ec1d7023523be08781bb043e3df246ec4b5230122762ef949090472bf47d347699cbe08dc72e4511828a04fc7b144db84723f8a03bc027003201dc408806d00d6030c15b821105d103b679084db0c3655fa03bc82310221da40668511002e55b403b890d01da23bc3f0806b11ba225ca5640ed81da0094a01889d06052436036806b1147228c8218e9304724132411c5110ed2005c2e5899d0a221da400b85cb1eb601dc40880cd2ada009400c811d29ee53d203bc0770fc20704434843f0a211da6288843f0ed1144640880c300da01ac15f82e90a2253aa3b4c7e1102201dc06680c300da01ac43481e103822432288c0ed00d6030c067806f06060be444b8647078a5a64411446da3ee1a34376444fa34e14443b4921d25f20e64227846c9d33173c98f4d3989223fa25e4c06f2a02554a477c30301d9238e0948fd291bf101cac748dd80d633cc72d81391c8522fe2eb8224917b12dc58447198b9e46e219cc7190671208e1c38446816702cc93d4689a3d61d621e6c4b30d1103b607687e0805301bc035802900320f1421991550ace0e520edc4e120b503b6066806b004a0064076846102420bb491486be81db03b4444806b10aa076c10d84cf09b220da0edc0cd018601b40f084d9117a0b4c19781db11ba3ffa0edc0cd117a0b4c19780c303b601ac0f084d905da05cc03b806f0976208c1e6861d2b2d208e03588ef10460c7409f8ff8917b211c06680c303b601ac0f084d905da05cc0af806d05d6223cbc6831b27865c3cb558367071222f425d88df11c522f603790f31ffe40d469c84910f92224245bc06f00da223c9ce48ad898212ec46748ab88f2473a454c8a900de01b487282d9091e42ca454c8491ff2123c873484980de01b4424489daa2620da44bc4d709be20da424d0e52009206e10b90a481db198ca45883680ef01dc07680c300da01ac40d82bf121d1f9e036806b214901de42488b7112e22fc3f38019004e085cb9e94ef2e0e22ac03b88ac912f03b4036806b123a206a424c5730fce193c8c480ed109201bc0368e9890931f9c076806d113a0c6c1758849112d213e2a1884e913b175444e87e7227622fa44ec57323061f9a424c0ed00da525c40d47e7917a03b433197b30cb903b645f87e710923bec07688ac9093227441b47e78fce22a44248302916b40642489110915f090c75848498bde033c037806d0a8e137c45b85eb0bb6444c863857922411f9e45484af115e22b43f38848915f01bc170950109fa22bc26a88bc915f554cb1f88b68fcf22a43f38ed311791f9e27985470fce22dc25a88ab179222d4bf5850d115d22e62a1859b0abd22a645c843f11513b4e25d87e6915322e476988bd115221a2769c86923463b4c41248a9886a22a43178efd115612f432a97bf0f7213f428388ad05c2550c1de95532a4a22dc45a859d2dc13bf63178efd2f7e13f428388ad099e0b8277ec4c30fcd3bee24388369df30174b934ef7ad662bc277ac6210c3a188ca6685949dd70e1cc194ee782125ee2771c6850c3215b276fc4f7090928f630c861b09ba4612235c10f08d528d6314975b2c2920762a881ef0ad52036406881c945b28d4516850d14793b6e04695e4901b20340b481611e393406b9d8d0117493b6604180891e493b368a086e29d8f41747a58163206d219e2d688669d7f0f2cb794b3f853e0a9459f4eb789b213bc2424d1da252120a192d57d1d8d0b9e19282e69a3733fc68e8d1b1a2e52ac675458780d2103c90f43a588ce1c5a1bdc46700920dea0fdc3a503f600da2c2c7a7077e07bc2c385852fbd161e2c391d100a23adc3d345878f4e0efc0f785872fbd3aee9d08bd89d7312cc25e8aa29d6f07bcabd821694ff2b7452982a314fd3abe078833f057934262a585d70f790e46318839099b344b46848cd9096232ba0fbc13f03ee04b2593c4b3164d107e20f83d49d53023c8af4ea7891a1d62750c0df0492543c9a24d01977a14345cb4cbf997e3402521d12b226e59424f1ca4313ca16744f14a438b3e16ac5214e9d840e2bea74cd1092f8242da74bcba31d2b12cc5c943db87b625fa747d7652b2d))) (q (ReplayFast.packedGroup 6 0x2522274c4e927bd3c36b3785269dff34742178efe9e171afc4de4eff9e1634740118efe9e17192c3278f0986063bea556c455099e51ca03acaad087e02e464197bf00e93bf62178efc991b1d14a0540b981723c1c2d5836d86da3232783ca8f096e2a4a05cd697096612f405c4f0589c20c0c68091009e0716e41124f01865a034a77fc32d1dfb110c0694aad8c5e18cc66785ab15593bee16482ee9db7005c8f84ed3afe611fa767c6690c013aa645484829d1f331c4b884bb1705331e25984c112e526ce7478cc7098626ca747c4b72e053a160d880d28ceb192c1648bd90cea2eb273cc2c9064e0bba73bc4bb09662662732c22b2c5d38ee28391ad28bd006608b80189b4f0c545b14da38c961644b178d71875217a26a9c32b01a5347632793d8998b30e418a8a3e910719a423e445b88b6220a65bc22d2b892ff6317811d06363bec91f4bc989ee4c6a5bdc4c11b45044e09a8112961311545844b6786ce2cde2668e6c9613133465b475585fe1d5257ec0a709f2062a16fc12905bd03362ec80cc8eab075ca3387551b2d047608e953a831b13e40c64ad399ea025a51ac4b70f55248e4918a35208204fc7e54a3592463a12486d323209d23ae0d6977e8033006468e48d380323aa2467c0191db507ee00c81fa864b006419248b7803228d2454c01916f5229e00c8e7891430064747489b803239da44cc0191c75225e00c8cc4912300645b3475580321d523d4c0190f510e7e00c839e8dcb00643724889803255d2441c0192cd921be00c920e816f006405b48698032506a431c01926fd217600c937890ab0064b0a484980325f8a423c0192f99210600c97a090770064b68483780324832418c0192bc120b600c930090530064998482580322cda410c0192535207e00c976490370064bb8481580325272408c019295d203e00c92a8901b0064953480980324d5a0eac01903a9200e00c934c8fff006497e47f380324bfa15ac0190569034e00c80d28fdb006489e4037803200da3f5c01922511f9600c912e8fb71e443c147d7aad6097a3d5c4ff16111dfe6958428893f3edc7b5444f8ba24b9a1c0c36f06b2180c302877f0abd0b86b7095dc80ef130403b418d814e46440c683c72e5d033e2e880a70509033634398090be9030e1e594a280ef5b84b16406fac8e59ea036c7ab0be501ae1c089a080531ab40bf811b023e04148e14027867e369a012c22b17f9006601480cf09aa00a401380cf00ee01b403580cd05ee00643f687db0a8e1f94012806f091e3f6472f82471fd901be03b80cf019a0bdc00c80290a8e1f943ed80c3004e01b40358eb120ea091c8624025804e01bc036806b20e63ab412390c08033030c03b80cf019a0bdc01486850c86006444c82e110b9006606780c300ee1a14321861b0052009c036806b004a00649e1957f023646e40eb8d9709fa10fc0d9844f05d2243494b8001101e3c52227c82d107620c4bf5882885c3030c03b80cf019a0bdc014802700da01ac012801908c212d409094ad093e075c17494f7102a3d9a066c0c322ae033a061c897019d00a601480ce804f033c0138029a34620da013c0270032033c1088217232a113c014806d00d61c642778f9f29ee030c3f9882d112e127c39c40c3819e113c27780270032085c108871929ee3e7c014806f00da225c7d98f9d0af23ef2014c0cf095e00a441284fd05c220da014c077019e12bc8db8627019a030c03680250032009c1088217089e465438c84ef09e25fec08d94f70156000c3f587d70fca00a456947eb819e465403b84af236e412c40f84b5234620823f0c34d06ed127e03b806b05da0d04a5640cf819e204208ec4fd1b2d033e3f0849f023a52e40128019106e0bfc469812110c621a406780cd1122147428087eb114d127e08e94b910d21f8441b87ff1112006401288d3024222840da8855093e211a3ffc0cf019a147445b449f897a127c89547fd896e462a3fdd0951dda08e486147f5847a3fb23f5c07700de01b441b88b70c9a4e7419e955e8fcf087c2d19568889f006401387e70421047621f811d0fd6113c036806b004e006410880c305760ba23f5c4f31005113e3ff8077089e01b403587e70fd619ac30b861105ea0cec17447eb80ee1ffc3f5826f27bd1fae3f3806d00d60ba23f3c019004e4d1ca8d444f8ffe01b40358019004e1fac3fa87e70cd6173c227881a8fcf1fd43ff811d09e61f5c40487e68feb030c036806b0032009c15d821121491fae03686170c220bc2227c06d00d609e448e411d823a113c423470b8982043c385444f8fc21fec3fe8077101a113c00c802502be046c03588410fea1fac7af8e45068204ec7bd484182be52ec26c84ef27263adc444888327b221bc42e83670c66504c44d47f5803200940af811b018601b403587f5108202ac2e8866b1a5e08e46b84841803201dc012815f02361fd4036806b10824f7c13782e8908301dc036866b050e185c30892648feb01dc0af80cd018601b40358025003219a4bfd84f101560a1c00183410fe9113e00c802502be046c03b80cd018601b403586290b9e20ac33594f72ff613c4055828700060d0422747f59dd208e43fa480d803201dc01287fb019a009c9a382170b9e19acbfd96908ffb1f843fe87fb02be20260138019268e01ac012811b042e1afc17685cf2659) (q (ReplayFast.packedGroup 6 0x75c04b4cc78202516a648c0e70d552a8602b805b031d279e01b885d2af9267e164941e91bb2bcc18b8097140920ce9908c910986267a22fcb7d044a0f2c5d6443d9066279c22f88dd087a20ac1c484d928ee115c95a889b8882485a21ec833087a117c4f38aa10b9e20ac1c497cb2462226a550d72510652376277882f106519d6379894711ba2a8222fc43d08be5ddc22f85ad13ce10f44198d710b9e2e3c5ec8af71b46331c3178b9f0caa1edc1898b6927be556433a4d71887a117c419854d0b5a279c2b48367171e2f646b88da3875655ec21685e89ae34e845cf445f887a117c75c4cab952e168454d4ab9a7824a943384a459b46084244dc54d0c961beea768d710b21117e4f388331e921bec2b3843d0c96153455c8cab0b9e32f48e582c908be4fc237dcf4910661534325843d0046291444d8f4b095e25141d586fa928b251454784bb1285251625984c112893d2e7a48833294a017c314802306fe15341b38863089229b48da87b90e8a11a452d4a45a94a017c2a68211004a29142f44da38a9a368a40bd7cb077a205a7a4c8332f961534a9b843d0c52008c2c4837f10c620946d18f45902a3cf60849712902f54bc33497cb0a7e0ec440b4da38456368a441c56d0ae2187c4414f378b9e226a793c6690ad126464c898329e4b031415d49918c32188430f862913213c4e2bb894c9e0f13ec33549e7887a279c782d7771d7329a42d08a64935f03d415d4945935e16b44a24ea9a25a16b473bceb91e0d2ae602881e30b0a4cbc2c84a458a9a192c40e8025084653b24f3c8330a9a10f455c89e70b9e58ec4138447265e55ea4f3c8331572153421e963b13ce19a4223932f01e603a46d1957b076215b45229231031e5a2a522c44701e650bc9318a449573105420c957a948b50bc8d0844693cf1534325952f0ad2209c1c697d129d9274e4f38a450b4a33bc65391bf13a5291654f8953237e2ae24f3c9e70b4a291221ec43f08790e4e00e83931e4e5a3431480230ad2187c30c8ea8991f133c64784a6989f12f42598c4e934f008c40a885d0ad110f64d3843d1066008c04b88a72c26083c01988311c730cb477e4e3782b2229a58ccd010a4d269e4d3864f1066171c2b8838919822c6428b8f050b8e15ac2a886191e4910f64d388330b8e193c21e83892f4a5a34be2861f0c32008c3d486291cee38da21ec42f134e193c21e84e11c723cdc4198443023e008c3d48f3d0562229c3d38f13068e0bd4467969c9e7b269c327843d09c238e479b8833239639dc30c9525071a49b49ef4e3998f2193c71c4f379066171c2b586192bf6269c792c0230f523c4c11782f4887b269c327883300461ea42e3864d1e4a0c0c21e4f258c9a269c41980230f5233043d38f1305e931e61d085a51e4a31e426189429e4b12f4b8f4e7780463c4c73b4cc18b8e15c471a856a9633330458c84b718f1330625e84b3198216945514c8f836253f2039c22f00e531e664785a515252c6663c85a5151d269e41985c7294a192cbe38f2b0a9a5cf401187a90c52193c4d38f2506062c6417884e105ce05548ce851705da26f48804f258b8e52941c6842f2f8e008c3d484431dfe0cac0e693731e6d269e41985c7294a192cbe38f2b2e7a008c3d4864f023e3cf418181df1632138417386a71e4a145c4d391009e7b20cc21780230f52110c77f832b1e7a5d9c790830a9e7b171ca52838d2f8e3cde108881d2d493cae1da858529d9325664a84b719013c76b4482829cef008c73b952500be209478e82f49cef188473b4f2986360cecb3f8fea9e4f008c2b8856b0726217266bc62119ad3c967688fab0282416a78ec5c71a4139de3d382f49c730c0c0ef811f1f56416c39a85a510a5335e66b856a98ef43a40118897aece225c14c443d9a420bc2215c43d0856034a58cc54d0c9618a4011936302aa2c624d4ce77135231da4d5c9ab18f212ec4cd49ab898212cc4d54d1387962e9a558c4cf20b5252e4df84bd133120ee1be88289067347421f883b1a263c745668ab112962aec53d883303821f043b993a919d220ec5588abb1a26252c78e8a7b03822b3441987c10ee64ea45574ab190762b346898f1d0b3a16ac55e894d14fa070441987c10ee64ea45584c39957630e445e8aa499d3169467449e393c6344e689859d0b562af4261894c9a27252c2618aba93c719543e0877313c6252c55d8e390a59278e55e89e30a5933e655e8aa7096e344a61ccc391576141c5524c39957a141c553476b8ed62af461c97be8ed7193c55d97bf097a33e43b54f239a2630e62ce85ab157a12f454b4a7b9872169453d4215806a008410a49e38c9e16742d589e3037a29f278ecd1d087e0c9cb488d1d1e3a3c8620c85fd0886233c1a34f1d9a3a5d9c04b883b1a3a5d9c66fccdf1ded33e62d28a94959b3c745664abb99f22aea4a5c94b0b4a2722689c59d0b562af478e96631561337e2ce8cc98b562992552caa50b4a332265fccbf19bd2b3656685a51a253c762ce85ab15a92a9e327859d154d33e62d28cf89e230e842d2859d093a252a77fc02301a520ee77f864b1a3a0b2419393df107611142188f1d2e5520ee77f8d1d09d20c9c16480232ece4dcc41d8443039a3c4278ec02301a60cac0e8937289d30b2419384e89e2b192c1774f1386563bf2788d3732b820c2a787c9470d46) (ReplayFast.packedGroup 6 0x250c40c8ee91f0e193c33a85cf11be1c4475494a506ce25143b5878f171d2516327843d103219d44a18ee90b9e237c388963b294a0d9c7c385ad14b629741128a6114b2297c1e597c2928719d440c8067087a193c46f8f05012e1c463aa82ff154919d640c8067087a1c444ed85cf1e0a20d4a528ee906ce19d45c78ebb173d19d621e9789103216b44a286550f721edc3a2874f0cea29bc4a18a8f153e16ec54849db80ce5de42d696648e23019c3888f048f1f46f43f24711903210f43c7806725561c423c7c067012e1e3c2d68a4913b60c4c4ef4c7783ae13cc8999638987319a4312919d1dcd2576327895c97f720b491f475589b21d52593c4d9184d06361b3818c959b5ba42e147ab977225fc5cf81c10f562eb255dc5d91c55290e2ec8a42929b08945b296e5179d25162d685a100ce2514523894d19552abe4c68c27185d246648c936b12152a9eae58224954b13ccb1d81d724322a94a97858927c64cfc0c5810102412a966738aa114f709dc9f0494b92b60c5c4fd84bd140124cebf88bb091bf237c49985ad129616b44ee4a47a5560da24f1c4bd2a0524ce03388df1e9524beb1993a092572e7c25d897e91bf019c40c843d25561c4478248a1837614b240cc0671a391f9630784688f330c5450a476b8c6618d45fd41c7838e164c19794df06111c46b09854d0b9e08b4413859280eb2c9c5cf406780ce01d41c9c43f15a501d6523843d0c9e3d243cc842f087e01d40338a4700460e4c77f876b059e229c53d82170e220e2c02d83d5899e4e621c9ca47086a110c21e864f05f61e64b448075087e10bc03385cb004622dc2f682571d9e3bf43f288a72f4a0e4c417815b2c9a077c0f1851707aa340474847e58f3210fc03a806714f6085c1c597530e211e6603387990f930e24be24799887a01d4609843f13c51c465668abb19f22a9461c8335238919be1c5805b090901d621f8067148e368c5698a47085e10fc033843d0c9e008c17d866f0bfa1c4440681c700ea0edc1dc85171d123bfc48e885303be086c4de905c8cdf110c21a843f0b965c9401188b729be095c77e86a70cde085c028805b121e1e62337c5cb088610d445b94df087e0a1c33786df13da1e6628b885303be3c2c82e43d5937a3b1c87e892b125e0f2c4994067886a019a0fcccb5197d042e019801d106232ec08540b980b6061a03ad4df045a07e448a4067948e10f43278f49148e008c03388a7006610bc1ea843d0c9e0bec03a80b9017b10bc2f640b98046291c2178067114e02e401983d5087a193c17d843f00ea584c1188c79017a1dae1688efe817b5f141df83b1077a247487990fb220a42cc05e908e821700cc00e89d302b20b44450830f035209c40c54075ac2618a421f85cb087a15cc2a697072f8e209c1df83bd1dea1f94312864900ea17f43cc890f1cee43cc87d8ed121b2237c8594075887a3ae2033ca47087a193c7a4843f00ce2aec21e8c13159a1dac2808f2319d201d205cca470b96180203acf23155d019e21e842f087e291c033802300ea20342fe87110172042c8e88e891dfd1c4632483ab1ee5042eb628a470c9e10f417d843f038e055c35383b707620ee428b90fb1da2423c81a90ed2202091c271855d155d01d652380670216110c217802301a61754523843f087a1a9c68080748d4f0eac662410b8bde172c21f843d0c9e0bec0858ecf085e110c01186a71032085c13882cf122a034a353c711119e2a82085c25b087a0a04a6f95d10b2619bc1d583b1077239dc085445d992a12f4b154067888610bc0338a47087a193c0118aa7114e117400e830103c6047c4e9831b087e193c27082e70d4e0bb44de87c8954f019c553843f087a193c18080b909c2077c82d88530b5631da77fc80d04d6245263bc11f297a3eaa553c43d148e193c7a449d38066007440d815b01a5117601188a70066007477f882d02b6206a085d10521b243b4768828f1d41019e523843d0c9e008c55388a72c2600747748c13046210fc08f82ff03c631e463b81df02162034487885300ce274c7878f13208d042e168845d02b6042a774d6131cdb08b42a94aa7948e10f432782ff18ee2a9c21e83ab1dfe33166628cc98c2e3bd2662c649214e245412b87e50959071e0e3859329be2452553cc13159a10fc53d843d1e2219543db9135154e16942ce8e6d14e52a9e6648cc4954b2a9c55243d19dd23c7c1e890229ef34dd41a3436dad2e0db2190c3210a02583a7bbc44d28c5291e21f8097148d29f61e9851b0789291e21f8a46929b13044a64a7b94f616742d58a7c9cdb5944653c5df0449303e65384bd1a092fc660584bd17e1291e52385a5157b252c4ee4a47981e23724a5c317148d127624e894a95772af455d4c0f887e025c736495d92ba0c4c4c34bf5981e12f45fa4f75a3a2164a7b9c5fd2d6e163a736ce6d2e7a5c1cbe38367071a08440f785531ee62bec57493a115d53dce18b89fd141a4e844fd45538c92154a78ec31713b939b67368ef70b56291a736cef7062e59e245bcf1d050103960728282899b174499243838a9a192422a84cd1ab639b41c188b69edb1534b9c4b098a2a2c227b4cced09fe333a7b2c62f0ce13d7e18e93c09ebb2cccb1c4f4b95ee0c5c5044a49862e0c545244eb9a3a23ae27a4c2ff18ed3ae61d885929b4731dc21e92609ae3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eac42987bf0f0e26543db91351f0e2532429c1bf036e01fc03386350ca21edc89a97791f0e2a9a3d5c1bf00fe29a45218a6c88d706dc74c8cba837f01fc0db8b6900ce18d432887bf0d0e1e1c0df899516ca3e1c572974516d906feb298a80836f06dcaed81b708e206dc03f81bf2be6290caf641bf8f56019c31a86510f7206dc0df87450c9e0c044fb846b023e2d6c5ae810f09a63eaa3d5c1b708e206fc03381b70c6a19443dc877929621eac1b38b370c9e0c0418a8b2713f91eae31a86510f721de4a588367166e193c18087aa836f01fc4ed80670c6a19443dc877928d606dc03f879110a6081c4ef8a171486097c6d180670c6a01fc5c982e11285285e32887b90f222bdc51c8b8e93bf019c31a86510f721de4a588367037e193c1808a1713be33a250bc0670c6a19443dc87911b46097a4efc0670c6a19443278301037e1ee43bc94b106ce2cdc5938c3290a706fc033864f060224f44ef8a1710a6097a50bc6351b15277e31a86510f721de4a588367166e2c9c52e41b796c625b403381bf0c6a19443dc877929620d9ca3582030a8a13cc3c8864f060206dc0678b592dc22d6cba987ab964e2d721d1c44928ed06fe0df83a308e33a244b643a38c9e019c18081bf03be0e8c754811f03be2d844fb81bb16b6043c7bf43a3837e0e8c327830103be277c5588cf08747077c327830113ee2d840dd905b099e285c5ae41bf80fe06fc238893d074625fa238c471037e01fc0338cbb0f560e8c03386350ca21ee43c88b8f178628e61708da316f91eae6ec83a30f5511c60df80670c6a19443e0877308e1214e31a86510f721e446d18a6288e34df453041bf92da019c23880670c6a19443dc8779036e1e444298b631b4606fa429cc2b16c511c632783012206133c801812916b9076e18a89dc80ff10fc0ed806700fe5a2c327830103be417c4299103117a28e44ef847094735cf477484e088e3193c180959908e1076e03f85c70c5226740ed44998c5255aa0edc1db197511c6a4b8b64803313dc3e488a70712584c107801883b75dac03386350ca21ee43a2807f0c9e0c0474c8a39021613e424c813189f25dac0ed8131021a061423891a71e9a0f7c5b94a398c9e019c180807f117b440c1de97c489332e145b783cb03b504c6107820d114e00cc0ac82d1026220c418794d3088620420edd6c721fd042e10688a702b20b4408580d12b2d01fe0ed95db03b601fcb51897900ce18d432887b70e9e12645cc8e91117a2eca24cc979174e16ec5e341db80fe019c327830103b6126451c864f0c6a3ae418a95d705c227e42698e2d26113ae618081df1d53277c82f4a3980ce18d432887b90ef252c41b38b3703be277c5584499947201fc24c81db117a019c31a86510f721e446d18eb91d223aa275cc97105c225ba754cb8705c22dd2748c0670c6a19443e0877326f9362e52d82e114b112660ed80670c6a19443dc877929620d9cad141db80fe12647488635062a076c4fe81291251076e327830103b6019c18a95d71b160b8498489f883b7077c4ef81da9d2318ac67884ef2a725a2a678c64f0602077c6788e89862a24a2678c9df2982285e0948fce8933285c615825f0c9e287c24c4c2b8c6a019c32887b919e21e4432784e1185625c4170825f1b4625ba678ccf1170530ae3278301184d285e67a825e80ff019c327830100fe285c615811f13ee25b45ad8e33821e3eba615c0670c6a19443dc8779036e172c7ad81df13ee25b45b08a3583762ac250bc0670c6a19443dc807f16ba1d1450b846b93ee25b42358b5a942f019c31a86510f721de40db85cb1eb601fc5ae8a1716c228d45af407f80ce18d432887b90ef206dc03f8b630c6a19443dc8779036e1e442a2946b2962080c1b380cf037e22f626984999c5a55aa0dfd4b106ce18d4ad18b6116b20d645ad41b796c651ac093ca57040e2b9203fc635024e2d8c2e580670ca21ee43c887451b463d6c5ae8b5900fe2d6a093c96d0c9e0c040338e330ae6049c6158c290c6a19443db874f226a1ee43c8877926d652c46d18b5d16da2d6409485071c5648f41b58499053622f40df81b70b0d38ce5b280670c6a19443df87870a96295c9c6857e97db0c544fa4be997d22fb26fdc10d2c012a9e553965117b1376631a86510f721de427b975306ce52c44ed4da3ac3a1514b848cf984060d9c0674cf18f22019cb0e85452e125b84101836716e2033c12f4ce989b251dc22b83d921f625bc662c3cb12e930ce26c947708ae0f6487d8b7107962e524c5c0cf168524c64989671131630ca524c0d7149132ee04b968a93a700ac4e94381897a0e023bfc4f90efd32ae3198e328ec718dc3b147ef81ae1fba012c555004932560428ed898f3115c6ec4aa580d24ba238ac03f0e291ba606f86e8855b177c1564a9f8b52588a524c04726211d8e2d4876293a30104375413185a204c2358c1450d6126ae0708dfa826708e4099470581c21c12149c9ab13a107b614981ec90835db44204a3984be58da067c0cf19e24642498ca191262070451c4a1793be27dc4b681bb16c1277e18a95d31401276e5e38b4d1786290c5b14945a82e08924a1cb7d16b22d0c5218b808e971d2c50b48df8b9a15aa40cc5cb1eb50d5e1ab878f80ba0e523b5c1d503111c4692580cd0f7d19d609b901880cf019c7828067087a) (ReplayFast.packedGroup 6 0x25044a74953a02e04dc7dd494daf2239ca4a4c241045a430a4a3c5d9151921e643c90e8928325244a08951128e5d644a9492789c632ca48dd0b3027e3f9245ec8bd0aee15e487c48bda15e15d485c48afa0d23bbc09d9018912f0cec12c830891132224a888e9f047a421a444d0a3115e41d2411c889047a208a444cf9d026e3fa243ed15524f921e6a2a889690cf41c479f82652139217e01e803b0005216e20b853e8647448c86a85b922310c7e191831e90a72a2c1e58ab6907b29bc0948a8e863f330c685850d063d0c8e9b38323063d20e6a7496fc906b43e485c85792211204e28387628f5f08bc17847ab907a17ca3ccd3f31112218a3a5c6310c5e303a37cc4bd0a591b362f9852d0a4e17e4bed828f033247ca33fc4b305c106368d386f3021a06322bfc08f01160a122afc455134111c62a2941319f251aa229c54b0bbe15fa0e3c45326d621f49af82950df106de62284b71885059e4f18b83096e2e1a063c1672f6d030e2a2855f2e1619fa03fc30f122a1b8a00cc22500fe00644b5407f803201fc26080c701862f7c18a8a0e8187031c03f84c3097600640618471036e0b0c0e3447197c22f94161c4ef105d030e063807f098612ec00c8067018606dc0e38b3706ce2ab460994130f31071e18a8a12836f12ec18a8a1081872f845f28be7166e4bec556836717ba2fa40618be2818f01fc26080c700322d12063c07f003212ec27b80c7105e2d1a063c07f09ee019c00c84bb0986031c0db8b3706ce2d34bfb8b56836f12ec5a340c798122fe4556975310f2302a00cc0190586031c0db8470818f0b0c00c863500ce11c432987b7226a031c0e3831312d259442ea85df06d2258a0e3c019058611c431a80670ca61ee43bc81c70626019c4b085450b1a10a44ac40c7818e00644ae807e88e30b0c4b643a3854601d2161c07f0982071e06380192f55031e063801910a625b20dbc3150626249a063c01900fe12ec26181b7038e031c277882f00fe006425d81c706262baa063c0c70712568c18a831313dd071e0db807f098612ec00c82c3074613dc3a541b78c6a019c0e386530f6e44d43dc877908e206dc59b836729622f1c55696510bbe2efa0dbc07f08e212ec0e394c102be193c17e8433036d11c600c8cba838f01fc26184bb0032019c5b086350ca61ee43bc8b5d166e0d9ca589636837f0dbc0614019837e006423841bf803201fc26095d7038e01fc25d8019037e1b343a7c5cf10691b3631a80670ca61ee43bc94c1166e0d9ca5895da837f071c03f84bb037e0b0e277882f16b906fe0e3807f0976019c31a81be838f01fc26195e3003318d403f84af00ce193c17e81c70ca61edc89a82c300323a3c4c195b72ca213f42ea85df102625ea33dc971097a25da00cc63500ce194c3db913509ee19ec3f186cd12f200644bf8f5f13051b3603386530f721e443b084af0a8a504c8a3836704062cdc9e180cf12e6115c4ba83d912de5fc41e5848d1ff919ee31a86530f721de425795f708aa11f41c48367296225e2161c67b0c5201fc0e3863500ce194c3db82c3093213cc26091352a722e4c7af8b8e8cf7019c03f81c70586193c17e8499098218d432987b7226a1ee43c88b890a8a504c8a38b8517260d9c101831d2782033c5c78b6f2d8e55ac1e58df68933130c2608b86858701fc25d84af09ee0b0c16284f7105e21841c4882b28ee046430f8847041a079a162c82f2bed0b0e033807f09ee126425d86350ca61edc89a87b90f221de432782fd02be10cc0db8b371ab62ab41b3837d17a652c440f8bc7283e2efa0dbc63500ce194c3dc876117322dc442d885f0a8a06dca0991470c1a0b14161836700960daca3b867b08ae2e5436683d9079644fc9ff8ffc8933130c31a86530f721de425795f708aa11f41b394b11765071e0e3896c83b7130c5b041c780fe13045ad8a5700fe130c25d864f05fa18d4033862b09ee076c32987bf0f0e0e8cab5882f1f0e071c4ca8c2c874720bc61441db8c6a019c5b081bf96c62d745b39412836f194c3dc854528261ebc1b383a28217016cabc407f844a01fc4b5810b00fe04c6bc78b40821706dc085807f17d9042e0858067036e01fc0ed8a548217193c0df806706021264bb580190cae1ee43a2807f168a22f4098810a837f06dc03f81bf14aa019c0edcb53054a246c5ab41bf80fe019c0df8b4d0cae1ee43c887790a8a4d94a588b4504060d9cb70898a837f019c03f81b70b96195c3e087731eb62d2c5ab81c127522d220dbcb4100ff06fcb4587ab00fe06fc0db80670b9e18d432887bf0d0e1e1c327830103b60a944ca83150bea175450294a52a5e440c1d98f74892f153441c41c789de13644178aae80ff01fcaf981bf837e071c3a7849690a70c4c4aa474f9486260a24bc1bf12d9071e0df807f12fd06fe03f864f06021eac42981bf0572219cb3281bf8f56214c52181bf036e019c31a86510f7e1a1c3c38a6d054a26542fa85d500ce18d432887b70e9e44d44a68ee917262e8c0948497072e33240e3485380fe214cbbc4943853e2c92429c7ab036e01fc03386350ca21edc3a79135154e2f644298ee9173d214e2dd8bac8f57019c3d586350ca21efc343965316d91eae03f8b6888d70a8458141bf80fe193c18081bf08d61eac42982a512860ae426c90d89287019c31a8651036e)) (q (ReplayFast.packedGroup 6 0x1efc12883910e8a1a1c39a945f17ba28c2057c2ad10fe0ab4193843f00ce047c05797cb0162438484b8fbd1eae09a456340af855a0b4c0338343068e195c16493df164606d405787c104a21b1408f8f4b2d1e2f841c8873500063e9c7c98f9d0296036c0994597ad22165c1a381d102b9250627783272d220d1c0e891312afe3b4cb30487f8b9e0a1c193834317ce0d1a43ec32727be556417543f1859621fa1e6cf951f52090c72b42c5864e5a441a381a710f90ab615680670c9e0fc44a080190f921d545a88b53058a0f324a0c3f1181e2a1c2e7894100ce2a2454d8bf52a5e492c5f887bf0bb65cca54dc3f11282303c54480670cae1efc34382252ca62d5a544cbf3182a2fbc6068c192ed23012543c2ad012e250661482ad0032075c1f8806716a608948b28b5690630e341bf883087e30ab462185cf263e2a241568bf9187e310c00c85ef00ce18d432987b7226a173c4a081e72f9618842a8854f2ac60fc414e82870502028c128883106362a1c55c839115a92a1e55f8adb235e2aca4a3c6870bf1250603386530f7e1a1c3dc873d06ce250404985f307ce251c543494186ce17bc03385cf050a0a1c0478257053a139c40a838d06fe54bc0ac88310cee250419f84c11bf6061a544cbf9187e310c00c8c4915362b5c56f8a89156a5da45604c49af8e30d2621cc3f012e0ab261fcc2917f2019c00c822514da30cc5344c2991060ab25fcc0670c6a303c61f8c430ca61efc343822517f22abc7c38c2897f3019c31a86530f7e1e1c7c38bf8858b13dc1624c4587125f2a621c2ad187e025c15680190c9e1d5261fc635181e30fc03386530f7e1e1c34385cf044a019ca978bf9155e30a2620c45f175a585c5ec4c3f855a025c60782ad00ce353c00c81d7044a18d432987b90ec230fc6218441294e5e6c6204c43971e45945c94531af6e14c48d34c41975a45945d84c3f95ce2df4ba28b80981f5f1c00c8c0f186b48e4bb34c0f855a2fb62e386292db9220e2e38d4e879b57245ab8651281a594a156c2ad11060f34afd801914b62fb4b604c0988864024be243cd879a0ab452a95fb003230245f6cd6513da0ac4be382310c9e2fb21e6c22500ce18d400c82ad2f8e57ec11883cd181e19443db91350f7e1e1c3dc954b08865f1431090091aca30d450289dd08a6283261ac2250f220c5c46e941f15f5303ebe38067097a28045ba8a61176a110cbe2821f201235947a0809915dd1e264f68bec879b10fc156c3cd16a60f3453482250c6a019c3c485cf2a5e117c5e5821f055a2f623c4cf4b079b0f344fa8a55168608946078b49079630b43c48b4e9867193c615c5d905fe5d7a614d653179d0f3661482250c6a0f346158aaf18665f2c5024c33844a019c32987b90f221d8418b97cb16f22bcc0f385410c422ea4bdb8acd879605345664c2b80ce30aa616c5cf2a5d0f36614822500ce18d46158aaf079a2814a9785cf13d25d1450643cd86ce089403386530f721e441e68317071a30b4a9785cf148e2baa616cb7915e6173c4f78bcf04a217648a48ba8985718d432987bf0d0e594c5364c299106089452d96c1155e173ca978b8a981f0c5c5714c0b95da0c5c4ff4883871253c44414bf99796114c5ec488391060e243e48c09157a5f2c5fc4c09ad762b8a5fcc2251e962abc46e4bed85fe4292441c38909b2220a5f4ca0501322de25f3c5cf0c5219ac5db81d103b20cf40f393392b7d2f965ef8a0097c72f8426096c097c3255418b892897bf0c5c5774bdd862e0894c068af296cf0c5c5734b3f835e034a59ac64910a92c965578b0093af13044eb4b23a88658f2385c70b0982180c1704b218a02098a58dc4b92e452c2e7cd8e4d04723e3a53fc36f1645289e5138a7e92bf257c59a49bba3de45e4141499393760f2c4c94a5384de48fa4f2c9e5151602645294a43a1423ab411b8ec28dc71b8c36080c51485289e59f8c41167e289a582cc6519d60f2c68b4b0383ea4c9a561d4df1fd12ac654585a918dd2a9e56c85a91a4929ee54e8c9d0b5232ba528d763285d293602b8a7a949729445258a4d0cfe293a513c2a1161528965538a2508a2289a3edd49f0fb62652557cac92d622652540ca8118bd2aae6668c9c954f11342258a2a92bf4e544af84bb16412a3e8218fe102763a8a520ccff148206f461f4a8d9cee2b0c55584b115392a062588c5694df0a842734a4385760d1a51dc3cb189101b6036852c8ac70dbc2b146e58dca129a1d3c3a7088d28762a0937a931f18d417041b98372263c0e08a3a931f263c0dc8a1c84b3096448a4a3986de59242c64a17a14e2c14acb49c586122454197496180ea2c6a49bc9c5126d25364b0894d1cad284e8858d0a9423534ca1846778cee328c6504677996257f46564321864219da507d0931a0d27bec178280874720fc1d18986837306ec0dc8c3493b3166c4ec49c5938a06f44c749e3a4ae33b24c5c98b063d277e30e8623036212b2237c44d08dd276e28b86752201262e4c583210b3632d47b44321864233bc27f8cd2931719dc2cd8cbe8cef0c84682467598e619dc67b84ff19b9145630e8623249d0eb61d68cc88a273ef433a8eee856b145428982b492c7542c11c911492c339640a0813b1ed5126e24d859488b7569422d803692bb08f47b049599c8a08dc723494fa0c63b7409d900c9283) (q (ReplayFast.packedGroup 6 0x3594a6f878880eb01d457d80af062e025c50640af80ea02bc57d8a6d03ce10f415687790f4610fcbde8bd8855b29b474e843d052751ac1124075852602bc0f38073055a01d421e924b0f821dcc1708a6114be140449e84c30a4d0d660cf8bac80eb079c03980af052601d421e835909b210fc5fe8a6886b30ab4170c43d24961ee43bc82e080eb01cc05781e700ea0a4a156c43d055a2bbc1ac84f712aa130c112924b0f721de431794b106ce5d4c57585072f7d0d6621e8482855b10f403a84d9087e2ff457b4075887a492c3dc84e92d220c9c21e807506ce3adc21f86e28527079c0578073055a10f492587b90ef20a4c170d46d04490ab621e862f15ce2ba417084c112a9079e0398bc7015e01cc21e8af11dee0d6453181e705590d6621e924b0f721d84b488b77171205345d397b704490ab692587bf0d0e0d620f3c4d917fa10fc5e140af80ce0ab40f380af074629845568a5d0ffa297a1d1c07303ce0ab41d184e715f6572422c44e780e6079c15684e70c5e11641d144e7815e079c156924b15de1f043b9864f155a257c786448395de2f844f48b2115d90e8e5318bc724961efc3438af11dee0d66bde8ad317850ab60f38073055a298c52c8a610702296a156c1e700e60ab45e3834397262e041c08bbc855b01cc0f3862f055a1164039924b0f721de43178ae715d20d641b78ca50ac90ab604b83a315e1079e0f38073055a29b4149d24b0f721de45318a5b14b260ac11241e78686079c327848305fe1d5474e8afb2b120a4c79c448383ce01cc5e3434380e6079c5e3848306862e4ca46836f1701120e4b48b0116222c74260898e86871df43df95c90ca5079e05783430c9e1d540f3862f00e6116477b41e78c9e1d5426c8be10c9e0bfc0398aad03ce423c25d8aea83cf079c36e434380e60d0c0eb864f05fe0d2421f89ae8687492c3dc87790c5e0e8c578834316ce5b045f182e08747492c3dc87791dee523418b96c106de27e21a1d57113d61592057c067015e0d0c1c8c09715790d0e03983431826492c3df878700e60e8c1c884598d6a08921c8caf307222b8a1d1d24b0f7e1e1c5df8b4d0723114c1124343978e3a7491d8bce815f02bc5368073015e193c17f8bc71d3a4242149ca0d01322e02057c0af05260ab6327875515790a4e92587b9015e01cc32782ff0eaa562477b82930ef2081cace8be91e710a4e32782ff087e2bdcbaf85db15e5079e6138aea81630bfc1a140af816201cc04b8cdf1296304c32887b90ef202bc77b96c106de2d9cab893d1144102c632782ff03ce4864a33843f0161079e0398cdf0c9e01cc17f811f18262f8c0f384d3052608cc8488faf216e1b7410f873483cf01cc08f864f05fe423c0f38faa85273c7452541e7958e0c5cab84133803e08c2057ccdf0ca21ee477b80758ef2547c2b29571062e2bca039c075185a01d462280752a5e1624be580730c9e5f1c156806705720c0c86d80af148e0e8a057c64f060619a4325854d22060eccb17822b05265a2a03ac45900ea01cc65d407580e60ab43278075071251dc181861b0c3e188c17881e72ab22f4c48a87ec80eb01cc156864f02660e440578073055a019c3278bd300ea19341818fdf065a1fb203ac96700ea261c41f88591d2d1166039864f055a04cea9b86190c5204ca057c0af09e601cc15680670c52546416496d30cae1edc89a87b90f225204a0f96ec8723220c05742c5989a460462c414ba4961ee43db95d52f065902057c0af00e657b2057c2ad00e6019c0574133860604ca057d24b0f721edc3c891352baa57b44cf964080e70ab403980af0a9a54dc0a58096852751fc1bf8629104a30e440a414b8c965f1c0eb8816815f01cc0578e99072102be156832700e60e442e78d4f05260ac414e8067015e0a4c1c885cf00ce01cc6a782b10cae1efc343829d0bf2195c3df86870f721d840a58c4117710a4e03983910b9e0a04143864f247e3124a21825123de0ab4033829317a21384173865111120b121c8c2ad064e0e421d0d4670fd90e461c88073055a0e8404b8f252ec6193c9c4844110910e86aa595fb045e188430c82f4815f1d2c1d08833015e139a1c8c073247e025a162c7b914ce1e44532978b14d1052e33b85f5171d01ce156832700e504ce30f8e4a80e701cc1c482ad026653c443e413380e60e24a7880730f9204cc1568f2505925a4444b803102b904ce03983892f960ab419583892f960b24b488b2305ea186c30c856f0cd20d1c3608482815f19dc2ed85d713ad01ce03980af058a2f8a039c2ad029601cc099432ba7be510c175413380ce02bc1568133058b173c3148f0685271934bb095368267195c3dc879127be3d2cb4782512f162372039c2ad0c52171caa58c092bf601cc3108d65112e0b12039d54b2bf601ca057c2ad064e02bc1c487c928ee187c0f38597026602be15680af02971534a9b84e8815f0ab4057843f0c9e0b249ef825128860bd4326896700ea0e4414940af855a02bc1c4882b28ee11640a5832b0236006c3f6414b815e0e24a3b861f03ce1f240a585979e4a51143f6414b815e04ce1c494770c365f2c2cb82ac815f0ab405781330b9e54bca9b86210c321544117920705e904ce05782ad087e1bf4058cf250fd902be156887f087e02bc26982ad00ce13a47a596c12d1e2f8432b93df0f72) (ReplayFast.packedGroup 6 0x4fc7b04143a95a33cc4b28bd50286396a4b2ccf31cf6390a14fc2a5053e2592518d09521be08dc861498d85420a7c4c649f7896a12e454944db93ee123c7ed84db1cc528ae2488eec9443031415f494384f20ae2235cfa31d7a04dc7f842a388d6293c53b82a3155111ae4a1846b185d144e39c8513144204e40a28e63047e397a510c8231d6208fc76245138a2604e40a28e72943b29c40948aa281e303c415f4481ab3e120212cc25902ba5c4a503c5cd228527de521908292870a944a147b18f620d224f7d0af081a42d24a8c3db11f6176c39a493f960a346a49dc95112760a8c49f456f8ade1faca3b43f184ae0fc24f4c9e9102927ae26e91b68e9714043a549e9845e263a2b7c5cf0aa208342b747eb8c3e360c3f548b78802535a072c0e5116d26464c893a893af13f48c64991a356469a4c7c64d1a95261e1c4947692cf17541b4495f812e5c5a4a5c6510f7e1a1cc06494596c607044bc49418ad215ac02f832492672b842cf8d22913350e492c432b864e0cac3258e788cfb113433e40bf8e8602fc9c74883a79e46ac58d488194be081c576487faee6255243ec40118f12166a6383d8902f133c40b884d82320e2cbf641fd83fa27ba424d4b1044906de62781b6886303d4069843105751e661648798908f5864112483b811e022c141478384ae57c2369c7830f9a1b4a40bc83b108d1dae8e18e8304151c2e2cc80188dc70ef4881467ba4ba36ca2ccc067019a1c2c37185990cf51c2e06686e309f21c2ca3f81cd10411c2e06686e30cf64f6c05384f9031604042e8964f239e100a33dc70b012e033224cc4990cf51c2e21986e38dc601d237cc0352c0919fe101867e8d9b1f043b987bf0d0e1ee439e936f0d9905ae1098074819b019c385816b09ea18ac69580cd2e2d05ae066876b177a2e4c50695c90ca61ee43e087450ee62ec473f816b0df11dae38580cd09e2193cb8b85d10cd6047c47d8848819b205c38584cd0e16492c3df8817044a1ee421a85d1019a1f043b987610e8a1e249258225102e1c2c27885d10cd61efc06684350c9e1daa424c2ff1ae9205e40b924b0f7e1a1c41fd68f2ca63d2a40bd24b0f821dcc3dc87450e16212441f971118162f7cb60894b102e39fa41fd24b0f721de441f484988721c2a41fc5592ae251ac503481797be05ac9d4478994122eb45c78bb9097a1df673f944d02c24ea23b5c2ff023e0f6c6ba474b8a0e28aa385c06702961b8e10195c9128919fe8a28224896f188ca3b41db840625120a5c14b00e6576403a807316c6052e03a96830e1610f403a81db062a052c4fe867f096e581a33fc43d0cfe575c315968b09de54e4af995d50a8a57b42ec875513fd052e03a81db062a1c2c21e874b2c0e1b8caf684cf08aa0b2421e94730295076e3858075087a076c5ae876b16c212deaf684b70a0e5bda3b5d5ed087a19fcaeb862b2d1613bca9c95f32baa15142ec8b5f0eab143453c467f8c6619fa0edc0750e161d2c21e8b610702575c327896d13ee076c0ef830314691d2e03a870b087a5754af6862f28260d9c1b78b372bad076e0ed896c8d332cdc50e94b4813f027c34c94c88e1701d400c46e393f60e044fc46d3ac4e122ca6a46c595d60c5c4fe45f98b3e343a1f8c55507e117762438caa80d7115c0354597947a196a2b2c38f1321158625c8e3a8a17115464741fb811a07ea273c4f30ed5120e04b8f4a8053015401444598c7234321ddc15f07750e8e1658898801f325c00742a79dca0bd2057cccb096e149a03ac0af00e62f1c5368b810b5601d41538bbd07022e4c4c184c30cae1ee43e087790ee6149c11294b106ce568c68042a780ea02bc0398bc714da16ac5c084f303ae08944c1843f17b201dc5c982a70c662e8c1b5cb0907410a9e2d5941328d20d9c3dc8b370ec22e8cb6b84fd1265081698f832714a64f7a03ac0af00e62f1c53685ab141a01d45de8983098606ecaff4075815e2e040398075044a2f1c53685ab141a260c3858b9309de18ac335820527be09bc26c8940840b260c53685ab0c9e57245ab82ff28260d9c59b8b27174505c6853851e815f019c03a8171015d071e17f834882e3492c3db91350f7e1a1c3dc87910ef218bc12d8171044a51ac1d181c714b221345ba8b7d040a505439697af0bba0a9a0e3c779044a52c4a35804b06d6594c5dc8881044a1e443b0845f175a071ca5043a3a4960e8c3df42a78a160a9ca1a43a38b960d66158967f0ac105c692587b90f2210fc0b8822506b208949ef82510e5a117c9af4359a4961ee43bc94b106ce2cdc6198b9f28ee188c1ac4171887e492c3dc87910ef20e8c9ef8251044a1cb40b843a3887e492c3dc8779044a30cc0b8cb7d30562e3a057c06700ea02bc0b8807316ee492c3dc876107462ecc1129691174e0534a5b43a38c56492c3dc879109de08949ef953904a22f0c689938a82e301cc0b88bb3093a598c5d3417182e201cc0eb843f05c32f0c156d165044905c6039924b0f721e443698a03171218bc9ef8251044a05c45e197190c122dec4bc4171ad2205341938d6526e6024c0da94bd02e102be057924b0f7e1a1c03a807317660ab45a6924b0f6e44d432782b101620c6c8d78ba6855b2f0c0f3d653044902be03a8073015e079c0eb864f276902be039864f015e079e5e18c33044902be53182b11b6a)))) (q (q (ReplayFast.packedGroup 6 0x3aaa0eec0270a2e26f485a406b80d65b12078c51b00d603541d890af21620d4485b8479216611ec230802700ce03c42238417083242d485c848b27da1aa426340f19b9a03c42fd866a81e342dc8ab8593117a019c5e6406b81e20dd485783f9082a01ac85689a108aa0ee41d78eab2c76186c32f8455111e0e140ee9046870b4b2485a86750e1607e21bac0f121660f74230802707de411c1c290ad13420d3422a8717216a109c28c8191036206bc175902f1fca03f4247812d0d761b0c384875d06ea1c2c26346a58eb240ba1f7c0f107de0fe61fc93248b0f123c250d2b11b950fbe8598027215a268422a92c90d8242d48178fe5091a2b446bb40f187ba118401383c308f23aac856804101e20edc85787e10e461a5c6e5927b1e7e037c8e9909e81e342b41e18eab01e2411a0eed0b307ba118402084ab0d1e1c241bb834f2ce642c2078c0dd0082009c1db927b215e1a3c38487e0804f1a94755891b07de3cfc3528eab01ae018c04188fd208e035429e802703ba4b140c881a9216a42ac7f283b7077a42dc85789ef215a12441a68399243a1cbc910869705360a3414b8db32172427c2508916804f0fbc79f86a51d5600ec47e904701aa0edc1de90b70046009c2f7842f01e217f4434909f121e42ac14697d504b60c461348a3520e103c621a90ad215e42dc0af83ef1e7e1a94755803b01ae42e403087270e5e1a6c34b809d013636cc1ef825b122e42c4521821507b1009e1de90ad076e42bc1a690b702be23f4823853d07de3cfc3528eab01e20c4484f8027205e05cc5a88f9881e30fbc79f86a51d5600ec06b80d50d1a1a3c392869b27da027485c83dd0832111a013c023215e0fbc79f86a51d56035c04188fd208e37340788027039a42ac05b819d217222f414d85868d4b0f0c3524b67a392411a352c8fd208e1a948e48f988e27047c08d810508f90fbe47e904707de05fc7cc87131d562d4609b8fe48e2723f482383ef02fe3e641e186a5a16604e47f243ef91fa411c06a91ef1d560fbc0ee853d12350fbe8f78eab00c6606c85688fd208e06440d381ab035240bc85a90ab1fca021409b8f9923a61ab484f83dd07de037c14690b1069e10243528712964f136408f48fd81aa23f47558fe5026a485c7cc4939878642ca47ec07111f916d607e8fe4883f3734335440b8ae6019c2da43119c4e36ca085c3d32161035606a80e901de3cfc755803b127249ec20590b901e6411c0858199032e42d43e390aa82171a4c36d868f0d361a34364893901de3aac079904701d23cfc07a909f01aa042c7cc816903861fbc19b909d21560c1c966902e82170c44347869b127203bc75580e91e7e03d484f810b083e0f7453e4b23ab7640ba20fc1512a9a096c130907122f64272085c68f0d3603bc75580e91e7e03d484f90b1083e42bc1d8890f215a0f7c9a0916d2a9a096c130855920e2042c84e441f8d1a1c9420590b92fce15cca68431181e6411c0ca83b7215e1a4c36d868d0d7224e420590b901de3aac03180f3208e03a479f80f5213e035420f840713de42c42998311090e3f943ac9573205d0c462998ddd062242ac81783372629107e3468725010626ac855841f090e377485a8b21924a3f9220fc39925f254ac1a590ad21620fa420f493981de03cc49c440b81de3aac0748f3f007603cc06a840b127249ea205c68d01ea427c14780ef1d56018c0748f3f010603cc82380d51642103c20590af216210dc1e94b218e6206560ca8fe49637360433540bf8a8a02fa588c62717392c1621e953a96033e5472b82391f412bde27c982c95df06ec4c84aed8396442244cc4b911312b9e31c85d92e612b8ea5e870b1cd12b8631f86371835136e26d888895bf141c9098e2a95b7013494b915295af105c7424ad5896a12c44bb493596ca25ec0e08bb4909f18c4427967c8af7007c49a42fd8c9e10f42cc82fc8013103c2bd800929ba0054003981f07352b06043930a957f500401a8e609573254473488fb07b610f4ba147f18fe229aa55acaa104211fc63f88af895675e942704aa980ce44ea1d6c02f075a116a4f3c62913cd182692587b90f221d8428083cb2a7652849c0831b0c120534809830c932312fc4c84aa3a94a2a6e1d98c749527080c03a4a8985922c8cba34a878b5a29ba46fc8df00e52a0603395de94f3019cbd74a778916124480c4a71af4a0b9a533c20f041a00da529c2f90c8e0c0a42fc85f24f50a9e30c8621054e5a12527ca811895292e85e848d1fcd290ea92854f07b11f5e0348089080e48823ccc28b046e551a23bc18f0316040461b4475994a0704093c12716c5115e03383ed99ea0fb421a862b0ab2084c03a8cbb29021f5c25796d31dbe18bcb8643ed822e0464385862b08ae11dc1f64457886a1c2c2ac864f08ea115c03a8cf50425115e27b847d08ae188c08c8303111e08acab1882888eb18ac3858119022e11d41f6c6fd0f3107e61f681f9199d28d65f6821293c704f409f8e9287cf0dbc81582032ece36d46b285d504a2024cbc9938507cd1d0e1b785a90e85134e2698d968b6f12c4283844b0b6d26363148a0692af5fe413e9152924b1ae43928491081a2494aae43ed83f2278a1f5c3eb07d90a7e4c6829f12ad136e26d8a35147a08dc521848f1cbd28f674d848f1cb928d68508243047a54524b2c14529f2) (q (ReplayFast.packedGroup 6 0xd3497c839d098e0dec207859d109d02ee8b890b3077e42b485b8fe5215e0d340228f9908ce01a40218083004e035407c848f057a42d40d5816f25f20e7405d88bd289e4bbc46986bb0d864274384875d03d20dec91d84c682df1c9c8f2816f25c10af66d091691aed07161e38179008a3e64859802701b206640b48525038a0efc36c90ad243a35dc03541799d56035c85880451f323aac01e8027057a49ec34687250a3642cc0bc90ac857b37341f541799aee0f4c85741538216008c0228f990086009c06a80d7025a372c3da83dd0d1a1a4c12d87250db6054c84f8179083202dc2fe82bd285e064419881d10386411a0bcd0b90a3642c40bc8193876242ba0bcc35127d9054e12d805f04c249b484e4105820a0f0c7554105820a42bc20980451f32035406e81530d1a1a4c39286db02f2057c0b492e51e7d05e6209802701aa0ef48568193088e42dc03090b90bfa065484f886f00ca05e20c9c0270a4614cc0e281992169054e06e80451f3200f4091c02724f504160228f99004e0f0c755803d01ba48b41e18eab01ba01147cc803d205e064c0b084af078e009c0e2927b0f861a34bab86b90eb23f92078c0451f3203c475580dd0d62146c85640f1808a3f947cc80fb004e0efc85692e10d5e1ae4b6f806b877242ba032c0e1256501167f283f9215a01ac859804500ca148c01380d5020a040481780f11d5601042c9868d0d261ae436d8ea7216a10cc29b86ab208e054c79f4105808a0414817812306ea3aac027811a86eb411c1fc90ad00d642cc02280650a46009c18886930db6054c9638f3e8247019409185372169048e082902f00d642cc0328523004e03542468ea70d86459c3ae8693098a11841ba8045004e372c0918f3e820b1b041c290b500d642cc2468105215e0fe4856804500ca148c013904707723aac18886930e1e1314230811e870b0fe4035804500ca56cc9e1811e86230104255410587f201ac859804500ca148c013831108c213bc23e81051fca123cbf487570d7224943ac8b2321690c46188843300c90c4606a80450d563cfc1cb806b2166019429180271fca123c18889ef0a6e411c1c2980b205d0e1650d81528623011403590b307f242b40328523004e123c97c872b22ce1c3c3ac84c9205e052c080958282f306b4855406b80ca2c9c022c045215a01ac79f817f208e05e4817819300ca057c291802706223aac02080dd245a0712188c3b900ca42bc2198045215a0d341e190b300d201ac79f817f208e05e48178193010a01540af806501aa37340568311252e09dca10915320e2427485a804b03d235dc39385b50cf10c4612d8523004e373484f80e1038a1b6490e86e11aee42d44ab915320e209d4025909d216e3e040f492e2808b01ac79f817f208e05e4817819302be01941d8804502170efc75540458a46009c06e81c50db21b6c348810b008a41c2085cb3307f637346a6827112ae427c84e89ef1c5101ae1c2902f0622411c0858eab00d642b403283ef08f30ef485943ef811a035c0af8523004e03546e5868f0d261a6c36d81c52a12065c85a90ab082e22443f9909d0fde427a1c2c31101260194279965e862301ac856815f00ca05cc8178fe5004e066c29b853d216a42cc75386bb0d9624b4271851b2161042e035809d877e42b2035c06b01ae03645b38eaa80d7019403590b31fca0f0c0af8523004e3aac29e90470f961b643488dca80d73f94035848f091a42bc85a8065008e057c01383b90a6e3aac82387b50626393a035c065008e057c188872b0d3e01ac04e90af07ba0f7c085431182be0194291802722ce1b6c3ac87cb205e05cc823406b869a011c29180271aee0e64a9590b5081e42c429b90b9208e1f2c36b869b013a0f7428740659b9a01941f5806a825b372c06b930e80d742dc032841301aa111c0968f3f07de057c1fc90ad004e0f4c857834d00d642cc1e18eab1b961ed4346825b0e4a4fb485c85fd0622427a035c06507a612bc8ab806b2f921292035c06b05cd04b6032841300aa0ffc976841e80cb3f9485883f9215a42dc03290b3070a0154027805b1e7e3aac838891d0aba45b2032c3f9215a009c1e183b71d5642bc2038065094254ac7468f3f0e56243c48e9167025a02a2032c3b7215e0f0c75590b700ca0fe48568487092242d420b847902be17ec8ad90468bf7105c011802701aa037493c868d0d92034c0d793ff205d11e61db90af080e0fe485683c31d56010485b808901aa164c34687252fce15cc45e8ddd21564b1482389ab266a427a1c2c385090e12bc035915705cd0e167f290b107f242b40138385077242bca9587270e561a6c8b38759205e11e40af817302f2411c79f804701b2555223cc027077242bca95872b22ce1d64817806b2b9d0e167f290b107f242b403580271d56010423c85930d1a1ae43ac83848b273aac013807b1b96243c48e80a91e7d11e61fc90ad0082009c0af8a491e7e05fc0bc9047205e1a2425543f9804e0ef41df83b121663aac8578fe5091e146c85884a12a563cfc395981b22ce04b60bc86a480271c9435c8399002604b21f7c06b023d0e16ae7902e86eb485c75541dd83ba272c4e641dd8b3a2762078c0d5242d01ae078806b21620774856834f08c2009c243975325da3cfc02383df06ee1c7439187250d2e54ac6e590af0772) (ReplayFast.packedGroup 6 0x552c1da83c12a01012622181e2808b18c45704027af8220d2009c5db0bb22b3a008cfc32236407c886912320da3d6489081390346149403540058022018402490b3008a3e640098eab007a00440029047017642c40138dcd069e119c20a90b70e2a41c4026868f1b9601ec2c98f3f121e015c0c18a4d25960ffa026c0451f3201248598467004e004c75580bb21620d3c01e90b70e2a41c4002904701aa1c248f2837707ba0f7c79f968902be05d408992e080930edc0084013877200468578fe5002600442478938802300447f280bb216242bca9580451f3203e405d90b106a2101c01380d50e4e1cac3999167079e55743ac9817216a40bc855808d0ffe0c1ca4d40139fca42bc05d90b1008a3e640138eab007a004c026952a80273f9485784870922123c85a90b3000a411c29a915c802301147cc8fe501f202ec85890af080e0014823802707ba004485683df1e7e004c7558179216a06ac29b8049090e54d2032c0671595012602492f9009b1cac39791670d2e02cca274013808a3e6407c80bb2162101c0029047004e01344f68bab0786057c81790b30336123c97080130d5d00467f290af00223cfc08580bb2162009c1de8587216500467f280bb216242bc2038005208e01147cc80271b9a606c0ba902f0336004484f83bf1d5600f406f8479091e49ec009868c8023606c02c9297030500160028199017642c40228f99004e0044856804900ca01a41e183b71d5642bc06e927b0d221f5a035c3df25ed01a685980bb2162022400890ad000a10240cc806502223aac0228f9908ce0d3c01383b90e2e42ba032c00500d2019475583b9078642bc24590b280cb02d40228f99002242b40248005004e019493d868d00d62c84857406b808a3e641db90b31b423f92034c0b500d23aac0228f99002242b402480bb21620014204802724f61a3434987250e1e4be485783b7216614949fd4069817642c400890ad069e00140228f99004e0ee41e190af074a42ca032d1670d2602d40228f99002242b40248122802300140228f99004e3f941df8eab007a037493d868d124a064a002c0bb2162001420390af002201861d890ac802342d407880bb2162001485980451f320044755803d09561a3c384840501aa119c1a7837707be0f2479f87c301162cfc8174011817642c4002840700d5001600890b9020a42ac0cb80f1216642d405d90b1011201147cc80d500c23aac01e80dd095601a43478693051a0a5c34d86db213e234c00281af1e7e40bc13681610d622ccc8564061802242e408290ab01e242cc85a80bb216201147cc80d5013a0184032828d052e427c4698107035e41c481780fb02c20efc85b90ad0aba0d3c3e2837b0e461ada04ed0b5084a03c485981b5008a3e640138dcd01b2038479f909f0116013405b85fd252e06bc85b9293077e2b6c8388571215a50bc2ae820b08ce2662032c01121720414855819701e242cc05d90b1011201147cc80d5244249ac39887210d361b540028f3f009a01940af80ab07ba0ee41df90af1e3642b2032c197017642c4044926b0d361cc436a80051e7e4884390802700ca427c1df90b7025a42b2002c197008a3e640138169269201940e1825b213e0cc4002406980c601a2008c10521560a6c0cb80f1216602ec8588089008a3e640088eab00c600f406e8069a3aa12aa008c09d020a42ac14d819701e242cc05d90b101120444755801100c301a40354011817642c404480f121660414855819705360444755801101b2038479f909f216e04b438e872500c201aa096c0bb21620d3c0228f9908ce01241bd83770aba0f745269070802302ec8588089032e0a6c0888eab069e01147cc84670092009c910926b26b21acc39092230daa0ddc1ee83df1e7e01344f680e302be096c03292e1213e0044a1082552139044603180dd23aa0c42082c0f1216642d405d90b1008a3e6406a81b1082e203c84e8105215a0124233834f02223aac03180dd06221a3c348870906ee0f7c79f808b0ffe42e40ca8ac0822301147cc80f1216604148568467216a02ec858802701aa044485c93370ffe3cfc04683df1e5e044e07d902e822301147cc8105215a012485a81b101aa105c407909d036a02ec858829502221fcc046808b205e061c1398f3f0faa0f7c4f94111a13e427414a80bb216216e485690b70be201ac03085750bc1041608580dd008a3e6401e90b50362035420b880f01e242cc255868f0d36041479f81690136219c0a990b6820b1a3c8f2868d0dea01147cc803d0362035420b880f213a02ec858802701162cccc0d87ff04b6057c85c825500220442078d0b5077a01147cc80d5215a105c1e18eab216e008c06981af205e3f940b085fa817702ec1db80f11e7e05bc82380451f3205a408990ad009202ec013810507ba0f0c0968eaa81e303c40b7904701760edc082416f81760edc8578113215a01147cc802701aa0e7c41b90b513de40bc7f2849101f605bcaae4179aaba12440b7c6c30e5e4be2089c3bd017503c61fb83f5083d02ee05d86831e7d02ee85980451f32010c05d904701b205a40e290b501e240bc28d90ad08ce3f9408985232ae503c605d9047008a3e640b480f1216502ee05d8eab004e42cc8b890af1b961a4c387868f0e121a3439283c702f242d40228f990a364b24856848708ce))) (q (ReplayFast.packedGroup 6 0x492c38587b90f6e1e4489a80f8855b076c4bd82250bbe25e42a191a312e61d544ba41db927a25e4156897f03b616ac4c0864325a2196c2a391a3095e25c44bb89732b8e502a156c93d12f216a4156896d054a08942ec97af0bea26043d187a10a8e1de489a8977296260ac55d836712e225ccad18e8883b725e40ed80e31302190c968865b0a8e468c257897112ee25ccb7085ae83b70f740ed42ad87ba25e44c181db83b64b4c2a391a312e225dc4b989bd15aa46b4a0541db930201d431781da853717e49e5951e82db0c74112899f12d501b64b7806717c224f42e789771252089414d82ad0be605b43d2806d0f76126473e972512f50ab614d85f30f461cf466283e2853717644c14295817601cc31484ef25d62cda05dc7e312e618cc14d815f0712019c05d856f127a255414a8a6e817725cc319896f0fbe25dcafb86510d9a1efc05d8946853725cc0398067052e25dc3fe8974852f0e24277882b09b2016c389429584e6260a148d7f1044909ce2ec822484ab075c156422792de089cb1d897b0c6209544a5822484ab095421995f684ab4bec2198498844f16842d3897b2c7625e2110d4df23a20a020e2c82d1e0200620e1c5df08a65dbcb284199932627520cad03b0ad5064e11d8e30831b3cec7a082391c7905e61948346804f0bec013416f8c52265a0b0c6dd14a9054eadc8bc6825b21fc4bc4027804e001205fc5d9017d049e25c85072bdd048e27b882e8217043c5a24107844a04b409181071066019c32b87b90e8a1f043b987610216120c57b8126825b041c0918bb9171e2eb45be976917b1048e5d6812302165de45ec80190592019c925819f173e1edc89a87b90f2218a4443941f2be62f2c57b854d2b4a492453380728247048c2798a0917b218bc0838b8f175a46fc4bf412380ce042c3148a0708be2f643178b7d020e2e3c5d6844d0246075c32987b90e8a1d84272853109fa12bc6cb41238c5254647a5410b9a3a042c5dc8bc3020e2e3c4bf80771661042e0858067020e2e3c25e8bc30cae1ee43c8877907022df4112854528d652c410183672be6033cbbc410b820e2e3c25e85231786166421e83810cae2df43dc87c10e8a1d843c887730216048c1b382250a8a120c06781278f122f62091c107171e12f45e18599087a25f2085c107171e12f45e18599087a19fa083c1070216019c5dc8b7d044a2eb43048bd882230d9c424410b821624ac0888bc3166e0d9c5ec862f02270894033941282230b0c495810b975a2f640858bc3236a1c2c21e87b90ef20b2434c819f173d042e5ec91b50f721d843c8810716fa221c112845f2d2a2f2c1c193bb173d041e085810717b1042e27a862b1a563d2a083c06724961ee43c887790c5e08940838bc328d611c4b66410788662bdc24141058bb2554207fc2250d6a24f2071c019044a038cbe3897900ce193c18185451306492c3dc87910f6e44d407c85d501fe0c6ca9d96c721fe560418386ff207103fe1648f1481f33d942df80f1863609449ee40e3844a080c07189790a8a2a044c140e38c9e019c18180190c96260c92587b7226a03542ea8f6506363bea06ad7070a9a192c1d8858e81770a9449e40b5889a0632059c0df27de00fc93b401380264a9204ec0b1088610bc416408da7b20234109830321210236bbc8127011a0a94b32408dadb24f64bbc96372b7201eebd7822480d729741038aea804f009c5e6405789c201361738e1e802b468c00a843d14d6005403580052346154c21e8bcd0aee01344878241266a3b5a00ac05700d60014169804d1daa023400a8f4d013a434202bc06b00d201ec4c7864d00ae217479b91cb104a0bc200ac08d009a3b54035855300d201ec00282d30ab207c493789e91e9a43c401d8db302ca45b4346868f21b643fc8fb87090516089c110801506f20f7452183d326a2009a046c06b000a013476a823d121e154c034807b131e19348d1978105e20bac79b87a905960e8c1088eaf0cd2016c55a882f15723eba03dc06b000a0b4c0268487011a023c040808b0122008c7a68ed521a243fc81c80d7052201ec8019109033603f4738409da3b236ca03dc0cb00d6154c2f6406b80d2121c0f7806b0ae60eac73682d300f60234048802321fe43dc81c97e70e56459ca64900280f718a4035854d00d207bc7369363102a5c1c523406b8f4e01a6660875b00e6468c314806900d62b6456e8a8b148e2f342a585d700f615b42b8861f0c421864334882f153a2adc22680ff029a50ea03dd1a30eb601cc0358a47179a2a2c1b38ad915ba214ca4f87970e820f82035ca470eb601cc8d18ac5009a01ec2f2806a80f701a402682b92ec617ac2f1955927be08ca035c06b00f63bcc121909a80f709241228ea480d7438c7658247211901a68d1875b00e60134b0994f12a6e0d9c2a0854d179a08bc035809300d22b6456e8a8b10a6175c9d885bc80d7173cb0995370a9a08bc0398bcd30020a1414e825100d22b6456e978b0bae1e443d185f680d32b142f285e28017008c045808f288a002c422404d877e01348d18303245e15c4334875b29e2038c8d180730ada154431080ef03c6485c035801d00d101ae0c78f3280d335c412c406185760d22026d22f009a0efc2b697cb0aa208ba026c04d245e1d6c03991a301de014ca7882bb1f0229aa026d22f2f8a) (q (ReplayFast.packedGroup 6 0x3c416d8bb900de0e141c3c2ff10f10e1603782db177203c41c3806f177610f41e080f105b62ee44368443114e5d9c2ea842f070a274a1d2c54b28c90e1e5d9843507490e160378bbb063644ec5de4375867a08cc7438eb1027a397a037c3c101e20b6c5dc85cb2a3a10d48d18b4b00da2dd45cb812908860dd45da92d125a62a8c11284af170e2ecc03783e686eb2d2c53083c101e20b6c5dc82b10ae6087c1198fed1fc6167c122824917663f6472f820f03c502c618d80b085b7089416d80f12a3a2eec033973517790b6e5308b4b06ea2eec16d8bb3155e2ed41e085cf2e4a0b6c5d9837517762d2c5578bb50a9a0f042e7856906ce2b243dc87451dd22e1c5cb816723010dd61e082db1766173c53083750c86529454d868486eb2ed41ba8b75070a2d2a1bac3c105b62ecc53085cf169617bcb098375294a2ed411885d7043e168c2f290cc86eb0b6c1c38bb285b72d2c07885991776189c16d8375078e2dd49698bb514c20e161c287da878f0f042e8838389ea19aa1bac383172e0dd45ba8b97170e2e940368ad5078e1d442dd8bbc878f2e1c1e08745016a523c5004375970e151456a8c9285b703c42cc91a3177503c65b082db177208945de8a61054a29e45dd91a3044a03c45ba8ba507962ef416d8bb9172e34049f397f081e303c453040b58e8a1d8405a40f186ea0b6c5dc80f1176a16a4b1d8bb286eb2ef45b082db17720f04112960715ee02fc5d942db844a03c45da82db17660f1c5cb837525a24b4c2578b87086a2e946808b752fe2467cb3d4375878203c45da8bbd078e2e5c31c822505b62ecc2a28b6106ea2eea1e3c22505b62ecc2a283c101e22ed45de8b6123462eec317837580ce492c54081130f72080c1b387790f220dd45ba80cf2c0d0dd61ee858d0296115c5c342db81e22ed41e0961305b62e5c73691a306e90b6e0788bb50782172cb928b872e0e0d9c5de93a117760ef496840f181e20b6c21e8bbb14c2168c5dc91a3172e10d45de82250a96177c1128b750eaa2e9216dc2db01e20f1c5dd91a31a010b6e07883c717762d845a58bbd063a18fcadb87cd0f9e1d14386877b14c2168c2cf821f229a2ee45d982db0c16468c2cb87f7172e2e1c30c952506ce4604112848f0bbe160a1e3c5a514c103c61e38bbb003215cc1e38bbb1afe1ee43c88bbd044a152c2ef85bf01e244ea1e3cbbd0ae62d841e38bb907925504af48b4b05920894a0f87910f460ccc16543c98fa21a1c1e38bb90ae62d84112909905950f1e2b98b6107820f1c67a9606878f01b48d18b97177a2d845c3844b15aa145c6809107223a55dc32c8b4b220e21b471c8a888783025c5f243a5844a15145dd8bbd15262a021d1c455102d0e161e58ba4870716a4530437b9fee3b2409b8fa8853f0a7c49d4379a5a2171c54d97068623087c119800485bb176c2d0974285975e1c2fa4295933a4a5c91f429186061eba113c5d915bd05b65d7816d174107ae45f8bd683b720e4be9416d85222dfa091c2dd2df904169c8807281773b7c7ae809680db076c4bf810502462604071897902da0a5403680ba82db089c091c12309a20412091c1050246165c4bc4123927a076c4bf8983024625ec96e876282474b4c082406d81c625e408281db12fe048c0364105820a25e4071898112e20c444b7836f03b625fc4c1893d0b5207ac2a3897b0c6e176c45c829b153e1ddc4b586710f1622b40b6896c83d704144bc80e3130207ac4c14105927a076c4bf810512da0a944c182cb130209ccbd142cba3460af41654105930604140f58971020a25d422681db12fe0c444b789832346151c96e897b1a120892082c93d020a12bc314831103b625fc4c187e3130218bc0398e8f04e616b45378c2512aa5d7c27e820f041a0bfc61182c90c3e0c92156c9d71b2d04161568105130624f48d182cb0a8e137cb4c897b0c8e25ac10f823321890ab608281db12fe260c49e91a30b460ab4165410583b625fc4c081050b5a24f2082c9831302076c4bf810504490c464c1831108660b2a188d1a3044f0f740ed897f1302038c113897885d710fc0f5d1a30595076e0ed8983087e07ac16541db93060c440f581db1302038c4bc843f2e7a26f4afb82ea83b725bc2cb81da862321ac4c080e312f210fc1c7970700ce25ec6bf87b7226a0c444c189bd288e0892188c98303d71f8c8d1898101c625e431485c7087e0c44257849908aa07acbd287c92d1a06cc02d88a902061544a7e90a70dc90c468d183111302038c4bc801906eb0c0c00a4311a34626040718979236a1f043b9843f12ee171c188887905623ca47bc431181c625e42e386292dba2f82165c97112ee25cc56a844b05960c444bc83752b8e11a21bac36f086a25ba188c9730b8e16bc3a2918106ce52944bd82250bbe2b7a175c97b00ce329c8e642cb92fe25c44b98ad512ee09cc56f42bdad32294c33140ff86de150c2cd88b919261de436940e38c9e038c112854501fe25fc4c18a81040610d403a40ff8b4e193c11280e30a8a260c07f8a8104061c442e88074855b151c4bd40f989e234aa071c98313020ab44bd82250a8a1c2c033924b0f721edc3c8913501f21764071897e855b08942a289810e1659f43dc87b70f2244d44c185df01f103fe4c0862f01fe25520edc979127a076c4bd859f0a8608942ef82ad1302) (ReplayFast.packedGroup 6 0x1b9c111856d2031060e78c8ff504064814561827e82ff05841098fdd02460c6c036806b02fe329414b815282ff02a431382c6824702b4054834702465d8c07a942f02fe13cc8f79217031d05fe09180a90ba60612091ca63015a0d1c157815102c201b4035817f23de014c90b8f191dbe402cb1c836f07be2a440918b8682ff058403680ad068e060c7ee82af02fe096c7e9815f1cde03740c2827b04de3c647f8809b03d21a743708208830b02b4036814302c202a498f92e72c9e1e3c0c281d3a0163c641ef83d92021060e157933b25b209e40a1931f280505fe01c81e31cde00fc01d8fdd04ee3c620b0c06b00da04a40a8d1b714a902b68ab80a900da01ac8db862706620cf41a081cd03a6075c056815104b6057c8038ff5051a05847ee92b91cde05fc04ac0951e3105fe13e818282c30a340af806d23da3c648f7817f030609d473786f708d502b6243815f00da084c0a88fdd200e3fd4652828d23da3c648f78175015a39bc7e3803901be021473a9289080a141428c901682a304a452a40a98c4e1dfa04fc2131ece3e4c094816080d701acb538a5c80d74b442109157236e468c0a8806b04061eb4acc85bd013e2d1c10f806d1732050c19e8341049a344485f8822813f080c0388b47043e09345cc406ba3462e6c8ab91b70842093c2bd8231234602a404f815100da2d1c5b88b99043e167c0358d65173e131c1fc85111c6208942eb87db07be0a6a288d1a3015246dc0a8842100da093c2bd8231168e087c0358d65173e47248bb834706361f9c5d143f980e2090c288888906820fe2288c13f028e3f341a08fe2898f131c126406b973201ac2fc84c7920241d2127d1b722ae468c0a8806d049e0cf45cd8b471732087c2cf91b70466131a127d1a31736468c21089fd015246dc5a3821f02a201b40a180710bf208cc1e88d65173e2e642cf8511049e0a74ad5827e8a2346dc5a386ef0f022654112424d8b3e09320a8c6850c3205448d195370a21054621091a302a21b122b7c43f09f505460369157236e56642108597023e05441a092b90a25054634285970842047c0a8814288f3168c10f90cc82a3173c30c89bb22f2023c1a38f37060e5a7204fc09f08f21a1204fc4210bea1eb410985d1013e01b40a180512b9a26ea04fd157234646dc2fa821304b610843d6820b040602a411983dd06824ae421a8433086e45ac2ef915b119e000c2b78151013e0c8472a45f5a34646dc2fa80710bee17e2027c11f009e1daa2fccb4717362bac3788b988bef46dc8d191570bea02a411984210ba201b4143834122ee10cc10589fd168e2e6c5c188ef00dd17d62fb91b7046613342fa45f7a346144621086c4815310848db91ef0a2208cc05445118d0a607430c8eeb2b12173c41340a9a3de108428887ad0152144c0364511a3de108428885f5041601543b545f58842455c08f85e180da0b660a1834105b114468ab91ef23461084288834105d1144636f814312e5027e001825b07ba113c5e0803902a2391c7248e3f043e036c04f415182a21444411813f12b9177e39a810b07b652f410f93cd11f5042e4b5810b13e916f68d18b9a85b30b644444421ad4e10849688b9a8b7708cc17445b5ac9e4ad43c791cf198e15aa0d9c213197a06cca0145a58df2167635e92b48b2747bc96c828688435a9c2b991b70466455c2108b9f0d0a46dc5a3821f00da164c19e833b0b3a43147f6813d2099167630c859f173210fca92806f077e5cec8b18eb28b2710845cf86850c3218748db8b47043e2184036830906160564263859f173254943948814898f43147f68139027e04f47d08eb523922392210cba30d0a18748db8b47043e15cc2d185db0fce0c6c184830b046a055c86684211b2e34048644459a676500a199c5b700d90ab68f7805119b50a5e25c845883db445c11240c3abee0894747806701861d3c21f84af098e193c14b806d09760ffc5d182ad2f09030e061897909762e62061c2250b4a096c747859d09de164c2a2870b05a612bc03385b50c5e492c2ec97af282a1ee43db8aa90ef21e4406181a5066607b4b8c45b5974612ec07145a58b263a3c2ce84ef0bde156431584330ff10ab631785d9055916762c980672e6a26ca2c9d5f70b0f193c21f83fe8b07161c2c18a2d062e5c74595458796520c5c5168a3309ff13fc51b45838e960c5c58f45398a7260b22b8ceb709b20efc0a1456d9cde3fa41da8579201d07760ee89cf1392169c5e645118a22512476245118a22208a16cc2d912ca15b409c876885b30b644ac8243047a3e2a2b7cf6f1c8208f47b8456d92ca5122150c2a1054a2c1a2b2cf9d026a3fa22aad10f0cb514c60dd812686cb12e41b2450f8cd25bc2285c22500ce51aa272c43d0ca513260339734890b1c4c24244c79d0201ca262c2a514f112ae52d810f13b9128610d806c893312c4ae344798c323baa236c05100910bae2838a5505d6296c22583648167090c0594461821e2bba22fc3890add10c62d385f2883f155473243ff820e2f5a1fcc07112c50fde7b6856487eb168c3d543ef966e142a1f5c3272d22081491f815708610b7e16f860d2aed0eb62a686290b9e584c0ca8b3508b60b241d643e7807e11b43cc43e1887a492a1e7c26b247218021e3c3c718690f2620c89d2878f21e42e7970705fe0ec463a43c18782))))) (q (q (q (ReplayFast.packedGroup 6 0x4424084012466121c038d2d1256900468ab801106760e2c038811b020604041854071877e46dc8ab80ad0bc2001a019c50709fd004600891b7015900461df80d88003000429780010cd203b49d691b700d600cc8f7807109de13cc08f8547009e001c08580c503a208cc02981e3004210fc1dc933307b202ec0708121297a1cd44a8859f0021048624f823b1f3a122c525410b8d0a18740008033085a11040f1801b003a5fec07fc82d061503b6019844125b1036617480068067000429d8032813f168c8664033800213bc279811f01fd000604f853f00d6121c085800104264b9c13c834703624a7a000c0ed02160364019809f088201ac24391b722ae151c02780070c4e1a1495a861b024211fc1c5823309b6000419d82950d5500064518001026706340998e2f04823cd2099c24703250486027878f01fd03b60858033013e14fc220843f236e01ac2a3804f000e01c48f7889b25b2078c0769639003e006c11880e1026601b40908a0313f6283411289f90e862822099c1af0fd904862f2887707a21f7425a823b091e19dc80f410b8882042c1df92d91dc5042e035848701b2151c31392b525d6013c04f844100d6121cc1680d90a8e4ad4a1e86850c32165c08585b5023d042e0a1963917c1036604f84410042078c06c837d2c9e03fe0a1806c81b3008422081e3078a00ce04f885b087e46dc8ab85470a46001c3138331021608cc1dc83b1006600841ae947729b6050c07f86f905d2228c19d866b0bd64a5c2f1963912a2000c5858b0101b2065c0e486d90d22217c723823b1c8903fe1d8810b305a472c771409f8a8e001c8ab91b70682027cc16812101fe042c11991cb05d103fe8ab809f02421a1403e83410a8e0f141bf80fe82430efc95c8ee281ff001c0358487236e4ad42b3823309b5027e07f809f00d9042e2a3806b090e042a07fc1d722ae0d048db8547000e226c2bd87ad04620ba204fd1b700d6121c2a3809f046603fc085c42d075d03fe003915700421be48ac82d8813f07640eb9157068246dc0358547009e001c04f91ef2d1202ac09984da813f03b42a39157236e027c11981d7068201ac02780070242359426d807101c217940858b53169a2d0c5a78b4501fe2d5a085c12902161cd44a8821f1fdd048603584870a8e013c95c85a482173d8c11b8f6081c33e440858735297a087c126409f83ae455c1a091b700d6151c02780072b1203b4109809f1f22042c39a94bd0252087c12681451fb9027e36e812901c2000c04f8f63096a09a4574404f886601ac2438517009d038656382072979013e3138b9d009d02b69688232809f01ac8ab806d078212e40568007236e038408f857b0f2a3a040278121068208b444441218972248cab886dd0376238a070c06b00da0f0425c848701c2048468081239f76405c09a9066824301ac8ab806d078212e40038487236e0d0495c91591a02539451840e18416047c035806d078212e424391b71a02254c07040ad889e13e427a8433015a458c34240ad80d646dc08f806d078212e42438d011f76042c056836481c3121c28b8eed1ca639bc4de8129021502ee7da94bd11f60f6cbf58734815b121c22883bb144902a625a84b9170d012608f91ef239211da003c04900d601b400384b900de4b4c532859714c6297c0548a6d2fd610fc53440a98a1a29b2003c0a9015a01242668007080215ec0358487236e01b4969823114aa29940948fe9017607b41ec9014815301ac8ab804900da02a40a8812914be114405684cd236e038419e90070c82001c2cb92d314c629942a1848106ce0e2c5db8cdb046629a47f4859b05aa4782070cf671fa6050c0b491ef1e3102ee2bc8577201e394480d40ad800e2af2054c00713b9012603680070956047c03591b7009229540948f66809301b403584b514b5001e036806b090e46dc00384b5009227dc41e843303ae365c21f854709fa29a454b80ad2c9e226c98b80a909122a0c54c8d09152102b60eb963923de050a024c4f7009211fc2398ede809348cc9698a6500d601b400384b90092075c037404980d601b400384b9009201ba054cfd1028e39aa024c04900da001c2cb843f14d202842cd8a62814339cc0a38fd6809301ac036800725a6165c25c8487236e04a409f813d143a29cc53a81d7087e11042b88a69242e166c7494007800e165c00392d100da01ac8db8a5514ca04a402482330d0a186480c80a11fd23d9c2bc85772c9e403c80d84230f65028680c8fd3021a501c0a091ef0ada3c9c0c74049a2ae01ac03691b714aa04a41a081d71fea01bc0368a550252296c53690190b6e0bac2f88a68808f15948244007815229640038049008e33d408c80ba808f0124003804701520584056806d004201ac24392d10d0a186422180a100b630dc02a85b48143050c8f7805303a501260038047015a01b40248393239e050c22180528093001c02380ad00920256acf94d8809301b409080490285011e035848701524b4405691ff006200740198829257e012495a400782c2057c8ab91b70662048c19d8ff502fe001c7ee818323de39bc0c282750e023fc2003c331236e455c0b0833b015a3f4c7fa80e1000e096c0af91d125b23fa47378185051609f404a400784b63fd40af80a11e32060c7ee91d11fd20a2c8b082a9000e011c01d87032016) (q (ReplayFast.packedGroup 6 0xd9c3c6822526d6224c43885c5294a21d2035c0890106021c9b6404f8e160c5c12d8559009e28341f087b90ef255c4285404f84b6025a022cfa51fe604dc7604037862a2012016ca23184206f462f402b955a00ac6c3804f0716028408d8101020601c426880ad006e16645e6804506fa0e241b3862b00fe54e440d8251158a0c6c0168599179a1ddc0e5951e805b44d43c586712f2634a2015c02b0142013c1c5837d00d600b404f406b8cd201c426880ad006e1664050804f07124bec0358287176e071a035c2b100d500b6018804f07120e2c10b402b8142013c1c58389005a00ac03e40a199ea134403880ad006e1664027838900d72b142f282ff15d900de05684d100e20e1c0278389015a13441c5837d099e4bec22a80c1006e361c0ff8669127e25e4033814b1766130c035883b103e4cec050406b80d6440a01bc5e5015a1344027838925f601c4315847b006e0bfc0e59109158a4c3403a403781821344027838925f624fc02780bb018202b41c5837d099e4bec22a862b006e038441480c929f903860fa807481b349cc14340378176187408b80ad09a2013c1c5837d00e2558c01b82ff0d820d2205dc04f09a20e2406092fb017624fa060c04f071651c458480c1023600ac3f640c186d602b205dc7ad029502b60278389015a201c038838b06fa02ec1d1881f04ae271205dc4d12c6201c400c40ad89a2013c1c4836700e202b400c8bc4815b0ffc00c8bcd03d608a2035c26b06762102027d5a300d60f542678401015a01c4ac88301166e077c97d83d9009e48bc10d40ad899e5a9c056975300e20bfc1a480f30f6102b61ea806b2b4645cc135807e809f0c040ef80190332013c82c406b80e202ecac88071155a5d4c33492fb07aa568c0568c91050a08d459b80bb08020f64648917700d502ee05692fb07aa2cdc26782b1055e485c1d383c4815b5d4c33495a325f60f5403884cf050e27b435696a705fe128201bc037103e600a050d563013f036401b407188aa0b2404a84cf00e219348e3407187aa568ca5a8aad0f3d007e26792fb012a0b2432684550c562ab4a5a809f1b0e01c40ff8669003d027e5568095059252d43cf8e352b45025616494b508aa05bc326862b07120fbc153401f8aae2c0c00f81fc80fb046c6c38669042e15fa038c37d07a901ae0a581df0606013c0029055207e3a2c82c8f2d04720f7c5454053859a00c43268290809f06e449b4047915e278c05040438f06025a01cc38d06fe209431483ab0a9a107c22d4035839a0d1a008cd750cd5001e2a485dd19b90006968915700d60004008806d015246dc2438035000e00e41a094e722ee011c28b8123064201bc10f850713c100e6035804f000200e42439433236e00d402981e3003e08c40358007000201b400880a925b200e451884870772010c45a405381de00d201cd1b7006a01c401c844303c6007c118806b0002004403680a9090e001c1dc80530b3e145c0fc898880a7455c8db803503c6007c118806b0002004403680a900e2014c2439217000e145c1908123068228c2038c0350b8e01c201cc06b0002004403680a9007204a480c407188da4eb201cc0350072014e1568212807301ac000801100da02a401a91ef000e46dc6b286dd212d00d601a80110002013c003806b090e455c8db8039046616941749433285e4ccc20a83c506ce4afc8e782d900a601f4ae2898b0ff5014e4df89c3138e26c44e04039a36e08cc0278001006a014c528800705d200e403640538d0a186401a80110002013c003806b090e46dc2e795372c264b9c2b4959900a60ec4a19933300e201f44c289c3138e270410f85db013d01f6258899b1346141c865407180e2025403e8a77223902565158e6e80fb090469c894880e3444485e82411dc1014e0358001002202a401a8007090e46dc070811f0302145c457804312923bb2021c31f0b460c8201cc011236e566465e940301c100d603691b722ae01ac0038001002200d42e393ad0d0a00e411980e1023e06cc9cf818105624dcc457890d047e09241ba4039815201b201ac011009e001c035848722ae46dc1988071257e473c2d28039006a00bc1a9823105d203841a082b1025a228c59980531f2204cc021807c8073455c027801100e201ac24385a5257e473c8db800706620e5400f801b007201641188d6502660ba40708341025a228c02983b100fb3e4477e816903225eb451e4071a36e01ac2438011256a593c05680ec80a732dc74f824120e9004602980950021014e038801109ee46dc34284730c3a1864321807d03fe3b4c05d91ef00a645dc8e4837d01825d34a2d823310520c1c10040bba36e001c03886850c860df42dd801109ee11cc769868500fa186430e80710002013c8ab91b70c4e0d0405680f50bfe47fc2239763105209bc1004071802213dc038959f017611f2038c011012a1be4027805f25a2085c0f781f103ca004427b86270426096c035848702be0004003868500fa33d496d8279077e0454a1985e5090e0f64038810b0646435477890a90d41042e2438d0080e3262c7594011802201c48f7805122f2165c5e087ad090a11cc23f40d983e607c4b3a917e80e3004403880d9236e1a14321959901db01b4070c00722ae050c1a0851281b31eb423d80bb8ace4b9a038c06b090e22dc038401180d6) (ReplayFast.packedGroup 6 0x10f4925865701da13044c140ed887a492c5c9408b886605aa040c43d0101000e00186e8808b000c552403980064a2200ac0030e61002e2a680390ad20054a92864b2fba5a8400589431fbe0b248be93f1065a522421e802305e216140228ecd0fda025a022ca27008a260201cc64b0cba022c1c6841f002a08440058023071a192c314854d0116107c21e80151e5600e42b389a7233a04041c4898109c214e435f408b8016008c32586290a9a10f41d98661002a3cac1bf838d104a04040aa96a8802b002c21e80230a9a18a4325954b29125f2c00a83b3076a040440a822b2481005600580232f960dfc314854d0b12218c4129537083e3d12005c54d0c5203b408a841f002a552ca4497cb0b1254dc1bf800b102a209479e8862802b153408a962f002a43dc08180ed2c7615cc2c28ed5083203bc1c483bd0dc6533c33090ff2fce1cbc34b810b011623b446c8f4d096a372a085c11521ee15cc08184192c7603bca6790ff2fce1cac8b3838d06fe1534b1785851daa107c314864b102a042c43140ef8a9a5494077411581da040cb1d83d321fe162cb1d854d0ab20edc1dc83b10cc23b54be597dd2a4a43c4bfc8f4d22da0f7c48788cb1e4a02da081c0ed2c76153432585912af60f4c1db83b10cc25f2cbee9525135e5fe4aac94932b022cf2080d19d05da2602076c0ed06d20402076c0ed0baa153446f963b2c5e040c88183bd2fba549487889af2ff25564a498f4d0cae472c3df83d90d0e43fc2f983df161d042e16980f70212467480190391f5e066c09b812a8207005406140ed802a03b2080d57b01db0edc07640ef8c9617a42c740ed8186440a072cc7118ae312c9e38c5e81c3094407240d5a47e075c27981652be22ad2060c0c104ca09a46ed40c19b6e09846dc40bb8432500a056c5ef08150276734843d15c5026620b8b3e81130ca40ab81790312062c8cc94250619021e2798d7128ce365c42d82b5088a2fea042c36f27565eda041d4bf28b901fe2d18afe80fb02d49c1406b96fe282c04c8af8806f19d48658bcc800701ac0608037118e000c3dc873d00fa02b446a4003806e000c03f8331010e006203ec0c1006e231c04480830e7a4ef43b0808528ee01f2042c037010a022422484eb11ed01f603580c1006e231c001807f0662006403389030702027446a865700e21ee43b088e6806f0304035800300ce4dac01b879304061eec3ba814b0cae52c425780c306ce01f45e480ba80fb000c033806b26d61e4c3ba94b106ce01fc19880190f76195c06183e10f2e1d9c0428089166e01f2060c06b000601fc198801900ce08949b587930f761dd41f08657296212bc06183670abe236c26088008177000c42b84bd07810276001807f0662006406184bd00e22352043c3e1123d01ae112800300fe0cc400c808500d61e4c3cb87bb0ece0f8427289110c0a18c443a963b119a44fc47f406b800601fc198801900d6000c03f83310032027443a80850112021c485892107c21ee43b082c911f24d7427688d7092e23a2043c00300fe0cc400c809d10ea022404380c10a82180c27287b90ec2035405d85d50b8103560428089122223d49ae84ed11a25c3c47040c18112021c2e140bb800601fc19880d50031027604480872b6101fe001807f013a000c3178892813b194c03380028103030c32b407f909601fc040809c815b022404193a2813b02743dc40a78ef2142a04ec7912b4d02060538885015a000c158864f01020272056c0032d8e02b405d917b00e502ee31485c70cd6000cb6380670112020c1fe8f52815b000c0338089010e434a053c8850006020405080a70eb601ca053d17b27bd0286b48832726e6069c77e407f8f7208943c8808701124e2c449406b80d6224a03ec8db26ba23fa035c0030112021c9b483e0806f51ac9d9936a800701f44258037111601f403f800310960c4c421400396225b1403580830142000c04480871e8632541838f4f014e534c79880ad066a1fa2053c06b0106022464a80871e860c1c7a78157010214740538f513062203444981771e8e3cc419b88b10a0222ca056c089010604d478b40a7810602242f4851d1eaa3d4433680ba8143029c0358c9502f60282053c06b014e0f5c20e836307b20d841ad96fb015a062c27b964e815b05ecc1880e101da0302053d4d307ad01ae05680a7010a02240358cf51126040407788c5118623049c087650f1a4dac46340ef81de21c2080c5cb010a022404396c7206209c49d683bd29e103be0428089010603bc4798b8726ba0dbc9d540ef90ca0214044808327021d9439f878d07ca4dac1b788d480d7029c03580bb810a022448488ff119a03bc9b7802b0e76580c46d406b815a0404053806f011201ac05d4101810a022448288bb124223e49c085010eca1d9c3c687d32b6e229416494e1061e0c6c13889190ce630b443a406b810a022404183e300d61ceca7988f681df0214044808311fe23c41f1937124b103b644980ef01da22ea077c08901060f8c035873b0ebe239a076c08511f222941b988e881c3189c04480871166240c482890927161e343e896e5113e191c16488588183022446488cd0177231ca5588c0815b05f4050c62710a219aa04fc4df000101fe42891b880fb222c432807d0002137442b407d90a2000425780850112021c9ae96110eca))) (q (ReplayFast.packedGroup 6 0x38247098041069a004458d80091b2500460078df101be18a43158fc90176047c6eb940304b6057c37680f70d1e555c34d8de1013609c46b34009801e37c406f8e13026e4a2c34686b9124a388c299800905a604bc24380108013384c0bb80092b32375a004c137001e37c406f928b0d1a2494711823d001205ee9798e2482ef184c30891d10b2905be314862b08b10596169833105f10366314862b06aa0fa41ca405f80be003c314862b0cca084c37c9347072a0fec06c414182fa37f207ac041007e36f2007d4cb001d02de1b68aaa80af189c31582e6802f47bc23b40118c4e18ac02b400f8c4e00449348017001d00460078011002f019c6fe4011801e189c17f843d0301003e3088617001e05dc00b8341067e07341778010802f189c4c086670c5218ac05b801704261fc407a8d35256e012423b8e691add03d60a08d9e816f05f431389811b6205fc6c9400f8c4e03d4314800f0fe2005c06980b70396059205bc3a908325b22007c62701ea18a40c68017057e003c1a093d91bf9003e0c680170c4e260407a86670c5218ac33280d3016e003c99d92d92806339c0b78e6902f502de31486271b8e072c1d480b72d91063607a8efd057506263138dc71b76061621e82fe830716540e541418c5218ac0a0813b1ad611646c241819b62364c036817f8cce199409d81351a8e45dc58d417d8c4e18a49ec417b9a5e04ec6b640118cce18a4313862b0cca047c00841779db628820b7c6290c4e18ac6c9809d1ad505a633398131b55059e314862b093a013c4ad41658c4e17945628e2482c3189c0e540cb811e024406580231bc238642f38f031c4905763f88d6e80232b8c008415b897e01f2041c08328990556087888280fb140403e415187961d1a0a1c501089a2c5a095c21f1f410386bd785d922ca452414e80e0823717643c987cf1359036e06d826905510456279947e82134c648928c7c81a308542ce40c9836e293a034c739026e1fd41bd4027a34610fc28b842f004e006c000951d23460de41db8233087e17b46808037a1962372013c01b0b8e009c690881d294a5f1c1c68210804f171c01394a50a9a0452013c01b0b8e009c15b94d10235009e013802f8002241a013c5c70c0210641de97070bd9006eb0980ef087e18a4013801b0212009c853802f0c5210fc07796130036173c1d68417101a17b4300402f887e009c01790a72a6900be013843f0c5203bcb0981090037023c00d802f0dfa00dc06480cb0a3d009eb0980ef0b9e18a401380d10dfa0b244a0854f0a9a01a453391a300a501a6034802681a3009c034802701a251e41d685cf079e51e407789c502130b4445340d1841e584c077862904d62714311861d0c425f7401b8353095900de4e286210c3a215442080c9065d009e2e78027032a5f742b5961306fe00dc068976d10362104453881f0212510c9f894de81a308bc8e891fb001500de01b8027087e5e944f8862909f654e201bc0272fba00dc06881158c864b441d9859481a35f740778bd32c2620c4217843f01a2031419681c505f629c455989da81a303bc08a832e806f009cbee837f0b9e06542b580ef006e2f4c453881f02b20f3c1874037804e5f741bf97a513e2173c0ca961301de10fc06881432cce0ebc19780c9103e04ac01b41438dfa009c71c80d1afba0dfc2e781952eda206c453815b1df9009e2e786210a9a009c18483cf0c32009c06886290a9a187c155814301de1f243ad812b2c61050e07797470031034631080270616558c71b4027804e034431095631df904f65d88d071a0a0e9463040278c42153430c862906be009a01bc5ed2ac6031419681c5046200da013c54d0c4217b4ab1861901de173c30082b31a423c040e287f7004d04ce3db91350f721e44b2095ed283e5752077c3c728aa5d9c20c88a70886354c1e4401d8592173c077801d041e04cc48a830f050a028c0ae413382661504077820f00e6575caa596250e322e42099c2510f2204ca077c6fd01de21742a082c90f22575c0ac830f04a204ce5b7822528ba2e12095c56f306103be07782c90dfa18a4095808100e6083419287b7226a1e440998b8b283e2e4a099ccad18f6067c643412b8256191c5c8412b81de1e443b082c90c5218942248b6f171608942a58b85159a44fa077c7610dfa03545c88b6f075a2e0c2a38b85044a51f45c340d581aa153416486fd0c520094077832482475cfc0404121968e087c5cd411bad261802085c0d50fd5040664385d91911035610683f0804b153401297a51f0e0414b928669018602043e08773148a19bc26c83c12e76149a012c0d501021efc343843d004a171c2e78225020e594c4af4025887a020406a816707821ee43a281010206041cb8383670a9a0654314864b0f6e44d4085923d2eaa0c6c2ea957b004a16440fd94e0821702043dc874517061bcc5ca41038f7e1a1c0f340d5887e03542a6864b00160b9437d40d5ac7601cc08581032e2e0354b6941038216040a08ac3030015040e21f810701021edc89a843d022a040c36282552f09045621f81072daa0954605410b81021ee43a285cf020210fc08387b7226a042c5ca8b8301021ee42e78745294a0d9c74786f28217040c4978b8482072b9c112410197463a5c5c99633230103b61528b6c8103020403880ec81df083caf5807281db) (q (ReplayFast.packedGroup 6 0x37ac1ca803f005a0d2c34686930e4a1b6c9f68e1b0832111c069852303aa06449678dac80ab00a4004800d001e189c332828700aa052c02e806b1aad0176004814b0cca003c14386290c4e01743f88d5080bb003412480090296189c4f2405580be003c0af80551b8237ac6b082452656497496040558cce18a4315835501b21e3c02a40298012199c314862b005235041aa83f307d203643c7805d00ab3be441b818e80530154006800f1a6e002469a824500420ec401480230cce0244074981d1666111c069815f04b6148c0ea8d330a7e1c140d88d3a812301541d88d3f001234d40078d37001a18a43138d2d00ba057c960869d243a02ecbf3405d9a6a003c69b8d2d04d21994143862700af052c57c4055876234fc1a880210052002469a800f1a6e00341ee83fb1a5a553434e921d27da5f9c6a485730bcd011e69a855d1a79008695580208063003c0608d571aa209746aa4021876e003431486130c22189c2c781ca802304bc006c009001e00341db83bd009638246a38df11b8e384c016868d0e4a0044243839d25f215cc206840f02f6388a008c00d1a8e00241de804b001e37c46e3802d0d1a1c94313862b002214cc2704011876e384c1de8e09069a388c20683990922364a006c6110c2a003420a8417085a128c02b8e1e801b387c6a38009002200340104005801e42940028dbb3046378a016c24310e500860078df11b8e0f14709824301be00fc03c868d0e4a5f9c28d8e18801b00446a3800d0012003c1d88df11b8e012c12180df00f21a3434786b923ee1a6cc118dd7005a378405985b1004238942dc8e18805b371c0078df1005a03cc0748db11ace0c1c96081631b3900b60478ad7102222447118d93008e3a9c6ce4021801e37c453e8cb907ba55346b340119a8e0034004800f0cce19942b98011076260646f88dc70096090c06f80790d1e1c24016841b075e3864010834b00622c6c233837707ba0f7c6b380e901564ebc475880f050100c6315964e805b002400883b10096351c6e3800f1be2090c06f80790d1e1a6c2b9800d0cce199424380cb08ca2c6c01880e900aa00b46eb83e705a620b460340319b8e003c6f886290c4e19941438d67011a1fc40b583dd2a9900b630a822f0062536a008cd470012003c33386651be2371c1e28e130486037c01f8011090e11943758b1b1c32017406c4011878a15cc02b84330d9e08bc2f58010805334fc6a186110c4e18542098417084e35046a284a30186122c1b8400d9a8e00340148573001e00b41db83bd1c2638246f8834d0486037c995868d0d2a1c94383839b2fce103470c8e230122200c06d8db0805b00246e3400d8012371c6a3802d1c2600fc0148573001e04dc6f88e030486037c146800d00f203dc079868d1c461c941cf97e71c3104de01683c481ef069407b402d805200246a38e1f076260641d580571b8e00fc0078df101be090c03c86950e0e1a4c38786db0d1e1a6c70186670cca148c2198137005a2c6c23381450996052c0af926725821ac46d88d6702ea3672016c10d005a14dc711848d1b2500b601f800f1be2090c0168e02826f371c01f800f1be2090c70186670cca119458d81370d5a00b61a3802d1b6104de6e3800f1be218a43158665050e359c134954d14fe2c4a07bc40d007103d600780df00be37a4356848b08ca35ca014c0290bca00240078d471be2371c7018e231c4a037c121803f051a0694208803881af090c33d954c80bf003c06f80d71aad00a630b9563082e13f4004800f00be012c7048d471be2371c70180df04860a3407a80f30a6e111c1ee80790d1a1a3c34887250e361a6c384954d1ace36a470c834f06ee00a425783b71c261f5c4e897e71c2a06840ce863d17ed00a633386651c3e119c0148b1a81eb003c6f88d470012371c12180df1c06017c02586290c4e36c41a380790d2a1c1c908825b0119036e0078df11c060cdc146861701b6359c074809b81320c2a016c14701be18a4313862b051a065c19b926703922d6c06d815f0a4612f404d8a41005a118c2ad8a38813737fc6ae92672422057c12d9588809703d469e804b1a69017e1d880091b8e380c7098803001b351c01f800f1be2090c14686670c5218ac3328db1032e017c2038e1907e60d541f48d670f1e003458d405f9a8e003c6f880df0071002602f80088023374448940098012050431486130c22004407b809b026e16547e48d6a826f04bc004409b8282002400880f7078a18a43098611013604dc69740f78046003c31486130c22189c31581cb013a5b242ca841923f60c0cba6803501a5026e04d813901ee35e209cc6290c26184409bcfc90b2a04ba04dc62701360bfa097c62902c1026e313843d130204dc09d809b001e18a4313862b1af635cc6b693450a7a1a342708725090e0e7405dc5730395026e21e86290c2618443138fc90b2a2f342f28dd0802300440048141001e18a4313862b076e350c6f68e0501be092402093450d1e1a5434d8707025e35f47e480bb023e375412d815f05163644154809b0662358c180802905a61e746d7412f9b2203de09b806c802300240a084af078a004407b816f1a5e04e469840f78c5218ac22c8011028a04fc6b540118c52189c31581dd13020eac17e89a8801300241db8d471c3e364c09f806c8013199c3328d47078a) (ReplayFast.packedGroup 6 0x12400480050006003c33386290c4e19941dc86012d92072c7098d930f362c6a004c005001e199430080090c4e387c31481cb000a38840078ded1c3e17c400186130c2216442c28dc3048a29a2004c3c30005001600186290cca00140288213268e07c44dd400580060f0c006801108ca121c0868009000a189c3158e6905ce000c31391ef2c720c0a008c0090006003c31486270cca370c3f891ef050d003600186670c560124332800f00220a1c00486290c4e0572004c003001a03ac95c80090006003c31486650b26054c0c440098006002400b83c31c3d002600480050baa005492587bf0d0e008425780090006003495c800f0c22189c31586650c2a0b9c0b3981309460a1c2118808804312bc00186290c22189c3158615087e0ee42518961086226a200ac4af000618a4308862b0c2a0bf48f189a88013175427e800900ce3092004c00f0cca000c00692b901d606ac46982810c56002400a92bb006100564b484c1163900260048003001a00548e48d7c802b00340d584250a6a1472004c003001a4ae407581ab11a613f400483c30029002600285d50c5218ac6418c250012119417e84bb133100560078665050200546f68dc31bbe097457d40158c563a54232400d8c56175400684fd0042005c612801511f5005e00b8004804300143338665002a00a458d80178c4e0612006c00d002b18ac0018667002d00468f78002801b003400186110c2a00a41e183b90946004400a8e231c3e384c2458464802b18ac31486270139004633386290c4e18ac3328d7d163602dc2d58a8c801b000c33383c30a7d00160018005078637e400186110c4e18ac30a82e7077212a2002c43f000618a430986110c4e0ee46fe8183000637f401183bf1bea0f0c6fc800f1bc616146dd87ed048a15740b486290c4e18ac7084003800a10fc2218003082e185cac2800d011e026a006c003082e001421f95850c2e0c22001c0050c4e18ac00880050c2a184400184a3001a00b40018005086a0084031800f0c5218ac70e8ded1c02383c06f828d034a103400a868d078a387c95f824900f2011401e8491239e35aa016c6150c22000c251862b000a10fc313804d0006001421784430042003c01188690072364470e8ded1b5e383c124813b005a4a1a01cc003000a185430884a3001900b6492868c80070084002800f076200b40018d8d3032381c6f38e050346008c24680df04923bf40fb81ad01fa3662001c31b0c221854253800f0cca18042ea8435087e18a4313862b0006387c7118d93016e0324246836f18fe44ec22e4003801e184430a84a7085e10d421f8443004621a477e8191035a0f4c0018def1b1237b46d28d951bd612342928926800710d430a83d300821844253800f0cca180412493450d1a1ae401c8d911c3a36bc70b8d9b02761024179800305a62afc6ea40398c5610fc3138a8c805b184430a84a7000a10fc010800f0c4e18ac01c8de51c0200b470140398c2218542538005001e0ec421f80210c4e18ac01c98191bce00b47024039800a008401d81a50c2218542538435087e018c00786290c4e18ac02080391c3e364c6f8848d027e02dc06480df051a0dbc93d8c81170e1a34284801480730014010803b0c2218542538435087e003c31486270c5600e46c48ded091a02dc064836f18fe10f4385403980420104002803b034a184430a84a7086a10fc2f786290c56037c124828d268a3a8401c869504b6102438f80ad01a2106c6e0855d03f100ee3088615094e18ac21f800f0c4e37bc70e8e23005b092454640298c56047a010c0050c2218540108d43094e0032010c0050c4e18ac008ca1f076e559a006c6270c5610fc173400989661192002c00f001200340108029078a001469b8d431a6a011c1228010800b00840068029078a002400780051bda36e46f382470aba004631486270c56072c5658a950756363a002c021001a00a41e28009009618a4313862b01be092403c868d23ee00b400881cb0ae60eac5468433000a2b2c53d8a8b06de36f4c118dce800b189c21e807505f60012008c02d001200a402580df001a092403c86950e3e00841e286290c5600442b98253075629a42f88dc91c1615744d485b2805b00240108dc3001a00a4702855d049218a4313806480530084014851b1c2e00840148d43001e37b40048dc3007e0ec4707800d19c215cc0084029801a0ec4011800f0052015402c802d00ba03746d2880301ea37ba016c009005a00341d88021303a03a4314862b00b24afc02a8029004600ec01f806b00ae334420b809909ce111a02bc62b239d00ee1d8862b1b7e2a14035402d80b201540148009001a0ec402f805d005a36fc6a8803b00d500b6332800f050e189c01f802d0d1e1a6c0358d5f04d24b040af805680d718a431380bb19c10176004800d001e18a43138de91b72091c01f80bb26a5016602a8029001200341d88023001e18a4313862b07ba10cc21383fb1042017c0c880591bd236e4123803f0dd64d4c2438cd90b3602da02cc05f049201646df8d51080e00ec01c8ce10dd60a3c2b9848b1b924bcc6e24059807e00b4347869b2a9a357c67085730aea179c6b4405580520024007805507ba0fa41fd8dc11bd6035c6b040558052002400683b10042008c00786290c560154074981d07e601640af8e0d1b82)))) (q (q (ReplayFast.packedGroup 6 0x10f42e881070e220234048c4f1006102360408225009e10f43dc877929620d9c28582030f22151406782db006e2e4c04087b90e8a003c47d8e7e8113022438580810f721de428582030f2208940278545087a52c41b380cf0c9e03c4040843d001e0b24af681332c16192c18d8f0881131c2c04087b90ef2142c1018791044a013c2a2843d29620d9c06787bf0c9e13c4044804507fd022634396532bd9013e11280890b3202043dc8779087a1564a3581530112166421e80810f721de4a358203011a01d40488439009d0246044859901021ee43db91350f220b24a0f84e915e5023604681070112166404087b90ef2142c13995b8811b02242cc80810f7e1a1c218810681131c2cb45806701125eac04087b90ef25204214982b2d71022600796d300ce492cb4580670ab2193c3dc877901120d9ca8f96ed07da0232044ccbb166e5e1425b819e80f30a0c183818680ef283c09e406f9ab201bc8f7889b2c7101be037809f247e4864a338441085a354c17f406f855e519c0eb84f3006209ec0c5806f0132365a037c4f303ae00c413d818b001e0534b1c8c7704f20ac404f8011095e136403a806d178a22ac03b894f00de2a3a03bca7b154e3afc558406f840601d4c078bc480d7043ca4784b52d3d019626b800080c714040074029978600a45c780631d3257ca031c6fd08be165c01b805f012a4f7cb488251029a003c18f806318de2b14b224063863e003c16480810f721edc3dd8761226a284c03196e3079631a2031c00f063e284cb7f96e31a0500a668a8ca90b2e025466a8d2501020b240148d2680bf1bf4164810b27e1017687790eb09c640ca02cc2a11675000e001849a80af000c42c405580060d5a028c0032ad5013600186808097000cb6e404980062672023c0030b9101160019538806f21ac01b403b80062e7201bc0030efe00dc99285cd0ba200ec3858ef680774c942e88f3280730bfc8834037807200dc266968a807300dc01c859706060fda01cc4cd086a00dc2198437011a374ca598623007205cc0f081a9061500e697d84cd086610d401b8437011a374c26e8517007204640f18213001e248c15c8153194a11d4280906720a212e41514037899a10cc97d89eb007600dc04b800f04263ccc21e804502a63294ab8850104c604b2022c5171a02030c84a4037899a10cc21392fb076e145c68084e927be17b4aac803680830b8c39b403b800617341c1403984260ae44de812d053e4222018c0030cd500a60cf800e802f598c007c02923462ec4014800f0b2e00c4a8e800109be2e540148001095e00e400b8adf0781005e0148027002e33942ec8ce2802f00a400084af0a0e21ec2838029004e156401d80410bb6005c644860f2325010660091a5190900ee2ea86390052009cb0f83970926040201cc029004e26d44d289b9044e26da007c029001e137c8ab800f0052137c000868b05f1003e0018ba7176200a400780390062000425784dd172a01bc680806d170a181c5a48129089612543bf8751191a2dca018c03116bd00e60188b5f2a3a00a2018c029234600c45d380290b2e2e1401c8b4917620c740138bad06622e54036812924860af416d4039806200a401c8027174d00e60188ba70052165c1128bad0052191c5c28bb10bb25a648d1806d00760e12018c03100522d24345800300722eb40188b49070a00a45d8800f0b922b4c5b98b8523462e5424c940a8073297c5d885a90082300c3d187a10ef244d402282db1c562e545d8800f044a025c05f94b1005600e45b9404580622d2452f80291762010460187a1226a1e8c3c88225133e151c5d4404184e62ec201dc5b7172900e61b78b848063297c5d880390062089201ccba900520594a4440318b3e070a014cbb1175e00a400c80292d7a00c401c801b007500fe16486fd0856055c196830a80770b245d780810f6e44d43dc8791044a507c01d8ba8807b0cd4afc403b974e08945d780810f721e443bc843d0c5e00c4007845708e22e14c158b728073000c1128baf01021edc89a87b90f221de421e8031001e0b24b6e80972612171c586941f165a60ac5978457162900c61128bb1175a2ebc014801901021efc34380672ca500a65d78bb1005216640188123175a10d401480310a862ebc2cc843d176218bcbbe8074806300e40188baf0052166404087b90f221de421e8bb10c5e003c5d48bad08ae2e14071807716e611c41124039975e00a42cc80810f721de4440850a80532e9c014800f0072025c5d78bb100ce09540074039974e00e421f8bac807300a404b800e805300a4018cbaf176200b60338103249500a60778bac8047022494f4021864e025c9c4923f1ae20b249ef9691112e37cc0ac83eb18d9005e5ff8027180900560f88cbd04b1004600180f8801f08944ff8c0b062a2d7c0088ba7002a2ebc5d880ef175a297c2d6800f185500560778bad2a3a00545a48a5f044a17945d482331762176423c401193fe0c545af8011175e2ec400084dd09be135c0368b85078205545ca40118ab2004406640158b9e2a8c000401193fe302c04087b90f22193c18a8ba716be4f7c5d8822504a25e4c39685d52ece0ffa007cc0b01021edc89a87b90f220b24a0f80d5175100360a5820301021ee43bc843d2bb651acaea40098b421f62002c0bf0851000e00186670c56) (q (ReplayFast.packedGroup 6 0x14e16480810f6e44d43df86870f721e44033819f1736267c7338cd4805b006400680ef0012257c1e080ef0662019c016800f00a6025c4fd4053897a02043db91350f721d843a282d3234e582ca969271289900b61e080ef062e00b45744029997a154412c401980320024006801b19750066004800d002600a4083805300320354af697512c81014e74c800f15ee006404087bf0d0e019c1e082252c4a0354164979d01da0b2a014ccbb001300244c6800c80130034004843f0026193c007802900a6015c1ff8b57044a225455783ad179d015e3a78b8100ce030cbc486510f721d843a2801900de08945068b93018e469a029c00d001e002421f864f01021ee43c88053004a2e041ff82252b5a2f3a029c00d00e600a4107820d0012014c326800d2bda0354117974880a7003404a864f00de045416480d500a6279a014c05900ae0034039801909e6075c550805f09b24ebc63b802880bf13cc0eb8aa11b2e4ebc0c581af0741016621f800900ae5b4ca33802080af0024b8b40438bae2a1a004c0430012019c92587bf0d0e10fc41f404380860892023c5cf1dd2529406196f88087003421f80670012010c4c685cf001e3d6c023862f0026193c1ff97510bb25d7c17f806d01aa46fc502404780ce492c3dc87910c9e2e341ff80e116dd010e00c800d0012019c92582c901aa04ca00ec05f003900260068d5900ce492c3df86870026161cbde80430b0e003421f80730406019c009804700ae016414e9219247e0c6c8fd811d155200242ea95d116710166033807a80af18bc00c8b0700b2092c16e821d1672154c01240478992161a021c0130b0e010cba282248087161c0068af700ce004c02181d722ca2bd2021caf5098a2b9201eca3b021100a69d794032c71003601e8029001a3bda01ec089044a193c01e84c907fd00f621f800d1766010c01e8047009e00346d3404f8dfa0282023c01928aa193c2178443105a4dcc14c88cf27d100f6021806724961efc3c3802900260034405803d003228542298a3f2ece1754baa8efd0d4e28ba01ec0290086019c92587c10ee618bc00680632a760c6c0238a2900e2030c517852b007a2862023c31b001a12f4923852b066a2862021c04f00ce492c3db91350c9e003ca9685d907fd00a6033800d008e0264044924b0f721efc3db87610d0e010c02b80752d220534007808b0052594c67e402984ce51342ec80288117019c92587b90ec2003467d8fb9289a332c0158c9880eb011c04c8089012e015e033800d03ae0b82021c099008601bc0454043812e0034033808924961f043b9804319f6003c2808057193200ac0574057897a149a021c00f00ce022492587b7226a18bc04c800d008e193c0218cfd14f24f0414e80b080870034033808924961edc89a87b90132011ca96960b0bb20c6c021808d00ea318c02b82172ed2188c4268c9a811b00340468037193502660068bc70026011c04c8107098a089204cc047003202043df8687001a019c61d96531879011e04c84f3008a011c006816b2c6d02660af800d012e096c0278047013200641988cf50562003c04d8c111a32319c64f8635097a19543dc87450ec239fc7bb97b701f6140c0a783190da1026e00c80670c9e02c4b054099812e013c02380810592022402b800e811300345e340578f760034280819f2dfe4f1402b802b18a20f2c665405799320f2c623404f801a2eca00bc0370295004e536804f00ae019c00d924b14d21efc34385f300ae013c00d8a69002e173c00985d92e4a2a62016c00f097a46d43e087730f721d843a2877c802f00b425e801680af00b42918390809f0034531402d878210fc534802d14d9003638580810f721de4285804f0c46080c30d808900ae1c2c21e800f001a193c055822507960c0c87f404f8e1602043dc8779087a027404480990296013c08894d8809f027403880890132052c027809b0592045c45580810f721d843dd800d044a51dc078800f2e760f2cbf896ff1745013e04e80890132052c04087b90ef210f408897ec801b013c2cc80810f721de400685a7011201d41018292809f0224006801901020b243dd80b304490036044800d014e03340a5843d0102080c3dc877928d6307404e804f0112029c066843d0296080c04087b90ef251ac635881900e25a440078c532272316a053c00d013a0224027802b014e307c62a8599040a5a4462e9139001d029e04e8cf5009d003600680891701003604e804f001a2064083400d81120274027802b0186019c92587c10ee6003462a8c5d007a029a006c3310032492c3db91350f721e44044809d0ab2013c01580b5160a02b44cf800d07da0c8205ac089013a013c198802b00320b2492587b7226a1ee43c887610ef20c6ca708309029a094405a946b133e5e4c101866d02960fb45cd91a9001d02d66298c5b24b2003a056cc53238a316a053cc55238a317204ec70b0112027404080a7015a1eec1648225020e02ce5c0862f023502b604087b90ef210f41b7858d0c06044a055c08900e9029e04e80810f7e1a1c21e8b8f03ce2e4a04ec099009e02240a58051011202043dd82c9013a0e1411280a70f0a003a053cb6f2f3a003a04ec43d0685026e04480750133080c04080a70f71023625e80b481131c2c04087bf087a013c2e8822501120d643858225009e) (ReplayFast.packedGroup 6 0xc036800500362e0c4fd809f078214c4112401b80ca000a00bc003000a047c17b85a91cae005c03681bb1f120d048e88068802f005c0dd806c802f3e241a083cc800b00140014007973e2da45ec800716a50036a448002801700bc0014009a5a2000e004800300e5002600180250052002404b80230b8e19a400682c3130e20ac26c8623003e0e84181817300c60ae40059596801b000c00680528017002c02f400d800600240128097022a171c0eb8021001a006ca2d400d801200942e38003012e0894014814d001e00e41ff800d002e10ec144803d09fa134a012c0030095002601280290011008e06281cf02ae529a00fc02b0a7d0026001800904be12bc00f80490ba613cc0eb8d97010e008a015c85b0a4100a60018428804b000c04b401f8006014a00dc1d709e60bfc1a4803101ce09ec03040078972141c18e82de800b13740004003800a000c1ff4005800a00e400785ef000e002400d801f044a00349ec81be800b003c00b85d1044a001404883c0803700e400b85ef000e0024112800d0a8a00ac01e8755001d004e45091ab2f9d001e00b800700060ffc009822507fe00e402183ad007a0056b9b800e8027089400980770b46152c00b85db07ea015c01287a30f420b24bc14007931a000c1ff80170782003c1128005aeb200e40028af700510016003801f00125d6401c85ef002a4f64002401580360052014c015044a001c00f801b88c20202003d759006e00e2001c003008e000c01480170b96001c02483c10116007c007801b061a0c240a682c91862009200dc007001e000c01485cb0092022c00f83c1044a006c0048545002e094401680250c760c740a191db058258a2016c007001e000c01485cb0092022c00f83c1044a006c0048545002e538401f814d010600e200cc11f03be24c4a5e8f84800f001c01a800315a6011a003c0030b96013c00c8285012615fc02a822500360024003800f2d8e00b40518045065a4c1c0a6801f00720f2c0424045938a0cbc31089df103e0d4c05240078006011c01a804f0636006c11280090a8a001c18780190a1e0112003c2c10592001c00b401980aa080c112801b0012003c00c814d003e00e422685628033000c023804f00320c3c02c80a30171016600d82cf042d001e007806700b2001c58b4055809a00b2027c05b009e09b411283070032006c004802d0316061c27b810d001e015401c846f003d01560478e390032013c1368307005a061c00d818b09ee0c14001831b006a094411280092d8e01bc02a800f05f6285c038805c80df003c086862d00de192c32482fb142e019c8c7808880df01dc44e807480b70c1c00c8afd0059013e00180470036095c04780190b96013c71c80030b96088417d8f810025013e138821700b601e201ac5cb009200b60018046803310fc0d4800301e60782001c2252ece02f407780090a8a515415885cb009e10fcbb38435088610bc2ea80d300f633d401a831b0f8e00641d586490a2a1294256861f0442000a00cc00f00ce001c03787bd005a032468f801880f7172c221976728aa10bc06985d5056210d421f80ef00121514b438251105a05e42df8f2110061e5c07f87670a2a019c03d408b95a60cc4023405f80be4372004c0091789022600480e4810300244c040078012001a03dc00902d901de0048bcc80eb0024499407380123cca038c009301d01be0048c8a80cf002433a40638012289a02fc0091589016600482d680a70024b6c4047801258c2021c009111900f60048ba0807300245bf402d8012317a014c00916d500960048b54803f00245c84019801231c200bc00917b500560048a0a80270024535400d80122f6c13983fe801300b40068009002602540124009801a00b400a84f7001260b404b40158052004c04087c10ee61ee43c8802d0032002400693df002a007c2e780ef0186005c9378039163201da01cc4f5071e21f42014029801e004c0168019001a005400f80ef00a50056009802d0032003416493df064e0cacb2a82f50c32005408240138032003401c801301de0162009c009012e00e4006802d006e01cc1c48009002601bc2e3952519ae00a201cc00d005a00dc039800900ce193c7c3807b007a160c28b8038807b0024006802d1f0e025a016c009007a2e1c006804300be173c033802d0186195c3dc874500e258cc234402d808600340168ee900bd00f60068009005a010c02f804700ce01d492587b7226a018c033800d00120064016804300be01d492587b90ec21d1402385cf01de3ba4b1d94a501860d9c007831f0fca00f203ac0470b9e019c774963b294a030c1b386570f721cf43a282c52cba003a023c0471dd2030a023c067182e194c3e087730f721d147748047170e32b45f58526808f011c007405f844a019c03a924b0f7e1a1c004805f2ca6120a03dce6d03de154a03ac00912bd0166033864f1afe1efc343805880e31134007406380c65d72021c0670012193c0068043003635fc3db9135005a004c11283ff00e22f3cbae8063078101c6ba88aaf16ad010e01680090026025c02f8c1311ba5a3c7a580432ea22c92037c95f11ba5d447a5405f8012025c00685c7086a13ec018402d801a00b432780810f7e019c02f802507fe1a1c4b385f280bf02043df868700ce193c02cc3ff044a015e2f996532ee9))) (q (ReplayFast.packedGroup 6 0x70400f8013009e12bc00c8005002a2e6c65380568033005c009804f095e00a40078b9317462f3c2a1859f19265b6a007c007044a00a402c83c100da070402f80191746006c007804d068a0f2c5c04019801212bc112802900b2001c1e0804700da070402f842f00b600bc00a82c902e25b1c00b8b83000e0c5400789fd2e7601f4ba59064802b001c0e084af001b4f2418d800c80230c4c003c0070017000c0004007806a00cc0058017007e12bc02a802d00020f0402185af0e8a502c21a803c800301b40148017000e014c000801907820c6c0088021002a00fa010c00700a60f0400c80010022008401180388043001c02983c100320004008831b002b0704006c2c90019004600b831b1746010c5c181c1004e5382000c019078200840008011002a2e8c18e8042802b0f0400a802380ea00ca00ac015078100465ab8031168e07040938224800f001c0084019802e00ec0548b82802b07040ed800e8023005c00a801900220f045ec8b8f097e008c0148b9e8047490c09a93c8802b005c00883c1002a2e4c0198a6d097e0a9402040158022005401483c1052e010c02082a514b9005600f804b00e50046008802300c1004602e80150022008c5a3401580462d5a008c2250022008c5a980151685008600b8021172500660098025002e0f040158019108e011452d803714ca12fc0e0863700af1a8c0074045802e006401583c1008a2e2c033806e808b01c411280190056211c00f82c900fe0a9403b402b803201c45368bcf0066168c15282250bca175c03490e2803b004c0354019802e016403b83c103820064536806f14b5006600b805700e201dc02c83c1038200bc15280790b5200ac00e963b17122f1c2b08b99008a00b400c402b802e0f04054802a803b01c4017805700b20f0403b81c1054a01e42d4801f00f6005c5c4852d003a1dba03dc1c10a5a1dbc3a291a7001d01e6034905280ef004c0388033009e005c01f8025078200b4021807584e616da039c4af009d01c600b801300722e3c5ec802507820704037c991001d01ae01283c080af017c029c023003d01160ad800e8083070419c937c807712fc1e040138096007a003c00705a6004a017c0070012015c0d4801f076e069c020830a804f053433e800e803f004c003c01f000d0036185800f029a2262003c00d000e00c401b83110075001e003806f0782009c52a8053095e01b40e085290eda44d4adb8a6c804f014c0228027005e0c445c5402f80a601145a2402780a600b4013806b1735009e003802700de0f04029802d00da16043b7874528be043435f802f290d01be00383c100a600b40378a6d16ae0c445e7406f8a0e2e6c52e806b86222d1a013c3c300a5001e02a80528003000400340198002006200ec0010039000e013800280d30004b104067800224d2032c0012bb5018e000894480c30004098405f800232ea02ec4d50005016e00180010fed01662a3800280af0004914405589be000a029d1570005013e34280028097191c00140498c8a000a023c6430005011626e8002808700045ae403f80022d6a01ec00116b100ee0008b64807300045b440378002295a01ac00116c500ce0008b6c806300045a0402f80022842016c4d7000500ae00184bf23462e0a014d1a300050096b4c800280471a2c001402180022d6c18e8b44803f0494001401b800257b200bc003000213742aa401380020be2002c6370c722e6a000c003002e0004002948900362de43238b4306222962002c0030002005c036809f078200145b780131702141c22582f706ca2d0a00dc65d0005000600182250026027c1e08001095e479c00740138006027c1e08005002e006c00084af17062dc4009802717462e641b7822502a2003a009c00300362e7ca8e8b47044a004c5cd854b0bae0fd452e40138006006c0098367000a2e0c00b8b7106de2e6404f94a50b9e2bac18b809713f9004e001809f0782006c5cf8005170601b400084af14ba0f0c1db83bd00262e642d493a51dba40343b7813b0a59004e001800100da027c1e0801b003e54740028b83095e004c4fe8c750b9e025a00fc00300362e6c52e85a3000254740908233077a42ea00bc003002e027c01d40178006006c002801700da047c0108025004e5474775875b0a825664112801f170627f45cf8b9b14ba2d1c08785a30255007e0368005003e2e2c52d8b8f168a168c094821f1fd9007e001806d013e0f040118a09140a175c00f4023800601b404f83c1000212bc0dd8023291e01ac3a48b4f16a61e1c31e85a30bae00ac2be4025800601b404f83c1003600145cc8b89140605545e34021800601b404f83c1002e006c002963b2a3a2e645c48a0300422d3200bc435002d007e2db8a0c802f000c00d8005013e0f040368017173e2e3c504815517b1005e0368005023e007c00b80250b5238cc014402b821e06eca47874d23621b1c24881488053000ca44809f0782006c4fe8a0510262832012c9dd0047000c04f83c100da006c52e815514d9005e001806d013e0f0400d82f7002e29744ee8a55004306ec035401780060bdc000809f0782001408f806d003612bc2d4801713fa27d4225802109fa464c3a987710a5206d41e1894c8043000c036801b13fa0bdc4fa8129013e0f04019901c802f000c000810f0786005a00fc0051726) (q (ReplayFast.packedGroup 2 0xa452e804700b2002402d83c1002a01b2000c0050002000c0058bbf008e01641e0802900b62f1c5cc806d00c60032001c01d002e00140058b8900522f1c5cc8ca7066500060038017095e0014000804f000601245c48b9909620f040288064800f0014008800b15e10016000805300da0f04014800f000e) (ReplayFast.packedGroup 1 0x229b40018a65194e014c00b800114da00a452e8a5b06660f02001c00114da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39073 : (runProg 6 (evenMask 217) (s39073,get4 s39073 0) p39073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h75 h76 h84 h87 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4047 u76 76) u127 127),(R (R Z7254 u28 28) u75 75),(R u1 Z3 1)⟩,⟨Z859,(R (R Z4945 u26 26) u90 90),Z859,Z859⟩,⟨Z1969,(R Z5483 u109 109),Z1969,Z1969⟩,⟨(R (R Z2926 u116 116) u128 128),Z6586,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z194,(R (R Z4301 u26 26) u90 90),Z7513,Z194⟩,⟨(R Z1124 u94 94),(R (R Z5126 u84 84) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2186,(R Z5760 u127 127),Z2186,Z2186⟩,⟨Z3326,Z6773,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z418 65),Z4654,(R Z7763 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5221 u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2404,(R Z5842 u127 127),Z2404,Z2404⟩,⟨Z3546,Z6890,Z3546,Z3546⟩⟩,⟨⟨Z691,(R (R (R Z4797 u26 26) u76 76) u90 90),Z691,Z691⟩,⟨Z1743,(R (R (R Z5372 u26 26) u90 90) u127 127),Z1743,Z1743⟩,⟨Z2638,(R Z6162 u116 116),Z2638,Z2638⟩,⟨Z3784,Z7075,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4154 u84 84),Z7293,(R u65 Z23 65)⟩,⟨Z938,Z5007,Z938,Z938⟩,⟨(R u71 Z2021 71),Z5606,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z6698,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z287,Z4350,Z7581,Z287⟩,⟨Z1195,(R (R Z5157 u84 84) u109 109),Z1195,Z1195⟩,⟨Z2232,(R Z5779 u117 117),Z2232,Z2232⟩,⟨Z3378,Z6803,Z3378,Z3378⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4727 u127 127),(R Z7851 u116 116),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1574 u29 29),Z5278,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5866,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3635,(R Z6922 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z722 7),(R Z4866 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,(R (R Z5388 u26 26) u90 90),Z1791,Z1791⟩,⟨Z2671,Z6298,Z2671,Z2671⟩,⟨Z3826,(R Z7105 u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4190 u26 26) u90 90),Z7407,(R u1 Z39 1)⟩,⟨Z980,Z5045,Z980,Z980⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5650,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u57 Z3034 57),Z6732,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4523 u109 109),(R Z7616 u116 116),(R u71 Z318 71)⟩,⟨Z1235,(R Z5175 u84 84),Z1235,Z1235⟩,⟨Z2258,Z5797,Z2258,Z2258⟩,⟨Z3428,(R Z6829 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z557,(R (R Z4757 u76 76) u84 84),Z557,Z557⟩,⟨Z1649,(R (R Z5314 u26 26) u90 90),Z1649,Z1649⟩,⟨Z2507,Z6006,Z2507,Z2507⟩,⟨Z3677,(R Z6969 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z777,(R Z4884 u76 76),Z777,Z777⟩,⟨(R u100 Z1859 100),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6378,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3863,(R Z7170 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4280 u26 26) u90 90),(R Z7459 u116 116),Z87⟩,⟨Z1079,(R (R (R Z5081 u26 26) u84 84) u90 90),Z1079,Z1079⟩,⟨Z2136,(R Z5737 u127 127),Z2136,Z2136⟩,⟨(R Z3121 u116 116),(R Z6752 u75 75),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4599,(R Z7728 u116 116),(R u7 Z342 7)⟩,⟨(R Z1366 u28 28),(R (R Z5192 u84 84) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2291 u76 76),(R Z5818 u109 109),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3491,Z6865,Z3491,Z3491⟩⟩,⟨⟨Z653,(R Z4778 u76 76),Z653,Z653⟩,⟨(R u65 Z1703 65),(R (R Z5345 u26 26) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6078,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3735,(R Z7040 u75 75),Z3735,Z3735⟩⟩,⟨⟨(R Z809 u76 76),(R Z4914 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5434,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2848,(R Z6486 u116 116),Z2848,Z2848⟩,⟨(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R Z7213 u75 75) u116 116),(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4086,(R Z7262 u75 75),(R u1 Z7 1)⟩,⟨(R Z885 u26 26),(R (R Z4949 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u7 Z1992 7),Z5488,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),(R Z6622 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4306 u26 26) u90 90),Z7519,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5145 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2191,(R Z5765 u109 109),Z2191,Z2191⟩,⟨Z3337,Z6782,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),(R Z4671 u127 127),(R (R Z7768 u28 28) u116 116),(R u65 Z431 65)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5244,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2409,Z5850,Z2409,Z2409⟩,⟨Z3560,Z6894,Z3560,Z3560⟩⟩,⟨⟨(R Z701 u94 94),(R Z4829 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1752 100),(R (R Z5376 u26 26) u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2657,(R Z6190 u75 75),Z2657,Z2657⟩,⟨Z3794,(R Z7080 u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4166 u84 84),Z7301,(R u65 Z27 65)⟩,⟨Z943,Z5015,Z943,Z943⟩,⟨(R u104 Z2058 104),Z5618,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6714 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z294,Z4426,Z7587,Z294⟩,⟨Z1203,(R Z5162 u84 84),Z1203,Z1203⟩,⟨(R Z2239 u75 75),(R Z5783 u117 117),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3386,Z6807,Z3386,Z3386⟩⟩,⟨⟨Z503,(R (R (R Z4735 u26 26) u76 76) u90 90),Z503,Z503⟩,⟨(R u93 Z1582 93),(R Z5284 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5871 u117 117) u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3645,Z6932,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z739 71),(R Z4870 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1797 100),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2679,Z6318,Z2679,Z2679⟩,⟨Z3830,(R Z7126 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4262 u26 26) u90 90),Z7419,(R u1 Z44 1)⟩,⟨Z989,(R Z5060 u84 84),Z989,Z989⟩,⟨Z2083,Z5714,Z2083,Z2083⟩,⟨(R u121 Z3058 121),Z6737,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4543,(R Z7630 u116 116),(R u71 Z324 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5180 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2267 u36 36),Z5802,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3441,(R Z6837 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4761 u76 76) u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5319 u26 26) u90 90) u109 109),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2516 57),Z6026,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3712,(R Z6990 u116 116),Z3712,Z3712⟩⟩,⟨⟨Z783,(R Z4889 u76 76),Z783,Z783⟩,⟨Z1873,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1873,Z1873⟩,⟨(R u126 Z2812 126),Z6398,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3880,(R Z7185 u75 75),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4286 u26 26) u90 90),(R Z7484 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R (R Z5085 u26 26) u84 84) u90 90),Z1088,Z1088⟩,⟨(R (R Z2157 u46 46) u58 58),Z5744,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),(R Z6756 u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4611,(R Z7738 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1378,(R (R Z5198 u26 26) u90 90),Z1378,Z1378⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5823 u109 109),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3503,Z6870,Z3503,Z3503⟩⟩,⟨⟨Z663,(R (R Z4783 u76 76) u127 127),Z663,Z663⟩,⟨Z1717,(R (R Z5349 u26 26) u90 90),Z1717,Z1717⟩,⟨(R Z2607 u116 116),Z6098,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3753,(R Z7050 u75 75),Z3753,Z3753⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4921 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1951 104),Z5438,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6506,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨(R Z3999 u76 76),(R Z7223 u75 75),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z7279 u75 75),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4957,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R Z5498 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),Z6642,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4310 u26 26) u90 90) u127 127),(R (R Z7529 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5149 u84 84) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,Z5771,Z2207,Z2207⟩,⟨Z3353,Z6790,Z3353,Z3353⟩⟩,⟨⟨(R Z461 u26 26),(R Z4691 u127 127),(R Z7828 u116 116),(R Z461 u26 26)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5267 u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2423,Z5855,Z2423,Z2423⟩,⟨Z3609,(R Z6899 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z705,(R (R Z4837 u76 76) u127 127),Z705,Z705⟩,⟨Z1757,(R (R Z5380 u26 26) u90 90),Z1757,Z1757⟩,⟨(R Z2661 u116 116),(R Z6218 u75 75),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3803,Z7088,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4178 u84 84),Z7337,(R u65 Z31 65)⟩,⟨(R Z967 u84 84),Z5024,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2064 104),Z5623,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u57 Z3020 57),Z6718,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z298,(R Z4439 u109 109),(R Z7591 u28 28),Z298⟩,⟨Z1223,(R (R Z5167 u84 84) u109 109),Z1223,Z1223⟩,⟨Z2243,(R Z5787 u127 127),Z2243,Z2243⟩,⟨Z3413,Z6814,Z3413,Z3413⟩⟩,⟨⟨Z518,(R Z4745 u76 76),Z518,Z518⟩,⟨Z1606,(R Z5289 u109 109),Z1606,Z1606⟩,⟨Z2484,(R Z5962 u75 75),Z2484,Z2484⟩,⟨Z3661,Z6940,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z751 71),(R Z4874 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R (R (R Z5396 u26 26) u90 90) u109 109) u127 127),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2689 u36 36),(R Z6342 u116 116),(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3837,Z7141,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4271 u26 26) u90 90),Z7441,(R u65 Z64 65)⟩,⟨Z1023,(R Z5067 u84 84),Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z5719,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6742,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4567,(R (R Z7650 u28 28) u116 116),(R u71 Z331 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5184 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2271,Z5809,Z2271,Z2271⟩,⟨Z3447,(R Z6844 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z621,(R (R Z4765 u76 76) u84 84),Z621,Z621⟩,⟨(R u1 Z1672 1),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6046,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3718,Z7024,Z3718,Z3718⟩⟩,⟨⟨Z794,(R Z4896 u76 76),Z794,Z794⟩,⟨Z1897,(R (R (R Z5412 u26 26) u90 90) u117 117),Z1897,Z1897⟩,⟨(R u126 Z2818 126),Z6422,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3884,(R Z7195 u75 75),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4291 u26 26) u90 90),(R Z7491 u28 28),Z141⟩,⟨Z1108,(R Z5095 u84 84),Z1108,Z1108⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5752 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6761 u75 75),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4619 u127 127),(R (R Z7746 u28 28) u116 116),(R u71 Z368 71)⟩,⟨(R Z1391 u75 75),(R (R Z5202 u26 26) u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u126 Z2388 126),(R (R Z5833 u109 109) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3509,(R Z6881 u116 116),Z3509,Z3509⟩⟩,⟨⟨(R Z674 u46 46),(R (R (R Z4789 u26 26) u76 76) u90 90),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1730,(R (R Z5364 u26 26) u90 90),Z1730,Z1730⟩,⟨(R Z2612 u116 116),Z6118,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3760,Z7057,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z843 65),Z4931,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1956,Z5468,Z1956,Z1956⟩,⟨Z2885,(R Z6526 u116 116),Z2885,Z2885⟩,⟨(R Z4028 u76 76),(R Z7234 u75 75),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4132 u84 84),(R (R Z7288 u75 75) u116 116),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),Z4985,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5507 u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2955 121),(R Z6666 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z267,Z4330,Z7565,Z267⟩,⟨(R u7 Z1148 7),(R (R Z5153 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2214,(R Z5775 u117 117),Z2214,Z2214⟩,⟨Z3372,(R Z6796 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z484,(R Z4711 u117 117),(R Z7840 u116 116),Z484⟩,⟨(R u30 (R (R Z1521 u26 26) u29 29) 30),Z5274,(R u30 (R (R Z1521 u26 26) u29 29) 30),(R u30 (R (R Z1521 u26 26) u29 29) 30)⟩,⟨(R Z2449 u109 109),(R (R Z5859 u117 117) u127 127),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3618,(R Z6913 u75 75),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z714 7),(R Z4862 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1787 u36 36),(R (R Z5384 u26 26) u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2665,Z6262,Z2665,Z2665⟩,⟨Z3821,(R Z7097 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z35,(R Z4184 u84 84),(R (R Z7360 u28 28) u116 116),Z35⟩,⟨Z973,Z5036,Z973,Z973⟩,⟨(R u104 Z2070 104),Z5638,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3030 57),Z6727,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4458,(R Z7596 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R (R Z5171 u84 84) u109 109) u127 127),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2249,(R (R Z5792 u109 109) u117 117),Z2249,Z2249⟩,⟨Z3422,Z6822,Z3422,Z3422⟩⟩,⟨⟨Z550,(R (R Z4750 u76 76) u127 127),Z550,Z550⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5303 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2493,(R Z5990 u28 28),Z2493,Z2493⟩,⟨Z3670,(R Z6949 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z770,(R (R Z4880 u76 76) u109 109),Z770,Z770⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5400 u26 26) u90 90),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2735,Z6358,Z2735,Z2735⟩,⟨Z3859,Z7160,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4276 u26 26) u90 90),(R Z7447 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z5077 u26 26) u84 84) u90 90),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u121 Z2119 121),(R Z5724 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3107,(R Z6748 u75 75),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z336 7),Z4584,(R Z7693 u28 28),(R u7 Z336 7)⟩,⟨Z1358,(R (R Z5188 u84 84) u117 117),Z1358,Z1358⟩,⟨(R u100 Z2279 100),Z5814,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3471,Z6850,Z3471,Z3471⟩⟩,⟨⟨(R u93 Z631 93),(R Z4773 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1695 65),(R (R Z5341 u26 26) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z6062 u28 28),Z2560,Z2560⟩,⟨Z3727,(R Z7036 u116 116),Z3727,Z3727⟩⟩,⟨⟨Z804,(R Z4901 u76 76),Z804,Z804⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5416 u26 26) u90 90) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2827,Z6446,Z2827,Z2827⟩,⟨(R Z3976 u76 76),(R Z7202 u75 75),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4297 u26 26) u90 90) u117 117),Z7500,(R Z164 u36 36)⟩,⟨Z1115,(R Z5120 u84 84),Z1115,Z1115⟩,⟨Z2177,Z5756,Z2177,Z2177⟩,⟨Z3319,Z6767,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z389 1),(R Z4639 u109 109),(R Z7753 u28 28),(R u1 Z389 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5206 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2394 126),Z5838,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3521,Z6886,Z3521,Z3521⟩⟩,⟨⟨Z683,(R (R (R Z4793 u26 26) u76 76) u90 90),Z683,Z683⟩,⟨(R Z1735 u36 36),(R (R Z5368 u26 26) u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2623,Z6138,Z2623,Z2623⟩,⟨Z3776,Z7064,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4941 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1962 104),Z5474,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z6554 u28 28),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨(R (R Z4036 u76 76) u117 117),(R (R Z7248 u28 28) u75 75),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4058 u26 26) u90 90),(R (R (R Z7255 u28 28) u75 75) u116 116),(R u1 Z4 1)⟩,⟨Z864,(R (R Z4946 u26 26) u90 90),Z864,Z864⟩,⟨Z1975,(R (R Z5484 u109 109) u117 117),Z1975,Z1975⟩,⟨(R u57 Z2939 57),(R Z6594 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4302 u26 26) u90 90),Z7515,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5138 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2187,(R Z5761 u109 109),Z2187,Z2187⟩,⟨Z3328,Z6776,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z421 65),(R Z4659 u117 117),(R (R Z7764 u28 28) u116 116),(R u65 Z421 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5238,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2405,Z5844,Z2405,Z2405⟩,⟨Z3547,(R Z6891 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z693,(R (R (R (R Z4798 u26 26) u76 76) u90 90) u127 127),Z693,Z693⟩,⟨Z1746,(R (R Z5373 u26 26) u90 90),Z1746,Z1746⟩,⟨Z2639,Z6166,Z2639,Z2639⟩,⟨Z3786,Z7076,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4156 u84 84),Z7294,(R u65 Z24 65)⟩,⟨Z940,Z5010,Z940,Z940⟩,⟨(R u71 Z2022 71),Z5608,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),(R Z6702 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z290,Z4352,Z7584,Z290⟩,⟨Z1197,(R Z5158 u84 84),Z1197,Z1197⟩,⟨Z2236,Z5780,Z2236,Z2236⟩,⟨Z3382,(R Z6804 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z491 u90 90),(R Z4730 u127 127),(R Z7852 u116 116),(R Z491 u90 90)⟩,⟨Z1578,Z5279,Z1578,Z1578⟩,⟨Z2454,(R Z5868 u127 127),Z2454,Z2454⟩,⟨Z3641,Z6925,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4867 u76 76) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1793 100),(R (R (R Z5389 u26 26) u90 90) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2673,Z6302,Z2673,Z2673⟩,⟨Z3827,Z7114,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4191 u26 26) u90 90),(R Z7409 u116 116),(R u1 Z40 1)⟩,⟨Z982,Z5049,Z982,Z982⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5708,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u121 Z3046 121),Z6733,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4527,Z7627,(R u71 Z319 71)⟩,⟨(R u57 Z1250 57),(R Z5176 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2261,Z5799,Z2261,Z2261⟩,⟨Z3430,Z6832,Z3430,Z3430⟩⟩,⟨⟨Z559,(R (R Z4758 u76 76) u84 84),Z559,Z559⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5316 u26 26) u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z6014,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3707,Z6976,Z3707,Z3707⟩⟩,⟨⟨Z779,(R Z4886 u76 76),Z779,Z779⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5405 u26 26) u90 90),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6386,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3866,(R Z7172 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4282 u26 26) u90 90) u109 109),(R Z7466 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1081 30),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2138,Z5740,Z2138,Z2138⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6753 u75 75),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4602,(R Z7732 u116 116),(R u71 Z361 71)⟩,⟨Z1369,(R (R Z5193 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2310,(R (R Z5819 u109 109) u117 117),Z2310,Z2310⟩,⟨Z3498,Z6866,Z3498,Z3498⟩⟩,⟨⟨Z654,(R Z4779 u76 76),Z654,Z654⟩,⟨(R u65 Z1704 65),(R (R Z5346 u26 26) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6086,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3737,(R Z7042 u75 75),Z3737,Z3737⟩⟩,⟨⟨(R Z810 u76 76),(R Z4916 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5435 u109 109),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2850,(R Z6494 u28 28),Z2850,Z2850⟩,⟨(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z7216 u75 75),(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4100,(R Z7268 u75 75),(R u1 Z12 1)⟩,⟨Z887,(R (R Z4950 u26 26) u90 90),Z887,Z887⟩,⟨(R u7 Z1993 7),Z5489,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z6626,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4307 u26 26) u90 90),(R Z7520 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5146 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,(R Z5766 u109 109),Z2194,Z2194⟩,⟨Z3341,(R Z6783 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z436 u75 75),Z4683,Z7816,(R Z436 u75 75)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5245,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2411,(R Z5851 u127 127),Z2411,Z2411⟩,⟨Z3572,Z6895,Z3572,Z3572⟩⟩,⟨⟨(R Z702 u94 94),(R Z4832 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1753 100),(R (R Z5377 u26 26) u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2658,(R (R Z6194 u28 28) u75 75),Z2658,Z2658⟩,⟨Z3799,Z7082,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4168 u84 84),Z7303,(R u65 Z28 65)⟩,⟨Z958,(R Z5021 u109 109),Z958,Z958⟩,⟨(R u104 Z2059 104),Z5619,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6715,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z295,Z4430,(R Z7588 u28 28),Z295⟩,⟨Z1205,(R Z5163 u84 84),Z1205,Z1205⟩,⟨(R Z2240 u75 75),(R Z5784 u117 117),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3388,(R Z6808 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z514,(R Z4740 u76 76),Z514,Z514⟩,⟨Z1585,(R Z5285 u109 109),Z1585,Z1585⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5872 u127 127),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3647,Z6933,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z740 71),(R Z4871 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1799 100),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2681,Z6322,Z2681,Z2681⟩,⟨Z3831,(R Z7133 u28 28),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4263 u26 26) u90 90),Z7420,(R u1 Z45 1)⟩,⟨(R Z992 u28 28),(R Z5062 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u57 Z2086 57),Z5715,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),(R Z6738 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4548,Z7631,(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R Z5181 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2268 u36 36),(R Z5803 u117 117),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3443,Z6838,Z3443,Z3443⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4762 u76 76) u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1659,(R (R Z5320 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z6030,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3713,(R Z6998 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z784,(R Z4891 u76 76),Z784,Z784⟩,⟨Z1879,(R (R Z5409 u26 26) u90 90),Z1879,Z1879⟩,⟨(R u126 Z2813 126),Z6402,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3881,(R Z7188 u75 75),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4287 u26 26) u90 90),(R Z7486 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R (R (R Z5086 u26 26) u84 84) u90 90),Z1103,Z1103⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5747 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6757 u75 75),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4614,(R Z7742 u28 28),(R u71 Z365 71)⟩,⟨(R Z1388 u75 75),(R (R Z5199 u26 26) u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5826 u109 109),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3505,Z6871,Z3505,Z3505⟩⟩,⟨⟨(R u30 Z664 30),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1718,(R (R Z5350 u26 26) u90 90),Z1718,Z1718⟩,⟨(R Z2608 u116 116),(R Z6102 u75 75),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3756,(R (R Z7051 u75 75) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z823 1),Z4926,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1952 104),(R Z5439 u117 117),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6510,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R Z4010 u76 76),(R Z7224 u75 75),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7280 u75 75),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4959,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5502 u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2951 121),(R Z6646 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z247,(R (R (R Z4311 u26 26) u90 90) u127 127),Z7554,Z247⟩,⟨(R u7 Z1143 7),(R Z5150 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2210,Z5772,Z2210,Z2210⟩,⟨Z3355,(R Z6791 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z462,(R Z4694 u117 117),Z7829,Z462⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5268,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2432,(R Z5856 u127 127),Z2432,Z2432⟩,⟨Z3610,Z6900,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z707 7),(R Z4857 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,(R (R (R Z5381 u26 26) u90 90) u127 127),Z1758,Z1758⟩,⟨(R Z2662 u116 116),(R (R Z6226 u75 75) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3805,Z7091,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4179 u84 84),(R Z7354 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5028 u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5632,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u57 Z3021 57),Z6720,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4443,(R Z7593 u28 28),(R u7 Z304 7)⟩,⟨Z1224,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1224,Z1224⟩,⟨Z2245,(R Z5789 u109 109),Z2245,Z2245⟩,⟨Z3415,Z6815,Z3415,Z3415⟩⟩,⟨⟨Z519,(R (R Z4747 u76 76) u117 117),Z519,Z519⟩,⟨(R u30 Z1608 30),(R (R Z5291 u109 109) u127 127),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u104 Z2485 104),Z5970,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3663,Z6942,Z3663,Z3663⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z4875 u76 76) u127 127),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u100 Z1846 100),(R (R Z5397 u26 26) u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2690 u36 36),Z6346,(R Z2690 u36 36),(R Z2690 u36 36)⟩,⟨Z3840,Z7154,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4272 u26 26) u90 90),(R Z7442 u116 116),(R u65 Z65 65)⟩,⟨(R Z1044 u29 29),(R Z5071 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2102 57),(R Z5721 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6744,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4570,(R Z7676 u116 116),(R (R u71 Z333 71) u87 87)⟩,⟨Z1341,(R Z5185 u84 84),Z1341,Z1341⟩,⟨(R u100 Z2273 100),(R Z5810 u127 127),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3452,(R Z6845 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z623 u29 29),(R (R (R Z4767 u76 76) u84 84) u127 127),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u65 Z1689 65),(R (R Z5324 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6050,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3719,(R Z7025 u116 116),Z3719,Z3719⟩⟩,⟨⟨Z798,(R (R Z4897 u76 76) u127 127),Z798,Z798⟩,⟨(R Z1919 u109 109),(R (R (R Z5413 u26 26) u90 90) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2821 u117 117),Z6426,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3885,(R Z7198 u75 75),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4294 u26 26) u90 90),Z7494,Z155⟩,⟨Z1109,(R Z5096 u84 84),Z1109,Z1109⟩,⟨Z2164,(R Z5753 u109 109),Z2164,Z2164⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6762 u75 75) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4623 u109 109),(R Z7750 u28 28),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1392 u75 75),(R (R Z5203 u26 26) u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u126 Z2390 126),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3512,(R Z6883 u116 116),Z3512,Z3512⟩⟩,⟨⟨Z679,(R (R (R Z4790 u26 26) u76 76) u90 90),Z679,Z679⟩,⟨Z1732,(R (R (R Z5365 u26 26) u90 90) u109 109),Z1732,Z1732⟩,⟨Z2613,Z6126,Z2613,Z2613⟩,⟨Z3762,(R Z7058 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z845 65),Z4934,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,Z5470,Z1957,Z1957⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z6534 u28 28),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨(R Z4030 u76 76),(R (R Z7238 u28 28) u75 75),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4138 u84 84),(R Z7289 u75 75),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4988,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R Z5508 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),Z6670,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z268,Z4334,(R Z7566 u116 116),Z268⟩,⟨(R u7 Z1149 7),(R Z5154 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2217,Z5776,Z2217,Z2217⟩,⟨Z3373,Z6799,Z3373,Z3373⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4714 u117 117),(R Z7842 u116 116),(R (R Z487 u76 76) u90 90)⟩,⟨Z1553,Z5275,Z1553,Z1553⟩,⟨(R (R Z2450 u109 109) u127 127),Z5860,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3620,(R (R Z6915 u75 75) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z716 7),(R Z4863 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1788 u36 36),(R (R Z5385 u26 26) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2667,Z6278,Z2667,Z2667⟩,⟨Z3823,Z7098,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4186 u84 84) u127 127),Z7367,(R u1 Z36 1)⟩,⟨Z974,Z5040,Z974,Z974⟩,⟨(R u104 Z2071 104),(R Z5639 u117 117),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3031 57),Z6728,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4459,(R Z7610 u116 116),(R u7 Z315 7)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5172 u84 84),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2252,(R Z5793 u109 109),Z2252,Z2252⟩,⟨Z3424,Z6823,Z3424,Z3424⟩⟩,⟨⟨Z551,(R (R Z4751 u76 76) u84 84),Z551,Z551⟩,⟨Z1637,(R Z5307 u117 117),Z1637,Z1637⟩,⟨(R u104 Z2495 104),Z5994,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3671,(R Z6957 u116 116),Z3671,Z3671⟩⟩,⟨⟨Z771,(R (R Z4881 u76 76) u109 109),Z771,Z771⟩,⟨(R u100 Z1853 100),(R (R Z5401 u26 26) u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2738,(R Z6362 u28 28),Z2738,Z2738⟩,⟨Z3860,Z7167,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4277 u26 26) u90 90),(R Z7449 u28 28),(R u65 Z69 65)⟩,⟨Z1076,(R (R (R Z5078 u26 26) u84 84) u90 90),Z1076,Z1076⟩,⟨(R u121 Z2123 121),(R Z5734 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6749 u75 75),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4587 u127 127),(R (R Z7695 u28 28) u116 116),(R u7 Z337 7)⟩,⟨(R Z1362 u28 28),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2280,(R Z5815 u127 127),Z2280,Z2280⟩,⟨Z3472,Z6853,Z3472,Z3472⟩⟩,⟨⟨(R u93 Z637 93),(R Z4774 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1698 65),(R (R Z5342 u26 26) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2570,Z6066,Z2570,Z2570⟩,⟨Z3729,(R Z7037 u75 75),Z3729,Z3729⟩⟩,⟨⟨(R Z805 u76 76),(R Z4904 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5417 u26 26) u90 90) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2830,Z6450,Z2830,Z2830⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7204 u75 75),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4298 u26 26) u90 90) u117 117),Z7501,(R Z165 u36 36)⟩,⟨Z1118,(R Z5121 u84 84),Z1118,Z1118⟩,⟨Z2180,(R Z5757 u117 117),Z2180,Z2180⟩,⟨Z3321,Z6768,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z392 1),(R Z4644 u109 109),(R Z7755 u28 28),(R u1 Z392 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5207 u26 26) u90 90) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2396 u109 109),(R Z5839 u117 117),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3522,Z6887,Z3522,Z3522⟩⟩,⟨⟨Z685,(R (R (R Z4794 u26 26) u76 76) u90 90),Z685,Z685⟩,⟨(R Z1736 u36 36),(R (R (R Z5369 u26 26) u90 90) u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2632,Z6142,Z2632,Z2632⟩,⟨Z3778,Z7068,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4942 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1963 104),Z5478,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 Z2907 104),(R Z6558 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R Z4038 u76 76),(R (R Z7250 u28 28) u75 75),(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4059 u26 26) u90 90),(R Z7258 u75 75),(R u1 Z5 1)⟩,⟨Z868,(R (R Z4947 u26 26) u90 90),Z868,Z868⟩,⟨Z1977,(R Z5485 u109 109),Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6614,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4303 u26 26) u90 90),Z7516,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5143 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2188,(R Z5763 u109 109),Z2188,Z2188⟩,⟨Z3333,Z6779,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z422 65),Z4663,(R Z7765 u28 28),(R u65 Z422 65)⟩,⟨(R u93 Z1484 93),Z5240,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2406,(R Z5846 u127 127),Z2406,Z2406⟩,⟨Z3548,Z6892,Z3548,Z3548⟩⟩,⟨⟨Z696,(R Z4806 u76 76),Z696,Z696⟩,⟨(R u100 Z1749 100),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2652,(R Z6178 u75 75),Z2652,Z2652⟩,⟨Z3787,Z7078,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4162 u84 84),(R Z7297 u28 28),(R u65 Z25 65)⟩,⟨Z941,Z5012,Z941,Z941⟩,⟨(R u71 Z2023 71),Z5615,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6710 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z291,Z4359,Z7585,Z291⟩,⟨Z1200,(R Z5159 u84 84),Z1200,Z1200⟩,⟨(R Z2237 u75 75),Z5781,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3384,Z6805,Z3384,Z3384⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4733 u76 76) u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1579 u29 29),Z5282,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2461,(R Z5869 u117 117),Z2461,Z2461⟩,⟨Z3642,Z6926,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4868 u76 76) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1794 100),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2675,Z6306,Z2675,Z2675⟩,⟨Z3828,(R Z7118 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4248,Z7412,(R u1 Z41 1)⟩,⟨Z983,(R Z5050 u127 127),Z983,Z983⟩,⟨(R u104 Z2076 104),Z5710,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z3047 121),Z6734,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4531,(R Z7628 u116 116),(R u71 Z320 71)⟩,⟨(R u57 Z1251 57),(R (R Z5177 u84 84) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2264 u36 36),Z5800,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3437,Z6835,Z3437,Z3437⟩⟩,⟨⟨Z561,(R (R Z4759 u76 76) u84 84),Z561,Z561⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5317 u26 26) u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z6018,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,(R Z6980 u116 116),Z3708,Z3708⟩⟩,⟨⟨Z780,(R Z4887 u76 76),Z780,Z780⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5406 u26 26) u90 90),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2745 u61 61),Z6390,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3868,(R Z7179 u75 75),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4283 u26 26) u90 90) u109 109),Z7476,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R (R Z5083 u26 26) u84 84) u90 90),Z1082,Z1082⟩,⟨Z2140,Z5741,Z2140,Z2140⟩,⟨(R u126 Z3204 126),(R (R Z6754 u28 28) u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4604,(R Z7734 u28 28),(R u71 Z362 71)⟩,⟨Z1372,(R (R Z5195 u26 26) u90 90),Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5820 u109 109),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3500,(R Z6867 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z657,(R Z4781 u76 76),Z657,Z657⟩,⟨Z1706,(R (R Z5347 u26 26) u90 90),Z1706,Z1706⟩,⟨(R (R Z2586 u54 54) u58 58),Z6090,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3738,(R (R Z7043 u28 28) u75 75),Z3738,Z3738⟩⟩,⟨⟨Z811,(R Z4919 u84 84),Z811,Z811⟩,⟨(R (R Z1949 u46 46) u54 54),Z5436,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6498,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R Z3990 u76 76),(R (R Z7217 u28 28) u75 75),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4104,(R (R Z7270 u75 75) u116 116),(R u1 Z13 1)⟩,⟨Z897,(R (R (R Z4951 u26 26) u90 90) u127 127),Z897,Z897⟩,⟨(R u7 Z1995 7),Z5491,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z6630,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4308 u26 26) u90 90),Z7521,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5147 u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,Z5768,Z2196,Z2196⟩,⟨Z3351,Z6786,Z3351,Z3351⟩⟩,⟨⟨Z440,Z4684,(R Z7817 u116 116),Z440⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5260 u109 109),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2413,(R Z5852 u127 127),Z2413,Z2413⟩,⟨Z3575,Z6897,Z3575,Z3575⟩⟩,⟨⟨(R Z703 u94 94),(R Z4835 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1754 100),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2659,(R Z6202 u75 75),Z2659,Z2659⟩,⟨Z3800,Z7084,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4170 u84 84),Z7309,(R u65 Z29 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5022,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5620,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z3018,Z6716,Z3018,Z3018⟩⟩,⟨⟨Z296,Z4434,(R Z7589 u28 28),Z296⟩,⟨Z1207,(R (R Z5164 u84 84) u127 127),Z1207,Z1207⟩,⟨(R Z2241 u75 75),(R (R Z5785 u117 117) u127 127),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3390,Z6811,Z3390,Z3390⟩⟩,⟨⟨Z515,(R Z4742 u76 76),Z515,Z515⟩,⟨(R u93 Z1591 93),(R Z5286 u109 109),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5954,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3649,(R Z6936 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4872 u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1805,(R (R (R Z5394 u26 26) u90 90) u109 109),Z1805,Z1805⟩,⟨Z2684,Z6326,Z2684,Z2684⟩,⟨Z3833,(R Z7134 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4269 u26 26) u90 90),(R Z7421 u116 116),(R u65 Z62 65)⟩,⟨(R Z994 u28 28),(R Z5063 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u57 Z2089 57),(R Z5716 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),Z6739,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4551 u127 127),(R Z7632 u116 116),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R (R Z5182 u84 84) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2269,Z5805,Z2269,Z2269⟩,⟨Z3445,(R Z6839 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z599,(R (R Z4763 u76 76) u84 84),Z599,Z599⟩,⟨(R u1 Z1663 1),(R (R Z5321 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6038,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3715,(R (R Z6999 u28 28) u116 116),Z3715,Z3715⟩⟩,⟨⟨Z787,(R Z4892 u76 76),Z787,Z787⟩,⟨Z1893,(R (R Z5410 u26 26) u90 90),Z1893,Z1893⟩,⟨(R u126 Z2815 126),(R Z6410 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3882,(R Z7189 u75 75),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4288 u26 26) u90 90),(R Z7488 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),Z1105,Z1105⟩,⟨(R Z2160 u58 58),(R Z5748 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3231,(R Z6758 u75 75),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z366 71),Z4616,(R Z7744 u28 28),(R u71 Z366 71)⟩,⟨Z1389,(R (R (R Z5200 u26 26) u90 90) u109 109),Z1389,Z1389⟩,⟨(R Z2321 u61 61),(R (R Z5827 u109 109) u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3506,Z6878,Z3506,Z3506⟩⟩,⟨⟨(R u30 Z666 30),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1720,(R (R (R Z5351 u26 26) u90 90) u127 127),Z1720,Z1720⟩,⟨(R Z2610 u116 116),Z6110,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3758,Z7054,Z3758,Z3758⟩⟩,⟨⟨(R u1 Z828 1),Z4927,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1953 104),(R Z5442 u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6518,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z4014 u76 76),(R (R Z7225 u75 75) u116 116),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4130 u84 84),(R (R Z7281 u75 75) u116 116),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),Z4960,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5503 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2952 121),Z6650,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z261,(R (R (R Z4312 u26 26) u90 90) u127 127),Z7561,Z261⟩,⟨(R u7 Z1145 7),(R Z5151 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,(R Z5773 u127 127),Z2212,Z2212⟩,⟨Z3357,Z6793,Z3357,Z3357⟩⟩,⟨⟨(R Z466 u26 26),(R Z4696 u117 117),(R Z7830 u116 116),(R Z466 u26 26)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5269 u109 109),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2434,(R Z5857 u117 117),Z2434,Z2434⟩,⟨Z3611,(R Z6904 u75 75),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z710 7),(R Z4859 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1763,(R (R (R Z5382 u26 26) u90 90) u109 109),Z1763,Z1763⟩,⟨(R Z2663 u116 116),Z6250,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3806,(R Z7093 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4180 u84 84),(R Z7358 u28 28),(R u65 Z33 65)⟩,⟨(R Z969 u87 87),(R Z5029 u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5636,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u57 Z3022 57),Z6724,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4446,(R Z7594 u28 28),(R u7 Z305 7)⟩,⟨Z1228,(R (R Z5169 u84 84) u109 109),Z1228,Z1228⟩,⟨Z2246,(R Z5790 u109 109),Z2246,Z2246⟩,⟨Z3417,(R Z6816 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z547,(R Z4748 u76 76),Z547,Z547⟩,⟨(R u30 Z1609 30),Z5296,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2487,Z5974,Z2487,Z2487⟩,⟨Z3666,Z6946,Z3666,Z3666⟩⟩,⟨⟨Z758,(R (R Z4876 u76 76) u109 109),Z758,Z758⟩,⟨(R u100 Z1848 100),(R (R Z5398 u26 26) u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2691 u36 36),Z6350,(R Z2691 u36 36),(R Z2691 u36 36)⟩,⟨Z3854,Z7155,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4274 u26 26) u90 90),(R Z7445 u28 28),(R u65 Z66 65)⟩,⟨Z1046,(R (R (R Z5073 u26 26) u84 84) u90 90),Z1046,Z1046⟩,⟨(R u121 Z2112 121),Z5722,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6745,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R Z4575 u117 117),(R Z7685 u116 116),Z334⟩,⟨Z1352,(R (R Z5186 u84 84) u127 127),Z1352,Z1352⟩,⟨Z2274,(R Z5811 u117 117),Z2274,Z2274⟩,⟨Z3469,(R (R Z6846 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4768 u26 26) u76 76) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1692 65),(R (R Z5325 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6054,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3722,Z7026,Z3722,Z3722⟩⟩,⟨⟨Z799,(R (R Z4899 u76 76) u117 117),Z799,Z799⟩,⟨(R Z1920 u117 117),(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,Z6434,Z2825,Z2825⟩,⟨Z3898,(R Z7199 u75 75),Z3898,Z3898⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4295 u26 26) u90 90),Z7497,Z162⟩,⟨Z1112,(R Z5097 u84 84),Z1112,Z1112⟩,⟨Z2166,Z5754,Z2166,Z2166⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6763 u75 75),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4627 u109 109),(R Z7751 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1393 u75 75),(R (R (R Z5204 u26 26) u90 90) u117 117),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 Z2391 126),(R (R Z5836 u109 109) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,(R Z6884 u75 75),Z3517,Z3517⟩⟩,⟨⟨Z680,(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),Z680,Z680⟩,⟨(R Z1733 u36 36),(R (R Z5366 u26 26) u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2619,(R Z6130 u28 28),Z2619,Z2619⟩,⟨Z3763,Z7061,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4937 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1959,(R Z5472 u127 127),Z1959,Z1959⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6538 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4032 u76 76),(R Z7244 u75 75),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4140 u84 84),(R (R Z7290 u75 75) u116 116),(R u65 Z21 65)⟩,⟨Z917,Z4989,Z917,Z917⟩,⟨(R u71 Z2018 71),(R Z5604 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),Z6690,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z269,Z4342,(R Z7568 u28 28),Z269⟩,⟨Z1182,(R Z5155 u84 84),Z1182,Z1182⟩,⟨Z2223,Z5777,Z2223,Z2223⟩,⟨Z3375,Z6800,Z3375,Z3375⟩⟩,⟨⟨(R Z488 u76 76),(R Z4716 u117 117),(R Z7849 u116 116),(R Z488 u76 76)⟩,⟨Z1560,(R Z5276 u127 127),Z1560,Z1560⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5862 u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3632,Z6918,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4864 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1789 u36 36),(R (R (R Z5386 u26 26) u90 90) u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2668,(R Z6286 u116 116),Z2668,Z2668⟩,⟨Z3824,Z7103,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4187 u84 84) u127 127),Z7398,(R u1 Z37 1)⟩,⟨Z976,(R Z5041 u127 127),Z976,Z976⟩,⟨(R u104 Z2072 104),Z5640,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z3032 57),(R Z6729 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4462,Z7614,(R u7 Z316 7)⟩,⟨(R Z1232 u87 87),(R Z5173 u84 84),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2254,(R Z5794 u109 109),Z2254,Z2254⟩,⟨Z3425,Z6825,Z3425,Z3425⟩⟩,⟨⟨Z553,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z553,Z553⟩,⟨Z1638,(R Z5308 u117 117),Z1638,Z1638⟩,⟨(R u104 Z2498 104),Z5998,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3672,Z6960,Z3672,Z3672⟩⟩,⟨⟨Z774,(R (R (R Z4882 u76 76) u109 109) u127 127),Z774,Z774⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R (R Z5402 u26 26) u90 90) u127 127),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6370,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3861,(R Z7168 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4278 u26 26) u90 90),(R Z7450 u28 28),(R u65 Z70 65)⟩,⟨Z1077,(R (R (R Z5079 u26 26) u84 84) u90 90),Z1077,Z1077⟩,⟨(R u121 Z2125 121),Z5735,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6750 u75 75),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4590 u109 109),(R Z7696 u28 28),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),(R Z5190 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u100 Z2282 100),(R Z5816 u127 127),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3473,(R Z6861 u116 116),Z3473,Z3473⟩⟩,⟨⟨(R Z647 u109 109),(R Z4775 u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1700 65),(R (R Z5343 u26 26) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z6070,Z2576,Z2576⟩,⟨Z3732,(R Z7038 u75 75),Z3732,Z3732⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4905 u26 26) u84 84) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1924,Z5432,Z1924,Z1924⟩,⟨Z2833,(R Z6454 u28 28),Z2833,Z2833⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7211 u75 75),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R (R Z4299 u26 26) u90 90) u117 117),(R Z7510 u116 116),(R Z166 u36 36)⟩,⟨Z1121,(R Z5122 u84 84),Z1121,Z1121⟩,⟨Z2183,Z5758,Z2183,Z2183⟩,⟨Z3322,Z6770,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4646 u109 109) u127 127),(R Z7756 u28 28),(R u1 Z398 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5218 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2401,Z5840,Z2401,Z2401⟩,⟨Z3524,Z6888,Z3524,Z3524⟩⟩,⟨⟨Z687,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),Z687,Z687⟩,⟨(R u100 Z1740 100),(R (R Z5370 u26 26) u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2634,Z6154,Z2634,Z2634⟩,⟨Z3780,Z7069,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4943 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1965 104),Z5479,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u104 Z2914 104),(R (R Z6562 u28 28) u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R Z4042 u76 76),(R (R Z7251 u28 28) u75 75),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4060 u26 26) u90 90),(R Z7261 u75 75),(R u1 Z6 1)⟩,⟨Z877,(R (R (R Z4948 u26 26) u90 90) u117 117),Z877,Z877⟩,⟨(R u7 Z1990 7),(R (R Z5487 u109 109) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z6618,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4304 u26 26) u90 90),Z7518,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5144 u84 84) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,(R (R Z5764 u109 109) u117 117),Z2189,Z2189⟩,⟨Z3335,Z6780,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z430 65),(R Z4670 u127 127),(R (R Z7766 u28 28) u116 116),(R u65 Z430 65)⟩,⟨(R u93 Z1487 93),(R Z5243 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2407,(R (R Z5849 u117 117) u127 127),Z2407,Z2407⟩,⟨Z3550,Z6893,Z3550,Z3550⟩⟩,⟨⟨(R Z699 u94 94),(R Z4828 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1750 100),(R (R Z5375 u26 26) u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2655,(R Z6182 u75 75),Z2655,Z2655⟩,⟨Z3789,Z7079,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4164 u84 84),Z7300,(R u65 Z26 65)⟩,⟨Z942,(R Z5013 u109 109),Z942,Z942⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z5617 u109 109),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6713,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z293,(R Z4366 u127 127),(R Z7586 u116 116),Z293⟩,⟨Z1201,(R Z5160 u84 84),Z1201,Z1201⟩,⟨(R Z2238 u75 75),(R Z5782 u127 127),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3385,Z6806,Z3385,Z3385⟩⟩,⟨⟨Z499,(R Z4734 u76 76),Z499,Z499⟩,⟨(R u93 Z1580 93),Z5283,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z5870 u117 117) u127 127),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3644,Z6928,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z733 71),(R Z4869 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1796 100),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2677,(R Z6310 u28 28),Z2677,Z2677⟩,⟨Z3829,Z7124,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4254 u26 26) u90 90),(R Z7413 u28 28),(R u1 Z42 1)⟩,⟨Z986,(R (R (R Z5057 u26 26) u84 84) u90 90),Z986,Z986⟩,⟨(R u104 Z2080 104),Z5711,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u121 Z3048 121),Z6735,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4539 u117 117),Z7629,(R u71 Z322 71)⟩,⟨(R (R Z1256 u26 26) u29 29),(R Z5178 u84 84),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R Z2266 u36 36),(R Z5801 u127 127),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3439,Z6836,Z3439,Z3439⟩⟩,⟨⟨Z564,(R (R (R Z4760 u76 76) u84 84) u109 109),Z564,Z564⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5318 u26 26) u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2515 57),(R Z6022 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3710,Z6986,Z3710,Z3710⟩⟩,⟨⟨Z782,(R (R Z4888 u76 76) u127 127),Z782,Z782⟩,⟨Z1871,(R (R (R Z5407 u26 26) u90 90) u127 127),Z1871,Z1871⟩,⟨(R u126 Z2809 126),(R Z6394 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3875,(R Z7184 u75 75),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4284 u26 26) u90 90) u109 109),Z7483,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1087 30),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2151,(R Z5742 u127 127),Z2151,Z2151⟩,⟨(R u126 Z3205 126),(R Z6755 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4607 u117 117),(R Z7737 u28 28),(R u71 Z363 71)⟩,⟨Z1376,(R (R Z5197 u26 26) u90 90),Z1376,Z1376⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5821 u109 109),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3501,Z6868,Z3501,Z3501⟩⟩,⟨⟨(R u30 Z658 30),(R Z4782 u76 76),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1712,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1712,Z1712⟩,⟨Z2605,(R Z6094 u116 116),Z2605,Z2605⟩,⟨Z3739,(R Z7049 u75 75),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4920 u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5437,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6502,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨(R Z3998 u76 76),(R Z7220 u75 75),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4124 u84 84),(R Z7274 u75 75),(R u1 Z14 1)⟩,⟨Z909,Z4956,Z909,Z909⟩,⟨(R u7 Z1996 7),(R Z5493 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6638,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4309 u26 26) u90 90) u127 127),(R Z7527 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5148 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,Z5769,Z2198,Z2198⟩,⟨Z3352,Z6789,Z3352,Z3352⟩⟩,⟨⟨Z453,Z4688,Z7827,Z453⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5265,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2420,Z5854,Z2420,Z2420⟩,⟨Z3603,Z6898,Z3603,Z3603⟩⟩,⟨⟨(R Z704 u94 94),(R Z4836 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1755,(R (R Z5379 u26 26) u90 90),Z1755,Z1755⟩,⟨(R Z2660 u116 116),(R Z6206 u75 75),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3801,Z7086,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4172 u84 84),(R Z7322 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5023,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5622,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u57 Z3019 57),Z6717,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z297,(R Z4438 u109 109),(R Z7590 u28 28),Z297⟩,⟨Z1222,(R (R Z5166 u84 84) u109 109),Z1222,Z1222⟩,⟨Z2242,Z5786,Z2242,Z2242⟩,⟨Z3412,Z6812,Z3412,Z3412⟩⟩,⟨⟨Z517,(R (R Z4743 u76 76) u109 109),Z517,Z517⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5287 u109 109),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u104 Z2482 104),Z5958,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3651,Z6939,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z746 71),(R Z4873 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1817,(R (R (R Z5395 u26 26) u90 90) u109 109),Z1817,Z1817⟩,⟨(R Z2687 u36 36),Z6334,(R Z2687 u36 36),(R Z2687 u36 36)⟩,⟨Z3835,(R (R Z7135 u28 28) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4270 u26 26) u90 90),Z7440,(R u65 Z63 65)⟩,⟨(R Z995 u28 28),(R Z5064 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u57 Z2091 57),Z5718,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3071,Z6741,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),Z4554,(R Z7641 u116 116),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5183 u84 84) u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u100 Z2270 100),(R Z5806 u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3446,(R Z6841 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1666 1),(R (R Z5322 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z6042,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3716,Z7003,Z3716,Z3716⟩⟩,⟨⟨Z788,(R Z4895 u76 76),Z788,Z788⟩,⟨Z1894,(R (R (R Z5411 u26 26) u90 90) u127 127),Z1894,Z1894⟩,⟨(R u126 Z2816 126),Z6418,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3883,(R (R Z7192 u28 28) u75 75),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4290 u26 26) u90 90),Z7490,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1106,(R Z5092 u84 84),Z1106,Z1106⟩,⟨(R (R Z2161 u46 46) u58 58),Z5750,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6760 u75 75),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4618 u127 127),(R Z7745 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1390 u75 75),(R (R Z5201 u26 26) u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u126 Z2386 126),(R (R Z5831 u109 109) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3508,(R Z6879 u116 116),Z3508,Z3508⟩⟩,⟨⟨(R u30 Z669 30),(R (R (R Z4788 u26 26) u76 76) u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1729,(R (R Z5363 u26 26) u90 90),Z1729,Z1729⟩,⟨Z2611,Z6114,Z2611,Z2611⟩,⟨Z3759,Z7055,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z840 65),Z4930,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1954 104),Z5461,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2878,Z6522,Z2878,Z2878⟩,⟨(R Z4026 u76 76),(R Z7226 u75 75),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4131 u84 84),(R Z7287 u75 75),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4984,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5505 u117 117) u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2953 121),Z6658,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z266,Z4318,(R Z7562 u116 116),Z266⟩,⟨(R u7 Z1146 7),(R Z5152 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2213,Z5774,Z2213,Z2213⟩,⟨Z3359,Z6795,Z3359,Z3359⟩⟩,⟨⟨Z473,Z4704,Z7831,Z473⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5270,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5858 u117 117),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3613,(R Z6911 u75 75),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z713 7),(R Z4861 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,(R (R Z5383 u26 26) u90 90),Z1765,Z1765⟩,⟨(R Z2664 u116 116),(R Z6254 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3808,Z7096,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4182 u84 84),(R Z7359 u28 28),(R u65 Z34 65)⟩,⟨Z971,(R (R Z5035 u109 109) u127 127),Z971,Z971⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z5637 u127 127),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u57 Z3029 57),Z6725,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4450,(R (R Z7595 u28 28) u116 116),(R u7 Z306 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5170 u84 84) u109 109),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2248,(R Z5791 u109 109),Z2248,Z2248⟩,⟨Z3420,Z6817,Z3420,Z3420⟩⟩,⟨⟨Z548,(R Z4749 u76 76),Z548,Z548⟩,⟨Z1614,(R Z5297 u127 127),Z1614,Z1614⟩,⟨(R u104 Z2489 104),Z5986,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3668,Z6948,Z3668,Z3668⟩⟩,⟨⟨Z765,(R (R (R Z4879 u76 76) u109 109) u117 117),Z765,Z765⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2731,Z6354,Z2731,Z2731⟩,⟨Z3858,(R Z7156 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4275 u26 26) u90 90),(R Z7446 u28 28),(R u65 Z67 65)⟩,⟨(R u93 Z1054 93),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2117 121),Z5723,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6746 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4579,(R Z7690 u28 28),(R u7 Z335 7)⟩,⟨Z1353,(R (R Z5187 u84 84) u117 117),Z1353,Z1353⟩,⟨(R u100 Z2276 100),(R Z5812 u117 117),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3470,(R Z6847 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u93 Z628 93),(R Z4771 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1694 65),(R (R (R Z5326 u26 26) u90 90) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u117 117),Z6058,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3725,(R Z7032 u116 116),Z3725,Z3725⟩⟩,⟨⟨Z800,(R (R (R Z4900 u76 76) u117 117) u127 127),Z800,Z800⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5415 u26 26) u90 90),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2826,(R Z6442 u116 116),Z2826,Z2826⟩,⟨(R Z3974 u76 76),(R (R Z7200 u75 75) u116 116),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4296 u26 26) u90 90),(R Z7499 u116 116),(R Z163 u36 36)⟩,⟨Z1114,(R Z5118 u84 84),Z1114,Z1114⟩,⟨Z2171,Z5755,Z2171,Z2171⟩,⟨Z3318,Z6764,Z3318,Z3318⟩⟩,⟨⟨Z387,(R (R Z4635 u109 109) u117 117),(R (R Z7752 u28 28) u116 116),Z387⟩,⟨Z1427,(R (R Z5205 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u126 Z2393 126),(R (R Z5837 u109 109) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,Z6885,Z3519,Z3519⟩⟩,⟨⟨Z682,(R (R (R Z4792 u26 26) u76 76) u90 90),Z682,Z682⟩,⟨(R Z1734 u36 36),(R (R Z5367 u26 26) u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2620,Z6134,Z2620,Z2620⟩,⟨Z3775,Z7062,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4939 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1960,(R Z5473 u109 109),Z1960,Z1960⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z6546 u28 28),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨(R (R Z4034 u76 76) u117 117),(R (R Z7246 u75 75) u116 116),(R (R Z4034 u76 76) u117 117),(R (R Z4034 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4150 u84 84),(R (R Z7292 u75 75) u116 116),(R u65 Z22 65)⟩,⟨Z926,(R Z4990 u127 127),Z926,Z926⟩,⟨(R u71 Z2019 71),Z5605,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),(R Z6694 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z270,Z4343,(R Z7578 u28 28),Z270⟩,⟨Z1193,(R (R Z5156 u84 84) u127 127),Z1193,Z1193⟩,⟨Z2226,(R Z5778 u127 127),Z2226,Z2226⟩,⟨Z3376,Z6802,Z3376,Z3376⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4719 u117 117) u127 127),Z7850,(R (R Z489 u76 76) u90 90)⟩,⟨Z1563,(R Z5277 u109 109),Z1563,Z1563⟩,⟨(R Z2452 u127 127),(R Z5864 u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3633,Z6919,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z720 7),(R Z4865 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1790 u36 36),(R (R Z5387 u26 26) u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2670,Z6294,Z2670,Z2670⟩,⟨Z3825,Z7104,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4189 u26 26) u90 90),(R Z7401 u28 28),(R u1 Z38 1)⟩,⟨Z977,Z5042,Z977,Z977⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5641,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u57 Z3033 57),(R Z6731 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4466 u127 127),Z7615,(R u7 Z317 7)⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R Z5174 u84 84) u117 117),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2255,Z5796,Z2255,Z2255⟩,⟨Z3427,Z6826,Z3427,Z3427⟩⟩,⟨⟨Z555,(R (R Z4755 u76 76) u84 84),Z555,Z555⟩,⟨Z1640,Z5310,Z1640,Z1640⟩,⟨(R Z2503 u128 128),Z6002,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3675,(R Z6961 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z776,(R Z4883 u76 76),Z776,Z776⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5403 u26 26) u90 90),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6374,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3862,Z7169,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4279 u26 26) u90 90),(R (R Z7451 u28 28) u116 116),(R u65 Z71 65)⟩,⟨(R u30 Z1078 30),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2131 u109 109),Z5736,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z3120 u128 128),(R Z6751 u75 75),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4598,Z7727,(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R (R Z5191 u84 84) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u100 Z2285 100),(R Z5817 u109 109),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3489,Z6863,Z3489,Z3489⟩⟩,⟨⟨Z652,(R Z4777 u76 76),Z652,Z652⟩,⟨(R u65 Z1701 65),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6074,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3733,(R Z7039 u75 75),Z3733,Z3733⟩⟩,⟨⟨(R Z807 u76 76),(R Z4908 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1931,Z5433,Z1931,Z1931⟩,⟨Z2836,Z6478,Z2836,Z2836⟩,⟨(R (R (R Z3985 u26 26) u76 76) u90 90),(R Z7212 u75 75),(R (R (R Z3985 u26 26) u76 76) u90 90),(R (R (R Z3985 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7512 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1123 u94 94),(R Z5125 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2185,Z5759,Z2185,Z2185⟩,⟨Z3323,Z6772,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4647 u109 109) u127 127),(R (R Z7757 u28 28) u116 116),(R u1 Z404 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5219,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2402,Z5841,Z2402,Z2402⟩,⟨Z3545,Z6889,Z3545,Z3545⟩⟩,⟨⟨Z689,(R (R (R Z4796 u26 26) u76 76) u90 90),Z689,Z689⟩,⟨(R u100 Z1741 100),(R (R Z5371 u26 26) u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2635,Z6158,Z2635,Z2635⟩,⟨Z3782,(R Z7072 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4944 u26 26) u90 90) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1966 104),(R Z5482 u109 109),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2920 104),Z6570,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R (R Z4046 u76 76) u127 127),(R (R Z7253 u28 28) u75 75),(R (R Z4046 u76 76) u127 127),(R (R Z4046 u76 76) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39073 ok39073)
