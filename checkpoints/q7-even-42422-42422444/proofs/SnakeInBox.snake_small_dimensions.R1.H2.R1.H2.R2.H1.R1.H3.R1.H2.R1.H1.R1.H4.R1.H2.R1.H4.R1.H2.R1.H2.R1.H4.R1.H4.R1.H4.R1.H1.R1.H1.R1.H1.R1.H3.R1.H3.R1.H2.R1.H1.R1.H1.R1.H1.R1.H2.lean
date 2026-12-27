import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s23971 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123157516910646) (lf 57349) (lf 57349)) (node (lf 62126769446953) (lf 1035944470984310868) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711950553) (lf 9127067656) (lf 16711950553) (lf 16711950553)) (lf 3342681)) (node (node (lf 112711552966797) (lf 14362165334) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477601) (lf 16845438984) (lf 4362477601) (lf 4362477601)) (node (lf 135805189808295) (lf 122055857782806) (lf 135805189808295) (lf 135805189808295)) (lf 737291)) (node (node (lf 50031738740763) (lf 1008906380545622070) (lf 50031738740763) (lf 50031738740763)) (node (lf 126458200121538) (lf 1130525562596212762) (lf 126458200121538) (lf 126458200121538)) (node (lf 8523800679) (lf 8781623061066245931070) (lf 8523800679) (lf 8523800679)) (lf 8412670146501176623132)) (node (node (lf 55528357437477) (lf 8486457142587358347328) (lf 55528357437477) (lf 55528357437477)) (node (lf 14430134467) (lf 1103490772168654896) (lf 14430134467) (lf 14430134467)) (lf 3227925) (lf 131948912394280))) (node (node (node (lf 1089541) (lf 16107044922) (lf 1089541) (lf 1089541)) (node (lf 1499191) (lf 117656200757334) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 6124985642184786214924) (lf 69825498701915) (lf 69825498701915)) (lf 3457381)) (node (node (lf 1543675923) (lf 126459138850916) (lf 1543675923) (lf 1543675923)) (node (lf 15235342531) (lf 1130512367516958732) (lf 15235342531) (lf 15235342531)) (node (lf 15906676909) (lf 13153894432) (lf 15906676909) (lf 15906676909)) (lf 1117015860944044043)) (node (node (lf 18143888187405) (lf 105560230330426) (lf 18143888187405) (lf 18143888187405)) (node (lf 972888033719779464) (lf 134704670638112) (lf 972888033719779464) (lf 972888033719779464)) (lf 25233924184) (lf 13422362664)) (node (node (lf 10847144912192639614982) (lf 1008911878103760960) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9003002018649834291348) (lf 138003608961118) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293473) (lf 11543593004))) (node (node (node (lf 13221601413) (lf 116561655005256) (lf 13221601413) (lf 13221601413)) (node (lf 9076626847213796245654) (lf 1035953267077333092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457315872) (lf 96766418878476) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3441009)) (node (node (lf 10537312389) (lf 918834384642457654) (lf 10537312389) (lf 10537312389)) (node (lf 97926681115941660810297348) (lf 1103490770289606676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 24696987758) (lf 104464745218086) (lf 24696987758) (lf 24696987758)) (lf 105563585773596)) (node (node (lf 4228112411) (lf 7114276922) (lf 4228112411) (lf 4228112411)) (node (lf 1495237412451287052) (lf 16443015204) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3162371) (lf 6040272936)) (node (node (lf 11611234467) (lf 8265105225299742343240) (lf 11611234467) (lf 11611234467)) (node (lf 9076798002144061472918) (lf 16443277380) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211569) (lf 1035922479140782124))) (node (node (node (lf 9740205152083120300038) (lf 131955086458956) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 532509) (lf 137997836353544) (lf 532509) (lf 532509)) (node (lf 1876069) (lf 8781541973183208931348) (lf 1876069) (lf 1876069)) (lf 3359103)) (node (node (lf 12416376981) (lf 8265006136212335362102) (lf 12416376981) (lf 12416376981)) (node (lf 8412670170696942895236) (lf 1130512368188047382) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2023651) (lf 118759067680816) (lf 2023651) (lf 2023651)) (lf 918820090991296540)) (node (node (lf 2617548835) (lf 900825484630753344) (lf 2617548835) (lf 2617548835)) (node (lf 16175079629) (lf 1130534359494672422) (lf 16175079629) (lf 16175079629)) (lf 3227913) (lf 1117004865827602472)) (node (node (lf 1062946280693907596) (lf 1026932873683042380) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709622509781) (lf 16443441240) (lf 123709622509781) (lf 123709622509781)) (lf 3260743) (lf 1035922479141044268)))) (node (node (node (node (lf 286727) (lf 131953610063926) (lf 286727) (lf 286727)) (node (lf 11216124835161333661712) (lf 9150666041026793046100) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 52232909840411) (lf 855785093397463048) (lf 52232909840411) (lf 52232909840411)) (lf 3490139)) (node (node (lf 112161730035853) (lf 15033172058) (lf 112161730035853) (lf 112161730035853)) (node (lf 12953567408) (lf 1130485979237498892) (lf 12953567408) (lf 12953567408)) (node (lf 1108012517094375590) (lf 747682203089240090) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1032199)) (node (node (lf 85232590957989897477251082) (lf 1035927978309894198) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 48933166964745) (lf 134701180551200) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798647) (lf 8781541999571487998020) (lf 7986798647) (lf 7986798647)) (lf 1008892084881145884)) (node (node (lf 94569074278532) (lf 8265105220901695832128) (lf 94569074278532) (lf 94569074278532)) (node (lf 1531272257522516036) (lf 1103500667773452336) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227927) (lf 131949851967528))) (node (node (node (lf 4630585349) (lf 112163071557696) (lf 4630585349) (lf 4630585349)) (node (lf 65425170161703) (lf 125352782102618) (lf 65425170161703) (lf 65425170161703)) (node (lf 69825364451415) (lf 6051225687487578062860) (lf 69825364451415) (lf 69825364451415)) (lf 3408231)) (node (node (lf 10403094675) (lf 15301853284) (lf 10403094675) (lf 10403094675)) (node (lf 42336097181763) (lf 16442818572) (lf 42336097181763) (lf 42336097181763)) (node (lf 69826572574827) (lf 1071975465952673824) (lf 69826572574827) (lf 69826572574827)) (lf 94568469331996)) (node (node (lf 121506572230797) (lf 109957203165242) (lf 121506572230797) (lf 121506572230797)) (node (lf 58829979639883) (lf 2056224) (lf 58829979639883) (lf 58829979639883)) (lf 1121531563521802424) (lf 737320)) (node (node (lf 22542605918217) (lf 1035933475868033088) (lf 22542605918217) (lf 22542605918217)) (node (lf 48934106488855) (lf 1130512370872401982) (lf 48934106488855) (lf 48934106488855)) (lf 3227943) (lf 819749694074175532))) (node (node (node (lf 7231862348606289805445) (lf 125357748158536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16711622839) (lf 1080990361923174502) (lf 16711622839) (lf 16711622839)) (node (lf 15101305049) (lf 82473304375316) (lf 15101305049) (lf 15101305049)) (lf 3391859)) (node (node (lf 1237015) (lf 1008906378532044854) (lf 1237015) (lf 1237015)) (node (lf 117111747322053) (lf 1130525562193559572) (lf 117111747322053) (lf 117111747322053)) (node (lf 132507124990128) (lf 130853024677926) (lf 132507124990128) (lf 132507124990128)) (lf 117658213859356)) (node (node (lf 6375858207) (lf 123153758814266) (lf 6375858207) (lf 6375858207)) (node (lf 112713566560397) (lf 1130500274633703462) (lf 112713566560397) (lf 112713566560397)) (lf 3227907) (lf 8456192040)) (node (node (lf 3288703019) (lf 109959619231816) (lf 3288703019) (lf 3288703019)) (node (lf 48934106603593) (lf 1130514570432561222) (lf 48934106603593) (lf 48934106603593)) (lf 3424567) (lf 7822284272944942678060))) (node (node (node (lf 221195) (lf 14227816532) (lf 221195) (lf 221195)) (node (lf 69823350956091) (lf 1130496974085505032) (lf 69823350956091) (lf 69823350956091)) (node (lf 125909316706469) (lf 96767089967126) (lf 125909316706469) (lf 125909316706469)) (lf 3473791)) (node (node (lf 14564139159) (lf 9150449851752004452406) (lf 14564139159) (lf 14564139159)) (node (lf 56630687899719) (lf 16845553686) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056371) (lf 12752191550) (lf 2056371) (lf 2056371)) (lf 85769020981276)) (node (node (lf 6644097059) (lf 8855337980866691924032) (lf 6644097059) (lf 6644097059)) (node (lf 16107798728) (lf 1130511270018580522) (lf 16107798728) (lf 16107798728)) (lf 3178765) (lf 1035945568885194792)) (node (node (lf 1450151) (lf 963886874530332756) (lf 1450151) (lf 1450151)) (node (lf 136904298930391) (lf 16846143582) (lf 136904298930391) (lf 136904298930391)) (lf 3195211) (lf 1035922479409578028)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13690830906) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174817457) (lf 1117010363385856086) (lf 16174817457) (lf 16174817457)) (node (lf 1558295504352788506) (lf 108860778528776) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375457)) (node (node (lf 9961593097067841011718) (lf 16643981402) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 5033730115) (lf 1130493675819008012) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098570) (lf 12349292570) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 7114014727)) (node (node (lf 10470252690) (lf 900825483422728250) (lf 10470252690) (lf 10470252690)) (node (lf 13490512069) (lf 134701985955872) (lf 13490512069) (lf 13490512069)) (node (lf 16712130743) (lf 8781623065464292442182) (lf 16712130743) (lf 16712130743)) (lf 1035913683316555804)) (node (node (lf 1026915284114751620) (lf 9150548936441364922432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1531272257522401300) (lf 16845766704) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3162395) (lf 109962706092076))) (node (node (node (lf 4630683653) (lf 123158187999296) (lf 4630683653) (lf 4630683653)) (node (lf 101717107957911) (lf 131948912394330) (lf 101717107957911) (lf 101717107957911)) (node (lf 105785658223678075989245982) (lf 738667307118886924) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3359083)) (node (node (lf 7748434236364146507923) (lf 15436071014) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 46734412161093) (lf 137998641659924) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438324327) (lf 12349374500) (lf 69826438324327) (lf 69826438324327)) (lf 7822194192156302082076)) (node (node (lf 120956816408716) (lf 1035940071326974010) (lf 120956816408716) (lf 120956816408716)) (node (lf 99740291233317385788735498) (lf 1130496975964553252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007277) (lf 868392)) (node (node (lf 1333088032240467976) (lf 1080969472141819968) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 122610110881991) (lf 16443228222) (lf 122610110881991) (lf 122610110881991)) (lf 3408169) (lf 8264961094718503436332))) (node (node (node (lf 581639) (lf 136352864600136) (lf 581639) (lf 581639)) (node (lf 4228341787) (lf 1117019159881777254) (lf 4228341787) (lf 4228341787)) (node (lf 7181475939) (lf 7305604288900155785236) (lf 7181475939) (lf 7181475939)) (lf 3424633)) (node (node (lf 10256777044239291965446) (lf 1080963973643714614) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 125907571875973) (lf 1130488178931875862) (lf 125907571875973) (lf 125907571875973)) (node (lf 811059) (lf 8781623050071129653290) (lf 811059) (lf 811059)) (lf 126454307012636)) (node (node (lf 53330676293649) (lf 126452293746746) (lf 53330676293649) (lf 53330676293649)) (node (lf 5302214727) (lf 1130512369261789222) (lf 5302214727) (lf 5302214727)) (lf 3318163) (lf 918844280247222312)) (node (node (lf 97318390292645) (lf 1035937872572366920) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426882121) (lf 16443293766) (lf 66526426882121) (lf 66526426882121)) (lf 3309887) (lf 918828890439909420))) (node (node (node (lf 24740152582149) (lf 14227947604) (lf 24740152582149) (lf 24740152582149)) (node (lf 11732696719620923932702) (lf 1130507969201946632) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 9003074083391570215076) (lf 7969849206241004863510) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 94560953106439)) (node (node (lf 101165137297544) (lf 900819988146356278) (lf 101165137297544) (lf 101165137297544)) (node (lf 98531217821735768159698950) (lf 1130494776270176282) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040053) (lf 13557497930) (lf 2040053) (lf 2040053)) (lf 7822284264148849655836)) (node (node (lf 12013838499) (lf 7896125303430559924288) (lf 12013838499) (lf 12013838499)) (node (lf 5839167571) (lf 1130525563669954602) (lf 5839167571) (lf 5839167571)) (lf 3162383) (lf 131948912263208)) (node (node (lf 1564843) (lf 1008922871206723668) (lf 1564843) (lf 1564843)) (node (lf 16711885015) (lf 5460866824533992112136) (lf 16711885015) (lf 16711885015)) (lf 3375445) (lf 94566456573996)))) (node (node (node (node (lf 1335443) (lf 15033172026) (lf 1335443) (lf 1335443)) (node (lf 3691405347) (lf 1026938369899003990) (lf 3691405347) (lf 3691405347)) (node (lf 14832803997) (lf 118756383326216) (lf 14832803997) (lf 14832803997)) (lf 3514795)) (node (node (lf 2214731785) (lf 15033253984) (lf 2214731785) (lf 2214731785)) (node (lf 14161584323) (lf 1103478675124649996) (lf 14161584323) (lf 14161584323)) (node (lf 16175177957) (lf 882802288551657504) (lf 16175177957) (lf 16175177957)) (lf 918839882200645643)) (node (node (lf 18143888236557) (lf 105559156588602) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564270277) (lf 134703328296992) (lf 14564270277) (lf 14564270277)) (node (lf 2039929) (lf 130856782774366) (lf 2039929) (lf 2039929)) (lf 94565113888808)) (node (node (lf 56628540153895) (lf 105561572720704) (lf 56628540153895) (lf 56628540153895)) (node (lf 9003002018649834406084) (lf 134703463465030) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178785) (lf 11543461932))) (node (node (node (lf 11074084997) (lf 131954281152576) (lf 11074084997) (lf 11074084997)) (node (lf 135802102669479) (lf 1026943868799320160) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827030) (lf 891789696731185164) (lf 1827030) (lf 1827030)) (lf 3285391)) (node (node (lf 1243039678052057092) (lf 136355548954736) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 55531042086981) (lf 1103478675661520916) (lf 55531042086981) (lf 55531042086981)) (node (lf 13503584177088541540430) (lf 130852890460196) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 8855211860285916020764)) (node (node (lf 2214846487) (lf 116556688949306) (lf 2214846487) (lf 2214846487)) (node (lf 1679437) (lf 1130507971080994852) (lf 1679437) (lf 1679437)) (lf 69826438225983) (lf 100059450884136)) (node (node (lf 10994520700901422022666) (lf 7896161336625625464904) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 9076798002144061571270) (lf 1130512371275055172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195179) (lf 819749698637578284))) (node (node (node (lf 9740061023700435124228) (lf 123158993305676) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 532539) (lf 1130480481410842632) (lf 532539) (lf 532539)) (node (lf 15369789603) (lf 891794094777696276) (lf 15369789603) (lf 15369789603)) (lf 3539321)) (node (node (lf 14429905047) (lf 7527136373262611120182) (lf 14429905047) (lf 14429905047)) (node (lf 125908377182341) (lf 1130496975025029142) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007267) (lf 107763951239216) (lf 2007267) (lf 2007267)) (lf 10470015004)) (node (node (lf 87046201075363972919820304) (lf 136347898544186) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7449731143) (lf 1130522264866586662) (lf 7449731143) (lf 7449731143)) (lf 3547567) (lf 1117002666804314152)) (node (node (lf 130304007577741) (lf 109959619362888) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769417) (lf 1130525565817438282) (lf 66526963769417) (lf 66526963769417)) (lf 3195205) (lf 963864884297777196))) (node (node (node (lf 81000834017446539126980612) (lf 14362034262) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1581121) (lf 1130514566271811592) (lf 1581121) (lf 1581121)) (node (lf 65427854647335) (lf 8781541974282720559126) (lf 65427854647335) (lf 65427854647335)) (lf 12885426187)) (node (node (lf 118759605043336) (lf 963870384271835190) (lf 118759605043336) (lf 118759605043336)) (node (lf 117661167575234) (lf 1130507970409906202) (lf 117661167575234) (lf 117661167575234)) (node (lf 8523817079) (lf 8781532989073698357310) (lf 8523817079) (lf 8523817079)) (lf 864776898818342940)) (node (node (lf 12013887651) (lf 918839885556187200) (lf 12013887651) (lf 12013887651)) (node (lf 6107586579) (lf 138001058758704) (lf 6107586579) (lf 6107586579)) (lf 3293455) (lf 1080987063388209192)) (node (node (lf 1958079) (lf 9150611997831264501844) (lf 1958079) (lf 1958079)) (node (lf 136903762026697) (lf 666607513789169672) (lf 136903762026697) (lf 136903762026697)) (lf 3490133) (lf 109963377180726))))) (node (node (node (node (node (lf 155653) (lf 125356540198966) (lf 155653) (lf 155653)) (node (lf 62125695639569) (lf 1080980466318524500) (lf 62125695639569) (lf 62125695639569)) (node (lf 16711885001) (lf 90169080578056) (lf 16711885001) (lf 16711885001)) (lf 3391835)) (node (node (lf 94568470126724) (lf 131955757547606) (lf 94568470126724) (lf 94568470126724)) (node (lf 106115691389105) (lf 1130534357481406472) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720846534) (lf 8781650060673777647638) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 15301640203)) (node (node (lf 50031738707987) (lf 1026920779055136822) (lf 50031738707987) (lf 50031738707987)) (node (lf 1646665) (lf 16442933274) (lf 1646665) (lf 1646665)) (node (lf 8523800663) (lf 122058542137406) (lf 8523800663) (lf 8523800663)) (lf 963856088204754972)) (node (node (lf 10773348923200854310916) (lf 8855392024062220468288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430134419) (lf 1130512369932877872) (lf 14430134419) (lf 14430134419)) (lf 3277077) (lf 136347495776296))) (node (node (node (lf 872488965) (lf 16643981370) (lf 872488965) (lf 872488965)) (node (lf 34638307680295) (lf 1080981566769725526) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825498701911) (lf 828743704692031500) (lf 69825498701911) (lf 69825498701911)) (lf 3506533)) (node (node (lf 1812111379) (lf 15301689444) (lf 1812111379) (lf 1812111379)) (node (lf 15235375299) (lf 1130514566540247052) (lf 15235375299) (lf 15235375299)) (node (lf 15906480301) (lf 1071964470836232224) (lf 15906480301) (lf 15906480301)) (lf 126452293746699)) (node (node (lf 2214830101) (lf 1080969471201902650) (lf 2214830101) (lf 2214830101)) (node (lf 1663051) (lf 138003205521440) (lf 1663051) (lf 1663051)) (lf 136905708437720) (lf 13690830888)) (node (node (lf 15503646887) (lf 1026926275271098432) (lf 15503646887) (lf 15503646887)) (node (lf 1761367) (lf 2007224) (lf 1761367) (lf 1761367)) (lf 3227941) (lf 131952938975276))) (node (node (node (lf 11074183301) (lf 117661166649416) (lf 11074183301) (lf 11074183301)) (node (lf 9076653868811560468630) (lf 1080989262411546724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556769312) (lf 12349177868) (lf 193520556769312) (lf 193520556769312)) (lf 3457393)) (node (node (lf 14295474325) (lf 954863182198292534) (lf 14295474325) (lf 14295474325)) (node (lf 125907571876035) (lf 1130514567077117972) (lf 125907571876035) (lf 125907571876035)) (node (lf 202317723713584) (lf 7969903258232626429990) (lf 202317723713584) (lf 202317723713584)) (lf 109961632350236)) (node (node (lf 6375596059) (lf 8456454202) (lf 6375596059) (lf 6375596059)) (node (lf 182524098150412) (lf 1130534359360454692) (lf 182524098150412) (lf 182524098150412)) (lf 3187075) (lf 126450682773544)) (node (node (lf 11544125602) (lf 8412679177889687191624) (lf 11544125602) (lf 11544125602)) (node (lf 9076798001593970114710) (lf 16845930564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244337) (lf 94565114003500))) (node (node (node (lf 13490004101) (lf 136353133035596) (lf 13490004101) (lf 13490004101)) (node (lf 368669) (lf 1103472077786349576) (lf 368669) (lf 368669)) (node (lf 195719848542276) (lf 8781559987581718446100) (lf 195719848542276) (lf 195719848542276)) (lf 3383707)) (node (node (lf 14563860629) (lf 8412580088802280210486) (lf 14563860629) (lf 14563860629)) (node (lf 8412670172895966150788) (lf 1130514567211335702) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023635) (lf 8781623053369664536624) (lf 2023635) (lf 2023635)) (lf 954848888547131420)) (node (node (lf 2885984291) (lf 8265042170506912530496) (lf 2885984291) (lf 2885984291)) (node (lf 16175079625) (lf 1103478677137915946) (lf 16175079625) (lf 16175079625)) (lf 3260681) (lf 1026937269984591912)) (node (node (lf 1062944631225090188) (lf 1117004865827848268) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441764553) (lf 16846094424) (lf 119311441764553) (lf 119311441764553)) (lf 3293511) (lf 94566456442924)))) (node (node (node (node (lf 286739) (lf 12214845494) (lf 286739) (lf 286739)) (node (lf 11216124835161333628944) (lf 1080980467258097748) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1558297154224275530) (lf 12349145096) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277151)) (node (node (lf 918828892453707908) (lf 15435874394) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953518256) (lf 1130488178260787212) (lf 12953518256) (lf 12953518256)) (node (lf 1108016365720617126) (lf 101165404782618) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1032203)) (node (node (lf 85232590957989897410068490) (lf 1080963973644107830) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933166948361) (lf 137999715434528) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986667575) (lf 7969903274725300846660) (lf 7986667575) (lf 7986667575)) (lf 85769021243420)) (node (node (lf 125355869642914) (lf 8412679173491640680512) (lf 125355869642914) (lf 125355869642914)) (node (lf 1531272257522515988) (lf 1130522265537675312) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3277079) (lf 100067101294636))) (node (node (node (lf 1409392645) (lf 116561118134336) (lf 1409392645) (lf 1409392645)) (node (lf 11437512784544503578662) (lf 126450951569498) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451407) (lf 6125012663782550487052) (lf 69825364451407) (lf 69825364451407)) (lf 3424615)) (node (node (lf 10403111059) (lf 15435907174) (lf 10403111059) (lf 10403111059)) (node (lf 55530236715075) (lf 1130534357749841932) (lf 55530236715075) (lf 55530236715075)) (node (lf 62129856929871) (lf 91270471270436) (lf 62129856929871) (lf 62129856929871)) (lf 774704901707366428)) (node (node (lf 121506572181645) (lf 1008916274136809530) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829979607107) (lf 138004682096672) (lf 58829979607107) (lf 58829979607107)) (lf 136905573990584) (lf 15033172008)) (node (node (lf 26940786663433) (lf 1116998268758081600) (lf 26940786663433) (lf 26940786663433)) (node (lf 52232641372183) (lf 1130514569895690302) (lf 52232641372183) (lf 52232641372183)) (lf 3260711) (lf 7527091331768779194412))) (node (node (node (lf 73735) (lf 126457259802696) (lf 73735) (lf 73735)) (node (lf 16711688377) (lf 1117019159479009382) (lf 16711688377) (lf 16711688377)) (node (lf 123709958095064) (lf 6051225691885624573972) (lf 123709958095064) (lf 123709958095064)) (lf 3252619)) (node (node (lf 10256632915856606773254) (lf 1026920777309962294) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125907840344261) (lf 16442884116) (lf 125907840344261) (lf 125907840344261)) (node (lf 974947) (lf 96768432144426) (lf 974947) (lf 974947)) (lf 10469720092)) (node (node (lf 53328528793629) (lf 125352782102586) (lf 53328528793629) (lf 53328528793629)) (node (lf 13758931085) (lf 1130507971215212582) (lf 13758931085) (lf 13758931085)) (lf 3252619) (lf 105560230330408)) (node (node (lf 26941055131661) (lf 1008916274808094792) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426882133) (lf 1103500669249847366) (lf 66526426882133) (lf 66526426882133)) (lf 3522871) (lf 7527172396562072010796))) (node (node (node (lf 352267) (lf 123159530176596) (lf 352267) (lf 352267)) (node (lf 69823350956087) (lf 1130500272620437512) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099008066820260036) (lf 8781442895090918227990) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3506559)) (node (node (lf 12416360585) (lf 7527172402059630149686) (lf 12416360585) (lf 12416360585)) (node (lf 98530627489893313900199942) (lf 1130534358420930582) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859795) (lf 13154844740) (lf 1859795) (lf 1859795)) (lf 1080949679992553500)) (node (node (lf 3422904355) (lf 9150485886046581620800) (lf 3422904355) (lf 3422904355)) (node (lf 16107962572) (lf 1130512369530224682) (lf 16107962572) (lf 16107962572)) (lf 3195149) (lf 1117010363385823272)) (node (node (lf 1564849) (lf 8265105231896812109908) (lf 1564849) (lf 1564849)) (node (lf 15101272279) (lf 1130534363252768862) (lf 15101272279) (lf 15101272279)) (lf 3375437) (lf 1035922480751755308)))) (node (node (node (node (lf 1204357) (lf 14227767354) (lf 1204357) (lf 1204357)) (node (lf 132504104607917) (lf 8412724221582542372950) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101305045) (lf 7969903241739952013320) (lf 15101305045) (lf 15101305045)) (lf 3408225)) (node (node (lf 1140957193) (lf 1032282) (lf 1140957193) (lf 1140957193)) (node (lf 5033746499) (lf 1130494775330652172) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098538) (lf 882795691481792544) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 900825483422728199)) (node (node (lf 1269906) (lf 918839882200645690) (lf 1269906) (lf 1269906)) (node (lf 110514274869385) (lf 138000520839200) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781975) (lf 122059347443786) (lf 16577781975) (lf 16577781975)) (lf 11543085096)) (node (node (lf 125355869642884) (lf 963875881829974080) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311307530437) (lf 1130534360165761072) (lf 119311307530437) (lf 119311307530437)) (lf 3195163) (lf 112161729380396))) (node (node (node (lf 4630814725) (lf 125357211287616) (lf 4630814725) (lf 4630814725)) (node (lf 105015777091751) (lf 8456585306) (lf 105015777091751) (lf 105015777091751)) (node (lf 15034212566) (lf 747674506507845644) (lf 15034212566) (lf 15034212566)) (lf 3391851)) (node (node (lf 1220629) (lf 16107044970) (lf 1220629) (lf 1220629)) (node (lf 55530505183301) (lf 1130493676355878932) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076833871) (lf 107763145932836) (lf 61030076833871) (lf 61030076833871)) (lf 8412490002516081475612)) (node (node (lf 990878240020267148) (lf 112157300195386) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13691871426) (lf 1103478676735262756) (lf 13691871426) (lf 13691871426)) (lf 2007261) (lf 16107044904)) (node (node (lf 1333091880732491784) (lf 1116998269160849472) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 122610110881943) (lf 16845881406) (lf 122610110881943) (lf 122610110881943)) (lf 3457321) (lf 8486322023603420708908))) (node (node (node (lf 1122313) (lf 13422805064) (lf 1122313) (lf 1122313)) (node (lf 3959775259) (lf 1117024657037197418) (lf 3959775259) (lf 3959775259)) (node (lf 7181492323) (lf 738671705165398036) (lf 7181492323) (lf 7181492323)) (lf 3449251)) (node (node (lf 84023517546408279781031942) (lf 1116992771199549494) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125908377247941) (lf 137998775877654) (lf 125908377247941) (lf 125908377247941)) (node (lf 1666396739890462770) (lf 122057199960106) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 10469851164)) (node (node (lf 10625612834976808796176) (lf 131948912394298) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6375989323) (lf 1103492970520854566) (lf 6375989323) (lf 6375989323)) (lf 3350935) (lf 954873077803057192)) (node (node (lf 95119232770189) (lf 8855473093253559795784) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287332425) (lf 16845946950) (lf 53332287332425) (lf 53332287332425)) (lf 3350935) (lf 8486457131592242069548))) (node (node (node (lf 42334217805837) (lf 131955623329876) (lf 42334217805837) (lf 42334217805837)) (node (lf 11732696719620923899934) (lf 1103489669972656136) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1099008066820014244) (lf 104463671476246) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 94560953106443)) (node (node (lf 118757323341960) (lf 900819989488533558) (lf 118757323341960) (lf 118757323341960)) (node (lf 118210990497987) (lf 1130496975293464602) (lf 118210990497987) (lf 118210990497987)) (node (lf 2007269) (lf 14497022040) (lf 2007269) (lf 2007269)) (lf 864776896402423836)) (node (node (lf 15235063971) (lf 8412634137495366893632) (lf 15235063971) (lf 15235063971)) (node (lf 6107603027) (lf 16443064362) (lf 6107603027) (lf 6107603027)) (lf 3211535) (lf 136347495645224)) (node (node (lf 1958059) (lf 8412724220483030745172) (lf 1958059) (lf 1958059)) (node (lf 123709622493385) (lf 5682227753418909384712) (lf 123709622493385) (lf 123709622493385)) (lf 3391829) (lf 1080958477025542188)))) (node (node (node (node (lf 1597587) (lf 15301640250) (lf 1597587) (lf 1597587)) (node (lf 3691405331) (lf 8855464093750886432854) (lf 3691405331) (lf 3691405331)) (node (lf 14832738461) (lf 122054918258696) (lf 14832738461) (lf 14832738461)) (lf 3375461)) (node (node (lf 3288473609) (lf 131956428636256) (lf 3288473609) (lf 3288473609)) (node (lf 15235326147) (lf 1130500272888872972) (lf 15235326147) (lf 15235326147)) (node (lf 16175177933) (lf 11811553312) (lf 16175177933) (lf 16175177933)) (lf 105560230330375)) (node (node (lf 2214830107) (lf 1008911876090232890) (lf 2214830107) (lf 2214830107)) (node (lf 13490495625) (lf 138001863180320) (lf 13490495625) (lf 13490495625)) (lf 206716307161176) (lf 94566456066088)) (node (node (lf 10846928731713944436742) (lf 8412724209487914467392) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 9003002018649834406036) (lf 138001998348358) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211553) (lf 123156845821996))) (node (node (node (lf 13221568645) (lf 136352327729216) (lf 13221568645) (lf 13221568645)) (node (lf 135802102669463) (lf 123153758896224) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 9395503116) (lf 1843297) (lf 1843297)) (lf 3309935)) (node (node (lf 10537312403) (lf 16107159664) (lf 10537312403) (lf 10537312403)) (node (lf 55530505150469) (lf 1130500273425743892) (lf 55530505150469) (lf 55530505150469)) (node (lf 16175194343) (lf 93469628776486) (lf 16175194343) (lf 16175194343)) (lf 774704906270769180)) (node (node (lf 4228128799) (lf 1080981565829988410) (lf 4228128799) (lf 4228128799)) (node (lf 42336231399437) (lf 1103489671851704356) (lf 42336231399437) (lf 42336231399437)) (lf 1720444884563640414) (lf 864791188308672552)) (node (node (lf 10994736873683535806474) (lf 8265096218100487585864) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8191327264458147414166) (lf 1130514570298343492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244331) (lf 864785690750566444))) (node (node (node (lf 9740205138888510980100) (lf 125358016593996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 483373) (lf 1130484879457419272) (lf 483373) (lf 483373)) (node (lf 15504007363) (lf 8781442893991406600212) (lf 15504007363) (lf 15504007363)) (lf 3187075)) (node (node (lf 118209782145171) (lf 7822284278442500816950) (lf 118209782145171) (lf 118209782145171)) (node (lf 8412670172896167502018) (lf 1103478675795738646) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2007251) (lf 8781532981377116962864) (lf 2007251) (lf 2007251)) (lf 819740897981153308)) (node (node (lf 10625756967207516225552) (lf 7527172407557188288576) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7449862223) (lf 1130525563401519142) (lf 7449862223) (lf 7449862223)) (lf 3383707) (lf 954875276826345512)) (node (node (lf 130303739076749) (lf 1080973870188331080) (lf 130303739076749) (lf 130303739076749)) (node (lf 103972048137830297584173128) (lf 16443326538) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3162439) (lf 8265105209906579554348))) (node (node (node (lf 95118293049477) (lf 123159664394326) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362592305) (lf 1130522262853320712) (lf 4362592305) (lf 4362592305)) (node (lf 13208400242012121219110) (lf 111060741341206) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 13422362635)) (node (node (lf 1269787) (lf 100062672404534) (lf 1269787) (lf 1269787)) (node (lf 126457260597442) (lf 1130511268944838682) (lf 126457260597442) (lf 126457260597442)) (node (lf 8121147495) (lf 108864402407486) (lf 8121147495) (lf 8121147495)) (lf 7822320292945868685340)) (node (node (lf 15235113123) (lf 7896161332227578953792) (lf 15235113123) (lf 15235113123)) (node (lf 14430150867) (lf 1130507971886301232) (lf 14430150867) (lf 14430150867)) (lf 3326223) (lf 1035953265466703912)) (node (node (lf 1450033) (lf 1026937271729553492) (lf 1450033) (lf 1450033)) (node (lf 14564368585) (lf 693629111553441800) (lf 14564368585) (lf 14564368585)) (lf 3359063) (lf 112162400469046))))) (node (node (node (node (node (lf 286725) (lf 126456051843126) (lf 286725) (lf 286725)) (node (lf 11215908654132547092496) (lf 1117009263874359380) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9150593986187843240136) (lf 91268592222216) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3440987)) (node (node (lf 112160656171140) (lf 136353804124246) (lf 112160656171140) (lf 112160656171140)) (node (lf 106115624272048) (lf 1130484879725854732) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108016365720846502) (lf 130851950936086) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 15435874315)) (node (node (lf 85231410240267290920763402) (lf 1035927976967716918) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 48933166964805) (lf 16845586458) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523800631) (lf 130854635290686) (lf 8523800631) (lf 8523800631)) (lf 8265105201110486532124)) (node (node (lf 125905692565667) (lf 9150539929242110165056) (lf 125905692565667) (lf 125905692565667)) (node (lf 1744981) (lf 1103492971191943216) (lf 1744981) (lf 1744981)) (lf 3162391) (lf 8456585256))) (node (node (node (lf 1409359877) (lf 1032250) (lf 1409359877) (lf 1409359877)) (node (lf 30239992635415) (lf 1117010363788755030) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690001951) (lf 7305577262904345001996) (lf 53332690001951) (lf 53332690001951)) (lf 3539301)) (node (node (lf 1812127763) (lf 131956697071716) (lf 1812127763) (lf 1812127763)) (node (lf 8338874188302428700867) (lf 1103500665357533196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1957999) (lf 1071965570347876384) (lf 1957999) (lf 1957999)) (lf 10469310492)) (node (node (lf 1946329101) (lf 1116998268757737530) (lf 1946329101) (lf 1946329101)) (node (lf 50033081294923) (lf 138003608223776) (lf 50033081294923) (lf 50033081294923)) (lf 136905708437688) (lf 14227767336)) (node (node (lf 126456052375714) (lf 8855464081656258527296) (lf 126456052375714) (lf 126456052375714)) (node (lf 52232775721031) (lf 2056376) (lf 52232775721031) (lf 52232775721031)) (lf 3162407) (lf 136350985551916))) (node (node (node (lf 13221666949) (lf 13422510152) (lf 13221666949) (lf 13221666949)) (node (lf 12953526455) (lf 125352782151780) (lf 12953526455) (lf 12953526455)) (node (lf 15101321437) (lf 107761535320076) (lf 15101321437) (lf 15101321437)) (lf 3482023)) (node (node (lf 14295408773) (lf 963870381587251254) (lf 14295408773) (lf 14295408773)) (node (lf 125907840311491) (lf 1103500665894404116) (lf 125907840311491) (lf 125907840311491)) (node (lf 24696987696) (lf 118758396592166) (lf 24696987696) (lf 24696987696)) (lf 112160655638556)) (node (node (lf 4228112407) (lf 1026943867054456890) (lf 4228112407) (lf 4228112407)) (node (lf 13758980293) (lf 1103475378334548006) (lf 13758980293) (lf 13758980293)) (lf 3195139) (lf 7114014760)) (node (node (lf 1417261) (lf 9150548940839411433544) (lf 1417261) (lf 1417261)) (node (lf 1777753) (lf 1103512763743715396) (lf 1777753) (lf 1777753)) (lf 3309873) (lf 1080958476085575724))) (node (node (node (lf 13422895236) (lf 13691240524) (lf 13422895236) (lf 13422895236)) (node (lf 1564735) (lf 1130493675550572552) (lf 1564735) (lf 1564735)) (node (lf 195719848542244) (lf 10066591766) (lf 195719848542244) (lf 195719848542244)) (lf 3408255)) (node (node (lf 12416376969) (lf 8486367065097252634678) (lf 12416376969) (lf 12416376969)) (node (lf 8412670172896167501956) (lf 1130525562327777302) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2056419) (lf 882809992917844030) (lf 2056419) (lf 2056419)) (lf 85767947239452)) (node (node (lf 2886000675) (lf 8412616123096857378880) (lf 2886000675) (lf 2886000675)) (node (lf 131956429390024) (lf 1130500274902138922) (lf 131956429390024) (lf 131956429390024)) (lf 3293449) (lf 1035944469373550632)) (node (node (lf 1062946280693858444) (lf 9150666036628746534988) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 136903762043093) (lf 1130534362850115672) (lf 136903762043093) (lf 136903762043093)) (lf 3342663) (lf 8486511174787770613804)))) (node (node (node (node (lf 548883) (lf 12885426234) (lf 548883) (lf 548883)) (node (lf 12953460909) (lf 1117009264277127252) (lf 12953460909) (lf 12953460909)) (node (lf 1558297154224275482) (lf 104462731952136) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3318163)) (node (node (lf 253969) (lf 868442) (lf 253969) (lf 253969)) (node (lf 1597507) (lf 137998104789004) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 891797393312579610) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 100059450884103)) (node (node (lf 10470252690) (lf 100064014712886) (lf 10470252690) (lf 10470252690)) (node (lf 1477229061188665352) (lf 137999849668640) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16712130791) (lf 118760409858116) (lf 16712130791) (lf 16712130791)) (lf 85770363420700)) (node (node (lf 1026915284114751620) (lf 963875880487796800) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12544182333624451366932) (lf 1130525564072607792) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3293463) (lf 11543199788))) (node (node (node (lf 2483134469) (lf 117660629778496) (lf 2483134469) (lf 2483134469)) (node (lf 11437512784544503578646) (lf 1080990361923141722) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105784551419033653416149022) (lf 828747003226963980) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3457383)) (node (node (lf 14161207443) (lf 131956831289446) (lf 14161207443) (lf 14161207443)) (node (lf 55530505150531) (lf 1130485979774369812) (lf 55530505150531) (lf 55530505150531)) (node (lf 69826572574823) (lf 93469494558756) (lf 69826572574823) (lf 69826572574823)) (lf 7379472334386467536924)) (node (node (lf 86321998758028) (lf 1080973869248479290) (lf 86321998758028) (lf 86321998758028)) (node (lf 99739700883462732043010058) (lf 1130494776941264932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056429) (lf 15301640232)) (node (node (lf 26940786647049) (lf 105561572851776) (lf 26940786647049) (lf 26940786647049)) (node (lf 103367511432038939215151174) (lf 1130522266477199422) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3309863) (lf 7822239236948668891180))) (node (node (node (lf 188423) (lf 13422641224) (lf 188423) (lf 188423)) (node (lf 136352328261814) (lf 126452293779558) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 6125012668180596998164) (lf 1859683) (lf 1859683)) (lf 3375481)) (node (node (lf 10256777031044682629126) (lf 1035927976698921014) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125908377215173) (lf 16845537300) (lf 125908377215173) (lf 125908377215173)) (node (lf 974931) (lf 12349423658) (lf 974931) (lf 974931)) (lf 123155772080156)) (node (node (lf 53328528777233) (lf 126450951569466) (lf 53328528777233) (lf 53328528777233)) (node (lf 14832738445) (lf 1103489671985922086) (lf 14832738445) (lf 14832738445)) (lf 3260675) (lf 1080969471201902632)) (node (node (lf 24741897609229) (lf 9150593976835685220424) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348809) (lf 1130522267014070342) (lf 53332287348809) (lf 53332287348809)) (lf 3244351) (lf 8486421102795223040044))) (node (node (node (lf 614411) (lf 125358553464916) (lf 614411) (lf 614411)) (node (lf 69823216705591) (lf 134702523547656) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099008066820260004) (lf 12349259798) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 10469212167)) (node (node (lf 14564139157) (lf 900819987072614454) (lf 14564139157) (lf 14564139157)) (node (lf 98531217785703672605851654) (lf 137999044313114) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859763) (lf 13289062470) (lf 1859763) (lf 1859763)) (lf 85770363158556)) (node (node (lf 11208532131) (lf 900825487046672448) (lf 11208532131) (lf 11208532131)) (node (lf 16107962568) (lf 1130514568553513002) (lf 16107962568) (lf 16107962568)) (lf 3244301) (lf 126450683035688)) (node (node (lf 1958065) (lf 8412679184486756958292) (lf 1958065) (lf 1958065)) (node (lf 136903762043081) (lf 16443621486) (lf 136903762043081) (lf 136903762043081)) (lf 3391821) (lf 1080958476085968940)))) (node (node (node (node (lf 1335429) (lf 14362001466) (lf 1335429) (lf 1335429)) (node (lf 131954281685164) (lf 1008923971389489238) (lf 131954281685164) (lf 131954281685164)) (node (lf 15101304989) (lf 111059801817096) (lf 15101304989) (lf 15101304989)) (lf 3440993)) (node (node (lf 2214731789) (lf 125359358771296) (lf 2214731789) (lf 2214731789)) (node (lf 13356277955) (lf 1103475376589717516) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545428901930) (lf 11006148640) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 900825483422728203)) (node (node (lf 1286173) (lf 954868679756480570) (lf 1286173) (lf 1286173)) (node (lf 14564270279) (lf 16845832224) (lf 14564270279) (lf 14564270279)) (node (lf 16577781943) (lf 122060286967896) (lf 16577781943) (lf 16577781943)) (lf 954857684640038952)) (node (node (lf 1368103) (lf 1026926274868363328) (lf 1368103) (lf 1368103)) (node (lf 119311307415701) (lf 134702926594110) (lf 119311307415701) (lf 119311307415701)) (lf 3244315) (lf 116559775957036))) (node (node (node (lf 9463472261) (lf 126456722931776) (lf 9463472261) (lf 9463472261)) (node (lf 105015777091735) (lf 131949851967578) (lf 105015777091735) (lf 105015777091735)) (node (lf 1835231) (lf 101164465258508) (lf 1835231) (lf 1835231)) (lf 3441003)) (node (node (lf 1243008891726479364) (lf 16643981418) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 42336097181701) (lf 1130494775867523092) (lf 42336097181701) (lf 42336097181701)) (node (lf 69826438324303) (lf 118758262374436) (lf 69826438324303) (lf 69826438324303)) (lf 8486276978811053899804)) (node (node (lf 120956816359564) (lf 112158642372666) (lf 120956816359564) (lf 120956816359564)) (node (lf 1671371) (lf 134702523777060) (lf 1671371) (lf 1671371)) (lf 1941725) (lf 16643981352)) (node (node (lf 1400875) (lf 9150503904843137646664) (lf 1400875) (lf 1400875)) (node (lf 119311441649815) (lf 1130534361105285182) (lf 119311441649815) (lf 119311441649815)) (lf 3522857) (lf 819749697295401004))) (node (node (node (lf 40134925950981) (lf 116561923440716) (lf 40134925950981) (lf 40134925950981)) (node (lf 34638576115755) (lf 136347898544234) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504023779) (lf 747678904554356756) (lf 15504023779) (lf 15504023779)) (lf 3473785)) (node (node (lf 12282159251) (lf 100064014319670) (lf 12282159251) (lf 12282159251)) (node (lf 117111747289221) (lf 1130493676490096662) (lf 117111747289221) (lf 117111747289221)) (node (lf 2023669) (lf 12349472816) (lf 2023669) (lf 2023669)) (lf 131951865233436)) (node (node (lf 10625756950164884652048) (lf 8456585274) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7449731147) (lf 1130514568285077542) (lf 7449731147) (lf 7449731147)) (lf 3482023) (lf 1026930672914726952)) (node (node (lf 97318390243469) (lf 1035937873914544200) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769429) (lf 1130534361642156102) (lf 66526963769429) (lf 66526963769429)) (lf 3547567) (lf 8855392013067104190508))) (node (node (node (lf 80999653353768227677749252) (lf 136353669906516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11732696719070832541726) (lf 1130511267736879112) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1892455) (lf 8781505945485701529622) (lf 1892455) (lf 1892455)) (lf 475147)) (node (node (lf 118759605059732) (lf 918834387998048310) (lf 118759605059732) (lf 118759605059732)) (node (lf 127008023060679) (lf 1103478676064174106) (lf 127008023060679) (lf 127008023060679)) (node (lf 2007253) (lf 14899675230) (lf 2007253) (lf 2007253)) (lf 864776897476165660)) (node (node (lf 12013854883) (lf 918839884214009920) (lf 12013854883) (lf 12013854883)) (node (lf 5704933395) (lf 16845717546) (lf 5704933395) (lf 5704933395)) (lf 3244303) (lf 8456454184)) (node (node (lf 1564839) (lf 9150593983432754987092) (lf 1564839) (lf 1564839)) (node (lf 136904298930389) (lf 630578716770140168) (lf 136904298930389) (lf 136904298930389)) (lf 3424597) (lf 12214288438)))) (node (node (node (node (lf 1597603) (lf 15435874362) (lf 1597603) (lf 1597603)) (node (lf 12282388643) (lf 1026938371241181270) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 130851011411976) (lf 1826911) (lf 1826911)) (lf 3391845)) (node (node (lf 3288604689) (lf 136354475212896) (lf 3288604689) (lf 3288604689)) (node (lf 13624729795) (lf 1130507969470382092) (lf 13624729795) (lf 13624729795)) (node (lf 16175177901) (lf 1507360) (lf 16175177901) (lf 16175177901)) (lf 963886874261880843)) (node (node (lf 15944730714125) (lf 1026926274868150330) (lf 15944730714125) (lf 15944730714125)) (node (lf 119310502109321) (lf 138001997414432) (lf 119310502109321) (lf 119310502109321)) (lf 25233924214) (lf 475176)) (node (node (lf 10847144904496058220550) (lf 8855446067257749012544) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 9002984002601856041108) (lf 138002266783818) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244321) (lf 125355869110316))) (node (node (node (lf 10000375941) (lf 12885934144) (lf 10000375941) (lf 10000375941)) (node (lf 9076653869361651925158) (lf 1117015861346893920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018337) (lf 90169349013516) (lf 53332690018337) (lf 53332690018337)) (lf 3375473)) (node (node (lf 14295408787) (lf 16644030584) (lf 14295408787) (lf 14295408787)) (node (lf 97926090784102505085681668) (lf 134702523645972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16108085478) (lf 96768163708966) (lf 16108085478) (lf 16108085478)) (lf 100066027552796)) (node (node (lf 6375612447) (lf 117656200593466) (lf 6375612447) (lf 6375612447)) (node (lf 182524098199620) (lf 1103490771363348516) (lf 182524098199620) (lf 182524098199620)) (lf 1720444884563640382) (lf 100064014286888)) (node (node (lf 10994736881380184383498) (lf 8412670170690432434248) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 9076798002144061571222) (lf 1130522266879852612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260715) (lf 900814488306401324))) (node (node (node (lf 79791760605864921497911300) (lf 126457528238156) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 483357) (lf 1130485978969063432) (lf 483357) (lf 483357)) (node (lf 15504007331) (lf 12349243412) (lf 15504007331) (lf 15504007331)) (lf 3219847)) (node (node (lf 117659959222418) (lf 7896071254737473241142) (lf 117659959222418) (lf 117659959222418)) (node (lf 7822338331541218279556) (lf 1130500273559961622) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2007219) (lf 8781541988576371720240) (lf 2007219) (lf 2007219)) (lf 864776894657544220)) (node (node (lf 10625756967207516209168) (lf 7822320312737077985344) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15101173961) (lf 16443031590) (lf 15101173961) (lf 15101173961)) (lf 3178761) (lf 1026932871938015272)) (node (node (lf 792728653582860428) (lf 9150539935839179931724) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12691792317210438565960) (lf 16845979722) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211591) (lf 963864886713696300))) (node (node (node (lf 112710479093893) (lf 125358687682646) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362592289) (lf 1130525561388253192) (lf 4362592289) (lf 4362592289)) (node (lf 13208400238163494748198) (lf 118757322850326) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 14227767307)) (node (node (lf 50029725442067) (lf 100064014581814) (lf 50029725442067) (lf 50029725442067)) (node (lf 1035945575462789314) (lf 1130512368456482842) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8121147479) (lf 8781541996272953114686) (lf 8121147479) (lf 8121147479)) (lf 900805693421453340)) (node (node (lf 8338730055520019054755) (lf 8265096213702441074752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295916739) (lf 1103489672657010736) (lf 14295916739) (lf 14295916739)) (lf 3178773) (lf 1117019159478976552)) (node (node (lf 62125695672361) (lf 1035944469642133588) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711885013) (lf 7969687068957837836296) (lf 16711885013) (lf 16711885013)) (lf 3424599) (lf 116560447045686))))) (node (node (node (node (node (lf 548869) (lf 12214681654) (lf 548869) (lf 548869)) (node (lf 11216124826914660876304) (lf 116556689129556) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232909905995) (lf 96766150443016) (lf 52232909905995) (lf 52232909905995)) (lf 3473755)) (node (node (lf 112161729912964) (lf 14362329174) (lf 112161729912964) (lf 112161729912964)) (node (lf 12953567416) (lf 1103464381473275916) (lf 12953567416) (lf 12953567416)) (node (lf 1071983720075411622) (lf 738675003700281370) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 16643981323)) (node (node (lf 85232590831888008332066826) (lf 8855473083357955145782) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 40136939708425) (lf 1130534358689366042) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798679) (lf 108864805060676) (lf 7986798679) (lf 7986798679)) (lf 963856090620674076)) (node (node (lf 125905692565637) (lf 954868682575216704) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933972254741) (lf 1130514568956166192) (lf 48933972254741) (lf 48933972254741)) (lf 3211543) (lf 1117024657037197352))) (node (node (node (lf 2483101701) (lf 109964048269376) (lf 2483101701) (lf 2483101701)) (node (lf 34638307581975) (lf 1026943867054456922) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701855) (lf 81373255860236) (lf 69825498701855) (lf 69825498701855)) (lf 3359079)) (node (node (lf 10134659219) (lf 136354743648356) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 1130525561656688652) (lf 1613893) (lf 1613893)) (node (lf 62129856929895) (lf 14496235552) (lf 62129856929895) (lf 62129856929895)) (lf 1116978477548240924)) (node (node (lf 86322065875085) (lf 105561572507706) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979623499) (lf 2007072) (lf 58829979623499) (lf 58829979623499)) (lf 1121531563521802424) (lf 14362001448)) (node (node (lf 26940786663461) (lf 1026926276613275712) (lf 26940786663461) (lf 26940786663461)) (node (lf 52232775720983) (lf 1130511271360757822) (lf 52232775720983) (lf 52232775720983)) (lf 3211559) (lf 11543756844))) (node (node (node (lf 13221798021) (lf 123158724870216) (lf 13221798021) (lf 13221798021)) (node (lf 136902151184567) (lf 1080989263351119972) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321433) (lf 7010438369321756573716) (lf 15101321433) (lf 15101321433)) (lf 3359091)) (node (node (lf 954848892909928580) (lf 100061598400566) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377182403) (lf 1130522263658627092) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175194289) (lf 122056931524646) (lf 16175194289) (lf 16175194289)) (lf 116558702215196)) (node (node (lf 6375596055) (lf 123152416636986) (lf 6375596055) (lf 6375596055)) (node (lf 13758980237) (lf 1130496976098770982) (lf 13758980237) (lf 13758980237)) (lf 3219847) (lf 131948912001064)) (node (node (lf 26941055131685) (lf 109958277054536) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287348821) (lf 1130534361507938372) (lf 53332287348821) (lf 53332287348821)) (lf 3359031) (lf 94566456180780))) (node (node (node (lf 106507) (lf 117661971955796) (lf 106507) (lf 106507)) (node (lf 35738356244535) (lf 1130494775062216712) (lf 35738356244535) (lf 35738356244535)) (node (lf 195719848296484) (lf 93468555034646) (lf 195719848296484) (lf 195719848296484)) (lf 3441023)) (node (node (lf 14563860617) (lf 864791191127326774) (lf 14563860617) (lf 14563860617)) (node (lf 1630279) (lf 16442900502) (lf 1630279) (lf 1630279)) (node (lf 2056403) (lf 891817192172601406) (lf 2056403) (lf 2056403)) (lf 1035913683047759900)) (node (node (lf 3422871587) (lf 900825485704495168) (lf 3422871587) (lf 3422871587)) (node (lf 15034056904) (lf 1130507971483648042) (lf 15034056904) (lf 15034056904)) (lf 3326217) (lf 1080980466318344232)) (node (node (lf 1450155) (lf 1117004866230616140) (lf 1450155) (lf 1450155)) (node (lf 14564384981) (lf 16443490398) (lf 14564384981) (lf 14564384981)) (lf 3457353) (lf 1008900882987483180)))) (node (node (node (node (lf 548899) (lf 13422362682) (lf 548899) (lf 548899)) (node (lf 16174686381) (lf 1026938369496268886) (lf 16174686381) (lf 16174686381)) (node (lf 1558297154224209946) (lf 107761266884616) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3342687)) (node (node (lf 647199) (lf 16107044954) (lf 647199) (lf 647199)) (node (lf 4765294659) (lf 1103472078054785036) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 972878684917268506) (lf 61030076604459) (lf 61030076604459)) (lf 105557411708935)) (node (node (lf 1278107) (lf 1116992771602710582) (lf 1278107) (lf 1278107)) (node (lf 1477229061188648968) (lf 138000118136864) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16712130775) (lf 118760544075846) (lf 16712130775) (lf 16712130775)) (lf 1008892086894460956)) (node (node (lf 125355399856260) (lf 8855401031261475225664) (lf 125355399856260) (lf 125355399856260)) (node (lf 1531270608053633044) (lf 16443113520) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326231) (lf 105564659515436))) (node (node (node (lf 4630618117) (lf 12885639232) (lf 4630618117) (lf 4630618117)) (node (lf 101717107957927) (lf 126452293746778) (lf 101717107957927) (lf 101717107957927)) (node (lf 105785658228184424664121374) (lf 7305604284502109274124) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3539303)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (node (lf 55531042021443) (lf 1130488178797658132) (lf 55531042021443) (lf 55531042021443)) (node (lf 69826572574799) (lf 96768029491236) (lf 69826572574799) (lf 69826572574799)) (lf 7527046286976412385308)) (node (node (lf 120956816408724) (lf 109959619084346) (lf 120956816408724) (lf 120956816408724)) (node (lf 99740291233317385855918090) (lf 1103475378200330276) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2056413) (lf 15435874344)) (node (node (lf 1333091880732508196) (lf 9150666030031676768320) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 103367511405016791359471638) (lf 1130525565012131902) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326247) (lf 7896026213243641315372))) (node (node (node (lf 319495) (lf 131954818023496) (lf 319495) (lf 319495)) (node (lf 4228341803) (lf 9150666050922397696102) (lf 4228341803) (lf 4228341803)) (node (lf 6913040483) (lf 828747003763834900) (lf 6913040483) (lf 6913040483)) (lf 3408249)) (node (node (lf 10256777044238822162438) (lf 100062672142390) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 117111478853765) (lf 1130534358286712852) (lf 117111478853765) (lf 117111478853765)) (node (lf 811091) (lf 7969903260431649685546) (lf 811091) (lf 811091)) (lf 125354795368476)) (node (node (lf 53330676293661) (lf 1080990361923141690) (lf 53330676293661) (lf 53330676293661)) (node (lf 8707854107422429315212) (lf 1130511269750145062) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3285391) (lf 105561572507688)) (node (node (lf 26941055082509) (lf 9150611991234194735176) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769431) (lf 1130525565549002822) (lf 66526963769431) (lf 66526963769431)) (lf 3277119) (lf 8855355984270085161004))) (node (node (node (lf 1155085) (lf 126458065109076) (lf 1155085) (lf 1155085)) (node (lf 11732417495893935570974) (lf 138001058430984) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1099004218327990436) (lf 7231979443291280621590) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 864776894657298439)) (node (node (lf 14564139145) (lf 8265042165009354391606) (lf 14564139145) (lf 14564139145)) (node (lf 98531217821735768226848774) (lf 1130493676758532122) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224480056518695862450) (lf 972888582535184458) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 7379562406379015110684)) (node (node (lf 11476967587) (lf 7822338327135587500096) (lf 11476967587) (lf 11476967587)) (node (lf 1728595) (lf 1130522265135022122) (lf 1728595) (lf 1728595)) (lf 3260685) (lf 7114276904)) (node (node (lf 1400999) (lf 9150548947436481200212) (lf 1400999) (lf 1400999)) (node (lf 14564384969) (lf 16846274670) (lf 14564384969) (lf 14564384969)) (lf 3457357) (lf 1116987273641803820)))) (node (node (node (node (lf 1597573) (lf 737338) (lf 1597573) (lf 1597573)) (node (lf 3959873587) (lf 9150593984532266614870) (lf 3959873587) (lf 3959873587)) (node (lf 14832804045) (lf 8191327221019652587528) (lf 14832804045) (lf 14832804045)) (lf 3490145)) (node (node (lf 3288473613) (lf 126458870415456) (lf 3288473613) (lf 3288473613)) (node (lf 13624713411) (lf 1130496974353940492) (lf 13624713411) (lf 13624713411)) (node (lf 1630361895557480490) (lf 11140382752) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 918839882200645639)) (node (node (lf 18143888236565) (lf 963875879145439290) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490512009) (lf 138001460477984) (lf 13490512009) (lf 13490512009)) (node (lf 16577650871) (lf 8781650096957661364312) (lf 16577650871) (lf 16577650871)) (lf 1035922479140667432)) (node (node (lf 30239321546787) (lf 1080969471202115648) (lf 30239321546787) (lf 30239321546787)) (node (lf 121510330671253) (lf 138001461477438) (lf 121510330671253) (lf 121510330671253)) (lf 3293467) (lf 117659287601196))) (node (node (node (lf 10000343173) (lf 12885770304) (lf 10000343173) (lf 10000343173)) (node (lf 101717107859607) (lf 136347898544218) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034212566) (lf 882782497342226444) (lf 15034212566) (lf 15034212566)) (lf 3457387)) (node (node (lf 10182981046450943836164) (lf 1032298) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55531042054213) (lf 1130496974890811412) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438291535) (lf 122056797306916) (lf 69826438291535) (lf 69826438291535)) (lf 774704904928591900)) (node (node (lf 2214846491) (lf 1035944469373550650) (lf 2214846491) (lf 2214846491)) (node (lf 1663170) (lf 1103486373316771876) (lf 1663170) (lf 1663170)) (lf 137455329968348) (lf 1032232)) (node (node (lf 58827831877675) (lf 918844283602698312) (lf 58827831877675) (lf 58827831877675)) (node (lf 122609976533143) (lf 1103490773510832196) (lf 122609976533143) (lf 122609976533143)) (lf 3162411) (lf 8855256905078282829868))) (node (node (node (lf 40134926016521) (lf 117661435084876) (lf 40134926016521) (lf 40134926016521)) (node (lf 34638576050203) (lf 1117024657439916144) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 101165002129428) (lf 15369789635) (lf 15369789635)) (lf 3506553)) (node (node (lf 14429642899) (lf 7379562420672666271798) (lf 14429642899) (lf 14429642899)) (node (lf 125907840311429) (lf 1130494776001740822) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056437) (lf 104465416306736) (lf 2056437) (lf 2056437)) (lf 136349911810076)) (node (node (lf 10625756967207516225564) (lf 131949851967546) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 6375989319) (lf 1103500667102363686) (lf 6375989319) (lf 6375989319)) (lf 3514795) (lf 1035937872303685672)) (node (node (lf 130304007577765) (lf 1080973869248757832) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426865737) (lf 1130522267282505802) (lf 66526426865737) (lf 66526426865737)) (lf 3178821) (lf 954857687458938924))) (node (node (node (lf 81000833945388945089052676) (lf 14228111444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12886466742) (lf 1130512367248523272) (lf 12886466742) (lf 12886466742)) (node (lf 61029808136231) (lf 107762206408726) (lf 61029808136231) (lf 61029808136231)) (lf 12885426183)) (node (node (lf 118759605059720) (lf 954863185017077814) (lf 118759605059720) (lf 118759605059720)) (node (lf 127008023044291) (lf 1130500273828397082) (lf 127008023044291) (lf 127008023044291)) (node (lf 2023543) (lf 15973417070) (lf 2023543) (lf 2023543)) (lf 8855301932278463594524)) (node (node (lf 15235080355) (lf 8855355995265201438784) (lf 15235080355) (lf 15235080355)) (node (lf 6107619411) (lf 1130534359763107882) (lf 6107619411) (lf 6107619411)) (lf 3260687) (lf 1035951066443415592)) (node (node (lf 1958055) (lf 8855464092651374805076) (lf 1958055) (lf 1958055)) (node (lf 15101272277) (lf 5682263782215928414216) (lf 15101272277) (lf 15101272277)) (lf 3473749) (lf 105565330604086)))) (node (node (node (node (lf 106663500726404) (lf 868410) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282388627) (lf 1035945570495938646) (lf 12282388627) (lf 12282388627)) (node (lf 53332690034775) (lf 6051198665889813790732) (lf 53332690034775) (lf 53332690034775)) (lf 3424613)) (node (node (lf 1204243) (lf 15033417824) (lf 1204243) (lf 1204243)) (node (lf 14161600707) (lf 1103490769752735756) (lf 14161600707) (lf 14161600707)) (node (lf 15906676941) (lf 12751192096) (lf 15906676941) (lf 15906676941)) (lf 1035945568885194763)) (node (node (lf 1946378261) (lf 1035933474257109050) (lf 1946378261) (lf 1946378261)) (node (lf 14564270217) (lf 138002265882656) (lf 14564270217) (lf 14564270217)) (lf 206716307161176) (lf 12885426216)) (node (node (lf 10847144912192706764806) (lf 9150593972437638709312) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 9003002017000365523092) (lf 134704671424600) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277089) (lf 126455380754476))) (node (node (node (lf 11074117765) (lf 112163608428616) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651925142) (lf 8855473108646722584676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556818520) (lf 93467883945996) (lf 193520556818520) (lf 193520556818520)) (lf 3408241)) (node (node (lf 117108525670547) (lf 900819985864540214) (lf 117108525670547) (lf 117108525670547)) (node (lf 97926681079912863791333380) (lf 1130507970007253012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1974385) (lf 12349390886) (lf 1974385) (lf 1974385)) (lf 10469457948)) (node (node (lf 2080595991) (lf 126450683035706) (lf 2080595991) (lf 2080595991)) (node (lf 182524098199564) (lf 1130512369127571492) (lf 182524098199564) (lf 182524098199564)) (lf 1720444884563509310) (lf 105557411708968)) (node (node (lf 10994736881380117200906) (lf 9150539933640156676168) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 9076770979996205891734) (lf 1130525565414785092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178801) (lf 94564040261676))) (node (node (node (lf 9740205152082650513412) (lf 13691076684) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 532525) (lf 1130488177992351752) (lf 532525) (lf 532525)) (node (lf 1035953273856082082) (lf 107762072190996) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3416479)) (node (node (lf 10134659209) (lf 864791190053584950) (lf 10134659209) (lf 10134659209)) (node (lf 8412634141899923931268) (lf 1130507970141470742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056439) (lf 7969903263730184568880) (lf 2056439) (lf 2056439)) (lf 900805692213379100)) (node (node (lf 1335331) (lf 7896107289032050409536) (lf 1335331) (lf 1335331)) (node (lf 16174915785) (lf 16845684774) (lf 16174915785) (lf 16174915785)) (lf 3211529) (lf 1080976068271767592)) (node (node (lf 1062946280693907620) (lf 9150611993433217990732) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12691900403601495457864) (lf 1130534361910591562) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3227975) (lf 1008900880974168108))) (node (node (node (lf 112711552835717) (lf 126458199326806) (lf 112711552835717) (lf 112711552835717)) (node (lf 35738356162593) (lf 16442785800) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 8781623039076013375510) (lf 131407143297191) (lf 131407143297191)) (lf 14362001419)) (node (node (lf 50031738724379) (lf 8412724203990356328502) (lf 50031738724379) (lf 50031738724379)) (node (lf 126458200129735) (lf 1130514567479771162) (lf 126458200129735) (lf 126458200129735)) (node (lf 8121147447) (lf 118760007204926) (lf 8121147447) (lf 8121147447)) (lf 9150485866255372320796)) (node (node (lf 1351717) (lf 8412670166292385923136) (lf 1351717) (lf 1351717)) (node (lf 14295916691) (lf 1130511270421233712) (lf 14295916691) (lf 14295916691)) (lf 3195157) (lf 126452293746728)) (node (node (lf 62126769446957) (lf 8855473099850629562452) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101272265) (lf 882780298318970888) (lf 15101272265) (lf 15101272265)) (lf 3178841) (lf 12214550582))))))
set_option maxRecDepth 524288 in
private def p23971 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x366425b454f95222b4409b8ad28a972fbc0f881970a8e123c0ca84e509be36242a78143026e2c945308439076e06ac2a5454f832a139426f8a5f15fe06ac6a3854b891a36da2a3cb0f026e04e45798d8915b112de6db871b08ea12342548d471a89065e2db81ab17de06540f88671032e29a42a58546832f16dc0d38671032e1e9c5f785a5009e07c4075867316622b54559806b02ca02842a784b68ce707c4339806b00ce367c54b46738ce2065c5f785a5009e07c43398ad91baa032c2c586390aee02441aa83591b6919ce01c852f01d619c40cb87a717de169402781651b3e062409a8019022212dc31c858b15d2032c05280a1155d12de02785770b56024425b81a08ce3027459445b78f4e2fbc0ca804f09ca137c6db87190ce6123425484b51a8e3614703809d095d065e3d38bef032a139426f822104ee09e40cb8db70e3219cc338848d1c0e02746a384af891e2c7a0cbc22104ee09e40f881a7032e2b1c5ba804f00d616dc25484af03762c2e0488da70b7116de035804f1b86082425a85bf0376196c2db4ac7812e382404e8a8d1b3e2c2a485cac712162a5a714c35906aa382c6e08aa31c4f0c5c70ec03500c9152e1aa83591c39151e0278bef00d602442ba854b0b5215cc2a385b902ca139426f81bb091e29e470e8d4708ee12343f581a1095208846e1827904ed36d65b68d4716d5150e02780910aea152c2d485710a8616fc0b28de31b1636d423a82211b7209dc3c28279095a082a712c3351c160ce401180769c47059423b81a09c43013c6c5819f08ee2daa70fc64b0b5136660d381ab14c92b1e0e781cb1661169611a827704f207c42d280e51c1116966c48dbf0b4a2c3c6c48af301ca03840748a69156e2b1c7028ac98b3a158632585608b4b362456480e501c2297c2d28aaf1b323812564c0e501c203a42d285430aba16645638a611c0a2ac2563c15302b6045c21d8ac7086a10f456445a5809e15c42d2809106aa0d6470e81ab1bc612cc25b87849c3b29e46a38a769c0b013c0d58e049c37123c5aa4e1983ea2d7a70bc11502a538561aa83591c272d546a38b509c2301340488dc901a5383e1d183ab08722d6a706c47717a5382e6a38335068e2a82704c09d01362982703c1f1013a2c3a548c139027e2bb2485c1c715212416486890b095a2412702c02500b1380e5aa84771791373e6e780788ad719742b54d859b0a081a700cd93152537fe5788aff08ee351c57e4d9595423774553461b88ca134c6ca861a9bfb00fc04145a78b4e19742dc4dc79b8e16a26fdc4a9145d35165aa8a791bc6026c6a24df9826e04646fbc09100ee15c432d85689beb00d40414df392a212a44a64df18a5e37be06f812e826714bc01a8037026537061aa83591791154e2f280910aa615ea2a8c5a50b5a150c2a8855d0bc637026f6c54b1bd715d40484de9812215c42ba85430a9615742ef8dc19b8201726f3c64b0bbd3796027805116a1378e0b2819c9bc32e0c6efc47705260bc26eec3b70871376e1aa83591bb32e1c6a38b829baf351c5e74dd5813e02940898af29ba72bf46a38afe9ba3016400180ca9b87370c04846718e321c6c33884b51b0d373e2b5865d0b8137366e480909b8b37140484dcb8c9616226e4c5891b8f192c2ba4dc58a9e15da6e1c579041217162a885c49b83001c1764dbf80d201ac5794dbd89621e7a6ddc65b0b09360e02c80911b0615726dcc1b70e9212c43a14db78e321c6c25887168a9f153c2c580ca9b6b013c0488d870aea09e42a582770b5208840cd4db39b3216926d8c13f019536be0fa82409b5b196c2d24dab8a5a07c40f04da98cb6176a6d3c65d0ae5369604e8da382a636860488d830b31367e01f852f0312020c00c80eb022604ba6cec0cb00b2366e2c28d998cb615726cbc65d0afd365633186469b270d1c19a4d918cca363e32f86329b1b16b404885510af1062e0c580150325362e0b2819a9b1302ac0894d87840a361604885bf1b07196c2b84d8186ae0d4c6bfcbd51a8e2f7a321c669098615562aa86428ab713e42ad853c9afb005c00e81889af700ec69c4d2989f234a26bcc3d91aa9172e27a82c9082e0e622acc5590b9505de0ba817709dd35de27883f90a4535d61c585f90a3e155e2ab86568ab7156c3304d7381b209026b8c4f90a7d156e2ad864d0a3d35be28382e9075935b627c851e9ad705c400f4d698a0a14fa6b3c6630b8d359621f85f30cbe184a6b1c0c3025d358627a837b07ce1064061839a9abf0dcc1c54d5d8a1e0fc46ad45f58ca617d26adc4f10a4517ee33185fa9ab308441444d578a76130433086630c79355628d8d53887e185632886530c293546279846b0a6a0e626a7c3c91a9b0dc41c44d4b8026006c16e4d49853a0cca6a3c29d066d351610385a50cb616fa6a1c6390b1505c60b8817309dd14ae291850d0a1e0c02294c50d0a510f06278852a87770f0427183ba9a83111429b4d3f94f2102453e4d35852e34d269ec3111a770a5417d4d398636019269bc31705f534d61a283329a670c5c17c4d31883614da697c51d08ca34b6327861d8cbe1872695c327082134a628e853d0c9a349e33186609a4b13fc28f46f78dee096413086ea8def1bdc12e89229a470df41bf801e9a43107c68fc3770815347668e83cf07a2258a68ec95f07b2262268dc199035d) (q (ReplayFast.packedGroup 6 0x3b2c6a384e5091a0cdc14b83351b02050c03480fb009614bc27380910ae2196c2ae8ed10a72364c128895512a2129c4ab83611292107c49e83c30772038c09886710dd93b460258b6117aa2e4c5e381ab00520c1c02e4ecd88563b345bb4ecf804601e2766c5390856137c7658d4709ca12347518b4708ee09444a84ecb881210ac6c0814300d22f7c7678b6d1da22eac0fa81eb1d9a3b2a768c4091d9e2db42158bdf1b02050c034804b04ae14e476881e9170e026c04885770c72173c13d82709da310ac2048bdf1d9e2db46c0814300d2012c6fb8ecd012137de2048b5502ca14e412b814300d215cc2bb865d0c7216e42e78df69d9f10ac2048bdf1b02050c034804b03e2079c5d58b870a72026c04885770c72173c767827104fe2c7a767c40903e209445d54ecd81322c7a762cbdf09ca137c7624ecb96aa2e1c764c1ab0a853b162468e0312a137de0dc825f04e110ae2158be8925712f425f81c91b0910ae0fc8bb303e607dc0f68409028637dc0348bdd1a8e0cd46c98345066e0a3475e8ec708560d841af892b17a60c1c5e1442b809612f423a8ded16a22e0c0d5842a9bdb012c1ab8ded1d893b1e04d809315353b1602585df0b520bb41838b4f16fe05940d5819c9d7b10240a18069009639845b28db5168e2da4049802306ae06ac75e442b82ca12f423a819d1b1a16a4215864b12ae16ec2e681b903fe09c275ec3071d7a02426f4c3071bd13b0e0d58d8c925724bc210892a9d832a8c0f08ebf83963a126fcc1c7032d37de6fb8df903f22eba6fcc25703e62dc26fbcdf91bee07e47524df79bf2102407f810100d2012c1ab81f91d0e2eac0498023066a0ce46fb4df984ae37e40f98ea29bf3095c1ab840900d2012c0f98b6d161e398419a809900460ce46fc4ebd8aea158402e4ebb8746033275ccbeb07562baa75bcd93154d3a1e5d78a9d08123a1a730cb71152e10247304ea7963a3a9c6e04eb5800e016a74fcadf15c63a3c1984e5f8aee18e430585730cba17a45b38b6b1b6a2c3c5b88b77065a14e419c842f087610f45b7831506cd367e29c8e5e829f2d9c5878e9f16e22ddc29c842f029e367c4cc4eb38af60242758cae508122b8a757cbeb081235fa756caeb06aa2b8a755c30307460be2754cdb506aa2dda753c1191c153a965d48baf1a8e10245d54ea39b6a10245b84ea186720cd274fcb0f022e2ada74ec04b01992a467188a91160d0cc624783309d37099c0a94e998a7210243864e9787463a5605280cc9d27046436f4e91891e06fc0de800b04c60412747c257001a003c085832b037d37a60258de89d1b351c5ec4e8b891e2ed26e0cdc117aa0d445ef4e898ae20242743cd9317553a1613f82570f753a0e0f78b749ba70d4c1ab8dd29d030d4c1ab8bab1a8e2ea273fcd931555375e6eb8bd89cfb09fc4cc4e7b890a0bfa73ccb6716da14e42048a2e9cbb11dc72e4e77891e25026c6cd8d0339094e2478253128139661aa83591cb1192632f864909a51ce613487389cb7396c73ac26704d6250a46fc8df133209b448c4e7383562e42738c04b0352009c02c4e6f84ae09ba736c5610b8539ae1d88e69888e10ca733c43b0865399604c81ab1b39398e5bb81d1168539866c98b6c9cbf123c5ec4ab5804600945498ab11569397618382ec9b3b012c6e8860d0b5a066c00580051b39374602585650b1a37426c0c35b1b01371e6e3819e9cb723f413488c69cb32c7c6a38b1c9caf18e42e74e5596f6089c56e4e539b9616526d3c0110122369c2a24e519ca22c1a0e8c16f03a1394612b8b768b2f050403485969c9f05bc0f045e583ce2d1a2e8c5d30bc9165e13781050ba218342cb4e4d807e074c0b7818883a307440e14e4b9592054a724c04b012601d402d8e478ac215b2722c377083e1032721c41f147139061b983889c7f01ac0dc4e3d84b2207a71dca15035e38e62d986549b6f36dc0484e37822602a409a4e31960a12dc0298e31048a38ce719881e9c6b096c40f4e3384b220da4d6c259135938c66c4867301e138be02580990272054c0658e2d9b961672715c439062e0efa301c52f09be139c3014e1389f210846bc4e0783aa37f22d9c6450b65375600980351b8704d40884da19b4205626dbc6390aed12de403881f096e09b445b4d9f81c20a1a2abc5570bf112de40f84b7100d285627c851c8c0710f41d3841d077a112c50a45c78cbe180a25bc8b70b8e22d426b84df176612dc29245c78a0a085c39884e509be34a428e84a50c9a198c2e3822b032a066424288aa8ca3194c3284d9995f2362456f45f38cbe17ca69fc3eb08952ed619b8baa928f25544a0894708422fa2486c27911ce2ed44aa48e791ce099c13689ac91cf243413488e6976b09ac4674ba58a06108c29f4b3197560d545da4ac783862ace00c8112956302a409381108cc3198c3308d708aff15fc32e855e95232bcc2478afe950b34fc52f4197832e2e9238dc35706a6384a38cc1ad165919ce0548112832f065c70c46718ce219cc5428117151519ce0908119155d19c65588aed023a2a320cbc1f9032d152e12e87c6896f092c1248276832f065c25b854b0226006c6c487a117de07c42a3848f066e16de58f813915c5152e072854e896f12dc38c81ab150112de0cb8bef032a013c0f884e509be151c247854b0a9e044c00c80130312) (ReplayFast.packedGroup 6 0x15cc2ba865d0c96164c2dc858908f224d43198bc91bba3a5c571493588f201a40a0804b012215d4325858904e210e41d18e2f03ee3b6449a863b179237745714e2f88720e8c0258e951b9d24d6138843508720e8c2a980690282012c04885750c9616a42c485730cba16e412b82651db205940df83270c76373c0f68e01097a0d841448935122609ac7398d8a9c03012c23a8e731b19373e5ea8ddd15d518ee0a080690c7511e62a980690282012c04885750c96177c2b9865d0b72164c12b827108f218cc21c8435074637a46e782ea9bd30c242238bd69b9f16e42c98069001a003c0828be384c606e2319c257028201a4748447988f22f742a980690282012c04885750c96177c2b9865d0b72164c1388e8f03ee10e46e7843488f337a42a980690282012c04885750c9616a42b9865d0b72095c138841d17c62d545c38165035606fc6f18453092211e4319865f0cca14ec3a44be38aa601a40a0804b012215d432585df0ae619742dc859304e23a3c21c843507460bac184844717c537a66f481ed17bd37a62a980690282012c04885750c96177c2b9865d0b72164c1388e8f087210d40f68dcf87460bac2238b4f86122f922a9c14104e201a47008d47066a0cdc19c801d052e154c37781ef03e6070c0f381c5169e2d445c18bb9035600a47058dcf1da92d3e6a38359178e39fc76880291c8e01e2377c337052e10d419a832304ca03ec2978db516d20d641838b771b260d7454b813103da2c3c144811916ca09fc377455388720e8c19b8297051a351c025855303de07cc0f380910ae215d432d864b0aba177c7688b4f1dae2d425a7c04b05d60bc41838477169d154e19b828d0646012c6da85531bd138060a082711bda38bc70083591b820d547548ddd03de3ab470a8227163e39940f38b869c0305041388069009602442ba864b0bbe162470081ef16da3b345b58ddd1d2e2b62766c1ef052637a60258439086a0e8c17583091bd1380671782711d96079c7668271028201a402580910aea192c2c48e011db3012c5a88ddd15ae3a5e74b84389c03012c04885750c9616242b8865b0b7e099421c83a31dae377476c81ab1c02070c0e2827b040938062ba864b0b5215c432d855d009600740af816f033a066c23a822705f62b541818e009db3012c72a80d115b93b5e2b8865b0b7e15745c181ab1daa07140e1816f1ce22cfa76ac20504fe2c72766c0690282012c04885750c9616a42b8865b0aba0b9c7668b551c062e1c0d5819d000a0162766c069009602442ba864b0bbe0a4c7638439086a0e8c175830916b3111c5ac4ec78526012c04885750c96177c7634ecb80d2050402580910aea192c2ef8b6d168e3b345b58ddd1d962b62766c04b05263b1e23b8ebd9d7a0bc2717c2711bda099427484df16ee2f7c0f78b611d8e37041948ddd04862bac48680a5044e2cac46780ff1c5d3b1e5bb81ef16c20504034804b012215d432585df1d8e2f546ee8aeb1d9710e4052822707463842763c2931d8e0c245f2844708693b1e02582eb1d7b0e8c21c4e638ae2196c2ae8b7703de2d847388e629bdb07dc0a081ed1bda3a1c6ee81f3168e2d9456c8eb783563ad61138d9c9d0f3a1c5dfc351177d37b60a08069009602442ba864b0bbe37b47438ea188720e8c0a080691bba07cc5a3863b15b13a1e0f98b6a9bdb10e41d1843500962efc14982eb061207cc6f4c44716dd2efe0f98b6c8c7702941138e10897318ec0348141097118ee0498eb689732fac6a38bcf06b2012c04885710cb615a425c8b8d1b26397455345798962254a25ccd4709722fac5e78359009602442b8865b0aba15d432585df03d22fac5e7835900962d6c23b8eb505d912e66a38bcf060e34d45df442b96b62fac27284df179e123413ac477129909c65f4842b1d9637a46f6827104ea024c0fa8e8684eb37a42158ecb1bda09c46c0814300d2012c04885710cb615a413a81f516f63974743427583d237b2138c14300d2095c0f48ec7066e0a5c146801d03d206d46a38d81009614b40488ea10aea15dc2bc85390c9618e430685df0b9e18ec13a82711b2607843e38ecd09723af40ff8b829d9b088423a81a49d7b012c25c82ed03fe0c1c5bf4ea19b02012c04885710cb615a45c98e7f1cbb072c7508ece9c03009c02e4ded9bd23b2c2158e011bda024c74381eb1d8d37b62158ecb1bd238045f78337052e0a346a38d81028601a402580910aea192c2ef8e5d03d63b346f684771c3139762158bef00963a945a58e5d174d380619b8297051a137c6a384e5091a36040a180690096095c75e80910126382c73f853912a211dc7004ebd89be139424681430aee18e42e78ebd0a7209d44a8874903322d7a75ec5770c72173c2ba864b0bbe137c272848d1b02012c5b08bd5178e3af4183842905d53b365f78ba916a23b245c14ebd92a209d40cc87489bd33b346f481ef03ea2d9a6f4c42b1d9a2fbc7658d81028601a475e81f103ce0cdc7528b4b16f60a5c23b809b035637a45d34ed3895212b46f980ff0e213af67668b671d9607ac19b82971d793b36765842b1b02050c034804b0a5a0cd419b8339003a005c14682971d9a07bc0f48ea316d22d94014830701363984048806f0ae2078432d85690bae01e415f890b08c20632766cecb1d9a079c7698ec79b263b1a769c42b09be))) (q (ReplayFast.packedGroup 6 0x7a403946ab84ae14e44a145e5979e2dc45f58d4704ae39dc5ec44b981fa01a45f58b710972153c5ec45a59c5a056a2a7c2930661150e1d580cc85df05040a18bae80e707ac03942539b8e0242039c07301fa07b45f782711752351c5d581e704a62d9a138cbef1696139426f82e708ee1234515893f145e12a40f38a2d16ce083c0db87e080e703f427484df028201cc138843503da10ec177842f1a8e37741218ead1cb6150c70a822711fa12d447d45439c5e1614595865b16a110be21a80fd01f614bc6e083351b2634d4223835d02622ee47538bcd06161bf2177c43501fa03ec17383591b820cd469a844706ba079c4868e51125109c60f68d8117d60d641aa8e8d0a8501ce0a08069009601cc0f680910aea192c2ef858904e21aac76c8073028201a402580fd03da02442ba864b0bbe162413886ab0ae2196c2cc855d086a10ec21c83a309d2137c31d82ef1bba090c5698e5b02b50bbe58e81551ce2045408c8b3f1c0e2a82138c439074610d40258e2f088e2d3c138407381fa07b40398b5b16c214e44a182570bc901ce0a08069009607b404885770c72182c07e854f05ce351c03982ef04ae25046cf894285df16940a081ed01fa139426f853905de10bc1d181e7129e0c0c73d494f81fa137c4e4831516de356c1e78a368f7b046474c4073828201a402580910ae619742f485b90b2603f47318d7f04ae0594747832d021206e419c8073022a07140448aaa8a9f03f427284df091a150c2a78477127e28bc12b86ad8a7216960f38b708a9f15cc32e85b90b26050407e80691cc6095c0b28be30211150e5e78bd50a72250c12b81e716d50bbe29c843084e30b9c17582ef051a0a4c19b8e0317bd06fe5f483ab15d103f607e81bf0132026c58b81eb162506fe0df81f5037e1ab407e8ba91a8e07dc59887bc837f1ab41388435087610e41d180fb037e12944a78b59088e16946a38ddd0a9e38642a18e591bb63ab40528e651d3a08842c282770cb609e45a8c59902b5150e034804b012215c42ba865b0c9615742c481f116a206ac2a1805915b2000c0664b5195ba029474e45a589be139c5a88b1d17060efc09b85a517352d660f5894f837e129435680fd17521ef46a38b30837f2fbc0df892d83f22fba0dfc27101fa10e421a86ad08760e8c0348b4b17522c5c6a38ddd03e604dc5d58adf16ce1ef419480a502ca3a742c2858b0cb618e42cc85bd02aa03fc0df47bd8d5a09c421c83a301fa01a40258ba91bba2b7c052813f0dd702446e480cc8d5b09c421c83a3086a03f4034804b0d5a1bac5f781f506b224b458b8309026e02442b885750cb6192c2ae85df00b6001c17546eb81fa07e45d946ad8dd60b9c13880690096139426f86ad17de12341ac86ab0bbe192c2ba8091026e04045898b0d08ee06ac3a146ad84e210d407e894f0dd61ef41a88271086a03f407d852f0a5a07e40f98b7b17562d9c6c98335153a07840988b1706ba04640e586ac8f7b09c421a80fd0f7a253e18481f9125b111c5d647bd8dd609c421c83a300d2012c3de80910ae215d432d864b0aba177c175828d000e0a4c19b805d170e06ac5aa47bd81fa04dc0fc8b168dd707a407e827100d2012c0f68bef06b21aac2ef864b0aea024409b81eb162d1aae1ac82e708720e8c21a804b0d560a3414983371c0637a417746ab86b210e41d1843500960bac178830908ee2d62319c4bf12aa12b423ccdf3129d03f613884e909be099407e80990136024c589832504ae11e40f48e0b163e2c745868ddd03da090c5698b2b0aa7089c24788ce88f303f404c8093151a026c589832504ae07a46c982e709ca137c0f6848d163e2cac586848f04e90c960f38b0e837b164c2dc863281fb14b42a981b504ae06f41918d4701fa0c9423c81e91706382c0fb8e7300de072c6bf84b503c21f1a23cc2711a8e10d40da80fb0a5e14b423c81ed1706382c03781cb03c22c7409881190d5511e619a8d47064603ec29784e509be35fc2468e0b00de0d8475381310dd63b4c376432581fa09c40de855304ae0d6419281ff866e0a5c21a833504ae06d4132852d03da364c223836106ba07841448479121a24b43de81ff122124361848307177911e629780fb02622dfc54d8b13060e3a4a192c271066e0a5c21a833501f614bc5e383471cfe0c1c1ae8b2b02623a4a07ec271037a10d421c83a3066e0a5c14683350672351c2a9814100d2012c04885710aea196c32585690bbe16241928bb9005203f476c81e91706382c0e5807881fb06f41388337052e351c21a828d08720e8c2a980690282012c04885710cb615d432585df064a2ee401485730cba15142b48165002203f4712432580960bac1848307088e2ef20dec55304ae05041388069009611e421c8435074610ec49a81bd1792377457180a5019a16142c5865b0c7216642de8325163e056c13f81e9170d0c96571826509d2137c5aa824302ca089c0df88d51b3a12d40d58bdf03da2e1a0dec2710aa611e449a84350876095c0a0806906aa0c941948933121a07dc71785850b160d8432d86391656254c2cc85bd03d2056c0de81ff1725243613284e909be24340f68dc11b9e2d846ee82270486233a486c26509d2137c7398ddd0486243414489209ce709945c18b1d051209fc490493586a22f7223cc553028209c4034804b0122) (q (ReplayFast.packedGroup 6 0x7b427282e7091a002c02580830a9e0c8c19b801b051a0a5c0898afb160e2c046ff830706b214e417686a30bbe192c2ba80910126364c545454f89be07b427282e7091a002c71884e909ce37042dc8d8904860f0c0f3832d00d617942478e0317b22b8c29c854e8bcb044c04f8d890016020c5758eb916c2089c1928e108b73079c2d5c00b1521153e1d58a1e865b137c27282e7091a2dc4198832c8973012c575842d16c112be0a28aeb15c610be2478ad8885b089c065433196ee11dc5a3432d96ee2d1c56c8539044e2422084cda90ab9020e0a2814915ca3624580400b8016026c5c881eb0016026c04c8b1303d2020c5d940fd96962fbc27284df091a2ea423b8a2a8107020c07e800b0132095c4a0832d1a8e12bc0848bee865b03f404182570212139426f848d127e042407e8941128612c4005832581322caa041c0830016026419241ff89ca137c1738477091a1ab4517410983da020e005807381362e42005c0fd00e6002c04181ff17de07d404583591c2a07c475481ab021107fe0fc8082811f2e1c1a98b8c8107002c03980fd0106023c04581ff04ae25044a184b505122cac105c27f123107fe005808f1b022cc45f78baf1a8e0d64217408f83ee082c041800b011e012c0ff83311d022d2c5d78ba9035610e41db83a315be029474e85850b16196c31c855d0b5601646f1802908ea0cb2198c1ff0416020c03980fd09d2137c12b833105120cbc48c824304fe377458e4331866203f4041825704162d6c0d587408663002c105871b0356020c12b80fd0e8107fe1058083001603f407d852f06a20d5c0ff8baf175610d458b8d931a6a0cd4223835d02622a7448681190df907fe005835706a201cc07e8257066207fc49a4331836a14b45ec8d9303c22a9c0e587be841707dc0398b7b0106002c07e84e909be082c5c18dd906a62e346ee828904860cbe72d88de8417002c039835106ae2e1c0ff8b8c8107002c03980fd09d2137c0418d8101162fbc1ac83551d5207bc6eb842f051239646a38ddd04862eac085c27f11bd022e6ed8b928107002c0f98b67010636d419183531bda2dc2041c357177e1bbc5b8400b81fa2a84005808b17de07d40418a310213012c02984e509be1d043ba876f096206dc24784a90eda35146a3848c811707e40054083801607c45ba400b954203f4034804b165a022c0f780910ae619742c985b90bd2082c21684b900162fbc5d48d471756123c198832f001a003c19c8107037604540e281cb01122a72005cb2d00d2095c4a0810b0212002c05180a5022a06e40e281cb038e382c0418e9f0d56123c2f28ddd179112e6216820b165a01a40258aa1012215cc32e85e90ae2196c2b480fd09722fbc2a78bab1b26397454e44b9885a082c596806900962a8404581ef012215d432585df0ae619742f485b90b2603f412b89411286042c084800d0016028c08a81b9038a072c0e380830d5612c475e84b881072b3c5558b430086020a216ce830115082e0fb808b965a2a8407e806900962ba404885710ae615d432d865d0c9615742c985b90bd216a43f0808b04162ea45a58bef1a8e06ac5d58de3066211d4148832d9a7a2e9a105c0fd165a01a412b89410216002c0dc81cb1c16082c70d8b6084172cb403480fd04ae042c001804b03560162045c7e1165a01a40258ae9012215dc31c860b0ae619742f485710cb6157455080fd01162ea45a58d4703562eac1058d3d174e00a4148805d065a0c0c185833905fe2eb41b383a3076210ec2168bae8417139426f848481171f84596806900962ba404885750c96162403980fd0a5a022c5b08ed9146a2d6a045c7e1165a01a40258ae9012215c432d85bf154203f40d58b59169e11d40458775096212b44a082690415022e55081ab00d2012c04885710cb615746bf8bd5011634f402e8bc706060c2c17f8a2d17c92d663f08ae9154201cc07e8b771b6a0c8c76585e50a720a2473e8b0e969f02442b8865b0b7e094c6c6822102be396c0e181c504091f86596806900962ba404885750c9616a42b9865d0b72164c2b8865b0aba2a8417387e1169e095c5a58bef035611dc6f14b4f89be1394246807301fa01a44a089430216042449f800b0146045425881b9159e3b440e281cb008a2cfe0418aaa8fc3137c57484e505ce12345968aa101fa01a402587e116962d9c5f781ab08ee28ac6c68a2f02be12a44a7c1c3038a36123f0cb5f01fa2ba426f84e505ce12345968069009602442ba864b0b5215c432d85bf154206ac59f87e1097e361410581c51cb6070c110815f03351f8626f84e505ce123407e8bef08ee253c3f04b3f85ce2ddc7108477127e09b45174ae995d22cb60a08137162d2ba65748aa101fa01a402580910ae619742c985b9167e2d2c12b810b0212002c08a81b9038a072c0e38a931bfa2cb259fc5750c9616a42b8865b0b7e012c0d58d8b1bc6088423a84bd097e082c72d8bb295d307cc5ba4a358a72132451984e509be28d42538485145d2a860398b90946306ac70c4a2d87460ed431d8aea811701a402580910ae619742f4859301fa00840038003000a008c1968107145a2aac19c8115038a022a516c069009602442ba864b0b5203f40d58d871cea066a4e4c6490c51253e6fd8a2a92532e341d58adc91f7174417547e1946a28c42588a2c80e7) (ReplayFast.packedGroup 6 0x139426f842d17de12346ff8db90e2e364c6d54073811e07c41118d89085a01cc5f740a78c72160a039c073001638c42a3848f0b6d01ce053808f03ea023c11481eb00e508a604781f1045207440058e310096014c2168bef064a0d641aa8e15096612ac25a8db503561d240db8d44885b07e40474229811e07c4114806b00da2db2114c00b1c620744047822303e207e41928bef009602442b8865b0aba175c2478ec916a9088e04781f103f216aa0e8c1eb011f002c0478af90226006c5da800b011e38c40e88b4b03de2d9c24781f717dd0746005808f1b32074409c8b1683a307440478b7b0016366457c811301522afc0398e050aba196c2c2857100da027c0258091019a0d4c1d18439175d023e053808e840f044c00d8336814f002c19b801b02262c12047c00b1c62023c05381ef0b563624257808f014e07bc2d581130152027c00d81d100e63624111804b00a608a45e48ae315862db4012806b040e02446c0842d17b1081e02585710aea196c325855d0b12081a114c08f014e07bc2d581130152027c00d81d100e63624111804b00a601b411480911b820d4c1aa8beb085b10e41d880f28453002c71881ef085e012c2b885750cb6192c2ae858917de123c5b58ab7004a081e02d8eab0199029e111808f03a2029c6c485e303a2023c11180a700e6362410385e91bb1081e04781d10446029c6c484e909be090c114820706aa2fba103cac7038a01b4089809f021e04540398d89009602442b885750cb6192c2b4855d0b1212e42168207156a01d4549805903a61c62103c06d009602442ba864b0b5215c432d85bf0ad207140058e310356081c6c384a71cb636340cf8327000a0584113807915aa074c544442d80962b742168b48845308a45f740a780162c1c2d58af715fe2bf4578806d06aa029c0a280831bba2b42053c1ab0136002c718804b012215c42ba865b0c9615742d480a715a2089c129819b094e057c4a740a78356026c0058543014e381455745438016012c738805915de0084014816f003e0a5457d4223811e07440058e31044607bc2d58d8900e612bc2d5811301520b9c6e0804b0a86153c5b68ac300d6009404885710cb6157402d8de90869153e089809f1b12002c718804b00da10bc04885750c96162475d84388a8716ac089809f1b120b9c6e0800b1c62012c2a7806d012215d43258589085e150c2478eb90199150e025854316e110be2178aea8a9f012c5b68ae317b201ac1d586ea864b2e1c5b2848f1725088e04781d1064a36242f181d1011e0c9426f8d8905ce139c2dc808f03a20c946c480730226027c1738dc10096179404885750c9616242ee808f03a20c946c485e50226027c27484df048601cc1738dc10446153c56381c50bb5179627384df05ce0f0c272848d00da2f7c5718bd91c060eac34f45db83560b9c26f84e5091a012c2f28d871b0a11dc6f9826704a5153e5c38e5515ba24a40368e1084470c946c4807305ce370402585db065a088c5c3806b02ca380c761432585ce137c272848d1b82002c5838aff15e2153c23b806d00162bdc0d5809b1d8e2c0429c877e811f07dc19281d10c3636242f181d1064a186c6c48073022607cc04f804b011e10e41d186ad168e2b5c5aa806b019a162c31c85770dfa0242356c08f086a0744192861b1b1201cc089801b0d5a12f43b681ab0dde1c6a3b6cb830ddf0d8c17d46ad811e10e41d181d1064a186c6c48073022607cc04f804b08ea1ab40d586ef1bc601ac0b285ad1c0218342c686fd15c61d0611380d28dfb13a426f824303a2002c718832905120cba356c1d11721023e5af81d1064a186c6c48073022607cc04f801b011e06ac377871b0dfa1ab475a8ae28e373ad457046fd89be139c17d8301062a0ef2356c16500d6012c23a8e011bc60d4c2d68ae50c1a089c6e8408f83a22e1c5c18e5515ba023c0368e110d5a0e8c18046ef9d6a2b62356cb65011e0594700461b80162bdc57f8afd15e2026c0d5861b08720edc56886a3828a3ad230dc00b03e62bcc0b2806d15ee06ac04d804b01062c046e98e0112550c960fb83251b12178c0e8807303e6176c5c385e996aa3adc57145e3828a04ec56945db85260d440368113013e362402580910ae215cc2ba865b0cba192c2ae85450b1216a42eb85db0bbb2b5c70780cc8bb7044c054809f1b12012c0b28011004a2aec55681ab044e362a2ebc11301522d9455b8e05168d16e621c85e90869153e09d8aec864b002c58241d1801638c40f681d115f22fbc089801b1d1607440f38b6683a307a400581d1064a351c19b8afd0036044a192c1ed001638c42dc81e717de0c942478bdc864b36245b68ad9028a08a6089809f1b12002c718804b00da0d542478b4715b2089c065858b0c7215dc0488099161d088e00580830226027c6c4804b16ee2fac25c806b1b02162c31c8577064a02420e8c1ed0016012c2a78439074607441918335066e0ce400d828d052e044c57d8b0715e237fc014830706b20bc42ed85dd0bc6196c32e860d0bae15142d682bf057a079c0058e3108a2012c6df8af302ca378c7118011035208a411183750c3507462a78439074610d417381ed09be139c0e88d890bd30fac1df41d185ce3704005804b160e2bc457f85ab08ee0a4c0e882f115de178c0b081a90c1a16b40ce454f89be)))) (q (q (ReplayFast.packedGroup 6 0x16242bb809106a2373c052874082b710ec0ad410b883a0504034852f026210d421c843b0746042c5868b2b1cb22a340278097012218ec2ba8ad30c9637742ef8ddf1639042e0a0806904fe02740858a93023219bc0d0410b828201a402781a102322aac1aa863b01222a242ba8d950c960a4c23b85df05e1023e006828900e6023c1058223021606f45ad4223851213a426f82231649042e01a828902160a240de827f01fa139426f848d179e11dc128891e821713a426f8beb0812042a105c00b150629845428a7d04fe034e29c8998811f0a242978131011e082c2978131011e2cac59284091d32034c0758670841709fc0de8aa7040f046412886dc811f002c5418a61011e29f2045c289001629ac5a48b1301162e4c0de8b8d040e00d421a843907d603f426f84e7077e002c53580e516f1081e027814100d22a6c04a80910aea192c2ef8439074618ec56e8ddd1bc106f627484df044501ce0f9807281fb0c5c0324073801a01cc5b68257001629e45c38289163e09fc0de8035040e10d403284e509be0c5c1b180fc840f2464493852f17b210a421089171a7e246a0decb6d170e14b47604073801a0504034828900e62d1c5a48b0d04ae09fc04e868f12422464194840901222d6c0dcc571086a196c21d8b5080e70034144804f00e610d421c843b074606e40de8257041608a401a8207165209fc490832712260d740324229888e002c5308a7b1c1209fc4908919064e0ca4489863b06960d7452e8a75122237741828a76841700345c841bd886a111c21d843905122d945878b6f04fe027410381bd12420c9c19489131d420d2c1ae8b6b16d20c14488420789d2137c19780d9048506f60a0806909d2137c07f81590b3e18e42bb809106523a1c4738ddd048506e61d1804f028201a4297852d03c204c4103825702ca082c0de8229151a072c04b87c303720ca458542298452095c0de852f026209fc04e8e8512421b740e583290ce218ec06f8a888453002c5308ebf14b1082e12b83a316262a6c04a81190dd21bb437286dd065209ac31d86db01b22b72103c14100d22d9454b8b0f0232025c13f81a182b21bd4379859f065236da080c577012101ce027800d051205040348101029e082c12b822903421024592827f013a248419480910aee18e42e78e6f00e6081a0d0c28909d2137c0d0422989d2137c5c682238812068606981a1065d082e037828909d2137c5b28b0f1cc2042e08580d303430394121414f8a5e14b40f08131029e095c0d081bd08122c9475f8aa6837b24643df827f03962a320d0cb1315362e3408c84090dc9053e5b28a97161e2dc408c827f08121bca080c00b14d229ac5308a8504ae082a07ec4890979034e27484df047a0a14197408f8f7a2962038c8cf118e0c9c460400d83ce139426f800d03da2c140a0813f05de2eac5a58b6717de2b7c6ee848f091a2ea407e847702022532006cdbf001614b400681ed160a023c0a7807114e22eac5f7848f062e019401b8039006a04cc33881e316722a740e686b680e313a426f824304ae01c45aa8ae317be013c0b280a5044e2354467853909622f640d084390b5a0e8c306858d01a501c612b84e909be090c03881bd128210bc24781ff844e2d820dec25703fe01c410384390746088c5b08ad7037a0134052865d0b0e0332111c04f044e2bac75681bd0cba15cc0488ad3062e025403280351511081e2048eb1044e2d6a038c2570d1a231c4678329081210bc247832b014a2d845f5816508720e8c31d80d30b16162431c864b0a9a16f42ca8011037204140108071038a045459f414f811e07b458284df001a002c273814f14e22eac5f7848f01fa10245d78b9701de0efc21c414f89be07b4272848d011e2c14274800d0486095c0a78b5515c62f7c70182271199053e04781ed160a00340a784df09ce16e20ffc00b14ce29742a98a82811f07b458284e909be0034121800b14d22d9c5b68b4715b22ddc1138355011e0b9c0ff8439074618ec18b8b0f012a387454b41ff96e23a8c29c88fc811f139426f8b6b091a0cc412888cc801b00340f68b0503fe3774173808f040e2eac58b8ea517de123c18b8df11c3a1c2c08c8a9c840f37741738b051b7e081c1118b55163e375c0278d810d5637dc18b80911c3a0254551422384ae37741aa848f0d22250420481bd164a19742b98091012a389c553420784ae37741738b2b1d5e0c5c6f88e1d0dca046455541ff89be1394246808f0a5e07fc5d58b4b17522fbc1388477091e253407f8def0e2107fe26f84e5091a095c0ff8b5517922f7c76284770a7211e45ec82110872247c13580d9119907fe12b84df09ca12345f7848f129a38345af414f84ae053c24789550a7210aa0a7cbeb0812053a0e8c48f0c66254a0a7c6ab17dd023e00584e509be299c5388a791506095c2478941150a3774246827514ed01ce0728ba0801b2db40f68b7706aa2d1c027800b14d22bcc6df852f09ca137c587800d0122025454b80351c3a0c5c2428e0d1cf22dc421a835d1bde0212006cb7706aa2d1c02785750c96177c0068ddd08722dac1d1829306620bc2006c5770c72182c2b9865d0b262ddc1aa8b4716ce2dc4204814f020e07fc0068e5e8017023c0fa8073040e023c00581d103e22bca0e8c1d100162bdc57881ab00e6351c191808f1c62) (q (ReplayFast.packedGroup 6 0xe7e32d839e897317542da44b78c32185a25ac6190c1112ce30c85f8895f191431b448d8c8a18b223cc6450bdd11ce32285e688e3191431043ed8cc60fb2237c6630c6111b6331862688d7174c307442f8ba61802216c6390b3d0e8632e83a0885719742ec43ed8c8e134a008c54d00210e9e2a4801087431514008439f8a820042085c0990096042a1cec0a5009a36c21cdc4191ac50e662788528866313cc236432f89ea0e6a196c4f308d50cae2798472865313cc237432589e611c2178c4f507410bbe27a839c85cf13d41cc427589ea0e7a139c4f10a4909c6278852684af0c8c069423d8a1a356a114c29d05f1088e0058a82842b002c53d420b801629e2103c00b14ed07fe0058a7483a3002c53541bf801629a20dec00b14cd06e60058a64836f002c53041938016296a0a7c00b14b104ce0058a5e8217392c02c40fd87da143c29140d383d60032048c4230fb1020e2548d2880e3196c2c8400d80e201cc00680fd00e2362408980a9010501c600580d3021629c40778bad001a03ec6cc8b1700e22dec04e8bab00da002c53880fd027201340328d39062e0c0c0c98ba71752024414883a911f615ea085c071001a002c0858a79170e2c7c075809d04fe03bc5eb8d8915c62b0c050804d163e16dc087811502a616743258589019a0e8c1d3843917b1042e03880d303de0a24006810b01de0034038828903de042c0998145009a03f4089809f00ca0c0c0c9814f036e03342c586390bc234e418b8b1b163a0a4417541b796460e8c1d384391649064e0fb83171b81053e006810f022a01c414481ef021604cc0a2804d00da053c04e827f1b45053e00680fd00ca01c40f78d8909be139c5c581f7064a180c7158b8c826701b40388289001a36245698add04fe053c09981f71d59053e0f7869b03ee10ba085cd89001629ac7048a5d14c2051413f810b14b602840058d8914ba0134036810f022a054c2ce859f0c9618e42c48577019a02441d18353087229f2085c00b14d229ac2968ab114b207840e5824f0f75034e5d9800d1b1213a426f824300e20a24005852f09ae139c0698a7916aa2e1c58f8ae301fa03ac113827f158603bc1cd8bd711b60e1c69c8bba81a700340388d8909d2137c121828901a603bc26b810a826736245698add0276027413f80910ae2196c2cc8153022a043a069c32f096e0ca40368d8901a6002c5338a6b1c1229745308227028a09fc04885710aea196c32585990b12022c52d80a91c2e0442045c0a10195020e032831f01e901c60f4807080e7002c5374071801a01c45d581e71b1213a426f8243096e2d9c24781ed17dd01c60f3800d1b1213a426f824300e603f403281ed09ca139c041828700e205f469c8317063e03d415280a9003d01c603980fd00ca12dc6c4808b06be01c207ec03701f901c60388b9c811719cc0db408380e6135c27484e509be03ac077819302fa03f4291824d04f2022c109808281fb14bc6ea408381f612dc6c484e509be139c0328d39062e0d8c15283bf0866007c041809f0266053c5aa8ae3044e03f20a7c133085e123c0ff80fc82670cb45b5408b80e609e427284e9032605f40758d8901a612dc273814f006a019469c8317054a007c04f813316aa2b8c113808a8267034c21781330117051427284df090a032c2c4864b0b9a09cc5f784a90115053e297814e832701cc07584d709ca14b401c8d3908d6064a038c32f085e0c9c0998070832714bc0c78193003207546e141b78a5e08540ea814f826a043a099c227168e123c5b0407180e22362085c523049903f626f84e70786034c06585890c96173413781b70f5e06fc5e940d3809a013c56b4073896e002c53c81ed1506123c0f38a68801b2c145d9810b051200340f7852d00e62e1c58f8b6d04fe095c493892103ee2f7c25484c9124501ce085800d02b6082c0698257026603f4006810b0512056c10580d304ae04cc0a7815b04ae04cc0f7852f09ae139426f852d09ce34e4032831f08d601cc0c681df010e37d41ae812f0866037c1df418d82da063a039c2570a5e01cc2258947064a123c13f8b2a829f07bc0a781ef0a5a078412b84d709ca137c69c81bd090611ac0c681d10a5a07845c98b2b12163a120c6c16d0319034e14481ef16ca2ddc587827f01a60c5c70e8b0f0a5e04c41038a9681a707bc5b28b0f04fe034c5b8809d06aa05046df8b6b00a206e2069c40901a5082e0fb800c826714bc2968037006a04cc01d8671069e1b9437483270dc106f603283630869068617a83be82b7002c540410b83d20036582800d1765023e01c806480e301c413488f48117022c136857908f1022e48384b1120901ce48c89210812123c5f5400d801a0a24039814100d2002c0458a7916aa2e1c5ef8b1f009e09fc04e808f17b2042c037843502b6167c31c85771c520242085cb87163e0274034852f154604c408c86f90dea10d425a843b1b41023e58f8bdf028201a46c0853901222664493857101fe196c2cc81528117003414480730016022c047810b0342298401a8b15086a10e407e800b14c20fac26f84e701ca0efa0d0c14100d209fc04e81a116c2385421a815b0b3e18e42bb8091009a37946ee8ad68343027413f814100d2013c0d08355037306e404841a1809e027413f814100d210d421c83a302b616742cf864b0c72) (ReplayFast.packedGroup 6 0x323408e8c38945f048408b8c2e945b13e429d44d789ae2fe45f8811917ed135e26b8bf5023a2fea26bc121022e2fca05bc07709ae02da2dec00f000a16f24e4c49906590afe15f842b0abd263e2278462929f0dc46b7494784260a2a4a1c511048e09ca322c43f094a191430849418a7e153c335493f834e301a49dc4a1065524d622a84888ae3126c2b8492b8a2e0a82028c051033924a620c82e6924f0a5c19940a7827e029408b80a6924704c433985b69243263c12c893a9233193c30e846292270dec28b84ee921b0c04190490b856e241e2288462920b0acc23146078842181c26784cd11fb12446c8853a8c0f1084303840a91f70adc30f48f58a6a239e098812f11bf00f404348d988aa0cb2205c4210815235625384530921231e251808103c1230616182d1003d1f860fd84c28fb3149c32047bf833232fa3decccd1886072c66a47bb8302119a2e7c1990b9d1ebe28682728eeb13ac198476f9a4e14f23b6c4b307111d8e24c85368eb70c9c690475398ae313c08c8c228e83147438dc6270ca91c661f982e68e2f13fc28e471188260f84305470b98a6046460f46fd84da34a237cc1810deb114423246ef864e102a375c3e50dd3143c6ad451f864e125a116c4ff045a147c32cc5590cb11036210840c8dcb143c1f8827082f71d8c3ad82b30ea505e60bc817b09dd1b8e0278161073d1b86280853c8cc3198432646dd88a234ba36dc4670d6f34b428e46ad8bb6124a355c4c30d3f155432a442f885e159a083c031020d15fe185838700b615fc05b468d809a1baa338c047003d19be22d851509dd02ae05580dc8ca70ec417f40d1827237340684607896a19ac30384af09521244265853a89ef106c0408134850f0a1c33782590d1a194c31d825d04b21444287850d09ee138c41a882d0d821fdc418841504da085c200844b065e10744158d6906e220dc33284530c91194e288866f04b2097412d868d0a1e143427b84d509be18ec41a882d0d821fdc3c7842304da2e9433584b70ca614dc24e86708ca71064329882a8d1b18ec41e466f8c76143440e85110a1e13dc26a84df104a203412f82610f1a1afc40a87f504d61a3440c8423174a19ac25b866f0a6e106432988128d1b203413086bf04be1e34412850d103a13dc26a84df082a192c29b841d0cdf127433788208ca70f1c21f46459a4e14ea143c6530d1a0a1c41286450166144428784f709aa137c40a87f51042203413584ad04be098429e878d0d7e199406185f31026196c1b88819071e105429b84a30942204415c881a8ca71a3414388250166144428784d509be20543fa880d04d6097c130878d0d7e127406185371026105432988188d37092c347428784961a34059850f104a20543488813050e1a3c40c469184960ff41e0468f88020f02346c6450c76096c12e82590166144428784f709aa137c3c787f70d8220f4416826d018620ac32988310802105429b844b093a1074338c8390cdf12b46ab46638dc6098448a42878ca60994143465f889e119232dc371078e0e2a329c3710ca51916286865b0c89197625b866a8cb7096431d88348ca70f1c5d2838b0beb17d4333464b8802191e20a844a8c8b143440e463b84960d0231cc41305cd18de2888272815302a40864633895214f2318c4df0a6d18b6275832c8c57092c138446f853a0bea1a0c28b03d60a1a172c46f06810b6e16d801705c9189e2aa84c4869301041a4829705b9188621084408c3f17cc30e8463099e0e2230dc3710be60e2230cc4f30a6d185e28b823e8c270b34307c37b05dd183616682f08c170dec197460985a60c92301c51701b208fa24ac4a9092917ae22b832c88df11bc2f546018be6108c309843e8bfb145c06c83e7077917e61668d508bdf116400f440f8842103a2f6c64f0a3d17a622c8457003d179e1ea838b016604d22f2c0c3065d178e10982888bbf11e430345dd80da01ac2ea45db8ca218d22ecce450baf1814328851e8bab114424b441186e610421aac06d06aa134a2e9c0130311173e4e4847a8b97054c2c480748b93010404245bf8086063a2dec2ed021201722dcc4f3031d16de20a81348b6b02ac08645ad89460d3a113c145044e032a22fc45f09dd16ae20b85a989ea14da2d1c4190a6d0a86150829f09dd167e14c82dc8b2b0c5417f459380b6391c03b459187c60dec2e5458d851e0baa2c5c15500ee16262b5859a8b0b01d42c1c0b509af135c2b64581882e0cba2bdc02300b115e600e818e8aef007416f457589e214da083c387016d029e0668e53020d004605380108ae7076c29b4571882e14da2a8c0750aa215b22a9c34b010d0a6e14a82e085330a6c14c84ee8aa3158402c454f896e10fa2a6c37305620e222a4c5bd1cae09ba129c04f04a5014602885508a8f0144711406780ce3922295c4f10a55022e09c808a8a8b019c767405d8096017202cc04b00b1017e025805e80b7012c02d406180960182082c0690209066e027819a80f3019c03c41bb80d606ea083c069020d0bb602882ec80eb019c03a42eb80a20baa0cec04f0339067e027819e819b013406640cf809a033a068c04d01a1032e02680ca80ef019c03b40fd89e203f22a1c6530c55150632985fc8a53194c2e445278ca6187a292c65f0bd90e9e32583a68a47192c2d144d78c961602269c65b1d11))) (q (ReplayFast.packedGroup 6 0x2fd612f879097e735947204bf188062ef25f7c42314052fa6460832c967f12a459145bb864e235210cc2b11a9d02d622a8be88023086c10c801101690e9e0fb8b3e82c7058c1d385bb1c7d2fae22a832897d30bd459f4ab1893228d22fbc499065511e61b9832707a60ac423c45cb805604f42e5447987120cf423c85f68bbf177c19e4a7181b229c2541c4a9098129a600a801d05b9102e193840a881b0dcc20646ad8d5a147250bc5050a7927d60fe8bb293df1414541438d94d20e324ddc9bb12f9273627d88b0938b1e5412f882a93832704428889d07a621d24e0c9c115620f6442049c1908e0f5c43549bb87b225724dcc9bb138a26e44f749bb937627044e649bb93d627d41e889ba93830f2c1eb89c0939b27341e48a1693df27bc1e689be97cb13e427f84fb12112e0e2108b8297c722dc5efc42111192f761e7884296db2db43c94bd98f2e097c4164bd797ae224c20f888697af108c210887897ab1c7c12f8712979f1e8c12f8838979b11640be4bcb866e0d3a3b1c4f30ec52f2624f832c978f0b4c4934bbf895228b2303c3270c0d2ef612583c09777106406183fb05e12e0e1938b829773138c1c98d5a976b10a45164bb38d5628525d7c4ad09812eb617c84889637127c58d4bab893e0b4c1964ba9893615d2507c421141d2e9e1358ba4974307a42644b9d8852108450b4b9b84c61b62551c4191545284e2148a1293ab275436b4b9783021cda5c9cd2d0a352e4624c88d8971b0fec1974b8b9aa635b25c3c6b7120d2e0e5aa8d910a752dfe3b6890696b70adc485876d8eda188a5a8cb5116b52dee02382e08a7712c4280853a96f30ae430f4b77830234ba5bac7a704be20f25b8c4d509b2120a5b7c79504c61b1a259c4b30c452db612f8828960314345804b6b884614ea5b4c2630d9d2d9e236864c8bdf0cac19882d70bdd2d96211843e96c3144c17a83b896bf36f43d34b5b8d52097c3604b5987960f545094b5588a612c42484b5184c2098c3c74b4f807e0212259c4b30721176e30f85da96971b1413088288baf175c1994b49848a0a125a3c4a509912d0e15c8d4c967f144c2414b3984ba1b0a507c423141d2cc61b980810bcf0f542f38520965b096440e4b2b903209644184b29902e09644174b25883615d2591c50504d614f2589c2a3066d179e20d864f0be6179a52cc45309f629622ebc2a31625102e27c83d50bae102a58fc6d104c220d2328c6510ccd2c7627584e107712c6e16588d8962f0a9c1964b15854e2362589c29706592c3e1538324961b1b5c130883a953b193c28e4635953a18d2585c64f0a412bfe22a8afe960f363c31fc63f09812c06125827294071404256853a8093018c02449fd93fa280a57fc50d090527f625689fc93a712a425889d293ff12a425889fe93d3108421189e895fb12a425888ac93730f3c1ec89b888170dcc2054afb870613ba57cc4210cc12bde2018d5a95e709340784af1802e063a577c3d507212bb640982591055185622186150a41280612c882493af129c50047518ea2275a575c2cb06492ba625984fd0cae146a572c4a90ab52b8e36c826110792b8616b8adf830e0c92328c65114291b8625686e081a3013406845db8c9e35b224ac5db09292b7641982610d9d2b663698261106d2b5e03280f095ab07cc2644ad39042097436a49c587a60f541e389c495a3206412e86cc959f1b1c12e8812958f22b425888ba958713e427f880a957f206c12e86ce95772ad45564ab787aa0f1c4424ab584c2096435f4ab187a60f544284aaf903e09743694aad8d8209744064a93904e09644074a778d8609744074923882a248a05cc0310171162e04a858a82ab02640aa43af89fa0eba03cc02d00f129960278a7694bf297c53246078952181a489c4f51225019e01180668e33104c38c417582ea2a4a53ac02b14e92aae1358d6881170134045454581261512553c24b0dc9014623b80509547030c13a4aa183f60a2254ec6510a392a6e1f182e68b6318742d840b9870e02e254bc0190026063a549c22f03492a460b681a48d3f131434f85208b7b366c02d40518b7a0142378c043018d198e331825904ba1bc2546ccf119ee123c66643af87960dc41d749d584c61e92293c413065d141e28384fd0a06294225ac605096a149c3358465099614fa4e8c75113aa129c4ec4751895a12a44e846b38a2a115424146b185720adc3a8455180461542057c0af02251abe35786b305721ac2545c45d003d2a2614a82f88aa3024c2a84a858d4a1aa40c086ce94bb105452e4a83895a14f433385290a8608ac268847a923313ec22789190a39296652c851c950311dc0ce4a7d883604d253dc41704e9162e015858a87870f0c2024a798242172e04a85ca8893112430c40a78812029a53ac12114e929de0358165074129d604a807694e3145c121458b8242162a05bc02b012a02da316c41705a618b413a4a6f8d3e130203cc1cf00f129ae32a8520833705840cd4a698aae1482533c69f14292996683830b1a1d298652f8bcb06162eda52fc30706123432330c6611429296e52d8c1094bb127429b4a5b860a303a287cdf9037d0fa612b820a82d3143c1f48d5a82cf05a40b383ec94b30fb43264a3588aa0cc249fc4eb09c20efa245c93f1809121e24584e1090d28c620b860a816f048405b4a2f945e) (q (ReplayFast.packedGroup 6 0x9c6e84dd9804601d26ebc0a5019916a620985a89bab35ec0564dd39cda08126e8c1ad00b1373e1888a8885270a4c1a882ec815b1c4420983f701f203cc1978245015a03722d2c01300360b7a065c1390b4a032a6e6c039031e0624370c4a106590a7614e83008c8712b437082010c8536e61ad843e9b6b07ec2624191808e06425d9c0d7077d2ebe25686fc928b12a431f86f491ff251413688fe8a93123433444af87060efa12aca150caa15545d7416b84aa05ac2a48e3e88cb114423884af1b7211922e9c4a90ba60a240fd8bb2960f2c1c2484c1f879636d211cc47719d905d60ba8301183e007411c81a49b930d4414982ea8b270c2c19d85929b8f10f409e81548aff00942bf4dc1863e111c1b3413b827637026e2c09b00b916f616684a111b1022e04c808b004a16f22f2c4190bc9370e10b822a875b0dc41d64dc18132054c564805a9b7f0b344e44003800603323f0c5550fc136f627684e10481197e30e8d8f0cbe36e6249817f036a077a6dbc49d042613226dacd6d0c36193a6d8c2cd11b116b604085ac9a73106469c4ae189462b82304c49f0c1101e604b8078942312845084d958a2209246ca4da3809a37126d0c13902c9367e02c800503390fce1f9844a9b3b08043a04d9b882a2aba550caa10989365620082709b27011416e4d8587ee149a6b9c3f7089535a62108d6899bf297c60c4cc381b635ca61cc0db04812bee6cc8afa9827115c163832c97f336541954bc784d2203a5cec4ed09c208fa532c51509110dfe1bf8112943f0ccc0064a1188b2061419849e9817613da4d9cb9d13d222720ddc1bb1365280619a800c933f096413587f492b3145c5fc45078a0e287a492ccb5183206a4662490f841e0792474c2590f1907466c283cb07ae257a0cbc06501e5053e0e88197029d234e133880a917f09342028cf28ba7099469441ff89320cc2095c12b124607fa0dfc4190691065e0f88197039606fa2e0cdab051105be0b781c282b305640f045a18032174a2a9ccc3182606ac66f450f808e0cb20ffc12b03fe0d2671b8130842b0ccc22b8297064906e612d87a682cb0284066413384260792095c16509e6126409584190a6e387409981b902ca0a0c24c820983f213220dcc28b1b260fa2099c4f30932106429b8d93001904ae0b28499025604cc20d85f7008236520dbc2130327077c0acc1f1051104ce24c8a3504f2387425f811509e614dc272807303720c941a4800d050607440db8e09032604bc09980e1026e085421d81590b42171428781c50411143e0f8850e842b137c27380ed042a26e469d83be83270d2400681131566352c04081c30a1d04ae24c84f3025610546c4819309ca0cb2095c12b03fe064e45f85528257387424c84f3032604ac093853700e6137c27380ed187208541de89b88327059470e819303ff106c1b341939c9a00fc13c8499097e13cc29b81ff037e064c01888d3031207140408213066a0744006820b03ea0a440de812f1c12044c104809f14ca1702469cab3025d0cde19b800c8bd700fc04345a7940220f22a3c4e70a6d081e158834283a703644cf81f50c2d0596469803f02ca2f1c24c818908b20cb20ddc95904ce243a0b2cbc71722387424c84f3038a02042f58d9b082a362427283250666074c492820b001a06fc111827703ea0bec2478221037a081c0b285470b4e06ea469cbc70bed17ae5e384990bd522fe1a4849909e6075450885728e9f14546cc84ee8e93234c474473f84d222fa39ec02500b51cee39e874904ce1d3a39cc73f0e721cea57dc51715f52f1e5e385529b3308746cc45538082154a6b9c2fb077d249649285368fc7035407947dd8fce1f8c20f87dc978f35cc5e383489b33087c00f4cc199ae30340d58cc08e7f09ac136873e9ae713cc24c8d7303aa36646cdc08106cd36666c48a11899224960fc800c91d3249413688e893d3108c508491593d224526cac2dd08ae0cc26b9c04101021264279833109ca115c2d182dc93e3093467949eb981633540d58cbe817f1064691801f017e0cba4ddc71f04b21c724cfc5171ae52316134826b118925ae4dd896b130a0f4c4cf49bb93760f5c1ea8962922b27ac21489f0907720ec12c882291b7245413688da91a709ac13488d29b2310542ba45ad883616b26a2c5111a893636134871c943f13ec50f49cd8a3a28544e64d8b8fee09b440646518ca228b22adc26b0ab5362620a85369b0b25741e8897a9b03209c482c4511209288e27c84fd1445125e0da8323092d35fe14a82fc9adf11442484d6589fe2e1a4dac2b91369358e200823c8c7f187431f462b880218aa4dac2b71369354e15987ba9a5b0f3c4f645978146165a545c45b15151f6e21487da977f19445df4b7788a22dda535ca6b08c917661e785d894fb0a9c5dd4a6b88e229aa3b7c51b1a5a1bd231ec76f0c7901f603e8a7c9aa31eec3984d4f86f2086c3244b97972e1e9a5d4c41b175135161248272812310840484d3981860ff4197449388a2124a666cafd191b129c45847d98fb2131262bc4530a12129c627c19908f530e6070812e85930b245dd4c23984620ca617c2b7107d308e12f879c983f0a8418043bd886a0ef22ecc4fd0bb118d627d863511a9301e100869e97f712b44fa42a587020bcc1524bf9870213ba5fbc4a9176518061e986011a9d) (ReplayFast.packedGroup 6 0x12a431f89068c7b18f42604dc7882e0b9a11fcdaf047d36ce10b86488c8319046cbc543189d35d620c81349ae3062c0c7849d1c9d34c66ae824c98ab0dc427e8d748ebb13b410f821d11822722358c2cb18a905ee358817b0eb9332e4248cc9907e1d5615c884082f705ec35882b10ea91ac6358817a892712a424943dd86ae10f41d282eb1bfa0f7265cc26704da25b2564c30b1b8e2b247004cb5809606ac6c14cad83561312655c03d010906861f781a091bb231446e4a3d936628f247ac49d11e9321e2f4832898a70a8c1994c4d999232e40d48c1c84e3100c28882709897147471c81b098830ae42314a7b85aa29ea2d8c5b10de930fe17a89349867128c0f2494b9296310461e81c7187d177e19385df0ddd30c61bd8caa98570b3417784eb13912f16250832486470a9c19185ac96870f2c5a1463189aa18c25c9c25b103125ee01f80871a62381a4a5c94b19960734657494b839e072c65645af879e0f544bd405f83563712003c5af1b5a17442ae82ed000e017a48ec3b505fd242604d8dd0833f36cc0cf4671853219c2054c32f0bca02a247ac49b11e9240e12d825f10191d4e615875291cb06b465a48e391ca25441338908919b240c4d382671295232e46588e304da2472465c26b04d2232a3a4c8e504d609a446641bb8e9206ea470c8e104da246a30bcd990c2d0636279818c94db2fb45e8847716b9264e1d48050927b0114063493989e2093453640b989e202e2464c0ef17451cfe6588cbf0352302a36fc4011ab517d6134826b119115be135873e8adb23dc49c8267130d0e7649e88f904ce264a082c26104b21b7a052c5f51c8101c6052856d0ad215bc6e58071085a0e7474d8104966f00ec0324b1988020fc4219419185c200740c84adf86220cb21c5c37107960e2a55bc2cd153528be2868af693eb128c698470b8e16312a08ecc31190e04746294919823a30ca08cca2f023117be24f85ee910b12a44fa4575893a15d243acb93120d170604084a3042617046984619894218623cbc4a105b22b7a2c4c08503c515162798b0883270ae448341599c8e151209dc8750572218a05cc24d174501461e280b30a6613cc27884f5017203e40798d71070e04ec0c9843b0896246412682790f2e0edc0288b2717820b6c19c8b370b122aa2028c30302b207a40f68b2714fe2f445ae8bed013201423cbc4f309e221f4442872703020f5c3cb8843041a37c40ac491989e6136427880d9046e21f444283d7108637c448c8a6510fd064e6b883c5016602e407984f10326036455b887a832735c409d8b1909e205fc1e280b3017203e4298824d041a064a58cc4f309e22c641ea8735914e1cd40c087a4963313cc3ecc72b112a06043cd413b9ae20e1c05983c5017203e407984f30fb204ec70147d989e613c406c824510fa2adc4428727105a21ec1eb884306c6220c10087d8827735c41c383c5016602e407980f90a6613c4126813b0896083458c8df118992c6627984f502b22f045a08579808e15e417041599c120a2209dc3c5016602e427880f91ae213d44e08b1902760f1405984f101f209342988bc5041a05625e2c115078a37ca09dc38709e204ec36683d50dad04ee278824d016614cc27984f5026a13dc03d813b004a29cc531857905c52c666b8838709e213d46f889c0827713cc09d8b3b163229cc5db81d5031e02641448b7d02da0c240fc8b4d1b2e2f1209dc27909e613d429882e305b60074181818f02760a0c706c1f103bd01460d48050966f0d2c5e04b0983aa062a09dca63161204ec59b4e0b80b62b240ae4e09860607e40fa8b2714fe2f445ae8bed171e02646cbc1ab00a135c61e280b3017203cc6b884f510ce03643fe4d71878a365c26a84f109ea136c4338875077213fc20e851d0c9a349c43b8d7104da204a701c18b1681365e70184f51b2e21ac593843d17cd365e1e280b3017203cc1db8d969c07380c6cb4e0585120932701c3c5016602e40798533089610ec1db80b9164e29fc5e8802501320c2402d842f07b9380604c805a9bff03945d14d9789ea219a05ccb271746039457380a11b42161c6cb8d7b01722f026fecda90bfd37ee0c087949bf30d1c1b44df782c206726fac13d0b150426084805e9be70c842e4c34b0b9137c61888bc09bdf13c427a89c09bdb13cc27a829a91ff23fc51c4de983d21212627c509189d37960fb8ba08d5b114c25386ac9bc7129c2604dc383f611922d1c4f50b45187e30f85ec8aef00542bb4cbd89420cc2655c41705a60b9a57dcafb003d1f663ec84668cb309b427f8c030cb228522edc2b10bb5300e0cc8dc289171f542458c028fab1f540d581a9195d1f5665581ad19791c5638a82010fa937860b685be9ba737440d68dd29bbf0dec28b80d9077d37762108a2c9bb70fdc1784d57806a021a645c337052e00322fec37b0bf9316648583d717251c46388841307c230b602282e68ddf0ddc3774c2b9856322c6164c55893e0caa46fc34711bd2a6e1bd8a9a98a312b42808d5698570484616491f8242045c61548e59352247c13688e480a30d640284c358752368215fc02905220cec15f809300b930961fa8d5a823304646124c21986a3082626c3b701ba006c17c411998b204646284c35989a046462a4c2d986a045c6164c8b823a322a2c4c095024229d42c4815c9ba3))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4401c818f044207d40f480b1019235ec0c6817f00a609c429c8dcd09ca115c2f48175013e03446718d0119a23444654814500d6027413f861f01960d5c21d84371a2d03460f781950a0e0d7c1b18333086e294c6708d15194e343c1d5835b013a03423aecaa1152207d40f48b488e9b13f4403474b92b22bea058cd7b02da02c454d816d00722a4406a818f0bd23732058cd7b02da2a8454881f5016203ac29c40b195422a44138816d03ee07d40f480b11af605fc0ca80530a7209140778dcd09d60bbc642874b18ca31cc13f8c688e9731dc624874b13020e1c63e474b8e961d744d784a713551d2e3a684a70e951d7627d8c4a8a0f23e4283875d0f0a22ec25888b28f0b312c25684a70f091d76625872e8a732e746e640b1863e35ec0b6831701620e9649f8dcc816335ec0b68a9b1af60c5c1b1835f02da07a454881ef03ea07dc21b8271007206240c78dcd094222646db875d09d6115c5ce8ac9066603ac05880fb18ca0e9429c8c66874b31e463f8c6b18ea320c1d2843d04fe262229cca331442320429c891518e231bc1c38c469467123c63d4a21944228ec52a85d914652b2638882ee85830e1c01882c0954335ec0b68a9b8072063c22a8dcc94a701ac0368cce94a324b400646ad89f61ab2527c03f031d1f1612e86d682330ba408c46b98f8a097435c4a39913e10a443d4a13942628e2525c13d028e31923d3c1810f4d28de67b8239197d25ee44383cb10ed2506012809900b124be0358dea91f3292c52848d38942226450888c0919b02042518bca91970dec1f382e71a76191245bc56f125d22d61ea8d5e9157093407a489991320cb2063c01b002e031a451c2fb127d22662f48187065522365088be88c2f366430b48819a9624f230bc5171b5e185a2bdc0930af521c61bd863890bf234c412484d863234f449f48379196233240fc81504ba1b22403c4ff09f223e22b8c4f50ae11e864d98a368e2302f4062801e83b72f240ed447b8a0211ea0d0c51303411b4e0148ac88cd7140c5b54271849209c20a7cdab029d19161f38dde8c270f8c30945078a32141a099c49d026518ae1bd8710836f12740db450789f2141a313c0431ad504fe09f8dd68c3f06941108da28c2b07544bd4611839637620edc329065a076c2f5460d85720f5430f454f9ae20792294c3fb0c190c3e140861481ff03fc719422d8846250208fc529045503fe1168899023e220431388b701fe22d41168899023e2204211864481ff047c44088b7045a226421180ff11660c3c2a7411f9c02047c116889907aa19aa2edc5091805047e335822d1132148432b84b717c610fa07fca4f0bc6223407f88810c5608b444c841f087e03fc440822d113209943088d27174a22da07fc11f109a03fc700411f845a226407e88b5023e0f5470045c1893a084c6b88132861b106454d411f81fa22d41168a4f113222dc27c8bdf061903fe33587a101fe228c47d8b0a81ff1e8407f864f0bb503fe28c87a1023e03fc42f411f8be6149418182b106860e440928e0881ff171c2f987a1060603fc43888fb114622dc116889902561b4c446840d023e357a07fca4f09ea105c2e080fe8f4308b444c83d90cd72a9c45a46698a1a2bfc0fb89348c8b08b444c8b8b116d18ae11688990c4f0f3c1e688b50a9f2fc4426430f845a2264125830f0cd62fbc3d788aa861f08b444c83cd0a9d0c363228db6845b1cc418688b5103e22ac286830f116608b420e88b70f42201c313862b106d189e55582010c4e19a240fc30f116608b420e8c51116d1e861868d9511691aae1fb85e4861b0c3445b44738d561472186c22d083a1984132881f04d220dc144825b041a1e82116cd9b045a34fc440422d845a0c3452988b4861b0c3c459822d106e367432a8555160a1312116cd73100e22dc2818ae910be366c18788b308960d741e28401109a22d428d86550aaa1cc45508503061e22cc28d864d1ace349c32a855508e6099429f881f042e08b411583ab195a0c326b9c30f1166365445a8d9d0caa15546b98837048a36d41454d739b2a22d445b8503061e35cc3984d9d916e140c574885f06ba21341e8851a9ae736744594ae99b36043c2258ae910e135461eb854c81ff03fc36982630a6e128c3d04bd3889e313a574c3c507fe10041f5884d116a22045748218945b29bc28d430f945a0c3c45a4a2d88022ef45168a538c962b621ddc3eb0775176e6b688b6861f366c55788b7145a112c1e28d6d0caa11cc529851906c6213409588a306c2217c15985db061e21c400585a894a70d8c4268a2d0a6a126424d849d1146217c3d082b314a6193c30e8d50960b08043984a53916e13e428d83c50895043e2098d7281ff1b4c0878b05103e03fc4464a2d911a383c107836110be0d8c4268e0710e20ac47018bd3116a294c20e8e410be2349c45b8b471459383e1b0885f1c0e21c41b18e0317a61e8442688b5116e176c13188a31c1304ac3694e078872111c1bd85e5155d380e1b1884d17a622d41e883d7110238064388d61155d37f61698b9097a705a42238bd29be70a9c5c84bd3847a22ac4408a5306c6213417f82e9088a13c45e9853694af0f5c2ed4a53893a293e71a87a08323011c0c84a4b9496293c2588a52949712a42568a4a94a3294452b84a714a911ee22984b108f5374616589c88c7f) (q (ReplayFast.packedGroup 6 0x9843524b4991522e9c44a4b39902617b44084b2d908e241442c430d920e0a9c27f8b2d061a20c4414860d10552cb66c08828962720b44148b431055294e5298b2311751ab610b880c844b0dc427f82248b5b21b42d6884089f71dbc2288875075f05fc1538496844b114c52c82e908fa08941d741b58d5a06d427d429f85fa0a7c173402f812600ba451c45511451db61ea876c8c23024c30845ef8bde284e22b8a1283c707940f381e2806b14bc01a80370269164e0258d828283026c65a4071828201c2017c02f0b2502a61bf80a88e2b026c6e945ad88a2241c37a890518b20a9c0bf8855092f1c5424b85ac8dab1b0436a855b0db11b7636e80fe9617218441487fb0ab62192266cc59099a2d6a582c01700fe01145e54aff942a1c3c32a4afb87fe105454d48799c82353443c4ae990722b9612c8820930b2614419455b8952156a563c0ff106a2cfc4584aa18186375254dc8ab015604ba529cac701fd1afe52986bf0d51286e39583d50e4921a619388688d7f096c35f4a0f87aa0f2c43d49f78d4a097438e495993ee0f2c50d43a78952290217ac2f508aa0e9c289491f859a17da48cca0f12b1238e59688348e931d2447149159842247c48c8c8890372d6448a46e784b6206a35ac6e70d6a09743e046e784c6096c3734a7984c61f1a0dcc1b9104929563fa825b0f15240e40d825b0f3923a648188e90f1d294e131825d0f1928ee15c89788a27144c61f49af935e077a519c455175528c63d1825b104102162e4808504ea03b46e348d18f6e096c4684a279c82223a35cc6b904c61b524e0c5191381121e6e7848693db0f441eb89ec901f14644074a2192fe0f5c4b240bf858e02fa1c9c4f308d20e4a509c2c51791270e0f789c2936b00fc0218134926b115449a829517590eee06c83ba87070e0c4da479f8f3e096c40e49f3894222324f7cd230e2236124e7c2cd177518ae107862a938707a40ef49bf81aa145c1f7838306220efa3f1c0bb0fc512ee28a84bb034612122d7c5af13120f2c4be49bd89320c6446c49b58a2e330a1c9c39309dd26be5a781e08ed3145c1bd83e88c0318043b449ab88b21c424c8c3e71861228e22b88a2930b096440d49818026021a4a8c7eb04b625424acca13144d03de07a80cb01ed252e38e825b0e250fa627a84ef0a5e0cba0a7c3e9029d186e30d8664924b0a9c6a649159a5a27ca275c2591025117624e81e488b71174275845b0e220cba488c9c3079626f2438cc2d065d211627c88448c5714d426442df8c560f8416f887091e709141a048e59832249447281e919c1231e15c8b86916f0f84438480f94ee1fe645b88f3101e1fe41e280c30bca231c2738570908b10846aa480f91e6270447987f98ff2214c6b6864d1a4e203c13688471ad22112479c0af116e1fe4429880f04da212447983c50c5923ce27f8361108217b441f48d78102106c09848b790a229dc3fc88b70eba203c429884f11ae0f1406188f291af09b446b48f3918e02046ba48b790a2203c59c8853109e1fe413688b711af2b9407f48b7878a18b44e0470f89521c3a316c62d0cc115be2b788d70ade32e4488456f916e099c2b788f2918f106419782f106fa0b7c459c041026922665ee8846815f106435580c3015e04ba403c3271a1518a63148c4e8fcf363c31447e1820a209a3e4c95b1686257a0dac1b503f6231a3b6c2b90c1a132c266876d08c51e1632a87e1051117b65bc85ec8ebb203c12d87908e2b128c04081e28e1f15546e184c28e170c9c2538453160d1c264df89b5139d1c1615c895c8c5b1074323415d833227ba0abc1fd0e8102360ae808d02ad149e61283f509c6149a30fcc95180206a464b460b9b5a157402f45a38942168a27dc4fb094e11ca2fcc08d00b5163e5b4879c8a730acc1a14507893e18b2255c4ab0981120620c82f0886f138427183f90bf10b061fd8c2a84e31f9c32c87b083bb0f543ca40c98192032e01b806481930324699847f0196039c1db81e9099214d424d844b06cd032e06580c91a6611fc07a83eb06ce126c5d0411d823a1c2a0edc7090e0a10a43874177999621b4158885a823b04740908117185105d65eb8a391111034627a89b917c1033e62181211939032606480cb03d20a2a064c1e91c3a02740f780c901960be44a581dd00ca008401b81f519aa310c62e8ce9019e039c1d88c6d193a33d40a3827f14f1033e62e8ceb0c1e33cc1c387150f91032e07781f5034607a411e8e0481930a5469b83130076027414a80b1090237b417c837b07ce032405e80cb02ee007a065c1f519150326058860b146214d451a82de81630b8416e849f1469027601c8065013a03ac05880c91af605b45508a9103ea14e204ec0b1019235ec0b68aa1152207d404e80ef0a71027604e81db02da2a840fb8a910072063c0f4817f032a014c138818909421324283409d83b603443ae816d154207dc5488039031e118411081f503d202c40648d7b0606063413885391b9a13ac27285e905de05d404f809d18b6336c66e83870752219a04ec0cf18c233f46848ca5070e09fc04e80cb1309033e1d480cf0b0e163c21585d11b920b0467c8ca304fe02744c880cb8b5e032a160c28f05822c4c63140d181a2076e18b816d03d207bc01c818f031212840f080b1019235ec49f81da81a305b455081f703de) (ReplayFast.packedGroup 6 0xe24015807506ea160a0b1c6cb064e353c0b1411b823603dc12c80111a4a193c2f985190436204410a88890a9a211a10ac81708f22a4a08dc0f70022358427540f791d213fc28d8657096e193c2f98525042a07140088b4b044a1f84418844301ee198c15882af072103de1f38b4b0a32093407b83350b6a33bc647832702361bca157c43f08860d0c09185ca844b0894008421589fe146c32785f30c9a085400882190d5a20bc1b98e4107da114c41a82f515260ac441442258a32086e1f789f084333584415421591d2004427f8215043220cc33185ed169508664c284ff0a36193c30e830c842b07140088d6116962b7427f8875055a1dbc019851b0c9e363c228864d0d82097433b882f064e058c1bc821b07d907464fd83cb1439058e2ee81630ba902ee05d83d707a2219a05dc84307962102008c0bb0022074410a836f042a13fc28e864d1a4e151c1e583d710860d8c2948882842b133410a8899139e0b4a10ac3d907a221ea05dc1d1156a085400881d10a32179c05d8bcf0ab62dd205dc1d100220abc10a82190a32179c112849f09ee02cc05d80c10bd20b241b88b1707190b26441855b110d06d627f851d0c9a349c52981b5158d0896439855b10ed086610a82af0022074419f85af0a32086412682c884330e2c27f851d0c9e17cc10c8857061e089210cc2610d920864361438b84c21b1a19fc215055e13fc0e8851d0c9e17cc19f838b17b22fd44e2821916d90e2e27f851915f602cc28e864f0be62f641c589c4867f074400882af042a192427f851d0c9e17cc28c8b0b067e10942ad888710a6086443b442591061094439433f89422bec05d80c1067d192628c85e786c604aa212c219109d08564748215055e004427f81d10a3a193c2f984a10bce19246a682a711b2096441084ff0a3a19542aa8de3084a225a349c2a71275192643d84251105179e435842510e50c3e6f98d4c842b0abc28c88e9117e004410a81d10a3228441268cf3137a146412681a5169e1efc58f4215802214645ac8214844b13fc28e864d0bf61954246885510ae20fc112885c842b00440e882af0a320964126881109fe147432785f3042a05fc18782a7124e179a187c4ff0a3a19542d98b911392314c67883271112222c394830f1a35085624c85f7042a0a9c2f3ccf110f221a22d7c2610da90abe0e88011055e0dbe1b78ab4855f074415784ff04b22b942128818855f00440e8851902ea098427f851d0c9a349c36686c9174e1b620bac9cf025500460e88175055e004443e83cb10d9004627f851d0c9e363c30e8451170e34bc2ee82a7006605fc2d783cb1882215c008849717b116be27f851d0c9a349c2a3c86707a22104266836310e614a659f897a899b283c43383cf10d513164f68910855f05d40e882af15ba13fc28e864f1b1e114443a876f0bba00cc008c4ff0a3a193c2f9864d04c2198c33680110d910abe262898480230dc4157838b00220fb2262c17509fe074428e864f0ede05fc43a82a71b1e114412c88e9092e2ce2212c30f0e8105d647481d102ea2ad41e284ff0a3a193469380c3015e12041538b87084905d60e88175015e2ad20bac1d1156a13fc28e864d1a4e05d4212cb4910f905d627f851d0c9e363c30e84fb10ea0a9c5dd8b2d02ea3552169c26116b60f3c3644207840e20e2164c3ff19e507460e88aac840f1c7c62b883483a30b2427f851d0c9e17cc1698425098a151c20a812f026a0dbc0e888e9015601bc29284ff0a32128427b8529099a257c1038970899b17cc1b88d4d099a2c3a294c08f15e5133622686ad0c91131620a851907fe133454d442590560dbe20a80c307ee14a4097848101560b640cb42d389fe147432785c70c3a0b24169836f0a8e16bc21284f711d110960e885f3084a13122d7c2c9082a0dbc2a3812f015614641ff88aa8a8f13fc28e864f0be61336059838b10590dbe16484ff0a3a193c30e85c710560b4e20a86ab01860fdc1b78135025e120407d82a7120e2654695834b12e50b2616982c90b5e23a4415882d094213fc28d864f0be6353415388d906e220d43568a58867f17a444642d385920b4c19f44c592fe262c4b2821912e510962f9861d084a13343e4442592de24144ae433f89fe16bc28d864f12fa26244cd837108a236cc48d42d389fe0b2416985af11d2146c3278d8f09f602044bf898b06e2179a169c2c90b5e261427f851b0c9e17cc58942c989fe0b4c68e8a9d17760a9c30e85c7120e0b22169c0c309fe146428d864f0b8e131424082a710ea0b24212812b05a60cfc418442589fe146c32785c70186131424082a710ea0b24212899a85930b244e789731336262c3ad8994898b0fec27f8519084a1314095899d145a12a44d044c592c623344cd4425883213d428c842502560cfc169849f0a8e2a8a212c0c3084a131446684f71845131628c87f8884b13fc28d8657096e193c2e38425119a262c5b289a6884b257c4ad896d08461bbc4b0433f89fe146c32b84b70caa15543278525022a1a4c19f869912e21a5c4bb84ab1af2131422184251b490cfe20c80c3026a01bc19f8327105d1a4e349869512d2110c260843f098a04f46dc8da4919b13fc28d864f0c3a10645c38905054e2a8c1be88e9119a20a24c6ce3d13192da645b82a7120e2b725adc2610d992d661af812a969f))) (q (ReplayFast.packedGroup 6 0x1ee06a81de809301ec06080488c7b18d416885ed0c020ab41ff8cbd0bd20c6c3f146358c02128419585ed082a18042508bf90c53030445946018baa23a22fac37b07ce2b220efc24303e207ac0ef45ed9576175647982ac8b97260449145af882a239a2d4c5af01fd15be21c810e8adb091414545298d7214a412a86b48967299c54142ad855a15bc25985830ad915be00881b709672954156c56f0a320ab42ea85cb0b52128425987328b9700442ea85cb055a13fc2f687310a3a19542aa84a1146a378c39744b389fe147432a8555097e28d425945ed836e1d9c3c087890ebe1dc4205877889671cbc2598baf0e6d172e2b784f3082a172c2ea40bf8f2e02fa2eac2ad1295172e25085cb0a6d168e2e585a28b9f2a0c0dc4593944e21ca156c4ff0b260ab428e8655091a155425080ff146a173c45d82071159173e2678a831161172e2728cbc855b164c27f80ff0a3a195451882ad0371170e3c9825b102116ee3cc825b102d16be43985d310ed16b644785d3112516a648f812a8b2700440db8ab101fe273432a81b90f3e1234103457b97261e6a2b7cabb0ade06dc35f456f95a615ec35e87fb01fe15bc3ff83270b0618d44024583894228d22bdc0ff13ee133c2bd86d1146a128435f457b84ba098c40e8a3509421e322b7c2630f1515b640487fb100a03fc38587fe8ab7098c3c945478a8e0f645ee415982b215ea2a6c39d0ade0ba43a4454790f60f4442342358a2e13bc1df823500190f0e07483c28a7f133c3dc453d87ae3902294c52914f21bb2294c25b04ba1aea28dc6590f5514161f3860e89f70bec19f445f82e2117a275c2170b9d135e46a87e718ad133e38b8b6718ad12ce3a387451bc61d0a247c4510cbe18a223cc0dd01e511ce3ba8d8483fb07f4239446d85621c221c7c38f13c9099e13385f511c1118e29d84b10cbe1992214c42913fe27f2133c9491342099c480439d88c60e7208fc5050a7a047c333446391ba09b446289168853282c4eb8a06856310a415889f884d315b446d826904d6230a212c42514090ac615882b713bd10a615982b713b9109615c89e2875f390c51443a7894e0e9a0e4c1c919750e3e15c8a08871b26cc51e87a1083e2892150c2a1077d047608e84d6867f0cfc66f42bb80360b8208ec11d0352245210cc2bb04310e2e0f481f505110e2602282e086f31ddc3b286010efd0dd604d82050b86158470f8d9e86df00940118c268577274415d433f94be296a187cd1919a6123c689430d895218f2169c761064e1dca164c46d0be10aee4e989da855f10a429f42258966263a10cc75113b106d632084c082a319bc545874e823706b42c9401180221fdc082c2590fe902f630e85f308c6133c1c740119c6623a4008822509fe041428e864d1a4e046a008c105017a004410c8991044a13fc28e864f0c9a349c2f984f7036a02cc58d815110ee2cfc4394151855e2cfc429815111250abe4478151109d089605e8105044a14645ac8ab4844b23a410cc0bd020a2ad427f89850a3a193c6c7861d0429041608284ff0432147210dc3e706f6371a10ccae902c6169a10ac451170e0ebc37a410591d2041405e851916b22ab2082c0bd06c2085400880bd020a004427f8519106220cc33183d518b2086c3f04215802202f408283e706f6164420b82e7054e0d8427f883110661f841ec8874820b13fc6b083610a3a193c082899b132a2cc44bf41059b1e146427d835f12d502f608280bd09fe2dd410a8bce817b04145a880bd020a00441f584ff082a112c20e82190a3a19346938aab16e9086628c83630256358427f88290432308a103c4530962313a08dc6f7167e2b8a082c11b020a13fc28e864d1a4e169c59f8ae8820b041408d80bd0a32179c55a415187ae357a082c011017a046c27f851d0c9e081c08284eb09fe14743268d2702a2219459f886082a313fc28e864d1a4e193c30e819302a22cfc45242078c3a35845b44105823602f40088105040e198c5a584ff0a3a193c30e819315b9081e27f851d0c9a349c3278d8f0c3a0fac20a83630896107455585ad02a2278448589b682a313fc28e864f0c3a064c4544105893a02f400888b7124e041208dc1510236004405e83eb0cc62d2c1128833040e1f841eb851913e1081e17a8b1f055e13fc28e8655091a081a157c4a10a3209346f287bf0e3d089633184ff118d054605e811b002213fc28c8151044a04ac28e864f0be60abc0b18979130e26646a8896c855f260c4b489771aa2265a156c5551505089627f82f50a3a20a41b1864f0caa363c2aa8225150620e2112c999136216ec4d44151905202f408d801107d613fc0a882db043225fc510896505620cd4403899484332e1c159870482a313fc1b18151134e269410ac51d02c712a453741518d6e064c415411b817a004445b82a71aca20cc25082c7066604162d480f784ee003205ec0bd02362d4205ec11b038a03dc0088b4b02a2098412c8b5b07b20f54082866302c61b3c30980bd11a5058e27f851d0c9e363c30e866d08a22e1c37a82bb055a058a0a8c11b16961464126882f064e0cd4678411b81ee00446b0811b04b2204c1ea8818823703dc008821907aa20c207bc8e9023603dc6928657096e193c2f985250022071428c826116b62d2c10d824d0fc2110c0a88cf307ce198c1588aef0686) (q (ReplayFast.packedGroup 6 0x16a40d24113807217dc0ff831305a20c7449f80d70bd100e608983a5007217a418d89c88bc309342f041138636044a2f0c1bb19d1044e1d280390bd217b44f9836b02261afa11cc23919ed0e9618d83a4895f0c5c25745d1862e24fa1d2c3ef062e006406b83a48acf07b46f44031806216342f085d11a86159c2fc81648c030cec2c545ef86720d9a1c6c1cf02b109f61c681dd04f917065668acb0a6d0c8e228832289df12f467b4325989a07b424542ed8792253a165c4e515c2128419682cb069601941a2814f829e0032099ca010a6d02960528d688213105409989b50b81003e04c8e0a800f13cc192852d09dd00161ac8477000e2a04007800502120bb22f6c5e9179117660c5873516810ebe00b83ae8bab05fc056445b84da176a151c24b128d0a5e5e38826823b061c0c2801e80c302640304119823a1df43ac86a702321daa08ec11d0dad069e1998297054627220cdc1a703350dfe023804103c509d60ee80c308b60f14290864f0c3a09d415385ca84eb106413a812f86fe04ba22dc41908b612ea2e5c90701fd0ebe032815a84fb0ebc48c8a1c84f709f4140827b193d09f664d827d19ad170e15c863e893f127c57545af8186376a23ec44f08f90ebe48c83ae8b5b1ce439d42c3996e306c0d48cc68577004c15d40db85a20b0c06d88c08b47284c4f485a28b53115c06a4545884215122d1ca11003e061c2f740d58a2e366406a801e81b7036c30b458f8a2e163a163c41307ee27bc69182c705cd0b0624c8dbf0582304c4d545078a0e11645d5450794261c4428342d7884210fc32e8a02858b0b1416b8d98895b12b452243238c7e0c8c583458f843e30e22b8c2b710a9156e3e2882289ef1e9412d8822869f186c335422984522a241a7434d93ce0ae4506430f95fa03fa104c433061d07760418010830303b427b40a9929a096c3f440838152020c6b08084815302142ad841b0106030c097874d06fe02a413a83c5054e21d407f41578302252a098c01d0c4d020e042855b0106020420d81310ce613da041c20901fe28c40ab8265010606e20abc34d041228c407f857103ba193c0ab41dd88c218740ee86f48ae311442908a6b0f0a12a45cb42098ab6126c6ac81eb04110d362b8855b08c22b0c07f834d0b5115c61b0855b815a05fc56186dc803b0074578454b8dea03fa089c5af0b96044a29cc18b0159021655d808503250d3662c854a810b2abc35f8a150caa14e4251870f15a62854327861d155e1bd40bf86bf0a721184099807f06be0d34407890b159e15c42738085128d152e1ae880e8a8b108c381453d856e14f229cc53908ce05fc12e86dd09fe1fd229cc6bd09fe119c0bf86dc88e732ac0f14467815a2aea1c1c01b070510de21b8d7681a7351c06940d189e20342116c503045910a62a2861487e71bd4557439b84ba1a9216cc6f5126506de27f88f6815b02b402488a910ca06dc16c889f0eda21dc1cd8d6101f6221c2ec889285b306dc056804910ca03fc45480af10ee0ae45c388f3158506de05681938db2097441240ad836e02b450a86550aaa0b64233819301fe10a41f98a150c9e187448382a70caa15544828a831776213a214ca150caa155421483f3950621820c9c467015a06dc16c8a150c9e171c30e841508e6064c07f8907120a174c153884f116e0fcc441841d0dde16b2239c467024a21820c9ca150c9e187407f81930b51119e0568213093a0a241328b471a510b6650a86550aaa03fc23382d901fd119e50a84670ca911c640e825d0da110a6541842888cf1274232c213168e1192214c89b0eda21ca16cca8315a50ab654180fe847f084c2b641df848a2e8a0dbc0ad009206dc0dfc8a5024b174c07f40c18df203fa056c8f3129602b40dc40bd84b62092056c049015a13e44818b7701fd02b63c98049015a240c50a864f0a4a1afc20c8d61018606fc0378d57025e02ac07983fb0a72203a056c0ad009202f4454887710ca1db444f40bd809202b448180c10b8613e450a864f04b6187405e88128183012450a864f0c3a13e43ca8793017b183415c87d908cd02b6056804901821cdc50a864f0c3a1cb43928723032603fa056c0bd03be02b45cd80ad0249077e05e804911521e9c11f81df0f7621dc15c8864847f1ee43e887d709fe0ae436d41df88e219540abcac30a3904962a586ba817b02f4060c0ad0d7d02f60248a150c9e187427c80bd0dce1eec060812505720d8c0ab8860824b13e41b1815710e503060608c2f10a903066a98754817b02f43ce8a150c9e030427c836307fe18b4132828903f61d043d140c18f2a03043e583d711f5030652b8790817b02f450a864f0c3a163c3dd826316de0ae436240bd942a193c30e879d16de02f454286af08cd02f650a864f0a4a156c15c80bd024a0d0a056c0c30682030405641dd94361f640c081dc8183355c07585b680f72d045ae81a914fd0126024845503bd01262f686010942030415680490c02128415680c105a2077c03d85e883bf32f4300407b89c213b44e1807a81ab036c11f40c18baa17b406085a311d103062ea8519018217b409588e91382148432786550be6155457485a70d26130421484ad0952390451540c18bda030406183f709020b646ba8087094211ca060c6350bda0ab430084a10c7a01264e18bc509c213b425080490bd2) (ReplayFast.packedGroup 6 0x19141f385fd00fe02fc17b80c50a5e034c19b843505ce36ac1a582de818b191417b851706f613d40b88a970ce217d205fc64509ea232c17d852f125501fe32283e71ac2036400d800d0082145c1bd84f50b220684179845f09ca034c19b83e9195636aa00dc64500360c4403f401b80360f9c6b080d90082145c1bd84f50c1e0b9c06285350a5e162415081790e2101fe00d864507ce036400685770b4a0a54388801f007603ca00dc3e701b20dec2c884a30436160416a80410a2e0dec1ca83bf052a0bec00d80d31c1a0cda00dc37b09ea006c0a8400d80820034489807f01b20f9c451407f80fe0dec28b8613059a0f8c38c80e1077901fe02081d2801b0f9c2978ab709ca1e5c165804106f613d43b482e7124e003403f82350466034c6d58cab017e07040c28bcc80ff0194039404189da01043708d610082087c274851706f613d41f3821b0a0a0b9c098853508e50106020821d043e0b1400f4041843a01fc022804700820dfc192853507ca04d406a407f86f6128c03f8a7b0086078a192c01706f621c429a837f0be90b1614a864481ab119c2ad40b181162b9a00dc01b00321c444df8d4b05760b1406a80ed01610b160098019058a0b2c2d040b18036004c058838281ab006400d801301a90b1627982c508d21d2a191c5a315750b860b68a4e83a30e8c0ed8423064506f616d82e1008230ca061c1bd006b00d403240bb818615bc05d412f818602ec0578aba817704bc05d83cb15d904be05d83cb025e035c43640bb83a22634061881f082a0f14225841d0176221c1b18bbf12410746061812f068209140ee84c514320d8c4ac85d303a104be061808901fe25ec2598062818713341e280c3064a106409785e48187030c192cad1079e207a048c3250122076c13187db0fbd0c963ee826303b61c1c191c41f0e1902462a2826301210c761e3834e840308045fb431384da285a186c0631171046e013811a85cb0f2c62a42a187020a82169c1ab06e90b4620a8aa10b5d0b1e1d78a1e8337009c305819a853315ec5958299113636dc25285e3054622741328d29113d0a8e595829911360a8c2bd429981fe0a645958943113a12fc16342998e562004169889d05a2225426788970af6128425f82991b6228cc1b2429985a22254169889d1002133c44b84550af6128419682a70e2e193c2f982e505ea0a642d18ad085cb21ac43d84cd1a990b4e169886b165622241b9872b10022c0444b8453094e1424275881885a715ec168889509420b4c42c82cb0b550b4e444832705ca0a9c37582d285cb15ec16888950942200446c889709ae1caa169c88910f628e42ef42d190020b4443d850b113e2064136830c85a32cac0418aa7113907260e48e3a858f227c27c80ff11360b1c254889e858f29bc28e4299897e0d92120c41704810a1666684c2847729fc118cbd1060e2f020cbc6090091062619c8466821f175437a40f98962081c2a48b2281130d841b1849901120fdc087832d029e0b741d780f8823304ac55d410f8112139407cc4990891022624c80f9029e13846ad849901f2053c0448363002e115417d8b1d0896104c20a810f06c2062402485f70b92364c07985b51bca04620c4c0f90112112c20a81870d7d053e287833081f30d841b184990112112c20984150a5e043c2798bf9029e0cb407c8499029e0cb41b080890896104c1b18d4b082a05a46ca888101ba065a07cc2dd14d2062444080f301f204cc126823b04620a620a7c363021e0224225841508260d8424c8bf908ae116422a82fb08d20cfc0c487e1026736dc0fc85e2821f0d8c0448361093213cc09983310bee139427684e10076043c2cf413386c6023a044c439093213cc04484e51a8102261b0813302d20d8c0958089066a12642798331011e053a099c169041e179c1b0849909e61114099414f829e3502099c13303e226ba120c2cb0c3108e61bc8756842b14ec2a4847a83cf2e5c454411383ce2b5206dc4a90645018e51888bb00c621cc06d8215094a0c3c11c82a7183e044c44183d7016a213a10ac8bb142a19346938821111e194437e8ddd176a1074404889b110608546a383ba847322ec06d84a111b20c3a10ac0db094222ec2798d2904ca00346c48ad28227018c6b685570b25036e45280d715d1018e56988bb142a195c25b80db00c6226c1e78b6481b7358444140638826036c03188a50226288c37b85af054e03f2089c063114a22dc15388bb09f203f65c380fe81b7018c45280d791e6020a031cad300c601245188413136a0614163406395a622ec50a864f1b1e187427c80ff01ae018c45240d78b4628c2031c215146100e606c80d70072018c2c785171b7a09044f9821d0312010c07840d785ea018c548816d01b607d40f480d7065a128414288e881af018c54881f509da180a031c06303fe17dc1688ab10bd2035c42640638d62012407e84f701fa1ac40248039127632f425082a7089a115445789c300c601bc08988f90649044e3c187870ec20b4c25382e50921018e25081e2807300e4358804901fa018c11c8313063a0394075893f066232f429a8d57022508e601c832900c60fbc07285d0822704d44ea406380c60fbc01c81130652321c27080d7095d044e07e80390d6201241d28513115e32fc0898313097a08e21d2c03900c60c6c1948beb08b2)))) (q (q (ReplayFast.packedGroup 6 0x2d0439a80830e59035606181e9041e13cc278818b049a24e465f8b3503522f52061c4dd03d207ac538403581ee00d45808a92806b212c53b80c3006a1d7406a89471525035612480f6818700d423a885301ee213c10c872109de091c0ad403588ea030c25e821901aa00d411140d5825203dc59280f70252364406a80c3109e214c07c814f01ee2ef41e284750432213c4298167138e0b5c4e54167909e114c0da8720829f259c4b089630c0e256a07cc14f10a5035623a80c30432213c429812901ee23c40b388eb01aa3644477860711d9035649682c68187214c07b80c311da035420e84210c9623ba06ac0f702521d7406188ed10a603fc25880711092113c28088fd08c60c9c12b8ba911d5030e42980ff096203dc23a875d0e4201c4424812901aa066424780f90186085410989611b2210844b14167909e214c3ae85a301b621220adc827052e190a0a7c26b02ba1c82094ca9301ee2ef420080f70a5a14d43ae857509460d9207bc0ff10a21d745498133109e12cc4294097812e073c10240f185322614576876d01790136077804c818b075405640a3952e02b204ecb7b037901c60388089018901c6051809d12863574055869100e22fc4125827309c207fc2d08499065a137c0a780f705ba2ea449e8129085202243a9814319e90276051869100e22fc4125827309c207fc2d08499065a137c0a780f705ba2ea449e809d01e1050e0e881db0a8a1c1a094c0a304960a2a07bc0171afa304c5098bf8814723a4038c08909e601c408684e509c227d457b836680e3043404486e102b635146ae84a10b4604cc0a18433034e03dc3b181671bca028c31584a504ee0a9c6bd84c703c204a4038839d19821c9a038c27700e2330467f83c70e4901c62d68269078e0d3c03885531126305c2048bfc82cf100c2d1808906cd056e5dc8d388287022414c414180221782086c1331575040e681843d193d02760478b37065500e60a0809d0b7a040c01c878f04c2273c354403980720272081c141013a097c0818039848a00e2081c263139e1b0204ec09d00c6040c086888710a620f439b83d1180d043607f809d00c6058c08d409d820611540a081970a2a02245c88b2b0a8e24d404e8bd70866056c68a8cf5045e0e4a081c1410206018c0448dfd06cd040e22a8141032e05fc08d86550aaa16cc32785c70c9a05c420981790c32090407f800b0ba6221c344873710a6224c412886509fa06c40d984ab06ee0c9c69581670406040c2e385251a3e0cf40a182a9056a04320bcc14108aa065c28a811b0caa155426084a51afa0be424141718a8e0a6408d8657096e2f5c21f4151864623a20a0c11b0caa15540a08499094203fc2e780628283046c32785f30282052c03184550975052e32a85550559049609288e88283221c4bd8877162a3532098c0ff1506169a08dc8f3142a169a034c069023504860348140821b01a46d3410b80d20e82083c0691d650406034810081eb01a426940d980d2094a05fc0691b0d01de03b8b9e807300e422a80d8807300e458d8d4919e211fc58d830308aa118418b831118162fac3708ceb0bd6310c15f81ed13d500e601c8b1b08aa145424286b31a920c54188839917d61b840f485eb03de1ef454687ee807300e405a8106807303d42528455017e2c6c532803919e60c6437089c919d607a42f581ef0f7a310c2908d7d0caa0ccc2aa8cf109820cec3e74039807202ea07ac03901e9041e35980f5862a02ec67940d98346299206aca911385033e4d38a3b130d02de66482b30ae1028e24c81f3041e132203ec07d039a073c5b1407d965e072c599407780a22af2038cce103563312015c13d02421544015825f021501360348e1d1886019459b803719d631740268cf500e233b41ab807719e6039c6368a4b193a02841d580950d1901de1478387060a0f7464e4071809a33d40328037166e38740388ceb18ba33cc6218c9d027a10f42c5860106723524678407180ca00dc62e80171c3a310c0738c6d193a0be41d183eb1b42161c2b585ef14e901360328037002e013467682f9076e0ec407a404d9c3a2cdc032803700e2013462e8ceb00ee33cc03e8dc080ef0f141c3830509022102038c0cf18b901360348065006e317459b8ceb011e32c40108017002a01c467682f9076e0ec417d85f518da33cc5f580c9009a02841c381070e0232fc37d857d02c20aac1cf407180ca004c038810d192101c60348e1d1886019459b8ceb006e317464e8095051e023c6588021014602dc67980e71b8231b419c80770ad201c43718ce903ea32fa05bc3c5070e0c141e080b703121bfa069cc05182211dc60e40c181062afa05fc49f009101b604085b680d7052c213844080d302fc0348a150d1501a603580690c9e03043414069817e146418680890c9e0a642e3806900da1a2c20786808183363c2ee80fe80d703fc34580bf00da01ac24a8a14817f02fc06040c588662c6437440c18cf2096433a40bf817e1a6c34340bf817e1a1c3408bbd07fa100c1258aa7018218142a0867f0cf619f420f82ed0f5e1a12060c06900da1044690869c817f0a8c35040bd905209644084085817a2854327825b0c3a030438e401b8826010400d83e1186222dc49380f70c31010600d8d61008101fe72781e480832c340428adc8037006c006804106f6) (q (ReplayFast.packedGroup 6 0xd2c14d801500ca027407681c3004a29fc1b78405074603a4014833917ce2c9c09e805f00b205642ae8a87184e36ec0b2405f835a2d0202ec03114fe00145e0805d09ea13cc1b080650a6200bc264817b035607dc5ae405d80622c9c1b38ba301da14cc29885c117ce04f401884f109ea10141d18ba301d229fc02e89410aba36ec0b28ae680bb2e8c0748ae7067200c427884f5080a0e8c6d085871b9615ac53a8aa900ca0d1c5c78be7027a29fc04c804b035606b45a084f31c9a0b845a28b5306a624ba018cba314fe01745f38319062a0c0c07480ed0a6614c45e88bc115ce17041ab83ab006101765f3800506c62c9c5f08043887a0a6201ec4f109ea26e41d18050805f01945c7402580ca01f454c8a8f038e2a52002c00500ca017c0218303005e0c5418c8025178229fc5c78b4117a201dc2ae8da9007a0e8c2c6835903f22fb201ec043060600bc53f8005063200940328b8f168201dc2ae8da91cd20c545e8831917820a3c1818be706ae0bac1d58ae701d22e8a017cbe114fe010c002802f007a017203bc1ad1b8901761818065171e2d041908bd1035a026c013805d0aba36a41498d3517b500f60178a7f00860c0c02f800500ca0c445c78b41004a06b404d808b00b900be53f80430606017c00280650a6614c423a8077062237c45c78b41004a06b404d805d0abe158c215842d007a0a741808bdb002e0a3401785c1070e0af419c833b15523834043402f97b613d40638115005e2aa40938b2716061b4c09b8be71cce055201ec0430606001403b8311004a29fc5a08065171e06b404d805d0aca17142af856b1be2012c02f853309b2137429883a305e601442e08079007a01fc0fa8bdb16ba0a440b0810b013e007c0f8817c80f32d040328b8f09e613c429881e5155223a439a8539067201e203fc065171e026c0d681f516ba066c11080b904f2081404b81c511be2aa203bc05f03ea07e45364043800a01dc53f8b4117c200cc0214077806a017c002806514fe2e3c5a081ad004e01dc118807f121211d4045c55d1b5a37dc0fa8b5c80ff01945c785950ca611bc1da8be717b6292c0fa835302422d7203bc065171e06b427984f505b60d2c19c838d1551017e53f805f00ca2e3c5d88289164e23a413f81c50e29017e0028b40808700d403284f309ea0c2c1848bb717020b6c1a581ad06720e3454f40338a6614c401a80df151201fc1d1804500a21702014c0650136024c54c402581aa29cc0198a62800b011c02183031746019429984f30a6200146f88a7f171e00a401285c11bc22d7402f855d0abe15ac6dd8dad00ee01945c780e115ce13cc6f08b5d164e06ac04d86a3176204e402584f50116033409f809f16061bc409381f1022a2aa43088b7281170e8c14e8bdb03f20d545f6407780ca2e3c2798de116ba06ac23a819d02be16fa012c043000a0c545f0805107462e8c2798025003a2432012c065062a2f8402883a31be20e1c0598a7f171e026c1818475004a15fc07980b1015603dc593402581420094573400580860c0c5d185330a6229fc19080ed0b8200140748ae6800b0014110808b164d00165e88077000a2a445ae400580ca2e3c04d873d0aba36ec05081ab000a089c5f681f9176101de26c84d516e207dc2444025804a13cc54b818b00ca03241108237017e2d3403b8b7c8193071403284f1049a037413c8289074607d40288b5705a62e2205fc02500ca088411b80bf16ae01dc5c440bf870e02c627a824515d9010e01a823b174600d403284f30a6229fc5c7804b01be026c5f0818b003a071417d82f908ea0e8c1d883b517ce2b9c0a3804308fe2d740d580b106a62f6c6fc81f303c102c606c80bf044209e46984043828e01945c7809b009614cc26c84d50a622fb4242835b008604042e08d4302c901fe27984f506220a6a023c04700ca13cc27a8531031600742dc82e3069601fa03bc1ab033e017a032c1ed01f202c401a8077019229fc59b80651782005c17e8bd1060a23245f040c981f202c426c84d5090a2dc453f8065002e032207cc077016203e417f84d909aa159a07cc0b1006a01dc29984f309e213d4298823105b60d2c19c8aa917a22e8c1848be1080a111c21d80ed17ce2c9c6fa85c081bf0c2c5e040d58052009c59d404380860632061c5b1035d02c606f830300ee14cc29880c30442077c5d180d501de03b40748a7f164e02c42e040c381860044279835d041a14e2061c0c301f202e2061c07709ea1d3427981dd1036030c6aa40f989e62e8c14182451762077447f40f7822e2c0a06fc0f7041a037a07bc4f1107503560978be0818713cc278827c80ef030c2798129031603e403b80f701aa13c427a84db02822d0439a8539010621b40a78b6106ba10743ec83d51715053e01a83d717c105061f583ef06d904a610680f681f303dc07c808309e622a207cc4f1117903de0f580c309e209345ca80110375037e27984f10bb1035603b80d509e212f447c8bec80f701ec25884a7148d035603b84bd17da07ec06a80df149a292427c874081bf13cc06f83a7147d037e27881dd023619542aa82850619035607f84b1094e22ea03dc4ad148501de0f484d509ba13c403b821103d6090c0a0407780f6037c07381e90746137427881eb042229c4126807680f707a410784f309e2030c06a818b00f6) (ReplayFast.packedGroup 6 0x19542d9800b04ba09bc2e68e570a460404027804b000200240c181b0800f001c0108023001606fa011c00b1151008600588a9001e001c0108063040238f2010c0070022046c32a85550016268c54189a4800f002c4c2800b000e001448140078046001c11f8020800f002c008821300520a244548265000d008e00589028043002c4c2400f8042003c28c89f702ea1ccc39b8a150caa155454187308043002c396400f8e6e003c21d8a1b0061007e205802880370d7c01e400f93760a644a5871d000a0e6a005c1dd0236193c30e801b0016007c233400b83ba046c327861d0a9605fc0108e3303ba046c327861d001e002c482890714fa00d200fc17f07e5003e06b80268017077400d84610236193c2f9801f001e008c0168b4300162052016c023004f006c05e4023803e046c327861d00460ae462084cb01f9008e00d80ad0036046c327861d001e05fc16c4021803602b2007c01f001e046c3268d270c9e363c00d8021004613e4013802d04b225dc319824f092500b612c8974804f0ae407e4023804226b4010801b0236193c30e8461120e0964067402181fe046c327861d0036043a00fc00f023619542aa8873055a21da007c00f0236193c2f9801f006a00a429e8aec803f0d8c00d800f08c203c2007c23f001d006e0ee811b0caa003c25180ff003611940ee80ff001e128c0318aff023603fc007864f0c3a241c153854b02fe363c22884970325006e0ee811b0c9e18742a5817f1b1e03fc0078451120e0a9c24b8aba801f03fc47480830236193c30e84610dea079c042802911d2020c08d864f0c3a1bd4007864d1a4e171c230878d04ba2a1400d82991bba2be43898b5f04a209d42068dfa8037003c47480830236193c30e86f502fe0d84056400f91d2020c08d864d1a4e193c6c7861d044209e4007806301fe114437a8b9709f212a45df84930c6635bc0a4816b07da101c014400f91d2020c08d864f0c3a055c2a5400b8a3223a4005804101e1002e47485190036046c3278525157626145768923017a01bc15c8342800f2be414c4005882a18ec1688007001600cc002846d005e15b40628348800b002c00382d100660b6c20a843b038a045413c8ca11786023402d859d0b3615842b58005188a025403a802d004632cc0478c0e800b2f0c70e800503b2303c659890919b1002e00381330b460da2003c3ff0c8e10541ae800b054e003c25086190c62139c27284e908720cd40038adf054a2ecc08e400f80160ffc323841d082a0d74479836305a218ec010800f03ba028c056801d136a0ccc00f817302da009c19b8a5109be09940fc807b090a19845204027882a107402d81d70512099433088a8804305fc056813b114d003e453834d071e2514212400b86ba105418182d10876071408a827900ee02342ce856100d2014c0058067001e018402d86190042009c03682e3003a0e2c61e81d90fa901b6181827900d901a608a843b04f201dc046859d1bce0ffc1a0841506c60c0c03c8bc300d201b203cc3031af634d41888c11182a0a4c23a838b097a034a03bc3ff068210ec08a827900ee01e46bd8c0080f301a45ff407786ba0c0c1688415038a045413c800b00ce016c30c8077186e00140ec8c930e2a326203bc115038a0c0c03384150c520b8c61d801d03b2325438a8c9a80db07146508c0f00ce003c6228027000a32ca034c0eb01ca0c5c62f8c771a0e32846868c351c5a0232032c3c90069017e24d805a80bb2ef45a84005800a15ca02cc02f0a0e016202dc0050a6d016601e836880a328540db851c808f048c2218298807b00bc01e851902561afa01ec02f0a3204cc08c402f83ba00bc4c24033882a128c036808111ae2c14559818f03c500be0028083006a00bc01980c101fe240c52e8109075e387404080290666082c193885a80670a641ec88a900632114014402f810606fc4544029965218ec0178029105d00be12c8816805316ec01488911126052c50a40298266223a012c2b7006900160028ba301d600bc0148025000a14cc298831717a22b9c4c985c0805f37fc0024029800a35ec5d1800501d600d4012853309e613c427a853117821704182802900a22f4415883a31c3a08a2014c3d100a100965d1800501de2f82002c00500520d8c21a802480570c0c02d4029805200bc53f800506c200aa014c029006629fa017c4d500520f1427a84f11372136c012803514fe0c240178033077d00be01e84f509e226e41db8ac101c22e62014ca7f004a00a47358be0805300a4015c03509e613d416d8230805300d4118833900ca13cc27a802917020d2c54f802b02b207140e78191167900ae0328b81035a011c59e4029800a0d8427884f50a622f840128405076600140328345069600a42648b8f15ce2f6c0fc83511762051403480471681009600284f309aa13d426d8a7f006200d4012802b0772298416d836101a100ae0128031006a29fc00284f309ea00ac1b082db005d00ae0128031006a29fc015802f81be2f82015c02f004a2f9c0188a7f09e613d416d834b052a0e245bd805f1bde2a94562802b164100965f3803117460014032853309e613c427a805d05b60aec1a2834b06c2101407680e9074604d4088802516222e1455c8adb014e2bd2012c03109ea13cc02e8ba309b61354278800505b60d841e1829516f6))) (q (q (ReplayFast.packedGroup 6 0x24039807106d9002604e801700e6011400a89f700622b3c00f83c5053200240138abf004a0e442f88d270bf6207c00f83c5174e108c0198062801322c444388a903321424004865b059211f2018c01f078a1ff44028031100500560398017016600544fb804d997e007c05687fd100600940268ceb0af21cfa056c19908e100560d2801515ad01ce028801e805b00b4604405f80e6017a015c02b10be016a03ec32f00fa0bc201ac0350a9902a601a80bc814f00d40a840019ac60002038c0710001028e01a88e2813f1b7c000409d8d1e000204dc0350b59025e31b8000812b00d41334093806a0e72048c0351309023e01a8ae8811b00d4474408b8a4e0002044c6690001021e01a8d30810b00d441b4083806a169a040c169000101fe57b800080fb2ee4000407b850e000203cc23d000101de295800080eb1004000406f9ab60002036c50d000101ae1fc800080d300d44164067806a266a031c0351069018601a871e80bb00d4419405b806a20f202cc0350fed015e1fa800080ab00d44064053945e0002028c4030001013e01a89ba80970ff40004049806a09da015c035133e362a007c02b085e003a023cd4500010116372800080870fc400040418026006c6bf829e807700d455d403795da00d631d8000806700241d64031804a0892013c5010a0621fa010c0b702ed00660d2801901b9005e3d780008027000401980011ab6138c0138013072e005c03885110036106401080f3152e0372017c0330001009e000841900b9008600985c9002e14d44874017882e104c1b540138c72371c177892900260dac0008017195600a400d8031047a10cc01381e9005e0074010861f11ca010c1614021800208f43978001177a2b8c0008bbd0e562d2c5c18ad8803f0f040004017800210dc03883648027000400d8017002608f416782ef006e00ba009c01305de00dc00f4013800221c4009801b072e00ec6ad851108f1007e0008017008a08f401040018002007a016cce5005a339a00dcd610dd6006a008c3030021003e181800e805b0c1c01a4023861200d2006c0550069002e02b803480130ba401a4007879a00d2002c3d300690006000802d0619000600480290036008c002829901fe181c00680010b46006a000c0010c0e0034005825d01b6001a019c039006500f667f83a918e500e618f804c806300c418f8033850e356a018c08f1c3a083c22e402f921a0082016c0230266007a013c49d0a9d000600088a68047000441d401f800213da00dc0010ab5004600083da801f00041ef400d8002218a005c0011045002600088bc800f1b5c000c0090016001c000801b0072003408d864d1a4e0a6401481b91bba129405a8e1300690006003800b000214640ba80268003064c014801f0036046c32b84b70c9a349c110800b002209e40048007001e1afc0e2800d01760a6457c8ddd0c4236e40358000803f1afc00d800b002200240038133001a050c18786508037004400d801f0266009a00fc007001601644e780070016016400d82c10a51006e003800b00b200242de82f50176006c048843307f6345200dc0070016273c02c400b801e001c00480110046002c00d80ff0a3204cc13c830d0532007c1ea85210c9e195432b85f30aaa12dc5418689101613fc01680351af21a7c2558443040604f408380f508d616640a9804705ca22d4218402d89420bd446c8925110d007e00d8519002204cc186802301fe21dc0b18050803703fc0dc84b30372006c51880070012206400584550046126401e8dd10226175c50a864d1a4e00a42108ddd094a02d4104401b800e002c22a80230012096c518803d1ba2006c3d887ad003e1eaa00dcb91142a19346b384f904da1bf410b84a5045602d40ca84868017008c0078031001600b400d89cd0c9a02a44a88d27115a221425487c106261eca016c00b0062001c2d18470801700c40118011000e003c00581330b462b4c0168aae80172f9400d89cd0caa19342468d67005e00cc005804b0f6e116c3f940338fda1fc43da8baf0f8500be017825b12a62fec4aa402f939a19542468be50016234412d802e8063008c0048011000e003c024817f1522009c099816f006227343268d2700660104027825b104a12c46ee8028809f096c467895503320722020c0410fe21ed432c87c28083273432a848d0096010428d87d080971f1c10387a88083114c4e6864d1ace193c6c78029064e147c5aa824f0bb61ee2019c0330fa61fa43e6801f0fd500ce12d80a912a224dc00f893080632064018825b0fc900c612d8270805f081c4ab40278a32273432a8555004d00b612a84cf1015002e00582550a7d008e00882450045009e18680ff09822a0c646402380460044031802703f60a2a013c71b0235008e00880070266002428c829901fe06e4011825b0f2a1afc5ac802908161e4a011c29904f2008c014881307aa046c32785c70be608846af8af90b2e1032011c13304c61e32008c0110a320024003802311d2168c2d380bd053238cc0ba801f15d9008e008810d11d100465748011023619542aa81308013008c0048193001200142d34023801206e2010c4fb0069002e25381fc8013001c004808900c62abc2e98abb0013001c0448009000a2ba400284b31c65002609280070112018a003c00700162afa000c14d142a) (ReplayFast.packedGroup 5 0xc00588a910da006c00f887d04be2afc18e879d0012001a006cb23023e199c2688d968017003c041804700061184000801b005a002c0178b230cca199c30e854317a621bc01285ca801701b403f806d013e0234005817f00f200e400d820f04f607d4245400b853201e41e280ff00361bd431184b700160a04221400b800603fc230808d0dea189425c801b04c201e400b80150086008c03680c303660654006800b00562a5c00e8579175a2a2c01f8031016e31dc62f8c4501421612018c009007500ae046820f195d008e12f801a804310845f9401b80b6006402e801b00c6000c036807900fe0f140218044803701740308027008e01645e9862f0ab2116c02a401980e2003a009c4bf001f003c14c807b013d003e01d808d0876023c0418047009e01ec01580130146003c46b807f06c9004e321815d00b1003e009800f014e0062007c0470056012421d80830026006c20e800f00a200241b2401b8006024407d803702fe12d420680288033000c0c384a111b2022414a805305b9004e047808d0026020c01d801901b603fa00cc003002600dc04180a90b8603fa009c08d0106011c04880490b0612f407f84a900563412008c7371b1a0182003c0210007011c00180070036399a003c00700060124015806b001d001e025806f00da0104001843b0092006c219800f012600d40038d0e801f040c67f4003800600cc04a4003800601240078057011600c40658c0d19fe008c67d400f803600f443d4003809200f40358013070a01bc2718b8d05ce006418d8cff18e6303464f8011013204e42ff800f1b76000a01ec049009a01ac009803d003201f201ec06b002601bc27182e7062200f2026c0490096004c03784e300da0cbc020804c807b00f467d404d99f6006401e4033815e00ea018c0570036373c03b837d0c710006017803100da01e4000807f003e0f140258033008a09ac14c822d10ce00940528028808b01a401b802506e22dfc07f40338062000403c83c5003e00bc0198069010a08b4033403380f20f141358299045a21f2018c027014500be0828058805b01ec03f4027896203fa004c1810011007e043800880330384004401781da002200ac0e90013025c00f8051002a009c00b8009003e010c00c80ab01c6039c0258071005a04b4026402d8e7e2c244f54015804e005c004801f0086006403a804b123a01c44fb8015098e28dc11c877b004a1d9200ac01f0086009c03a80090156038c0738017123a04b447a84c906ce07e41a58014804f007c028807506d9005604d802c8013007c028809d06ce0054004841b005e017a00ac09d06d9002600f804b013a)) (q (ReplayFast.packedGroup 2 0x17c469387370a0600a400882ae800b003c00180010e4a00b414c80050e6e01c43968025004200a2000c00b0012000400c8053114100060078009001601c4450807900da22a4023809f0002001c14c40098016006c0068071115200240238802801b004c00d88bb0012011c4044009804e0664135800c800f) (ReplayFast.packedGroup 0 0xf00020014040872700060004392802d00e21cb401280651a9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23971 : (runProg 6 (evenMask 217) (s23971,get4 s23971 0) p23971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h64 h76 h80 h84 h87 h90 h93 h103 h104 h109 h116 h117 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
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
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s23971 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5320 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1200,(R Z5782 u127 127),Z1200,Z1200⟩,⟨(R u76 Z2287 76),(R (R (R Z6791 u52 52) u80 80) u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3732⟩,⟨⟨Z293,(R (R (R Z5386 u26 26) u90 90) u117 117),Z293,Z293⟩,⟨(R u30 Z1620 30),(R (R Z6024 u52 52) u116 116),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2659,(R (R Z7290 u52 52) u116 116),Z2659,Z2659⟩,(R (R (R Z4283 u26 26) u90 90) u109 109)⟩,⟨⟨Z615,(R Z5493 u127 127),Z615,Z615⟩,⟨(R (R Z1817 u67 67) u103 103),Z6284,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u57 Z3029 57),Z7793,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z5015⟩,⟨⟨Z877,Z5612,Z877,Z877⟩,⟨(R u121 Z2123 121),Z6506,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3415,(R (R Z5187 u84 84) u117 117)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5337 u26 26) u90 90) u93 93),Z35,Z35⟩,⟨Z1341,(R (R Z5813 u117 117) u127 127),Z1341,Z1341⟩,⟨Z2404,Z6888,Z2404,Z2404⟩,Z3780⟩,⟨⟨(R u1 Z389 1),(R (R Z5403 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1701 65),Z6076,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2816 126),(R (R (R Z7466 u52 52) u80 80) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4667⟩,⟨⟨Z663,(R (R Z5517 u93 93) u117 117),Z663,Z663⟩,⟨(R Z1868 u116 116),(R Z6334 u80 80),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z5076 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z943 u23 23),(R Z5637 u127 127),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2188,(R Z6560 u28 28),Z2188,Z2188⟩,Z3473,(R (R (R Z5204 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5353 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1391,(R Z5856 u127 127),Z1391,Z1391⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6990 u52 52) u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3828⟩,⟨⟨(R u76 Z477 76),(R Z5420 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1736,Z6142,Z1736,Z1736⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z7603 u52 52) u116 116),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6394 u52 52) u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3317,(R (R (R Z5107 u84 84) u93 93) u109 109)⟩,⟨⟨(R u87 Z1050 87),Z5673,(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z2240,(R (R Z6622 u52 52) u116 116),Z2240,Z2240⟩,Z3546,(R Z5230 u93 93)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5370 u26 26) u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5972 u80 80),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2560,Z7157,Z2560,Z2560⟩,Z3880⟩,⟨⟨(R u76 Z575 76),Z5436,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1762,Z6208,Z1762,Z1762⟩,⟨(R u121 Z2955 121),(R (R Z7728 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4968 u93 93)⟩,⟨⟨(R u1 Z814 1),(R Z5590 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z2070 104),Z6448,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3353,(R Z5146 u84 84)⟩,⟨⟨(R Z1126 u94 94),(R Z5742 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2269,(R (R Z6694 u52 52) u116 116),Z2269,Z2269⟩,Z3647,(R Z5287 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5324 u26 26) u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1206 u23 23),Z5786,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2310,(R Z6839 u28 28),Z2310,Z2310⟩,Z3739⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R Z5390 u26 26) u90 90) u109 109),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6036,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2663 u116 116),(R Z7294 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R (R Z4309 u26 26) u90 90) u127 127)⟩,⟨⟨Z623,(R Z5502 u127 127),Z623,Z623⟩,⟨Z1827,(R Z6294 u80 80),Z1827,Z1827⟩,⟨(R u57 Z3033 57),Z7802,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z5029 u109 109)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5618,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6518,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3425,(R (R Z5191 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5341 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1359,(R (R Z5827 u109 109) u127 127),Z1359,Z1359⟩,⟨Z2413,Z6918,Z2413,Z2413⟩,Z3786⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5407 u26 26) u90 90) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1713,(R (R Z6094 u52 52) u116 116),Z1713,Z1713⟩,⟨Z2827,(R Z7485 u80 80),Z2827,Z2827⟩,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨Z687,(R (R Z5524 u93 93) u109 109),Z687,Z687⟩,⟨Z1885,(R (R (R Z6344 u52 52) u80 80) u116 116),Z1885,Z1885⟩,(R Z3121 u116 116),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109)⟩,⟨⟨Z973,(R Z5646 u127 127),Z973,Z973⟩,⟨Z2198,Z6576,Z2198,Z2198⟩,Z3501,(R Z5208 u93 93)⟩⟩,⟨⟨⟨Z87,(R (R Z5357 u26 26) u90 90),Z87,Z87⟩,⟨(R u76 Z1430 76),(R Z5863 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u104 Z2491 104),(R (R Z7051 u52 52) u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3835⟩,⟨⟨Z493,(R Z5424 u93 93),Z493,Z493⟩,⟨Z1749,Z6160,Z1749,Z1749⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7632 u52 52) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4943 u26 26) u90 90)⟩,⟨⟨(R u7 Z725 7),(R (R Z5571 u93 93) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1957,Z6408,Z1957,Z1957⟩,Z3321,(R (R (R Z5114 u84 84) u93 93) u127 127)⟩,⟨⟨(R u30 Z1078 30),(R (R Z5686 u109 109) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2244,Z6632,Z2244,Z2244⟩,Z3575,Z5237⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1557,Z5984,Z1557,Z1557⟩,⟨Z2596,(R (R Z7246 u52 52) u116 116),Z2596,Z2596⟩,Z3884⟩,⟨⟨(R u76 Z582 76),Z5441,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1773,(R (R Z6228 u52 52) u116 116),Z1773,Z1773⟩,⟨(R u121 Z2960 121),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u1 Z827 1),Z5595,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 (R (R Z2079 u72 72) u103 103) 104),Z6464,(R u104 (R (R Z2079 u72 72) u103 103) 104),(R u104 (R (R Z2079 u72 72) u103 103) 104)⟩,Z3372,(R Z5160 u84 84)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z5753 u109 109),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2274,(R (R Z6704 u52 52) u116 116),Z2274,Z2274⟩,Z3663,(R Z5303 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5329 u26 26) u90 90) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1217 87),(R Z5794 u109 109),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6867 u52 52) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3758⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R Z5395 u26 26) u90 90) u109 109),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u1 Z1666 1),Z6048,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z7360 u28 28) u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5509 u93 93),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u104 Z1845 104),(R Z6306 u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z3048 121),Z7829,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z5047 u117 117)⟩,⟨⟨(R Z915 u90 90),Z5623,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6528 u52 52) u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3441,(R (R Z5196 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5345 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1370,(R (R Z5832 u109 109) u117 117),Z1370,Z1370⟩,⟨Z2427,(R Z6932 u80 80),Z2427,Z2427⟩,Z3801⟩,⟨⟨Z436,(R (R (R Z5411 u26 26) u90 90) u127 127),Z436,Z436⟩,⟨Z1723,(R Z6112 u80 80),Z1723,Z1723⟩,⟨Z2836,(R (R (R Z7529 u28 28) u52 52) u116 116),Z2836,Z2836⟩,Z4927⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5537 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1897,Z6356,Z1897,Z1897⟩,(R u126 Z3204 126),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5651 u127 127),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2220,(R (R Z6594 u52 52) u116 116),Z2220,Z2220⟩,Z3509,Z5215⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5361 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1450 30),(R Z5868 u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u57 Z2512 57),Z7061,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3860⟩,⟨⟨(R Z518 u12 12),(R Z5428 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1754,Z6172,Z1754,Z1754⟩,⟨(R u57 Z2946 57),Z7684,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4947 u26 26) u90 90)⟩,⟨⟨Z778,(R (R Z5580 u93 93) u127 127),Z778,Z778⟩,⟨(R u7 Z1990 7),Z6424,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3326,(R Z5127 u84 84)⟩,⟨⟨Z1103,(R Z5698 u117 117),Z1103,Z1103⟩,⟨Z2250,(R (R Z6646 u52 52) u116 116),Z2250,Z2250⟩,Z3611,(R Z5267 u127 127)⟩⟩,⟨⟨⟨Z259,(R (R (R Z5378 u26 26) u90 90) u117 117),Z259,Z259⟩,⟨(R Z1577 u23 23),Z5996,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2611,Z7261,Z2611,Z2611⟩,(R Z4121 u84 84)⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5450 u117 117),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1791,Z6244,Z1791,Z1791⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4981⟩,⟨⟨(R u65 Z845 65),Z5599,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2086 57),Z6484,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3382,(R (R Z5169 u84 84) u109 109)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z5761 u109 109),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u76 Z2278 76),Z6713,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3707,(R (R Z5309 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5333 u26 26) u90 90) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1250 57),(R Z5803 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2393 126),(R (R Z6879 u52 52) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3763⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1694 65),Z6058,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2809 126),(R Z7436 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4427⟩,⟨⟨Z654,(R (R Z5513 u93 93) u109 109),Z654,Z654⟩,⟨(R u104 Z1855 104),(R Z6318 u80 80),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z3071,(R (R Z7852 u52 52) u116 116),Z3071,Z3071⟩,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨Z926,(R (R Z5631 u109 109) u127 127),Z926,Z926⟩,⟨Z2183,(R Z6542 u28 28),Z2183,Z2183⟩,Z3469,(R (R (R Z5200 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5349 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1376,(R Z5842 u127 127),Z1376,Z1376⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R Z6939 u80 80),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3823⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z5415 u26 26) u90 90),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1729,Z6126,Z1729,Z1729⟩,⟨(R Z2850 u23 23),(R (R Z7566 u52 52) u116 116),(R Z2850 u23 23),(R Z2850 u23 23)⟩,Z4934⟩,⟨⟨(R u7 Z710 7),(R (R Z5550 u93 93) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1924,Z6368,Z1924,Z1924⟩,Z3231,(R (R Z5088 u84 84) u93 93)⟩,⟨⟨(R Z1044 u23 23),Z5663,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2236,Z6604,Z2236,Z2236⟩,Z3519,(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5366 u26 26) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5956,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u121 Z2542 121),(R Z7075 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3864⟩,⟨⟨(R u76 Z529 76),Z5432,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1758,Z6188,Z1758,Z1758⟩,⟨(R u121 Z2951 121),(R (R Z7710 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4951 u26 26) u90 90) u127 127)⟩,⟨⟨Z782,(R (R Z5586 u93 93) u127 127),Z782,Z782⟩,⟨(R u7 Z1996 7),Z6436,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3339,(R Z5136 u84 84)⟩,⟨⟨Z1118,(R (R Z5704 u117 117) u127 127),Z1118,Z1118⟩,⟨Z2259,Z6664,Z2259,Z2259⟩,Z3633,(R Z5277 u109 109)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5382 u26 26) u90 90) u109 109),Z270,Z270⟩,⟨Z1606,Z6008,Z1606,Z1606⟩,⟨Z2633,Z7277,Z2633,Z2633⟩,(R (R Z4263 u26 26) u90 90)⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5480 u127 127),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6260,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u57 Z3019 57),Z7775,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4990 u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z5607 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2102 57),(R Z6496 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3388,(R Z5175 u84 84)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z5777,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2282,(R Z6733 u80 80),Z2282,Z2282⟩,Z3713,(R (R Z5315 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5321 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1201,(R Z5783 u117 117),Z1201,Z1201⟩,⟨(R u76 Z2288 76),(R (R Z6804 u52 52) u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3735⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5387 u26 26) u90 90),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1637,Z6028,Z1637,Z1637⟩,⟨(R Z2660 u116 116),Z7291,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨Z618,(R Z5498 u127 127),Z618,Z618⟩,⟨Z1818,(R (R Z6286 u52 52) u116 116),Z1818,Z1818⟩,⟨(R u57 Z3030 57),(R (R Z7794 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z5021 u109 109)⟩,⟨⟨(R Z889 u26 26),Z5614,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u121 Z2125 121),Z6508,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3417,(R (R Z5188 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1352,(R Z5815 u127 127),Z1352,Z1352⟩,⟨Z2407,(R Z6891 u28 28),Z2407,Z2407⟩,Z3782⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1704 65),Z6080,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2818 126),(R Z7467 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4707 u127 127)⟩,⟨⟨(R u30 Z664 30),(R Z5518 u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1871,(R Z6336 u80 80),Z1871,Z1871⟩,(R (R Z3118 u116 116) u128 128),(R (R (R Z5077 u26 26) u84 84) u90 90)⟩,⟨⟨(R u87 Z961 87),(R Z5639 u117 117),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2189,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2189,Z2189⟩,Z3491,(R (R Z5205 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5354 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1393,(R Z5857 u117 117),Z1393,Z1393⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z6999 u28 28) u52 52) u116 116),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3829⟩,⟨⟨(R u76 Z479 76),(R Z5421 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1741,Z6148,Z1741,Z1741⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7619,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4940 u26 26) u90 90)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6400,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z3318,(R (R Z5110 u84 84) u93 93)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5674,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2241,(R (R Z6624 u52 52) u116 116),Z2241,Z2241⟩,Z3547,(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5371 u26 26) u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5974,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7162,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3881⟩,⟨⟨(R u76 Z576 76),Z5437,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1763,Z6212,Z1763,Z1763⟩,⟨(R u121 Z2956 121),Z7729,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4969 u93 93)⟩,⟨⟨(R u1 Z817 1),Z5591,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z2073 104),Z6450,(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3355,(R Z5151 u84 84)⟩,⟨⟨(R Z1127 u94 94),(R Z5748 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2270,(R (R Z6696 u52 52) u116 116),Z2270,Z2270⟩,Z3649,(R (R Z5291 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5326 u26 26) u90 90) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1207 u23 23),(R Z5787 u127 127),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3754⟩,⟨⟨(R Z298 u69 69),(R (R (R Z5392 u26 26) u90 90) u109 109),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6040,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2664 u116 116),(R (R Z7297 u28 28) u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R (R Z4311 u26 26) u90 90) u127 127)⟩,⟨⟨Z625,(R Z5503 u117 117),Z625,Z625⟩,⟨Z1833,(R Z6296 u80 80),Z1833,Z1833⟩,⟨(R u57 Z3034 57),Z7804,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5619,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6520,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3427,(R (R Z5193 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5342 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1363 u28 28),(R (R Z5828 u109 109) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2415,Z6919,Z2415,Z2415⟩,Z3787⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1715,Z6100,Z1715,Z1715⟩,⟨Z2828,(R (R Z7499 u52 52) u116 116),Z2828,Z2828⟩,(R Z4923 u93 93)⟩,⟨⟨Z696,(R Z5525 u93 93),Z696,Z696⟩,⟨Z1888,(R Z6348 u80 80),Z1888,Z1888⟩,(R (R Z3123 u116 116) u128 128),(R (R (R Z5081 u26 26) u84 84) u90 90)⟩,⟨⟨Z976,(R Z5648 u117 117),Z976,Z976⟩,⟨Z2207,Z6580,Z2207,Z2207⟩,Z3503,Z5211⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5358 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u76 Z1439 76),(R Z5864 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7054,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3854⟩,⟨⟨(R Z514 u12 12),(R Z5425 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1750,(R (R Z6162 u52 52) u116 116),Z1750,Z1750⟩,⟨(R u57 Z2939 57),(R (R Z7641 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4944 u26 26) u90 90) u109 109)⟩,⟨⟨Z762,(R (R Z5576 u93 93) u127 127),Z762,Z762⟩,⟨(R u104 Z1963 104),Z6416,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3322,(R (R Z5123 u84 84) u117 117)⟩,⟨⟨Z1079,(R Z5689 u117 117),Z1079,Z1079⟩,⟨Z2245,Z6638,Z2245,Z2245⟩,Z3579,Z5247⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5375 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1560,Z5988,Z1560,Z1560⟩,⟨(R Z2607 u116 116),Z7247,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3885⟩,⟨⟨(R u76 Z586 76),Z5443,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1787,Z6232,Z1787,Z1787⟩,⟨(R u121 Z2961 121),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4976 u93 93)⟩,⟨⟨(R u1 Z828 1),Z5596,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),Z6468,(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,Z3373,(R Z5163 u84 84)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z5754,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u76 Z2275 76),Z6708,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3671,(R Z5306 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5330 u26 26) u90 90) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1223,Z5796,Z1223,Z1223⟩,⟨(R u126 Z2386 126),Z6870,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3759⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z5396 u26 26) u90 90) u109 109) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1672 1),Z6052,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7403 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4421⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R Z5510 u93 93),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1848,(R Z6308 u80 80),Z1848,Z1848⟩,⟨(R u121 Z3058 121),(R (R Z7840 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R (R Z5057 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5624 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2164,Z6532,Z2164,Z2164⟩,Z3443,(R (R Z5197 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5346 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1372,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1372,Z1372⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z6933 u80 80),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3803⟩,⟨⟨Z440,(R (R (R Z5412 u26 26) u90 90) u117 117),Z440,Z440⟩,⟨Z1724,Z6116,Z1724,Z1724⟩,⟨Z2837,(R (R Z7544 u52 52) u116 116),Z2837,Z2837⟩,Z4931⟩,⟨⟨(R Z703 u94 94),(R (R Z5538 u93 93) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z6358,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,(R u126 Z3205 126),(R (R (R Z5085 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5652 u127 127),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2222,(R (R Z6596 u52 52) u116 116),Z2222,Z2222⟩,Z3512,Z5217⟩⟩,⟨⟨⟨Z141,(R (R (R Z5362 u26 26) u90 90) u127 127),Z141,Z141⟩,⟨(R u30 Z1455 30),(R Z5869 u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u57 Z2518 57),(R Z7068 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3861⟩,⟨⟨Z519,(R Z5429 u93 93),Z519,Z519⟩,⟨Z1755,(R Z6176 u80 80),Z1755,Z1755⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7685 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4948 u26 26) u90 90) u117 117)⟩,⟨⟨(R Z779 u12 12),(R (R Z5581 u93 93) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1992 7),Z6426,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3328,(R Z5128 u84 84)⟩,⟨⟨Z1108,Z5699,Z1108,Z1108⟩,⟨Z2253,(R (R Z6648 u52 52) u116 116),Z2253,Z2253⟩,Z3613,Z5272⟩⟩,⟨⟨⟨Z267,(R (R Z5379 u26 26) u90 90),Z267,Z267⟩,⟨(R Z1578 u23 23),Z5998,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R Z2612 u116 116),(R (R Z7263 u52 52) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4123 u84 84)⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5453 u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1793,Z6248,Z1793,Z1793⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4983 u109 109)⟩,⟨⟨(R u65 Z847 65),Z5602,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2089 57),(R (R Z6486 u52 52) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3384,(R (R Z5170 u84 84) u109 109)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z5768,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2279,Z6715,Z2279,Z2279⟩,Z3708,(R Z5311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5334 u26 26) u90 90) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1251 57),Z5804,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2394 126),(R (R Z6881 u52 52) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3775⟩,⟨⟨(R u7 Z340 7),(R (R Z5400 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1695 65),Z6060,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2812 126),(R (R (R Z7442 u52 52) u80 80) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4453 u117 117)⟩,⟨⟨(R u30 Z655 30),(R Z5514 u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u104 Z1857 104),(R Z6320 u80 80),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5072 u84 84) u127 127)⟩,⟨⟨(R Z938 u23 23),Z5632,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2185,(R Z6544 u28 28),Z2185,Z2185⟩,Z3470,(R (R Z5201 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5350 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1377,(R (R Z5849 u117 117) u127 127),Z1377,Z1377⟩,⟨Z2454,(R (R (R Z6944 u52 52) u80 80) u116 116),Z2454,Z2454⟩,Z3824⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5416 u26 26) u90 90) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1731,Z6128,Z1731,Z1731⟩,⟨(R u87 Z2858 87),(R (R Z7576 u52 52) u116 116),(R u87 Z2858 87),(R u87 Z2858 87)⟩,(R Z4936 u127 127)⟩,⟨⟨(R u7 Z713 7),(R Z5556 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1931,Z6370,Z1931,Z1931⟩,(R (R Z3232 u61 61) u64 64),(R Z5089 u84 84)⟩,⟨⟨(R Z1046 u23 23),Z5665,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2237,Z6608,Z2237,Z2237⟩,Z3521,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5367 u26 26) u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5960,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u121 Z2547 121),Z7127,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3866⟩,⟨⟨Z535,Z5433,Z535,Z535⟩,⟨Z1759,Z6190,Z1759,Z1759⟩,⟨(R u121 Z2952 121),Z7711,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4952 u93 93)⟩,⟨⟨(R Z783 u12 12),Z5587,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u7 Z1997 7),Z6440,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3341,(R Z5138 u84 84)⟩,⟨⟨Z1121,(R Z5706 u127 127),Z1121,Z1121⟩,⟨Z2263,(R (R Z6666 u52 52) u116 116),Z2263,Z2263⟩,Z3642,Z5278⟩⟩,⟨⟨⟨Z290,(R (R Z5383 u26 26) u90 90),Z290,Z290⟩,⟨(R u30 Z1608 30),Z6016,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2635 u52 52),(R (R Z7281 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4267 u26 26) u90 90)⟩,⟨⟨Z599,(R (R Z5484 u109 109) u117 117),Z599,Z599⟩,⟨(R (R Z1814 u67 67) u103 103),Z6264,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 Z3020 57),(R (R Z7780 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4992⟩,⟨⟨(R u65 Z856 65),Z5608,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2112 121),Z6500,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3390,(R Z5178 u84 84)⟩,⟨⟨Z1182,(R Z5778 u127 127),Z1182,Z1182⟩,⟨(R u76 Z2283 76),(R Z6764 u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3716,(R (R Z5316 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5322 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1203 u23 23),(R Z5784 u117 117),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2289,(R (R Z6816 u52 52) u116 116),Z2289,Z2289⟩,Z3737⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5388 u26 26) u90 90),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6032,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2661 u116 116),(R (R Z7292 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z620,(R Z5499 u117 117),Z620,Z620⟩,⟨Z1820,(R (R Z6288 u52 52) u116 116),Z1820,Z1820⟩,⟨(R u57 Z3031 57),(R (R Z7796 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z5022⟩,⟨⟨Z897,Z5615,Z897,Z897⟩,⟨Z2136,Z6510,Z2136,Z2136⟩,Z3422,(R (R (R Z5189 u84 84) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5339 u26 26) u90 90) u93 93) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1355,(R Z5816 u127 127),Z1355,Z1355⟩,⟨Z2408,Z6894,Z2408,Z2408⟩,Z3783⟩,⟨⟨(R u1 Z398 1),(R (R Z5405 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1706,Z6086,Z1706,Z1706⟩,⟨Z2825,(R Z7473 u80 80),Z2825,Z2825⟩,(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨⟨(R u30 Z669 30),(R Z5519 u93 93),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1873,(R Z6340 u80 80),Z1873,Z1873⟩,(R (R Z3119 u116 116) u128 128),(R (R (R Z5078 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5640,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2194,(R (R (R Z6564 u28 28) u52 52) u116 116),Z2194,Z2194⟩,Z3498,(R (R Z5206 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5355 u26 26) u90 90) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u76 Z1426 76),(R (R Z5859 u117 117) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u104 Z2482 104),(R (R Z7014 u52 52) u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3830⟩,⟨⟨(R u76 Z481 76),(R Z5422 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1744,Z6154,Z1744,Z1744⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R Z7628 u52 52) u116 116),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,(R (R Z4941 u26 26) u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z5566 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 Z1951 104),Z6402,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3319,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩,⟨⟨Z1076,Z5678,Z1076,Z1076⟩,⟨Z2242,Z6626,Z2242,Z2242⟩,Z3550,(R Z5232 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z5372 u26 26) u90 90) u127 127),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1553,Z5976,Z1553,Z1553⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z7200 u52 52) u80 80) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3882⟩,⟨⟨(R u76 Z580 76),Z5438,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1764,Z6224,Z1764,Z1764⟩,⟨(R u121 Z2958 121),(R Z7733 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R u1 Z823 1),Z5592,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R Z2077 u103 103) 104),Z6452,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,Z3357,(R Z5152 u84 84)⟩,⟨⟨(R Z1128 u94 94),Z5750,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2271,Z6700,Z2271,Z2271⟩,Z3651,Z5293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5327 u26 26) u90 90) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z1210 87),(R Z5788 u127 127),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6854 u52 52) u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3756⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1659,(R Z6044 u80 80),Z1659,Z1659⟩,⟨Z2665,(R Z7300 u80 80),Z2665,Z2665⟩,(R Z4313 u93 93)⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R Z5505 u117 117) u127 127),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z6300 u80 80),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u121 Z3046 121),(R (R Z7813 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z5035 u109 109) u127 127)⟩,⟨⟨(R Z913 u84 84),(R Z5621 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2160 u58 58),Z6524,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3428,(R (R (R Z5194 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5343 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1364 u28 28),(R Z5829 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2423,(R Z6922 u28 28),Z2423,Z2423⟩,Z3789⟩,⟨⟨(R u65 Z428 65),(R (R Z5409 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1718,Z6104,Z1718,Z1718⟩,⟨Z2830,(R (R Z7510 u52 52) u116 116),Z2830,Z2830⟩,Z4925⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5529 u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1893,Z6352,Z1893,Z1893⟩,(R u126 Z3197 126),(R (R (R Z5082 u26 26) u84 84) u90 90)⟩,⟨⟨Z982,(R (R Z5649 u117 117) u127 127),Z982,Z982⟩,⟨Z2210,Z6588,Z2210,Z2210⟩,Z3505,Z5212⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5865 u117 117) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2507,Z7055,Z2507,Z2507⟩,Z3858⟩,⟨⟨(R Z515 u12 12),(R Z5426 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1752,(R (R Z6164 u52 52) u116 116),Z1752,Z1752⟩,⟨(R u57 Z2940 57),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨Z773,(R (R Z5577 u93 93) u117 117),Z773,Z773⟩,⟨(R u104 Z1965 104),Z6418,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3323,(R Z5124 u84 84)⟩,⟨⟨Z1082,Z5691,Z1082,Z1082⟩,⟨Z2247,Z6640,Z2247,Z2247⟩,Z3609,Z5263⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5376 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1566,(R Z5990 u28 28),Z1566,Z1566⟩,⟨(R Z2608 u116 116),(R (R (R Z7255 u28 28) u52 52) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R Z4057 u26 26) u90 90)⟩,⟨⟨(R u76 Z588 76),(R Z5446 u109 109),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1788,(R Z6236 u80 80),Z1788,Z1788⟩,⟨(R u121 Z2962 121),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z5597 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R (R Z2081 u72 72) u103 103) 104),Z6472,(R u104 (R (R Z2081 u72 72) u103 103) 104),(R u104 (R (R Z2081 u72 72) u103 103) 104)⟩,Z3375,(R (R Z5167 u84 84) u109 109)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z5755,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2276,(R (R Z6710 u52 52) u116 116),Z2276,Z2276⟩,Z3672,(R Z5307 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5331 u26 26) u90 90) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5798 u117 117),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u126 Z2390 126),(R (R Z6872 u52 52) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3760⟩,⟨⟨(R u7 Z336 7),(R (R Z5397 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1689 65),Z6054,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R (R Z7409 u52 52) u80 80) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4423⟩,⟨⟨Z652,(R Z5511 u93 93),Z652,Z652⟩,⟨(R u104 Z1849 104),(R (R Z6312 u28 28) u80 80),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z3059 121),(R (R Z7849 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z5063 u84 84)⟩,⟨⟨Z917,(R Z5626 u109 109),Z917,Z917⟩,⟨Z2177,(R Z6534 u28 28),Z2177,Z2177⟩,Z3445,(R (R Z5198 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5347 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1373,(R (R Z5836 u109 109) u127 127),Z1373,Z1373⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R Z6936 u28 28) u80 80),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3805⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z5413 u26 26) u90 90) u117 117),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1725,Z6120,Z1725,Z1725⟩,⟨Z2839,(R (R Z7562 u52 52) u116 116),Z2839,Z2839⟩,Z4932⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5541 u93 93) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R Z6362 u28 28),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,(R u126 Z3207 126),(R (R (R Z5086 u26 26) u84 84) u90 90)⟩,⟨⟨Z1023,Z5661,Z1023,Z1023⟩,⟨Z2224,Z6600,Z2224,Z2224⟩,Z3515,(R Z5218 u117 117)⟩⟩,⟨⟨⟨Z157,(R (R Z5363 u26 26) u90 90),Z157,Z157⟩,⟨Z1458,(R (R Z5871 u117 117) u127 127),Z1458,Z1458⟩,⟨(R u121 Z2535 121),(R Z7069 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3862⟩,⟨⟨(R u76 Z522 76),(R (R Z5430 u93 93) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1756,Z6180,Z1756,Z1756⟩,⟨(R u121 Z2949 121),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4949 u26 26) u90 90)⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1993 7),Z6428,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3335,(R Z5132 u84 84)⟩,⟨⟨Z1114,(R Z5701 u127 127),Z1114,Z1114⟩,⟨Z2254,Z6652,Z2254,Z2254⟩,Z3620,Z5274⟩⟩,⟨⟨⟨Z268,(R (R Z5380 u26 26) u90 90),Z268,Z268⟩,⟨(R Z1579 u23 23),Z6000,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2613,Z7264,Z2613,Z2613⟩,(R (R (R Z4259 u26 26) u90 90) u93 93)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5463 u127 127),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1799,Z6250,Z1799,Z1799⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4987 u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5604 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2093 57),(R (R Z6488 u52 52) u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3385,(R (R (R Z5171 u84 84) u109 109) u127 127)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z5772,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2280,(R Z6716 u80 80),Z2280,Z2280⟩,Z3710,(R (R (R Z5313 u26 26) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5335 u26 26) u90 90) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1276 121),(R Z5806 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,(R (R Z6883 u52 52) u116 116),Z2401,Z2401⟩,Z3776⟩,⟨⟨(R u7 Z342 7),(R (R Z5401 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1698 65),Z6068,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2813 126),(R (R (R (R Z7451 u28 28) u52 52) u80 80) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4555⟩,⟨⟨Z657,(R Z5515 u93 93),Z657,Z657⟩,⟨Z1859,(R Z6324 u80 80),Z1859,Z1859⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93)⟩,⟨⟨(R Z940 u23 23),Z5635,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2186,(R Z6548 u28 28),Z2186,Z2186⟩,Z3471,(R (R Z5202 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5351 u26 26) u90 90) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1389,(R Z5852 u127 127),Z1389,Z1389⟩,⟨Z2461,(R (R Z6957 u52 52) u116 116),Z2461,Z2461⟩,Z3826⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5417 u26 26) u90 90) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1734,(R Z6130 u28 28),Z1734,Z1734⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R Z7586 u52 52) u116 116),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R u7 Z714 7),(R (R Z5558 u93 93) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6374,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5101 u84 84) u127 127)⟩,⟨⟨(R Z1047 u23 23),Z5666,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2238,Z6616,Z2238,Z2238⟩,Z3522,(R Z5223 u93 93)⟩⟩,⟨⟨⟨Z164,(R (R Z5368 u26 26) u90 90),Z164,Z164⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5964,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u121 Z2548 121),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3868⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5434,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1760,Z6192,Z1760,Z1760⟩,⟨(R u121 Z2953 121),Z7717,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4966 u93 93)⟩,⟨⟨(R Z784 u12 12),Z5588,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u104 Z2067 104),(R (R Z6442 u52 52) u116 116),(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3351,(R Z5142 u84 84)⟩,⟨⟨(R Z1123 u94 94),Z5715,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2264 u12 12),(R (R Z6668 u52 52) u116 116),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3644,(R Z5284 u127 127)⟩⟩,⟨⟨⟨Z291,(R (R Z5384 u26 26) u90 90),Z291,Z291⟩,⟨(R u30 Z1609 30),Z6020,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2637 u52 52),(R (R Z7288 u52 52) u116 116),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨Z606,(R (R Z5487 u109 109) u127 127),Z606,Z606⟩,⟨(R Z1815 u67 67),Z6268,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u57 Z3021 57),Z7781,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4994 u109 109)⟩,⟨⟨Z859,Z5610,Z859,Z859⟩,⟨(R u121 Z2117 121),Z6502,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3412,(R Z5185 u84 84)⟩,⟨⟨Z1195,(R Z5779 u117 117),Z1195,Z1195⟩,⟨(R u76 Z2284 76),Z6775,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3719,(R (R Z5317 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1205 u23 23),(R (R Z5785 u117 117) u127 127),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2306,(R (R Z6837 u52 52) u116 116),Z2306,Z2306⟩,Z3738⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z5389 u26 26) u90 90) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6034,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2662 u116 116),(R Z7293 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4307 u26 26) u90 90)⟩,⟨⟨Z621,Z5500,Z621,Z621⟩,⟨Z1822,Z6292,Z1822,Z1822⟩,⟨(R u57 Z3032 57),(R (R Z7801 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z5028 u127 127)⟩,⟨⟨Z909,(R Z5616 u127 127),Z909,Z909⟩,⟨Z2151,Z6512,Z2151,Z2151⟩,Z3424,(R Z5190 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5340 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1358,(R Z5817 u109 109),Z1358,Z1358⟩,⟨Z2411,(R (R Z6899 u52 52) u116 116),Z2411,Z2411⟩,Z3784⟩,⟨⟨(R u65 Z415 65),(R (R Z5406 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1712,Z6092,Z1712,Z1712⟩,⟨Z2826,(R (R (R Z7484 u52 52) u80 80) u116 116),Z2826,Z2826⟩,(R Z4919 u84 84)⟩,⟨⟨Z683,(R (R Z5520 u93 93) u127 127),Z683,Z683⟩,⟨Z1879,(R (R (R Z6342 u52 52) u80 80) u116 116),Z1879,Z1879⟩,(R Z3120 u128 128),(R (R (R Z5079 u26 26) u84 84) u90 90)⟩,⟨⟨Z971,(R Z5642 u127 127),Z971,Z971⟩,⟨Z2196,Z6572,Z2196,Z2196⟩,Z3500,(R (R (R Z5207 u26 26) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5356 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1427,(R Z5861 u127 127),Z1427,Z1427⟩,⟨(R u104 Z2485 104),Z7044,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3833⟩,⟨⟨(R Z491 u90 90),(R (R Z5423 u93 93) u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1746,Z6156,Z1746,Z1746⟩,⟨(R u104 Z2914 104),(R (R Z7630 u52 52) u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R u7 Z723 7),(R (R Z5568 u93 93) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1954 104),Z6404,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3320,(R (R Z5112 u84 84) u93 93)⟩,⟨⟨Z1077,(R (R Z5683 u109 109) u117 117),Z1077,Z1077⟩,⟨Z2243,Z6628,Z2243,Z2243⟩,Z3572,(R (R Z5234 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5373 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1554,Z5980,Z1554,Z1554⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7236 u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3883⟩,⟨⟨(R u76 Z581 76),(R Z5439 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1765,(R (R Z6226 u52 52) u116 116),Z1765,Z1765⟩,⟨(R u121 Z2959 121),(R Z7734 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4974 u93 93)⟩,⟨⟨(R u1 Z825 1),(R Z5594 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),Z6460,(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,Z3359,(R Z5154 u84 84)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R Z5752 u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u76 Z2272 76),(R (R Z6702 u52 52) u116 116),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3656,(R Z5297 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5328 u26 26) u90 90) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 Z1212 87),(R Z5790 u109 109),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6861 u52 52) u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3757⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5394 u26 26) u90 90) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u1 Z1663 1),Z6046,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,(R Z7358 u28 28),Z2735,Z2735⟩,(R Z4369 u93 93)⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R Z5508 u127 127),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6304 u80 80),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u121 Z3047 121),(R (R Z7828 u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z5041 u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5622,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6526 u52 52) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3430,(R (R Z5195 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1369,(R (R Z5831 u109 109) u127 127),Z1369,Z1369⟩,⟨Z2425,Z6925,Z2425,Z2425⟩,Z3792⟩,⟨⟨(R u65 Z431 65),(R (R Z5410 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1720,Z6108,Z1720,Z1720⟩,⟨Z2833,(R (R Z7520 u52 52) u116 116),Z2833,Z2833⟩,Z4926⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5531 u93 93) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1895,Z6354,Z1895,Z1895⟩,(R u126 Z3198 126),(R (R (R Z5083 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5650,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2213,Z6592,Z2213,Z2213⟩,Z3506,Z5213⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5360 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1449 30),Z5866,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u57 Z2509 57),(R Z7058 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3859⟩,⟨⟨(R Z517 u12 12),(R (R Z5427 u93 93) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1753,Z6168,Z1753,Z1753⟩,⟨(R u57 Z2945 57),Z7674,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨Z774,(R Z5578 u93 93),Z774,Z774⟩,⟨Z1975,Z6420,Z1975,Z1975⟩,Z3324,(R (R Z5126 u84 84) u127 127)⟩,⟨⟨Z1088,Z5696,Z1088,Z1088⟩,⟨Z2248,Z6644,Z2248,Z2248⟩,Z3610,Z5265⟩⟩,⟨⟨⟨Z247,(R (R Z5377 u26 26) u90 90),Z247,Z247⟩,⟨(R Z1574 u23 23),(R Z5992 u28 28),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R Z2610 u116 116),Z7257,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4069⟩,⟨⟨(R u76 Z592 76),Z5447,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1790,Z6240,Z1790,Z1790⟩,⟨(R u121 Z2964 121),(R Z7755 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4979⟩,⟨⟨(R u65 Z843 65),Z5598,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2083,Z6480,Z2083,Z2083⟩,Z3376,(R (R (R Z5168 u84 84) u109 109) u117 117)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z5759,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u76 Z2277 76),(R (R Z6712 u52 52) u116 116),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3675,(R Z5308 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5332 u26 26) u90 90) u93 93) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1248 57),Z5800,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2391 126),Z6878,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3762⟩,⟨⟨(R u7 Z337 7),(R (R Z5398 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1692 65),Z6056,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z7421 u52 52) u80 80) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4425⟩,⟨⟨Z653,(R Z5512 u93 93),Z653,Z653⟩,⟨(R u104 Z1851 104),(R Z6316 u80 80),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z3060 121),Z7850,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z5068 u84 84)⟩,⟨⟨Z919,(R Z5629 u109 109),Z919,Z919⟩,⟨Z2180,(R Z6536 u28 28),Z2180,Z2180⟩,Z3447,(R (R Z5199 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1375,(R (R Z5837 u109 109) u127 127),Z1375,Z1375⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z6938 u80 80),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3806⟩,⟨⟨(R Z462 u12 12),(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1726,Z6124,Z1726,Z1726⟩,⟨Z2842,(R (R Z7564 u52 52) u116 116),Z2842,Z2842⟩,(R Z4933 u117 117)⟩,⟨⟨(R u7 Z707 7),(R Z5546 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z6366,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127)⟩,⟨⟨Z1032,(R Z5662 u127 127),Z1032,Z1032⟩,⟨Z2233,Z6602,Z2233,Z2233⟩,Z3517,Z5219⟩⟩,⟨⟨⟨Z160,(R (R Z5364 u26 26) u90 90),Z160,Z160⟩,⟨Z1461,(R Z5872 u127 127),Z1461,Z1461⟩,⟨(R u121 Z2541 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3863⟩,⟨⟨(R u76 Z523 76),Z5431,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1757,Z6184,Z1757,Z1757⟩,⟨(R u121 Z2950 121),(R (R Z7703 u52 52) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R Z781 u12 12),(R (R Z5585 u93 93) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u7 Z1995 7),Z6434,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3337,(R Z5133 u84 84)⟩,⟨⟨Z1115,(R Z5702 u117 117),Z1115,Z1115⟩,⟨Z2256,Z6660,Z2256,Z2256⟩,Z3632,(R Z5276 u127 127)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5381 u26 26) u90 90) u127 127),Z269,Z269⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z6004,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2632,(R (R Z7270 u52 52) u116 116),Z2632,Z2632⟩,(R (R Z4261 u26 26) u90 90)⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5472 u127 127),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1805,Z6252,Z1805,Z1805⟩,⟨Z3018,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3018,Z3018⟩,Z4988⟩,⟨⟨(R u65 Z853 65),Z5605,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2095 57),Z6492,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3386,(R Z5173 u84 84)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z5776,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u76 Z2281 76),Z6732,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3712,(R (R Z5314 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1277 121),(R Z5810 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2402,Z6887,Z2402,Z2402⟩,Z3778⟩,⟨⟨Z387,(R (R (R Z5402 u26 26) u90 90) u127 127),Z387,Z387⟩,⟨(R u65 Z1700 65),Z6074,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2815 126),(R (R (R Z7459 u52 52) u80 80) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4603⟩,⟨⟨(R u30 Z658 30),(R Z5516 u93 93),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u104 Z1862 104),(R Z6328 u80 80),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z5075 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z942 u23 23),Z5636,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2187,(R Z6554 u28 28),Z2187,Z2187⟩,Z3472,(R (R Z5203 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5352 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1390,Z5854,Z1390,Z1390⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z6980 u52 52) u116 116),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3827⟩,⟨⟨Z473,(R Z5419 u93 93),Z473,Z473⟩,⟨Z1735,Z6136,Z1735,Z1735⟩,⟨Z2878,(R (R (R Z7595 u28 28) u52 52) u116 116),Z2878,Z2878⟩,(R (R (R Z4938 u26 26) u90 90) u93 93)⟩,⟨⟨(R u7 Z716 7),(R (R Z5561 u93 93) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6376,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z5102 u84 84) u93 93)⟩,⟨⟨(R Z1049 u23 23),Z5670,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2239,Z6620,Z2239,Z2239⟩,Z3545,(R (R Z5227 u93 93) u109 109)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z5369 u26 26) u90 90) u117 117),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5968,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2556 u117 117),(R (R Z7150 u52 52) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3875⟩,⟨⟨(R u76 Z574 76),(R Z5435 u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1761,Z6200,Z1761,Z1761⟩,⟨(R u121 Z2954 121),Z7719,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4967 u93 93)⟩,⟨⟨Z811,Z5589,Z811,Z811⟩,⟨(R u104 Z2068 104),(R (R Z6444 u52 52) u116 116),(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3352,(R Z5145 u84 84)⟩,⟨⟨(R Z1124 u94 94),Z5741,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2266 u12 12),Z6672,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3645,(R Z5285 u109 109)⟩⟩,⟨⟨⟨Z292,(R (R Z5385 u26 26) u90 90),Z292,Z292⟩,⟨Z1614,(R (R Z6022 u52 52) u116 116),Z1614,Z1614⟩,⟨Z2658,Z7289,Z2658,Z2658⟩,(R (R Z4279 u26 26) u90 90)⟩,⟨⟨Z609,Z5488,Z609,Z609⟩,⟨(R (R Z1816 u67 67) u103 103),Z6272,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u57 Z3022 57),(R (R Z7792 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z5000⟩,⟨⟨Z864,Z5611,Z864,Z864⟩,⟨(R u121 Z2119 121),Z6504,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3413,(R (R Z5186 u84 84) u127 127)⟩,⟨⟨Z1197,Z5780,Z1197,Z1197⟩,⟨(R u76 Z2286 76),(R Z6785 u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3725,(R (R (R Z5319 u26 26) u90 90) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23971 ok23971)
