import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s37522 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260747) (lf 6125012663782550487052) (lf 155653)) (node (lf 15235063971) (lf 8855211860285916020764) (lf 1071957877524906022) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 136347495694394) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 129757741613220) (lf 1130493676758532122) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 352267) (lf 3473785) (lf 1071941381091704852) (lf 352267)) (node (lf 97318390292645) (lf 9150566931048665137180) (lf 8781650087062056714310) (lf 97318390292645)) (node (lf 7449731143) (lf 9150666034429723279432) (lf 7449731143) (lf 7449731143)) (node (lf 15906676909) (lf 101166881923120) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456905) (lf 131948911968267) (lf 747680008495218710) (lf 11879456905)) (node (lf 34638307680295) (lf 8412670155297269645356) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511405016791359471638) (lf 981902372954128470) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130791) (lf 909801896485748744) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537319477275) (lf 117657073172566) (lf 855785095008075808) (lf 33537319477275)) (node (lf 6644359235) (lf 14227767350) (lf 6644359235) (lf 6644359235)) (node (lf 9224371956933029609626) (lf 137997836255240) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260687) (lf 8191120055436793167880) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3424599) (lf 7010501415318493364236) (lf 1335431)) (node (lf 1026915284114751620) (lf 918820090991296540) (lf 7305703380186586021930) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 8486421113790339317824) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071983720075411622) (lf 1130496975696117792) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81000834017453136398098442) (lf 85771235573788) (lf 101166210138132) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 864785690750533676) (lf 4228259887) (lf 4228259887)) (node (lf 13758963857) (lf 8412697194487219961932) (lf 13758963857) (lf 13758963857)) (node (lf 131957436039342) (lf 138002266783818) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5704491029) (lf 131950724382778) (lf 855766399552307222) (lf 5704491029)) (node (lf 94905178124558541550665770) (lf 1080958476085887020) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061472918) (lf 1117012562409160794) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754200232120) (lf 8191029983444245594120) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 120957017759884) (lf 14630871130) (lf 972865487422292000) (lf 120957017759884)) (node (lf 55530505183301) (lf 1080989262411497526) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832853149) (lf 1130534357481406472) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 7305766411889671651336) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 7453277316283856453644) (lf 4630683653)) (node (lf 7046832165) (lf 8486367050803601473564) (lf 7969885249331675054128) (lf 7046832165)) (node (lf 99740291179273090748661770) (lf 8855464081656258527296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584161893) (lf 1130496975964553252) (lf 7584161893) (lf 7584161893))) (node (node (lf 647185) (lf 10470088732) (lf 972881979022753812) (lf 647185)) (node (lf 16040452263) (lf 1026915279751823404) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 126457528238156) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011731837104) (lf 138001997692998) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5972959255) (lf 981894679258415176) (lf 6272631660065350516762) (lf 5972959255)) (node (lf 11732412989545260630046) (lf 105557411708982) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526426865737) (lf 1117019159478976608) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105581) (lf 6493974564656153624584) (lf 2105581) (lf 2105581))) (node (node (lf 10671579287) (lf 126453166194790) (lf 792723701350400036) (lf 10671579287)) (node (lf 112713432342661) (lf 1080969471201902650) (lf 112713432342661) (lf 112713432342661)) (node (lf 122610177982622) (lf 1130525561656688652) (lf 122610177982622) (lf 122610177982622)) (node (lf 3506477) (lf 7969903241739952013320) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1368199) (lf 3342703) (lf 765694402843820052) (lf 1368199)) (node (lf 95669055742090) (lf 8855355975473992138780) (lf 8191237178713918963774) (lf 95669055742090)) (node (lf 15906480331) (lf 963880277863219272) (lf 15906480331) (lf 15906480331)) (node (lf 109412288167125515646877738) (lf 1130514568285077542) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433759) (lf 3892756487) (lf 828747003898052630) (lf 1433759)) (node (lf 132503030833297) (lf 8412616112101741101100) (lf 132503030833297) (lf 132503030833297)) (node (lf 990910679573217476) (lf 1080980466318442580) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056403) (lf 6493884492663606050824) (lf 2056403) (lf 2056403))) (node (node (lf 85231410240267290920763402) (lf 981901276328181844) (lf 6493992592248802672672) (lf 85231410240267290920763402)) (node (lf 141300197744825) (lf 1117002666804314166) (lf 141300197744825) (lf 141300197744825)) (node (lf 136354006204616) (lf 136354743648356) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293443) (lf 738665112659066888) (lf 3293443) (lf 3293443))) (node (node (lf 106113677910173) (lf 16643981319) (lf 8191120071929467584550) (lf 106113677910173)) (node (lf 98530627489893313900199942) (lf 116554675683386) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789603) (lf 138003608223764) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 855760899175251980) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286731) (lf 3391821) (lf 7010456379322219577356) (lf 286731)) (node (lf 12013887651) (lf 900805692213346332) (lf 8191210143922015158310) (lf 12013887651)) (node (lf 40136939708425) (lf 126450951569466) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273252903) (lf 1130500273828397082) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1400971) (lf 3219847) (lf 101165807435796) (lf 1400971)) (node (lf 97318390243469) (lf 1080949679992864796) (lf 1071978764487688286) (lf 97318390243469)) (node (lf 1827023) (lf 8043735291414593568844) (lf 1827023) (lf 1827023)) (node (lf 62129856929871) (lf 1130512369932877872) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1450129) (lf 1105974) (lf 7305703369191469744150) (lf 1450129)) (node (lf 65425170161687) (lf 9150539918246993887276) (lf 65425170161687) (lf 65425170161687)) (node (lf 135804653084887) (lf 1026938369496318038) (lf 135804653084887) (lf 135804653084887)) (node (lf 2039929) (lf 5682272789415183171592) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477261) (lf 14362001419) (lf 101165808025632) (lf 33537319477261)) (node (lf 15235326147) (lf 1080981565829988406) (lf 15235326147) (lf 15235326147)) (node (lf 6510321755) (lf 1130493675550572552) (lf 6510321755) (lf 6510321755)) (node (lf 3227927) (lf 7305703361494888349704) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3440987) (lf 6494001588452941152268) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1026906483658801180) (lf 909828291207708714) (lf 88859811120685952352403462)) (node (lf 14564270277) (lf 7896161332227578953792) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243941) (lf 138001058627616) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95118293049477) (lf 954848892238331932) (lf 972868784883023892) (lf 95118293049477)) (node (lf 7449468971) (lf 963864884029079596) (lf 7449468971) (lf 7449468971)) (node (lf 113263389507728) (lf 1035940071327137868) (lf 113263389507728) (lf 113263389507728)) (node (lf 62129856946281) (lf 1130512370872401982) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691175955) (lf 1138746) (lf 8191327228716233981974) (lf 3691175955)) (node (lf 4094124077) (lf 8855464070661142249516) (lf 4094124077) (lf 4094124077)) (node (lf 48934106603593) (lf 1035947768177016922) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007675) (lf 6125012661583527231496) (lf 1007675) (lf 1007675))) (node (node (lf 4228128799) (lf 1106016) (lf 6272640672762163413028) (lf 4228128799)) (node (lf 55530505150469) (lf 15435874358) (lf 55530505150469) (lf 55530505150469)) (node (lf 995415378645057692) (lf 1130491476795719692) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3227943) (lf 855758702970912776) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3457381) (lf 7453340366678639755276) (lf 13221568645)) (node (lf 1333122666856742920) (lf 105563585773596) (lf 972874283515314224) (lf 1333122666856742920)) (node (lf 8043708269824413548682) (lf 12885770304) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642313) (lf 1130511269615927332) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81605370723245044590002182) (lf 94567328596012) (lf 107759119400980) (lf 81605370723245044590002182)) (node (lf 7583703087) (lf 1116987273641410604) (lf 7583703087) (lf 7583703087)) (node (lf 14698569923) (lf 131955086458956) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 138002266128458) (lf 974931) (lf 974931))) (node (node (lf 5972860937) (lf 1035937874786959432) (lf 7010510430214329516058) (lf 5972860937)) (node (lf 105565935485086) (lf 6442926134) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510288969) (lf 1117024657037197408) (lf 6510288969) (lf 6510288969)) (node (lf 17249018097) (lf 7305631303900850290696) (lf 17249018097) (lf 17249018097))) (node (node (lf 14966579351) (lf 15436144742) (lf 7969849213937586257956) (lf 14966579351)) (node (lf 125908377247941) (lf 109957605818426) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690051105) (lf 137999044263956) (lf 53332690051105) (lf 53332690051105)) (node (lf 3408183) (lf 972852293282758664) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4899020805) (lf 3457393) (lf 891795194289242132) (lf 4899020805)) (node (lf 26941055131685) (lf 954848889352650780) (lf 891817186803892286) (lf 26941055131685)) (node (lf 14832738501) (lf 119860189937736) (lf 14832738501) (lf 14832738501)) (node (lf 7315742797) (lf 1130534359494672422) (lf 7315742797) (lf 7315742797))) (node (node (lf 1187857) (lf 112155286749195) (lf 6493974572352735019030) (lf 1187857)) (node (lf 1080961229026328720) (lf 7822338316140471222316) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 120960776315076) (lf 1026937270387376212) (lf 120960776315076) (lf 120960776315076)) (node (lf 1728691) (lf 8190984947447971807240) (lf 1728691) (lf 1728691))) (node (node (lf 87421711769747) (lf 116557561544788) (lf 7010510433512864399392) (lf 87421711769747)) (node (lf 141300197695665) (lf 981896874993221686) (lf 141300197695665) (lf 141300197695665)) (node (lf 52232909905947) (lf 131956831289446) (lf 52232909905947) (lf 52232909905947)) (node (lf 3482023) (lf 828753600028393480) (lf 3482023) (lf 3482023))) (node (node (lf 105563922088092) (lf 774704901438930972) (lf 7305703377987562766374) (lf 105563922088092)) (node (lf 118210990497987) (lf 1080980466318344250) (lf 118210990497987) (lf 118210990497987)) (node (lf 1876069) (lf 1130493676490096662) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 972854491231715340) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 7969687071156861091852) (lf 77978150488493595035746308)) (node (lf 6778363941) (lf 85768349859868) (lf 8191246172719034187814) (lf 6778363941)) (node (lf 57730333745221) (lf 16107044922) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143526567) (lf 1130512368456482842) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 24740957921293) (lf 3441021) (lf 909815090625380372) (lf 24740957921293)) (node (lf 792728653582860428) (lf 1035913683316555804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 954875278302806092) (lf 16040714443) (lf 16040714443)) (node (lf 13503521126143666798638) (lf 1130522265537675312) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1812127763) (lf 109960491499578) (lf 855785094336987158) (lf 1812127763)) (node (lf 16711688377) (lf 9150548925446248644652) (lf 16711688377) (lf 16711688377)) (node (lf 122609976631447) (lf 14362083414) (lf 122609976631447) (lf 122609976631447)) (node (lf 1693419988130267224) (lf 6272568599774962565128) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 88521223397517) (lf 1035947770391609434) (lf 7969849211738563002400) (lf 88521223397517)) (node (lf 14161633475) (lf 125351037239350) (lf 14161633475) (lf 14161633475)) (node (lf 6510321749) (lf 138001058430984) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 8781442887394336833544) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7453232280287582666764) (lf 7158066364012550996100)) (node (lf 126455515504774) (lf 1116978477548388380) (lf 855785096081817648) (lf 126455515504774)) (node (lf 972888033719779464) (lf 963875879816708160) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66528037642343) (lf 1130512368859136032) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6346382602072256233604) (lf 1026906486276390940) (lf 93465468026900) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 94565113970732) (lf 11879702699) (lf 11879702699)) (node (lf 131955087179920) (lf 13690994764) (lf 131955087179920) (lf 131955087179920)) (node (lf 13577312605488510992432) (lf 138001460822078) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 86871553228934) (lf 105562445267008) (lf 6125039693076896153626) (lf 86871553228934)) (node (lf 4094009373) (lf 8855473077860397006892) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769431) (lf 136354072559706) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007677) (lf 7305604282303086018568) (lf 1007677) (lf 1007677))) (node (node (lf 6375596059) (lf 1035953267949748324) (lf 8191102056431446442020) (lf 6375596059)) (node (lf 112713432342723) (lf 16107044918) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690034719) (lf 1130496974353940492) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522857) (lf 7969876220142187741192) (lf 3522857) (lf 3522857)))) (node (node (node (lf 882795696314450053) (lf 3424615) (lf 8191264172823892541452) (lf 882795696314450053)) (node (lf 58827831877675) (lf 900805693824106524) (lf 999903583229689918) (lf 58827831877675)) (node (lf 981897982089117834) (lf 8486421118188385828936) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030211084363) (lf 137999715991588) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1433745) (lf 94567328907308) (lf 999917870841004052) (lf 1433745)) (node (lf 7583834161) (lf 7896071249239915102252) (lf 7583834161) (lf 7583834161)) (node (lf 46734814781461) (lf 8855401042256591503444) (lf 46734814781461) (lf 46734814781461)) (node (lf 811059) (lf 1130534363252768862) (lf 811059) (lf 811059))) (node (node (lf 1261056276323024904) (lf 112159514951756) (lf 747682207518474266) (lf 1261056276323024904)) (node (lf 35738356260897) (lf 136347495383094) (lf 35738356260897) (lf 35738356260897)) (node (lf 136903762043093) (lf 8855473108646722584676) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162371) (lf 720650714149552136) (lf 3162371) (lf 3162371))) (node (node (lf 4362346525) (lf 136348770959466) (lf 882795693897973796) (lf 4362346525)) (node (lf 8412670172896167502018) (lf 954875276826345530) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457315872) (lf 137999849668628) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391803) (lf 675616911396077580) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79174032212100) (lf 3391859) (lf 720660604922314772) (lf 79174032212100)) (node (lf 59926403964941) (lf 116558702215196) (lf 999903577860980798) (lf 59926403964941)) (node (lf 15906480269) (lf 1026930673317609544) (lf 15906480269) (lf 15906480269)) (node (lf 7584194605) (lf 1130511270018580522) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731785) (lf 117656804573238) (lf 7969714098252183502870) (lf 2214731785)) (node (lf 3959873587) (lf 8486421102795223040044) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1035944469642133588) (lf 48934106488855) (lf 48934106488855)) (node (lf 958549) (lf 720650709317615624) (lf 958549) (lf 958549))) (node (node (lf 711654513434574986) (lf 14227767307) (lf 747685506053357600) (lf 711654513434574986)) (node (lf 1153027620231119024) (lf 1117004865827602486) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 104576584825608357357961242) (lf 16643981418) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 8191102041038283653128) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 7527046286976412385308) (lf 8781442903887011250214) (lf 1335331)) (node (lf 127008023060679) (lf 117654187327546) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678058756990325784612) (lf 138001058545686) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211591) (lf 5682272791614206427148) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 7231844329804901122060) (lf 1335429)) (node (lf 11611185285) (lf 1116978477548355612) (lf 999890383721447462) (lf 11611185285)) (node (lf 12101532535098123534344) (lf 900825485033406528) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 131407143297191) (lf 137999044902938) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217805837) (lf 3383707) (lf 1071944679626637332) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 10469851164) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893214409) (lf 963882476886474828) (lf 13893214409) (lf 13893214409)) (node (lf 132507192058031) (lf 1130534360165761072) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013756563) (lf 125353654517818) (lf 101165136936982) (lf 12013756563)) (node (lf 33539064422427) (lf 119858310889516) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798002144061571270) (lf 14362165334) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140754200477912) (lf 7231799291609604079624) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 87971467575436) (lf 1117012563684425818) (lf 7453376406470775062560) (lf 87971467575436)) (node (lf 42336097181763) (lf 136347495694390) (lf 42336097181763) (lf 42336097181763)) (node (lf 6241820701) (lf 1130514566271811592) (lf 6241820701) (lf 6241820701)) (node (lf 3277083) (lf 972878683709308936) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 7453250294686092181516) (lf 2483101701)) (node (lf 3288653833) (lf 7896071240443822080028) (lf 855780693203468336) (lf 3288653833)) (node (lf 58829979623499) (lf 1035933474257371200) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121032807) (lf 1130525562998865952) (lf 8121032807) (lf 8121032807))) (node (node (lf 7527046286980775231620) (lf 1080949681804935196) (lf 104465953177620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 864785690750566444) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 9150611993433217990732) (lf 6107619411) (lf 6107619411)) (node (lf 17248952559) (lf 1130525565414785092) (lf 17248952559) (lf 17248952559))) (node (node (lf 2214780949) (lf 12885426183) (lf 7231844337501482516506) (lf 2214780949)) (node (lf 35738356244511) (lf 11543593004) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120901719) (lf 1117018059967332448) (lf 8120901719) (lf 8120901719)) (node (lf 14020074998952721350716) (lf 693629116385280008) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 10805829787) (lf 15301640199) (lf 7969759141945038684196) (lf 10805829787)) (node (lf 125907840311491) (lf 981890277923356730) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610245099727) (lf 1130512367516958732) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309867) (lf 7969885227341442498568) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3441003) (lf 693636807732150292) (lf 319495)) (node (lf 90068884478223274941366282) (lf 8043699236229295472668) (lf 118759604682840) (lf 90068884478223274941366282)) (node (lf 12249124504285601153036) (lf 954873078608461896) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 61030076604459) (lf 138001058676774) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695883) (lf 1116987274916986924) (lf 5903651740395191353366) (lf 1695883)) (node (lf 132503030849709) (lf 8855301941074556616748) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726248130400632852) (lf 119860995244116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023651) (lf 5682227753418909384712) (lf 2023651) (lf 2023651))) (node (node (lf 32437539397651) (lf 13691314252) (lf 101165405372442) (lf 32437539397651)) (node (lf 1441187619047604256) (lf 12885426230) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 119311374647496) (lf 1117018059967381604) (lf 119311374647496) (lf 119311374647496)) (node (lf 3227907) (lf 828752500516749320) (lf 3227907) (lf 3227907))) (node (node (lf 4362346513) (lf 1117024658312331376) (lf 6494019617145101828134) (lf 4362346513)) (node (lf 8412670172895966150788) (lf 1035940071326974010) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181475939) (lf 16845832212) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 747674506507747340) (lf 3277119) (lf 3277119)))) (node (node (node (lf 109960827576454) (lf 3375481) (lf 882790193923571732) (lf 109960827576454)) (node (lf 90673421184014633310388236) (lf 981870487116922908) (lf 972885278631592004) (lf 90673421184014633310388236)) (node (lf 5302214727) (lf 8855473093253559795784) (lf 5302214727) (lf 5302214727)) (node (lf 16175177957) (lf 1130525563669954602) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715085) (lf 9328918582) (lf 828753600967917590) (lf 10805715085)) (node (lf 12349489316) (lf 112161729380396) (lf 12349489316) (lf 12349489316)) (node (lf 52232641372183) (lf 14227947604) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 101164196724744) (lf 8121147447) (lf 8121147447))) (node (node (lf 981871590588432522) (lf 1026938371845161046) (lf 7305703374689027883040) (lf 981871590588432522)) (node (lf 1597507) (lf 1035944469373550646) (lf 1597507) (lf 1597507)) (node (lf 122610245001371) (lf 138000118751274) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 7010528434717234380808) (lf 3293453) (lf 3293453))) (node (node (lf 6644097059) (lf 774704904257503260) (lf 909828290939273254) (lf 6644097059)) (node (lf 7896134315035445444742) (lf 125351037239354) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 129757741859012) (lf 1130525562327777302) (lf 129757741859012) (lf 129757741859012)) (node (lf 3424585) (lf 7453160222693544607756) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 6272586616372495335436) (lf 286725)) (node (lf 11476983971) (lf 9150359765465805717532) (lf 7305766428382346068006) (lf 11476983971)) (node (lf 1646665) (lf 786490) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1130494776270176282) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 3506553) (lf 747685501624123412) (lf 614411)) (node (lf 97318390292621) (lf 119857237147676) (lf 972888577166475338) (lf 97318390292621)) (node (lf 7449862223) (lf 131954818023496) (lf 7449862223) (lf 7449862223)) (node (lf 15906480301) (lf 855780694075883568) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187977) (lf 131950724382774) (lf 7453250300183650320406) (lf 1187977)) (node (lf 34638307680279) (lf 8486457131592242069548) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610110882003) (lf 981902373625217110) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130775) (lf 972852292208459784) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944730714125) (lf 1080981567642140758) (lf 891813892027105312) (lf 15944730714125)) (node (lf 13356277955) (lf 981902372551442486) (lf 13356277955) (lf 13356277955)) (node (lf 9224362949183415074970) (lf 1130485978969063432) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 765686710423339016) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3490135) (lf 7453223273088327909388) (lf 1597575)) (node (lf 1368103) (lf 954848888547131420) (lf 7453277332776530870314) (lf 1368103)) (node (lf 14564270279) (lf 918839884214009920) (lf 14564270279) (lf 14564270279)) (node (lf 1108012517094375590) (lf 792721503199559712) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000834017453136196747268) (lf 864776899690758172) (lf 855775192826560532) (lf 81000834017453136196747268)) (node (lf 7449485359) (lf 900814488306368556) (lf 7449485359) (lf 7449485359)) (node (lf 16174915729) (lf 981896876067078220) (lf 16174915729) (lf 16174915729)) (node (lf 1080995317645164718) (lf 138003608961118) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5704425477) (lf 136348770959418) (lf 882787997316579350) (lf 5704425477)) (node (lf 94905178124558541550665754) (lf 1116987273641721900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798001593970114710) (lf 14630518874) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 675614717875765256) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 9329000544) (lf 8781623044573571514400) (lf 1302559)) (node (lf 42336097181701) (lf 1117018059967332406) (lf 42336097181701) (lf 42336097181701)) (node (lf 14832804045) (lf 137998104690700) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 7453340364479616499720) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3375461) (lf 7969786150348663422988) (lf 4630814725)) (node (lf 7046733833) (lf 864776897476165660) (lf 8191246178216592326704) (lf 7046733833)) (node (lf 99740291233317385855918090) (lf 125357211287616) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500738633) (lf 1130500274499485732) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 253963) (lf 10469212171) (lf 999903577189629972) (lf 253963)) (node (lf 16040583343) (lf 1035922479140782124) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 1080976068272013388) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 1130534361642156102) (lf 958515) (lf 958515))) (node (node (lf 5972877321) (lf 109960223260744) (lf 6493992588950267789338) (lf 5972877321)) (node (lf 105565935485086) (lf 109955995090998) (lf 105565935485086) (lf 105565935485086)) (node (lf 5973385289) (lf 15435874400) (lf 5973385289) (lf 5973385289)) (node (lf 2105565) (lf 828750301493461000) (lf 2105565) (lf 2105565))) (node (node (lf 12819095707) (lf 1080990363735162982) (lf 8781442902787499622436) (lf 12819095707)) (node (lf 125908377215173) (lf 1116998268757737530) (lf 125908377215173) (lf 125908377215173)) (node (lf 122610177917086) (lf 137998105378828) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522861) (lf 8191264170624869285896) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1630343) (lf 3375473) (lf 792716001010696212) (lf 1630343)) (node (lf 94569476931722) (lf 9150503880653881835548) (lf 882809987549134910) (lf 94569476931722)) (node (lf 13758980237) (lf 9150548940839411433544) (lf 13758980237) (lf 13758980237)) (node (lf 1941613) (lf 1130525563401519142) (lf 1941613) (lf 1941613))) (node (node (lf 1695903) (lf 9328607286) (lf 7010456384819777716246) (lf 1695903)) (node (lf 132504104607889) (lf 8486403088396713525292) (lf 132504104607889) (lf 132504104607889)) (node (lf 120960776315090) (lf 1117009263874277460) (lf 120960776315090) (lf 120960776315090)) (node (lf 2056371) (lf 7010393326728413020168) (lf 2056371) (lf 2056371))) (node (node (lf 85232590831888008332066826) (lf 116557561462868) (lf 738678306798600224) (lf 85232590831888008332066826)) (node (lf 106115691323553) (lf 13422362678) (lf 106115691323553) (lf 106115691323553)) (node (lf 1794139) (lf 1080990361923174502) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 8781388844198808289288) (lf 3318163) (lf 3318163))) (node (node (lf 106113677893777) (lf 16644104312) (lf 765703203097755686) (lf 106113677893777)) (node (lf 98531217785703672605851654) (lf 1026937269984591930) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 138004682096660) (lf 15504007363) (lf 15504007363)) (node (lf 3473729) (lf 882782497342128140) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286739) (lf 3440973) (lf 7231817308207136849932) (lf 286739)) (node (lf 15235113123) (lf 918820090991263772) (lf 855775195645329446) (lf 15235113123)) (node (lf 57730333745223) (lf 1080990361923141690) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029808136231) (lf 138001058578458) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 3375485) (lf 855771894291628052) (lf 1663115)) (node (lf 130304007577765) (lf 1116978477548699676) (lf 130304007577765) (lf 130304007577765)) (node (lf 1958095) (lf 954875277631717452) (lf 1958095) (lf 1958095)) (node (lf 62129856929839) (lf 1130514568956166192) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1204243) (lf 442379) (lf 7969786155846221561878) (lf 1204243)) (node (lf 11437512784544503578662) (lf 116559775957036) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610110881943) (lf 117654858498134) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466164312) (lf 5903633718300100444168) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85837127663781805736280084) (lf 14362435670) (lf 7231979448788838760480) (lf 85837127663781805736280084)) (node (lf 13624729795) (lf 14362001462) (lf 13624729795) (lf 13624729795)) (node (lf 6241869909) (lf 1130494775062216712) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 7969786148149640167432) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3473755) (lf 828753600296828940) (lf 1335443)) (node (lf 95668720124038) (lf 1035913683047759900) (lf 101166479114282) (lf 95668720124038)) (node (lf 13490495625) (lf 954868680561950784) (lf 13490495625) (lf 13490495625)) (node (lf 66527500755045) (lf 855771897982861344) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479093893) (lf 981870489734168604) (lf 91266444738580) (lf 112710479093893)) (node (lf 4228243495) (lf 981879282806997036) (lf 4228243495) (lf 4228243495)) (node (lf 1080977173958426768) (lf 112157300359244) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 62129856913457) (lf 1130514569895690302) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691241495) (lf 900825487650652224) (lf 972859989864153110) (lf 3691241495)) (node (lf 4094124061) (lf 9150611975841031946284) (lf 4094124061) (lf 4094124061)) (node (lf 66526426882133) (lf 126458467762266) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056411) (lf 6272586614173472079880) (lf 2056411) (lf 2056411))) (node (node (lf 6375612447) (lf 786443) (lf 6494001601647080685604) (lf 6375612447)) (node (lf 97926090784102505085681668) (lf 131948912394294) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826911) (lf 1130493675819008012) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 8781505937789120135176) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3506533) (lf 7453367388276404027404) (lf 11074117765)) (node (lf 1333122667527847944) (lf 7527172387765978988572) (lf 999895881279586352) (lf 1333122667527847944)) (node (lf 927853687049044106) (lf 131954281152576) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121098345) (lf 1130512369127571492) (lf 8121098345) (lf 8121098345))) (node (node (lf 1187979) (lf 864785695783780396) (lf 972886377069330452) (lf 1187979)) (node (lf 4362477613) (lf 11543199788) (lf 4362477613) (lf 4362477613)) (node (lf 14698569875) (lf 136353133035596) (lf 14698569875) (lf 14698569875)) (node (lf 1007715) (lf 1130534361910591562) (lf 1007715) (lf 1007715))) (node (node (lf 5972959241) (lf 1080973871060746312) (lf 7305658335394219212826) (lf 5972959241)) (node (lf 105565935485086) (lf 126450682773558) (lf 105565935485086) (lf 105565935485086)) (node (lf 8120967257) (lf 16107044960) (lf 8120967257) (lf 8120967257)) (node (lf 17249018049) (lf 7453205256490795139080) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966841503) (lf 15435874315) (lf 8191210142822503530532) (lf 14966841503)) (node (lf 117111747289221) (lf 1035937872303685690) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690018337) (lf 87969184874516) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424567) (lf 8781623031379431981064) (lf 3424567) (lf 3424567)))) (node (node (node (lf 139273) (lf 3482023) (lf 972859988789870612) (lf 139273)) (node (lf 26941055131661) (lf 8412670146501176623132) (lf 8781541996272953114686) (lf 26941055131661)) (node (lf 15906480325) (lf 1117002666804510792) (lf 15906480325) (lf 15906480325)) (node (lf 7315742765) (lf 1130500274902138922) (lf 7315742765) (lf 7315742765))) (node (node (lf 1140957193) (lf 112159514787894) (lf 828750302432985110) (lf 1140957193)) (node (lf 1080969475564880016) (lf 8043699245025388494892) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1761367) (lf 8855464092651374805076) (lf 1761367) (lf 1761367)) (node (lf 1126035161941164210) (lf 630578721601978376) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 120407194837147) (lf 1080980468130512980) (lf 7305658338692754096160) (lf 120407194837147)) (node (lf 141300197695649) (lf 112156629106742) (lf 141300197695649) (lf 141300197695649)) (node (lf 52232909840411) (lf 136354877866086) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 7010510420318724866056) (lf 3514795) (lf 3514795))) (node (node (lf 864779649745649808) (lf 774704901707366428) (lf 7969786164642314584102) (lf 864779649745649808)) (node (lf 127007083520195) (lf 1117009263874179130) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731139018789) (lf 1130494776001740822) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 999876089398591500) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 6125039685380314759180) (lf 1106053)) (node (lf 11611185315) (lf 1035913683047727132) (lf 891803992664358950) (lf 11611185315)) (node (lf 48933166948361) (lf 16643981370) (lf 48933166948361) (lf 48933166948361)) (node (lf 127008828350631) (lf 1130514567479771162) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42333143965709) (lf 3473789) (lf 972865486348091412) (lf 42333143965709)) (node (lf 1062946280693907620) (lf 8855473069064303984668) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972615) (lf 8855392030659290234956) (lf 14966972615) (lf 14966972615)) (node (lf 13503521126143398363182) (lf 1130525564072607792) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10403111059) (lf 112159514787898) (lf 882806692101259286) (lf 10403111059)) (node (lf 16644571321) (lf 117659287601196) (lf 16644571321) (lf 16644571321)) (node (lf 118211661586583) (lf 8855464093750886432854) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956299961) (lf 6493929528659879837704) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 121506840682651) (lf 119853881704455) (lf 8191210140623480274976) (lf 121506840682651)) (node (lf 15235375299) (lf 126450683084854) (lf 15235375299) (lf 15235375299)) (node (lf 6510321741) (lf 1130507969201946632) (lf 6510321741) (lf 6510321741)) (node (lf 3522841) (lf 855785093397463048) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1089541) (lf 3342687) (lf 747674510937079820) (lf 1089541)) (node (lf 3288653861) (lf 10469457948) (lf 972878686393663536) (lf 3288653861)) (node (lf 1663051) (lf 117660629778496) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 909815093511405600) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7526974222789667537028) (lf 1035913685262712860) (lf 855780690384781332) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 1080958476085542956) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 8486529206778466173004) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171696) (lf 1130534361105285182) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 963857191810515078) (lf 1080969471201902603) (lf 6272613645666841002010) (lf 963857191810515078)) (node (lf 1564735) (lf 126455380754476) (lf 1564735) (lf 1564735)) (node (lf 6510288983) (lf 1035953265466703968) (lf 6510288983) (lf 6510288983)) (node (lf 958557) (lf 7453178234893030866952) (lf 958557) (lf 958557))) (node (node (lf 4228112407) (lf 125353654567012) (lf 747687705076613156) (lf 4228112407)) (node (lf 117111478853827) (lf 16643981366) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690001951) (lf 1130500272888872972) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195179) (lf 8191237149027105013768) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3457383) (lf 909804097522712588) (lf 1105927)) (node (lf 58827831894059) (lf 9150485866255372320796) (lf 104465953521726) (lf 58827831894059)) (node (lf 1679437) (lf 918844282260521032) (lf 1679437) (lf 1679437)) (node (lf 61030211084331) (lf 1130534359360454692) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1695889) (lf 1026915282369413164) (lf 118754235842580) (lf 1695889)) (node (lf 7583703057) (lf 864785692898099244) (lf 7583703057) (lf 7583703057)) (node (lf 48933972254741) (lf 9150548947436481200212) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 138004682096744) (lf 679987) (lf 679987))) (node (node (lf 1261056276323008520) (lf 1026932874555457612) (lf 6494019610548032061466) (lf 1261056276323008520)) (node (lf 35738356162593) (lf 475190) (lf 35738356162593) (lf 35738356162593)) (node (lf 136903762043081) (lf 9150621013826612281444) (lf 136903762043081) (lf 136903762043081)) (node (lf 3187075) (lf 6125057697579801018376) (lf 3187075) (lf 3187075))) (node (node (lf 6509830173) (lf 1106026) (lf 8191327236412815376420) (lf 6509830173)) (node (lf 7822338331541218279556) (lf 981896874993221690) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401323098144) (lf 138000118136852) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3473723) (lf 693631310173995020) (lf 3473723) (lf 3473723)))) (node (node (node (lf 900799099506311300) (lf 3424627) (lf 747682203089190932) (lf 900799099506311300)) (node (lf 26941055082509) (lf 963856088607408156) (lf 1071961172301643838) (lf 26941055082509)) (node (lf 130305886822541) (lf 8855464086054305038408) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 1130512369530224682) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473609) (lf 119855827861558) (lf 8191075027137100775446) (lf 3288473609)) (node (lf 1466531) (lf 918828889097732140) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 8855473099850629562452) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023543) (lf 738665108095533064) (lf 2023543) (lf 2023543))) (node (node (lf 8043492070650799079562) (lf 14228217940) (lf 7453250305681208459296) (lf 8043492070650799079562)) (node (lf 1153027620231119008) (lf 13690830902) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 104576584825608357357895706) (lf 136355548954736) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 747672311913824264) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 7822194192156302082076) (lf 855785095410728998) (lf 2617548835)) (node (lf 118211393151171) (lf 14362001466) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076771388835266596) (lf 1130507970141470742) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 5903633720499123699724) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 7305631306099873546252) (lf 1597573)) (node (lf 15369347237) (lf 10469425180) (lf 8781650069469870669862) (lf 15369347237)) (node (lf 12101532535098123517960) (lf 109964048269376) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 135805189808295) (lf 1130534358689366042) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 136348770959367) (lf 855774093314916372) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 131951865233436) (lf 1433647) (lf 1433647)) (node (lf 16174932173) (lf 9150548943038434689100) (lf 16174932173) (lf 16174932173)) (node (lf 131957436235982) (lf 104465953628222) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14161240211) (lf 126452897726522) (lf 1071957876451164182) (lf 14161240211)) (node (lf 34638576115739) (lf 1026915279752134700) (lf 34638576115739) (lf 34638576115739)) (node (lf 8191327264458147414166) (lf 131955757547606) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140754200477880) (lf 7305586267904576503816) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 120957017759898) (lf 14630469639) (lf 7969885240535582031904) (lf 120957017759898)) (node (lf 55530505150531) (lf 786486) (lf 55530505150531) (lf 55530505150531)) (node (lf 6241755165) (lf 1130522262853320712) (lf 6241755165) (lf 6241755165)) (node (lf 3293467) (lf 999900281473581064) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 7969759128750899150860) (lf 4630585349)) (node (lf 7046832167) (lf 8043645193033766928412) (lf 8781505959779352690736) (lf 7046832167)) (node (lf 58829979639883) (lf 105560230592576) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274569) (lf 137999447556128) (lf 7047274569) (lf 7047274569))) (node (node (lf 139275) (lf 1116978478555529244) (lf 118759604551700) (lf 139275)) (node (lf 12819226795) (lf 918828887084318764) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 125358016593996) (lf 14430150867) (lf 14430150867)) (node (lf 16175194289) (lf 138001863475268) (lf 16175194289) (lf 16175194289))) (node (node (lf 1543675913) (lf 12886007872) (lf 7305631313796454940698) (lf 1543675913)) (node (lf 34638576148527) (lf 9150666019036560490540) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287332425) (lf 15301640288) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105595) (lf 6051252706886319079432) (lf 2105595) (lf 2105595))) (node (node (lf 10805829783) (lf 15301927012) (lf 828759099465662500) (lf 10805829783)) (node (lf 125908377182403) (lf 105559559241786) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610245099679) (lf 909804098395127820) (lf 122610245099679) (lf 122610245099679)) (node (lf 3375405) (lf 8191246156226359771144) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3457387) (lf 720658405899026452) (lf 581639)) (node (lf 90068884532267570048622602) (lf 918820092333621276) (lf 130854232637544) (lf 90068884532267570048622602)) (node (lf 12249124504285601103884) (lf 954873079279550536) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 109412288176133265261609034) (lf 1130507971215212582) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1302663) (lf 11543830572) (lf 6051225692985136201750) (lf 1302663)) (node (lf 132504104607919) (lf 105564659515436) (lf 132504104607919) (lf 132504104607919)) (node (lf 102762974726248130400518164) (lf 1026937269984690260) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023635) (lf 5903588682303826657288) (lf 2023635) (lf 2023635))) (node (node (lf 50029725442067) (lf 13690830859) (lf 8191210137324945391642) (lf 50029725442067)) (node (lf 1441187618913386528) (lf 918844280247222326) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 136354006221012) (lf 15301689444) (lf 136354006221012) (lf 136354006221012)) (node (lf 3252619) (lf 7010501413119470108680) (lf 3252619) (lf 3252619))) (node (node (lf 6509830161) (lf 16107233392) (lf 828755801064947750) (lf 6509830161)) (node (lf 8412670172896167501956) (lf 112157300195386) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7181492323) (lf 138001460477972) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 765688905285664780) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138699) (lf 3408249) (lf 891797393312530452) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 8412697168098940895260) (lf 8191327255104513048646) (lf 90673421238059478307651596)) (node (lf 6375989323) (lf 9150620998433449492552) (lf 6375989323) (lf 6375989323)) (node (lf 16175177933) (lf 138000118644778) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456909) (lf 125353654517814) (lf 7010510428015306260502) (lf 11879456909)) (node (lf 1507506) (lf 7896161321232462676012) (lf 1507506) (lf 1507506)) (node (lf 65427317907479) (lf 9150666041026793046100) (lf 65427317907479) (lf 65427317907479)) (node (lf 7986798679) (lf 855758700151996424) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286173) (lf 1026938372113596502) (lf 7969786161343779700768) (lf 1286173)) (node (lf 4765294659) (lf 116555346772022) (lf 4765294659) (lf 4765294659)) (node (lf 120410684874907) (lf 138000521404464) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 7305676339897124077576) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 8412490002516081475612) (lf 972878685722574886) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 126450683084858) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 129757741858980) (lf 137998776467478) (lf 129757741858980) (lf 129757741858980)) (node (lf 3457353) (lf 675616916899020812) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 548871) (lf 3342667) (lf 6493947545257412608012) (lf 548871)) (node (lf 12013854883) (lf 94568469331996) (lf 7453340380972290916390) (lf 12013854883)) (node (lf 48933166964805) (lf 1035953265466703930) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616135) (lf 765696606900404250) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155211) (lf 3539321) (lf 765699900402040852) (lf 1155211)) (node (lf 95119232770189) (lf 1026906483659112476) (lf 999917871512141912) (lf 95119232770189)) (node (lf 1695947) (lf 136352864600136) (lf 1695947) (lf 1695947)) (node (lf 1957999) (lf 1130507971886301232) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 136348502523958) (lf 8191120063133374562326) (lf 11879587985)) (node (lf 34638307581975) (lf 954857686116761644) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 9150566962934502342742) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 999873890375335944) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537051025421) (lf 1117010364392734806) (lf 972878685319921696) (lf 33537051025421)) (node (lf 13624713411) (lf 117654187327542) (lf 13624713411) (lf 13624713411)) (node (lf 9224371956382669815962) (lf 1130488177992351752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326223) (lf 828759097586614280) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3359067) (lf 7969732107153134878732) (lf 1204363)) (node (lf 3691372583) (lf 981870486714007580) (lf 7969786166841337839658) (lf 3691372583)) (node (lf 13490512009) (lf 9150503900445091135552) (lf 13490512009) (lf 13490512009)) (node (lf 1108016365720617126) (lf 792721503602212896) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95118293082253) (lf 900805696709787676) (lf 891803990382395412) (lf 95118293082253)) (node (lf 3154468903) (lf 918828887084285996) (lf 3154468903) (lf 3154468903)) (node (lf 16174882961) (lf 119860458373196) (lf 16174882961) (lf 16174882961)) (node (lf 131407076245678) (lf 138004682702958) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10182981046450943836164) (lf 1105978) (lf 7969885235038023893014) (lf 10182981046450943836164)) (node (lf 94905178115550791936065562) (lf 11543511084) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777753) (lf 8855464095949909688410) (lf 1777753) (lf 1777753)) (node (lf 1007723) (lf 8781325793804024987656) (lf 1007723) (lf 1007723))) (node (node (lf 2214846491) (lf 131950724382816) (lf 999887085186564128) (lf 2214846491)) (node (lf 55531042054213) (lf 15301640246) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832803997) (lf 1130485979237498892) (lf 14832803997) (lf 14832803997)) (node (lf 3178785) (lf 7969849198544423469064) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9463472261) (lf 3391845) (lf 792710507210866700) (lf 9463472261)) (node (lf 7046832137) (lf 8855301932278463594524) (lf 891809490222497840) (lf 7046832137)) (node (lf 99740291233317385788735498) (lf 1035933474525855808) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121032805) (lf 138001058660388) (lf 8121032805) (lf 8121032805))) (node (node (lf 385035) (lf 10470121500) (lf 104460584468500) (lf 385035)) (node (lf 8781505959783715651750) (lf 94565114003500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 1117004865827848268) (lf 14430134467) (lf 14430134467)) (node (lf 1007735) (lf 1130522267282505802) (lf 1007735) (lf 1007735))) (node (node (lf 2214764553) (lf 109960491696200) (lf 6272640667264605274138) (lf 2214764553)) (node (lf 12886466734) (lf 116553870164022) (lf 12886466734) (lf 12886466734)) (node (lf 8120901717) (lf 131948912394336) (lf 8120901717) (lf 8120901717)) (node (lf 1941725) (lf 7010483398720960593928) (lf 1941725) (lf 1941725))) (node (node (lf 14966579355) (lf 1117019160485757030) (lf 855785095276511268) (lf 14966579355)) (node (lf 117111478853765) (lf 12885426234) (lf 117111478853765) (lf 117111478853765)) (node (lf 122609909481630) (lf 1130534357749841932) (lf 122609909481630) (lf 122609909481630)) (node (lf 3309873) (lf 909801898499457032) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3408241) (lf 101165136265236) (lf 1122313)) (node (lf 95668988559498) (lf 112160655638556) (lf 7969885257028256448574) (lf 95668988559498)) (node (lf 130305886871749) (lf 117661166649416) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194667) (lf 91267720347686) (lf 7584194667) (lf 7584194667))) (node (node (lf 1695919) (lf 105562176487478) (lf 8191048005539336503318) (lf 1695919)) (node (lf 864788446912544912) (lf 900814490588217388) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 118761551708356) (lf 14227865684) (lf 118761551708356) (lf 118761551708356)) (node (lf 1859795) (lf 7453115184498247565320) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897477251082) (lf 1026937272601968724) (lf 6494001599448057430048) (lf 85232590957989897477251082)) (node (lf 141300197744801) (lf 954875276826345526) (lf 141300197744801) (lf 141300197744801)) (node (lf 52233044189211) (lf 15435907174) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326211) (lf 6272640657369000624136) (lf 3326211) (lf 3326211))) (node (node (lf 864779649745649808) (lf 16643981323) (lf 828759099599880230) (lf 864779649745649808)) (node (lf 98531217821735768226848774) (lf 1035944469373550650) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007331) (lf 1130488178931875862) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 891789696731086860) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548883) (lf 3457357) (lf 7305604284502109274124) (lf 548883)) (node (lf 1351717) (lf 963856087936057372) (lf 8781505954281794551846) (lf 1351717)) (node (lf 48933166964745) (lf 15435874362) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214782563847118798886) (lf 1130507970409906202) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155085) (lf 3391869) (lf 882793492458504212) (lf 1155085)) (node (lf 130304007577741) (lf 10469769244) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 8412670172889455689804) (lf 13893198023) (lf 13893198023)) (node (lf 61030076833839) (lf 972874284387729456) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1543675923) (lf 1138742) (lf 8191147084731138834454) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 8043744281021662281772) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804250415303) (lf 1080981565830070358) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693419988264583272) (lf 6051207670890045292552) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85837127663781805736280076) (lf 119856096346202) (lf 7305766425083811184672) (lf 85837127663781805736280076)) (node (lf 14161600707) (lf 1035947767908483126) (lf 14161600707) (lf 14161600707)) (node (lf 6241869901) (lf 1130496974085505032) (lf 6241869901) (lf 6241869901)) (node (lf 3293463) (lf 8191147077034557440008) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3490139) (lf 7010510422517748121612) (lf 1597587)) (node (lf 1035923583015338118) (lf 85769020981276) (lf 7453340383171314171946) (lf 1035923583015338118)) (node (lf 119310502109321) (lf 8855392024062220468288) (lf 119310502109321) (lf 119310502109321)) (node (lf 57731273498697) (lf 1130507970812559392) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552835717) (lf 981870490002604060) (lf 101166478606356) (lf 112711552835717)) (node (lf 7449468967) (lf 94564442882092) (lf 7449468967) (lf 7449468967)) (node (lf 131955221430416) (lf 1080976068271931468) (lf 131955221430416) (lf 131955221430416)) (node (lf 62129722695729) (lf 1130522266477199422) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5838921751) (lf 981890281211904064) (lf 999881587628425238) (lf 5838921751)) (node (lf 4362575917) (lf 125355869110316) (lf 4362575917) (lf 4362575917)) (node (lf 5973401685) (lf 14630600794) (lf 5973401685) (lf 5973401685)) (node (lf 1007725) (lf 6493947543058389352456) (lf 1007725) (lf 1007725))) (node (node (lf 2080595991) (lf 1138784) (lf 828753601907441700) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 868406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690034775) (lf 1130494775330652172) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309863) (lf 7305793433487435923464) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3539301) (lf 7453376395475658784780) (lf 13221601413)) (node (lf 1333122667527831560) (lf 7822320292945868685340) (lf 1071953475720249392) (lf 1333122667527831560)) (node (lf 981897982156300426) (lf 136352327729216) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7584161865) (lf 1130514568150859812) (lf 7584161865) (lf 7584161865))) (node (node (lf 1187975) (lf 900814492534374444) (lf 108858631045140) (lf 1187975)) (node (lf 7583703085) (lf 7379562415175108132908) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 963886874932985940) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 1130525566756962392) (lf 1007699) (lf 1007699))) (node (node (lf 1261056276323024916) (lf 13422878792) (lf 7453232287984164061210) (lf 1261056276323024916)) (node (lf 12819218590) (lf 7114014774) (lf 12819218590) (lf 12819218590)) (node (lf 8120901705) (lf 16643981408) (lf 8120901705) (lf 8120901705)) (node (lf 17248952513) (lf 7969714090555602108424) (lf 17248952513) (lf 17248952513))) (node (node (lf 1318945) (lf 15436177510) (lf 855774096133701668) (lf 1318945)) (node (lf 125907840311429) (lf 109958276907066) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457348696) (lf 137999446966292) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522871) (lf 999873891047030792) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4899086345) (lf 3539313) (lf 999881586956746772) (lf 4899086345)) (node (lf 24741897609229) (lf 8855392004271011168284) (lf 972881980096708670) (lf 24741897609229)) (node (lf 13758931085) (lf 13422559304) (lf 13758931085) (lf 13758931085)) (node (lf 7584194661) (lf 138001058709546) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731789) (lf 116557292929078) (lf 7010483406417541988374) (lf 2214731789)) (node (lf 1080969475564863632) (lf 918828888426643500) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232775721031) (lf 9150611997831264501844) (lf 52232775721031) (lf 52232775721031)) (node (lf 991349) (lf 675614712372822024) (lf 991349) (lf 991349))) (node (node (lf 120407060603027) (lf 1117009264881107028) (lf 7969741125347505913888) (lf 120407060603027)) (node (lf 141300197630113) (lf 1026932871938015286) (lf 141300197630113) (lf 141300197630113)) (node (lf 50033349713947) (lf 1117024657037197418) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 7305658325498614562824) (lf 3547567) (lf 3547567))) (node (node (lf 105563922088080) (lf 7084324429206577840156) (lf 8191147093527231856678) (lf 105563922088080)) (node (lf 118211393167559) (lf 14227767354) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076773038304280644) (lf 1130496975025029142) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342661) (lf 76972793430028) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 6272613637970259607564) (lf 1138821)) (node (lf 125905692565667) (lf 85769020948508) (lf 8191327237512327004198) (lf 125905692565667)) (node (lf 57729259970569) (lf 7822320312737077985344) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805726941383) (lf 1130522264061280282) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217707533) (lf 3506557) (lf 999887084514967572) (lf 42334217707533)) (node (lf 1062946280693907596) (lf 126454307012636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714439) (lf 9150539935839179931724) (lf 16040714439) (lf 16040714439)) (node (lf 13503516619794991923246) (lf 96765278486576) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013723795) (lf 119856096297018) (lf 972878684648833046) (lf 12013723795)) (node (lf 34638710399019) (lf 981879283209945132) (lf 34638710399019) (lf 34638710399019)) (node (lf 135804653068487) (lf 125358687682646) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775325369) (lf 828744803935240200) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 121506572230797) (lf 119856096428122) (lf 855771897110446112) (lf 121506572230797)) (node (lf 8338874188302428700867) (lf 7114326070) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321693) (lf 1130511267736879112) (lf 6510321693) (lf 6510321693)) (node (lf 3195163) (lf 882806691161735176) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3375457) (lf 6494019602851450667020) (lf 872488965)) (node (lf 2617548809) (lf 7379562406379015110684) (lf 101166881767472) (lf 2617548809)) (node (lf 58829174317131) (lf 119859653066816) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584161895) (lf 1130514567882424352) (lf 7584161895) (lf 7584161895))) (node (node (lf 7527046280383705464964) (lf 1035913685531148316) (lf 972874282441244692) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 1116987273641377836) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1026932872340865100) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792527921200) (lf 1130512371275055172) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 117657878806662) (lf 1080969473014235200) (lf 828750302701420570) (lf 117657878806662)) (node (lf 35738356244535) (lf 1080958476085968940) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426882121) (lf 125351439925344) (lf 66526426882121) (lf 66526426882121)) (node (lf 893021) (lf 7969687068957837836296) (lf 893021) (lf 893021))) (node (node (lf 6375596055) (lf 1080989264223535204) (lf 8781397866791225835556) (lf 6375596055)) (node (lf 125907571876035) (lf 900825483422728250) (lf 125907571876035) (lf 125907571876035)) (node (lf 12913153249393756454942) (lf 1130507969470382092) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244331) (lf 882780300735184904) (lf 3244331) (lf 3244331)))) (node (node (node (lf 73735) (lf 3359083) (lf 8781559983183671934988) (lf 73735)) (node (lf 58827831861283) (lf 109961632350236) (lf 1071965575314260038) (lf 58827831861283)) (node (lf 42336231399437) (lf 112163608428616) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076801099) (lf 1130496976098770982) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1302667) (lf 94567328989228) (lf 122052770775060) (lf 1302667)) (node (lf 91882494649641645491191824) (lf 8412580083304722071596) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 51132995510293) (lf 117661971955796) (lf 51132995510293) (lf 51132995510293)) (node (lf 111830139851395718072385586) (lf 630578715964833800) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269787) (lf 112159515033676) (lf 828755800259641370) (lf 1269787)) (node (lf 1441187619047702576) (lf 900825483422728246) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136903762026697) (lf 126459138850916) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195139) (lf 6272631650169745866760) (lf 3195139) (lf 3195139))) (node (node (lf 53328528777233) (lf 868363) (lf 972867686445547556) (lf 53328528777233)) (node (lf 8412634141899923931268) (lf 112156629106746) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859683) (lf 96765278027796) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 720652908340871180) (lf 3522875) (lf 3522875)))) (node (node (node (lf 900799099506311300) (lf 3539315) (lf 765696601867108372) (lf 900799099506311300)) (node (lf 33538393350157) (lf 9150548916650155622428) (lf 7969885260326791331908) (lf 33538393350157)) (node (lf 8707854107422429315212) (lf 9150611991234194735176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693613) (lf 1130514568553513002) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 119856096297014) (lf 720658410730946582) (lf 3288604689)) (node (lf 1466515) (lf 8855355984270085161004) (lf 1466515) (lf 1466515)) (node (lf 52232641470487) (lf 126458065109076) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147495) (lf 747672307484491784) (lf 8121147495) (lf 8121147495))) (node (node (lf 981871590655615114) (lf 981902375571374166) (lf 828759099197227040) (lf 981871590655615114)) (node (lf 1153027620231053472) (lf 116554675683382) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 104576584816600607743361050) (lf 137999045009434) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 8781397851398063046664) (lf 3244301) (lf 3244301))) (node (node (lf 2885984291) (lf 7895981168451274506268) (lf 882806693175001126) (lf 2885984291)) (node (lf 127008023044291) (lf 119853881704506) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304034852) (lf 1130512368188047382) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260743) (lf 6051207673089068548108) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 7453205258689818394636) (lf 1138823)) (node (lf 125905692565637) (lf 864776894657544220) (lf 1071947978162110502) (lf 125905692565637)) (node (lf 13490512069) (lf 918839883542921280) (lf 13490512069) (lf 13490512069)) (node (lf 1108016365720846534) (lf 1130493677161185312) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000833945388945089052676) (lf 85770967105564) (lf 765703198936973332) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 136349911810076) (lf 3288719403) (lf 3288719403)) (node (lf 16174932169) (lf 117661435084876) (lf 16174932169) (lf 16174932169)) (node (lf 131957436235950) (lf 138001461477438) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 945853788618670227) (lf 9329000506) (lf 7969849206241004863510) (lf 945853788618670227)) (node (lf 34638576050203) (lf 1035922479141093420) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061571222) (lf 136353804124246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315055288) (lf 7453160220494521352200) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 990879889489084556) (lf 14630838362) (lf 8191246169420499304480) (lf 990879889489084556)) (node (lf 55531042021443) (lf 1035953265466703926) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832853205) (lf 1130525561388253192) (lf 14832853205) (lf 14832853205)) (node (lf 3375389) (lf 101164197412872) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 8191120057635816423436) (lf 1409392645)) (node (lf 7046750217) (lf 864776896805077020) (lf 7969876242132420296752) (lf 7046750217)) (node (lf 58829979607107) (lf 1080969471202164800) (lf 58829979607107) (lf 58829979607107)) (node (lf 66528037642341) (lf 1130534359092019232) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 253969) (lf 1116978478823964700) (lf 122058139484180) (lf 253969)) (node (lf 16040452267) (lf 954857684640153644) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 1035940071595622476) (lf 14698586323) (lf 14698586323)) (node (lf 16175177905) (lf 1130514570432561222) (lf 16175177905) (lf 16175177905))) (node (node (lf 5972877333) (lf 12885426187) (lf 7453205266386399789082) (lf 5972877333)) (node (lf 96111964126363120197550110) (lf 131952938975276) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526963769429) (lf 126450951569504) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056429) (lf 6125039683181291503624) (lf 2056429) (lf 2056429))) (node (node (lf 12819112095) (lf 15301640203) (lf 7010555471708161441828) (lf 12819112095)) (node (lf 117111747322053) (lf 1035933474257109050) (lf 117111747322053) (lf 117111747322053)) (node (lf 122610177982670) (lf 909804098797781004) (lf 122610177982670) (lf 122610177982670)) (node (lf 3391789) (lf 891787499989942280) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122439) (lf 3285391) (lf 738672804676943892) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 8412634117704157593628) (lf 7305793463174249873470) (lf 90068884532267569981440010)) (node (lf 13758980293) (lf 9150539933640156676168) (lf 13758980293) (lf 13758980293)) (node (lf 109412288176133265261609002) (lf 1130511269750145062) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433735) (lf 11543085067) (lf 6125012669280108625942) (lf 1433735)) (node (lf 106114751766673) (lf 7527172396562072010796) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307530437) (lf 1035944469373648980) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023603) (lf 6124949611188743929864) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 13691347020) (lf 972862188887408666) (lf 50031738724379)) (node (lf 106115691389105) (lf 963880277192015926) (lf 106115691389105) (lf 106115691389105)) (node (lf 1117012018962530504) (lf 9150666049822886068324) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260675) (lf 7969732104954111623176) (lf 3260675) (lf 3260675))) (node (node (lf 6510092321) (lf 16107044875) (lf 7010528451209908797478) (lf 6510092321)) (node (lf 1630279) (lf 13690830906) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 138001997414420) (lf 15504023779) (lf 15504023779)) (node (lf 3375425) (lf 792710503452540940) (lf 3375425) (lf 3375425)))) (node (node (node (lf 106507) (lf 3424633) (lf 972862187813158932) (lf 106507)) (node (lf 90673421238057828838834188) (lf 8486484144393913319452) (lf 972886378143219782) (lf 90673421238057828838834188)) (node (lf 7449731147) (lf 126457259802696) (lf 7449731147) (lf 7449731147)) (node (lf 16175177901) (lf 1130534359763107882) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187981) (lf 126453166161974) (lf 7969741119849947774998) (lf 1187981)) (node (lf 1458340) (lf 8043735273822407524396) (lf 1458340) (lf 1458340)) (node (lf 103367511432038939215151174) (lf 131955623329876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 882780298318872584) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236565) (lf 1035945571099918422) (lf 8191147090228696973344) (lf 18143888236565)) (node (lf 5033730115) (lf 1080980466318344246) (lf 5033730115) (lf 5033730115)) (node (lf 9224371956933029675210) (lf 138002266234954) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 7453250292487068925960) (lf 3211535) (lf 3211535))) (node (node (lf 11476967587) (lf 8486276978811053899804) (lf 999900283486847014) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 7114326074) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 125909249589412) (lf 1130534358420930582) (lf 125909249589412) (lf 125909249589412)) (node (lf 3490121) (lf 5903651734897633214476) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 155659) (lf 3375437) (lf 828747003226963980) (lf 155659)) (node (lf 15235080355) (lf 85765799723036) (lf 7969849215037097885734) (lf 15235080355)) (node (lf 57729259987013) (lf 15301640250) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616103) (lf 1130496975293464602) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1269899) (lf 3187075) (lf 792721498568917012) (lf 1269899)) (node (lf 130303739125901) (lf 85769021292572) (lf 1071975465952804952) (lf 130303739125901)) (node (lf 1695943) (lf 7896161338824648720460) (lf 1695943) (lf 1695943)) (node (lf 62129856929895) (lf 1130511270421233712) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1319057) (lf 136348770959414) (lf 7010555464011580047382) (lf 1319057)) (node (lf 65425170161703) (lf 8855392013067104190508) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110881991) (lf 119861129461846) (lf 122610110881991) (lf 122610110881991)) (node (lf 136356019618006) (lf 74773770174472) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 18143888187405) (lf 14362402902) (lf 999900283084193824) (lf 18143888187405)) (node (lf 14161584323) (lf 1026938369496236086) (lf 14161584323) (lf 14161584323)) (node (lf 1810525) (lf 1130491476527284232) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 7010555456314998652936) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3391835) (lf 6272640659568023879692) (lf 1335435)) (node (lf 6912663591) (lf 85768349892636) (lf 792726999885283370) (lf 6912663591)) (node (lf 119310502125705) (lf 112163071557696) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870067985174806694) (lf 1130500274231050272) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479126669) (lf 918820095219302428) (lf 909818389160312852) (lf 112710479126669)) (node (lf 4228243499) (lf 954857684640120876) (lf 4228243499) (lf 4228243499)) (node (lf 131955221430472) (lf 1026932871938179148) (lf 131955221430472) (lf 131955221430472)) (node (lf 1974385) (lf 1130511271360757822) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 475147) (lf 8191246163922941165590) (lf 1237015)) (node (lf 4362575931) (lf 1026915280154820652) (lf 4362575931) (lf 4362575931)) (node (lf 53332287348821) (lf 125358956118106) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007707) (lf 5903651732698609958920) (lf 1007707) (lf 1007707))) (node (node (lf 2214846487) (lf 136348502524000) (lf 1071944679627227168) (lf 2214846487)) (node (lf 55531042086981) (lf 1080990361923141686) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832738461) (lf 1130488178260787212) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 8191210127429340741640) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3424613) (lf 101164465848332) (lf 11074084997)) (node (lf 1333122667527847972) (lf 9150449837458353291292) (lf 8191327243009885143088) (lf 1333122667527847972)) (node (lf 120410282221763) (lf 126456722931776) (lf 120410282221763) (lf 120410282221763)) (node (lf 7047258185) (lf 1130507971080994852) (lf 7047258185) (lf 7047258185))) (node (node (lf 647179) (lf 94561892663303) (lf 891820483057057812) (lf 647179)) (node (lf 1450033) (lf 1080958476085575724) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 13691076684) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 1130525565817438282) (lf 974947) (lf 974947))) (node (node (lf 5972959253) (lf 1026930675532202056) (lf 828753601236353050) (lf 5972959253)) (node (lf 12886466718) (lf 119852807700534) (lf 12886466718) (lf 12886466718)) (node (lf 66526963769417) (lf 868448) (lf 66526963769417) (lf 66526963769417)) (node (lf 140754267504860) (lf 7231844327605877866504) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 12819095703) (lf 1117019160754192486) (lf 101166076461092) (lf 12819095703)) (node (lf 125907571875973) (lf 954873077803057210) (lf 125907571875973) (lf 125907571875973)) (node (lf 1004422578034032798) (lf 137998775795732) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3359031) (lf 8191327221019652587528) (lf 3359031) (lf 3359031)))) (node (node (node (lf 73733) (lf 3441009) (lf 855766396733407252) (lf 73733)) (node (lf 1417261) (lf 7896161312436369653788) (lf 8191246185913173721150) (lf 1417261)) (node (lf 112713566560397) (lf 981894677043822664) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742821) (lf 137999850209318) (lf 7315742821) (lf 7315742821))) (node (node (lf 7600842271574581133446) (lf 109960491499574) (lf 6125039690877872898070) (lf 7600842271574581133446)) (node (lf 1080969475564880044) (lf 109962706092076) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 120960574963908) (lf 8486529211176512684116) (lf 120960574963908) (lf 120960574963908)) (node (lf 1859763) (lf 7969624018563054534664) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897410068490) (lf 1035944471588290644) (lf 828753601639006240) (lf 85232590957989897410068490)) (node (lf 106115288670369) (lf 963882476215304246) (lf 106115288670369) (lf 106115288670369)) (node (lf 51133398212635) (lf 9150666050922397696102) (lf 51133398212635) (lf 51133398212635)) (node (lf 3350935) (lf 6494001586253917896712) (lf 3350935) (lf 3350935))) (node (node (lf 88521290514576) (lf 16644137080) (lf 7010555472807673069606) (lf 88521290514576)) (node (lf 98531217821735768159698950) (lf 116555346772026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1035953273856082082) (lf 1130491477466808342) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522881) (lf 909804095509004300) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548899) (lf 3490125) (lf 7453178237092054122508) (lf 548899)) (node (lf 6778298403) (lf 981870486713974812) (lf 7969876236634862157862) (lf 6778298403)) (node (lf 57729259986953) (lf 868410) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526599) (lf 1130511268944838682) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 24740152582149) (lf 3416479) (lf 891800691847462932) (lf 24740152582149)) (node (lf 130303739076749) (lf 125354795368476) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 8486457149184428113996) (lf 14966972619) (lf 14966972619)) (node (lf 110620845065368920025317422) (lf 972874284790382640) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812111379) (lf 105562444922938) (lf 792716004769005590) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 963864884700430380) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631495) (lf 1117010363385905238) (lf 122609976631495) (lf 122609976631495)) (node (lf 1693419988264583256) (lf 6124994647185017716744) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85837127663780156267462668) (lf 1026940571136852058) (lf 7453340377673756033056) (lf 85837127663780156267462668)) (node (lf 15235342531) (lf 14630469686) (lf 15235342531) (lf 15235342531)) (node (lf 6241869853) (lf 1130500272620437512) (lf 6241869853) (lf 6241869853)) (node (lf 3375385) (lf 792708308187611144) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597603) (lf 3277151) (lf 7305658327697637818380) (lf 1597603)) (node (lf 126455045701766) (lf 1080949679992553500) (lf 7969903260431649685546) (lf 126455045701766)) (node (lf 14564270217) (lf 116561118134336) (lf 14564270217) (lf 14564270217)) (node (lf 7047274597) (lf 1130511269347491872) (lf 7047274597) (lf 7047274597))) (node (node (lf 112711552966797) (lf 85771235885084) (lf 909820588183601172) (lf 112711552966797)) (node (lf 7449600047) (lf 1026915279751790636) (lf 7449600047) (lf 7449600047)) (node (lf 131955221397648) (lf 1117004865827766348) (lf 131955221397648) (lf 131955221397648)) (node (lf 1657386792662171752) (lf 1130525565012131902) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 84023517546408279781031942) (lf 1026926277485690944) (lf 1071939182069088278) (lf 84023517546408279781031942)) (node (lf 4362575901) (lf 1035922479409578028) (lf 4362575901) (lf 4362575901)) (node (lf 53332287348809) (lf 131956025983066) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007709) (lf 7010456377123196321800) (lf 1007709) (lf 1007709))) (node (node (lf 4228112411) (lf 1035953267681312868) (lf 7969741127546529169444) (lf 4228112411)) (node (lf 97926681115941660810297348) (lf 1117024657037197366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690034767) (lf 765688910721662988) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457321) (lf 7453367386077380771848) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221798021) (lf 3359079) (lf 7969903243938975268876) (lf 13221798021)) (node (lf 1400875) (lf 7896107269240841109532) (lf 972881985465417790) (lf 1400875)) (node (lf 981896882577490058) (lf 918844281589432392) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8121032777) (lf 1130525563267301412) (lf 8121032777) (lf 8121032777))) (node (node (lf 1302673) (lf 981879286095626284) (lf 111057654333460) (lf 1302673)) (node (lf 62126769446957) (lf 7822284272944942678060) (lf 62126769446957) (lf 62126769446957)) (node (lf 51132995625029) (lf 8412679184486756958292) (lf 51132995625029) (lf 51132995625029)) (node (lf 811091) (lf 138003608305758) (lf 811091) (lf 811091))) (node (node (lf 1261056275651919880) (lf 981896878281670732) (lf 8191102050933888303130) (lf 1261056275651919880)) (node (lf 1581121) (lf 131948912001078) (lf 1581121) (lf 1581121)) (node (lf 119311441764553) (lf 1035953265735155812) (lf 119311441764553) (lf 119311441764553)) (node (lf 141303889133760) (lf 8191075019440519381000) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 6509830175) (lf 131950724382826) (lf 8781505953182282924068) (lf 6509830175)) (node (lf 125908377182341) (lf 13422362682) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738600517664) (lf 137999715434516) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359035) (lf 1071931485487693832) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598025) (lf 3359091) (lf 82470351585300) (lf 598025)) (node (lf 33538124898317) (lf 9150539909450900865052) (lf 8781623061066245931070) (lf 33538124898317)) (node (lf 14832738445) (lf 8486529204579442917448) (lf 14832738445) (lf 14832738445)) (node (lf 7584194637) (lf 1130507971483648042) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473613) (lf 116557561364534) (lf 7305631311597431685142) (lf 3288473613)) (node (lf 1466419) (lf 8412634126500250615852) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 125358553464916) (lf 52232775720983) (lf 52232775720983)) (node (lf 958565) (lf 693629111150739464) (lf 958565) (lf 958565))) (node (node (lf 120407194820755) (lf 14228185172) (lf 8191102054232423186464) (lf 120407194820755)) (node (lf 869299194036617376) (lf 1035940071326974006) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 104576584825608357357961290) (lf 16107044970) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 7969741112153366380552) (lf 3383707) (lf 3383707))) (node (node (lf 105563922071696) (lf 7379472334386467536924) (lf 792724800862027814) (lf 105563922071696)) (node (lf 127007486189767) (lf 981902372551442490) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304280612) (lf 1130500273559961622) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162439) (lf 1071933684510261260) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 7010483400919983849484) (lf 1204357)) (node (lf 15369281699) (lf 1080949679992520732) (lf 972868785957175334) (lf 15369281699)) (node (lf 57730333745161) (lf 7896107289032050409536) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805726941351) (lf 1130525562596212762) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 42333143932933) (lf 3539325) (lf 87967909806100) (lf 42333143932933)) (node (lf 1062944631225090188) (lf 1080949679992946716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 116561923440716) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058063) (lf 138000521297968) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161207443) (lf 9328918586) (lf 999900282413105174) (lf 14161207443)) (node (lf 34638710399003) (lf 981879283881033772) (lf 34638710399003) (lf 34638710399003)) (node (lf 122609976533143) (lf 126458199326806) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956054201) (lf 7010438362724686807048) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 121506840682637) (lf 1117012563415990362) (lf 8781505950983259668512) (lf 121506840682637)) (node (lf 1613893) (lf 131948912312374) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 1130512367248523272) (lf 6241820749) (lf 6241820749)) (node (lf 3244315) (lf 891813890416492552) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 828755799320117260) (lf 1409359877)) (node (lf 7046750245) (lf 7527136358968959959068) (lf 7969849220534656024624) (lf 7046750245)) (node (lf 50032947060803) (lf 1026926274868412480) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500755017) (lf 972865488697360416) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7527046286980976582794) (lf 85771235967004) (lf 96764002959380) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 11543167020) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 8855464088253328293964) (lf 6107603027) (lf 6107603027)) (node (lf 16175194349) (lf 1130514570298343492) (lf 16175194349) (lf 16175194349))) (node (node (lf 117658348609670) (lf 1116998270033264704) (lf 7010483408616565243930) (lf 117658348609670)) (node (lf 35738356244527) (lf 1116987273641803820) (lf 35738356244527) (lf 35738356244527)) (node (lf 5973401673) (lf 1080989262411497568) (lf 5973401673) (lf 5973401673)) (node (lf 761917) (lf 8191047997842755108872) (lf 761917) (lf 761917))) (node (node (lf 6375858207) (lf 1117018061242564708) (lf 6494019616045590200356) (lf 6375858207)) (node (lf 117111747289283) (lf 918839882200645690) (lf 117111747289283) (lf 117111747289283)) (node (lf 12913148743045081579550) (lf 1130511268005314572) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260715) (lf 7453376393276635529224) (lf 3260715) (lf 3260715)))) (node (node (node (lf 188423) (lf 3391851) (lf 972854492306014220) (lf 188423)) (node (lf 90067113590792198824411146) (lf 7822338307344378200092) (lf 111063023288394) (lf 90067113590792198824411146)) (node (lf 12249124504285601153092) (lf 7896161336625625464904) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 61030076801067) (lf 1130500274633703462) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433739) (lf 1080958477897957420) (lf 130849266532372) (lf 1433739)) (node (lf 106114751783085) (lf 8486367059599694495788) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400632900) (lf 9150566961834990714964) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056439) (lf 5534653800828964536328) (lf 2056439) (lf 2056439))) (node (node (lf 32437673631771) (lf 1117004867103031372) (lf 999900282681540634) (lf 32437673631771)) (node (lf 1441187619047702560) (lf 1026926274868150326) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1117012018962530504) (lf 1080989262411546724) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3219847) (lf 6493992579054663139336) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293661) (lf 1138794) (lf 1071946878650482724) (lf 53330676293661)) (node (lf 8412670170696942895236) (lf 1026932871938015290) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6913040483) (lf 138000520839188) (lf 6913040483) (lf 6913040483)) (node (lf 3211583) (lf 738667307118788620) (lf 3211583) (lf 3211583)))) (node (node (node (lf 109960357789828) (lf 3252619) (lf 855768595756695572) (lf 109960357789828)) (node (lf 90673421238059478307651620) (lf 117658213859356) (lf 891820485338775620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 125357748158536) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 1130522265135022122) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731940489) (lf 9060483126) (lf 6494001593950499291158) (lf 9731940489)) (node (lf 12416606373) (lf 9150503889449974857772) (lf 12416606373) (lf 12416606373)) (node (lf 65427317907527) (lf 1080980466318524500) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147479) (lf 792708304429285384) (lf 8121147479) (lf 8121147479))) (node (node (lf 981870491076804746) (lf 981902375839809622) (lf 7010555469509138186272) (lf 981870491076804746)) (node (lf 1153027619828400288) (lf 1026937269984591926) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 122610245066907) (lf 137999850315814) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 6494019600652427411464) (lf 3260685) (lf 3260685))) (node (node (lf 2886000675) (lf 8043555121041219354652) (lf 891813892429758502) (lf 2886000675)) (node (lf 127008023109831) (lf 14630469690) (lf 127008023109831) (lf 127008023109831)) (node (lf 125909316706469) (lf 1130514567211335702) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342663) (lf 6272568601973985820684) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 7969714092754625363980) (lf 1204359)) (node (lf 15369281669) (lf 900805692213379100) (lf 7010555475006696325162) (lf 15369281669)) (node (lf 119310502125765) (lf 8412634137495366893632) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108016365720846502) (lf 1130494776672829472) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017446539126980612) (lf 85771235541020) (lf 792724797103849492) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 94561892745260) (lf 3288719399) (lf 3288719399)) (node (lf 16174915785) (lf 981896875395989580) (lf 16174915785) (lf 16174915785)) (node (lf 1080995317645164718) (lf 138001998348358) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5704425491) (lf 131948912001035) (lf 8191210135125922136086) (lf 5704425491)) (node (lf 32439015923739) (lf 94565114314796) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076770979996205891734) (lf 1026940568519573594) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905708208312) (lf 7969669054559328321544) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 120956816408716) (lf 14630469643) (lf 891800694129475616) (lf 120956816408716)) (node (lf 46734412161093) (lf 125351439925302) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853197) (lf 137997836943368) (lf 14832853197) (lf 14832853197)) (node (lf 3440925) (lf 7231979435594699227144) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 7010555458514021908492) (lf 2483134469)) (node (lf 3288637449) (lf 8412580074508629049372) (lf 882802290967740464) (lf 3288637449)) (node (lf 99739700883462732043010058) (lf 12885688384) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454227529) (lf 1130494776941264932) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 385041) (lf 10469212167) (lf 12348882964) (lf 385041)) (node (lf 12819226791) (lf 981879282807029804) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 8855473095452583051340) (lf 14295916739) (lf 14295916739)) (node (lf 17248952497) (lf 1130525565549002822) (lf 17248952497) (lf 17248952497))) (node (node (lf 2214780937) (lf 12886040640) (lf 7969714100451206758426) (lf 2214780937)) (node (lf 11732417495893935505438) (lf 136350985551916) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510288981) (lf 1080990361923141728) (lf 6510288981) (lf 6510288981)) (node (lf 2056413) (lf 6272613635771236352008) (lf 2056413) (lf 2056413))) (node (node (lf 14966595743) (lf 15301959780) (lf 7969786163542802956324) (lf 14966595743)) (node (lf 125907840344261) (lf 105560230330426) (lf 125907840344261) (lf 125907840344261)) (node (lf 1004422578034032798) (lf 1130514566540247052) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3457325) (lf 8781541966586139164680) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1237127) (lf 3309935) (lf 747680004065902612) (lf 1237127)) (node (lf 783720904639398026) (lf 918820093004709916) (lf 7969876249829001691198) (lf 783720904639398026)) (node (lf 14832738507) (lf 116561655005256) (lf 14832738507) (lf 14832738507)) (node (lf 109412288176133265261412394) (lf 1130512369261789222) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1695879) (lf 11543863340) (lf 6272586621870053474326) (lf 1695879)) (node (lf 132504104607917) (lf 7822320301741961707564) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510599237829) (lf 116555346870356) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056419) (lf 6272523563778688778248) (lf 2056419) (lf 2056419))) (node (node (lf 50031738740763) (lf 963886877818667092) (lf 6125057710773940551712) (lf 50031738740763)) (node (lf 106115691389089) (lf 109957605818422) (lf 106115691389089) (lf 106115691389089)) (node (lf 136354006221000) (lf 131956697071716) (lf 136354006221000) (lf 136354006221000)) (node (lf 3285391) (lf 8191093033839028895752) (lf 3285391) (lf 3285391))) (node (node (lf 87046201075363972919820304) (lf 16107266160) (lf 7453250308979743342630) (lf 87046201075363972919820304)) (node (lf 56630687899719) (lf 981901273039798330) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789635) (lf 138002265882644) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 101164465160204) (lf 3408193) (lf 3408193)))) (node (node (node (lf 221195) (lf 3449251) (lf 84669374873620) (lf 221195)) (node (lf 90673421238059478307602444) (lf 981870487788011548) (lf 999907975907491910) (lf 90673421238059478307602444)) (node (lf 6375989319) (lf 13422641224) (lf 6375989319) (lf 6375989319)) (node (lf 15906676941) (lf 101166881873968) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715081) (lf 9329000502) (lf 8191102048734865047574) (lf 10805715081)) (node (lf 1507492) (lf 954857685445673004) (lf 1507492) (lf 1507492)) (node (lf 103367511432038939215151126) (lf 136353669906516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 891787497707831304) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236557) (lf 1035945571368353878) (lf 792721502327144480) (lf 18143888236557)) (node (lf 5033746499) (lf 1117009263874179126) (lf 5033746499) (lf 5033746499)) (node (lf 9224371956933029675162) (lf 1130480481410842632) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244303) (lf 7969759126551875895304) (lf 3244303) (lf 3244303))) (node (node (lf 12013838499) (lf 774704904928591900) (lf 101166210678822) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 131948912312378) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1062975421309026468) (lf 1130491477735243802) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195211) (lf 6051225687487578062860) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p37522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bea9cbc02b04c94e569be8e26a7271cac23e848127233a2c97f8e88a697021c9a54ea5a5fe3afa3abcb0d1d4a1d5c9c742d585aa03229c7c6e305f54e1e045937b890a039a3abd37726a20afc030873f0e564d8c99f834d0456035407181a30396070c00c802f03e207ec0ce845126f61d5c7138e091b66390c7358e931d1605fc2b5826d13ed1d5e02b938f270e1d5c134826b1b554e1e02b93871c994e3e39f819d0e5636c47208e071c4239d473c827302fe15ac4fb537b838e03549a8937b1bd93a9615f806110d23a929c6c37706894e2e03080708f8b1e2443b877e8ec71b7c36b84870c390b563c182d50ec61f129c1c6591bed4e0603f80811c0d3a96752936b857e4d76030822a9d4b1cf415f808527020a4c586872b003200ac0179349270a033c07181a3039606f405a80b108a2114c0bd8ea5038e4d72752c02b269207c400c873d057e4e04149806101020aa49c180571d4a4e1c7048e931d160444241856b0cb2110c9b58162a71321743cc5387847e09a43ab80711b311d5e15480810e5611f432c8b1704b21ecc3ab877d019203d46ff856b1c713a967218e011c3a393c726811101ea3a929c2c2bf06994e0e39e82bf27020a4c1a6937b80564d24017872b01c6072c0e384511bde37a46f28df71bf209a432c856b162d4d769ae8deca6eb39246c484091c954d767108e6b1c0e39e473a80f5054601fc0888ea5890615ac0024b0d8e7a2c349ae808526f64dd415f8ea505264e0610182649d4b3a949bfc35d06894dd69bd8e5326ba4dd473482351b42011496b537ba6ba2c341448e9900964dd499d8e6904724dea9bec19126d14dee96b8da0a6bb2c349bb936d1c7a4d740e38dfd0272378a9aecb0d26ee0ad49ae8348a6f322243ca53778e7a0a5414c808905764dc29bacb0d0e7a032c06780d106920b7407e829526e70a649b8c1fd04c91fbe44387eea6df1e543afc8890ef900160b187950f321d5c3af877d10020324002843ea6db06f415a836386c60d22586cb0d1d494dae3cc885d10014da63959367810e05d29b2c0cf05c94d8e0de835f06914d6e11c8e68a693070c99a47ab8f1621743d54b0d961a4d4473e8345267e4d041af835d1c7a3a64134826b1ca637140258de300e205146d04b0d961a4d041a680d126912c369ad8b0ca6930afc15a8e691d3208e41198da11ca6011c0384b0d8e561b8436b81cb038e070c0de8ed11bfa4d2476592ff16194d8609b8073084a1462586cec30a4613e4586535f913221ba9adc72b0dc21b5c0e581c703863b446fe8e1b0ad63b2c97f935b1d854d761ae8ea4a6b7148c27c8b12a6a302249a8535988c61132977c08b25dd4d5e3b187aca6ab01140384857911e215a9a9c7ad01921d8c3c1534b8e564d2a9a8c2bb04c14d3e1af8344885b10b403b534d810e4d2e0898178a693386c71e93470e7e1cac2b5819b13ed4d1e0be8de2a68b1cac23f847b26873b0c97f8ecaa683036c06e834ca67f033c99ec0d106994cee03082bf10d307ec115407780ba01da3b4c76910d14ce6024842aa66f03fc03853358e560d1e0438178868b0d1c0708344a6670ef43e6c5a309c11db63b687cca663081410386eaa65f155438c470f89b22064387876b8ed6220a996c59503a6173a0c5c15d03154c5698a87ce8df71bec1ef84fca6571d2438c47dd83fe00c23b7c76f0fb94ca61688b28a64f12ec2a884e2a64b12ec991c5a509c54c863ee931f91321f1a98ec6ed0e1d4c6e2cf8746a63304b4186487390e61b523cfc79f102b21fc40a531782321baa412c89910494c5644c8878a627204440ec89910394c3e98786eaa6230b8c16d80e6a61f00ac01685e6a61b1bfc299812d09fd4c2e38593098b9a12c643e887f1071129e25380d309614c1e2fc874509c14c1600b802d07a54c0e28b850f02394c0602e810100e14b3e1c592cea5ff022c246838b08a14bf606780d30b854bee28b85bea5f3034c07181e6a5ef1fd442e878aa5eb036406f8030a5e71ce4423887f112107fe0ff82010dd5146e382851b00c612341fd52f180c612341fc52ef891e1142976c7030b794bae03187190e021c0c20052e980ba041c973c42f00e54b9624b80e6a5c71b64372851ca5c306fc2df52df8e961c8296ec0ff25b706ec0f352d981fe4b5e02e807083df03fc02e842d00e507a60f780cf03d14b563418746a5a701740808074a5a30adc35152cf8116123422445218a421b6c28d52cd9b3215ac6ce52cb837e079a961c08b070a4b0a2e0c48700c610741c183fa8b7b170407185bca59306fc963c4890b854b1602e8487084a0fea215c05d020610ac03952c388ba121422452c1898a131c37492bd05f14afe39c8355111a223c3ef52bd843e085c01852bb8df2152c38752b98dc24ade2d38746a56b163439384390cd215bc39c882525672264445465f8e4e19a421c865ea5631bb438685ef255f21ec422c88f10894ab613b87bf8e721efc4358892a5571c9c2c684390ae94aa637482faa54f16242b852a58236066a951c6ed0dee14e438752a1823605ca94fc6e50db6188c30e929d858208aa94dc6ed0c9e151c38852998dda1be43875297865e0cc456c5295948a0cb45005293897e130401852918ce20b3c35a528f8e520bc419a832706414a362c487270b5a12e42b7528b844e091a385c6ed0e15) (ReplayFast.packedGroup 6 0x5082a18c0cf2696371c043801702d2373454c81871b4a0a240584175a69635d46e380870e76506ca0e8333039a0dd44e9873f0e5605d499a81a1002e03eca10c07128614f6e159822a9c171c346ecc73910f6223c4464d75860a4f6c39d941b283a0ccc0e6837513a61b8c6ba47af90d61eba3e3c75313a6506ca0e83330dc61cec5d687c706ea37fc9a58de7060a387c6bad40b05f91f1e3a989d32836507439e87c71b924d2c0dc933526fa371c0158da3060a37646e8836704560ae46eb8d751ba51f1e3a989d713a6506ca0e872b0f8e4d2c0dc933526fa05d4015801703c601c470583671b2204eca104e0b9c16360c6f782451bf5382e39e813b060a35fc6c78d8b04560ae46c68d75852a09ac59c47c78e7e1b843e38cf909c650ec68c9439025a06ec6f247c78ea6303ca0d941d1c160d9c7048d7505e2274c39f86e302422a6417e8311033e35c40258d470df24aec9ee88791b0a226411c813b0f8e0c3aa1dc73f0dc61b84273854f18fe0bf4037804f25b23612a1cc9d3026e34640968de4a86f01c402382fca86b005c0229433834205daa15c85d0f01509e35d86a0a8470fc4291470f8dda12dc2a2858b0e1d1dae3b58818a8170acc43447538ea6303a6e6c6e305f91d4e3a98bac9a17172c27785ab0a3a342a413c28903411f3e44788268ea71f3c62489d313ae1b8c9c782fd28161d4ca138ddb285604ec0238d928ea74d2c39f872b06be0d740e19349267e05d41a6801703420b0c038808d284604ac6e687531b1d508e6f39423286305146c1540b9c1a37241af8dff028a3614023940aa85b0b441aa47cf8e460c9c5d682f106461f3c44c8835069e0d1474e9427024e383439586d70dc20c4ca1685ab025a34b468c851d0aa2149467c8d470b1650be0ee85d2a85b021c3958eaf038a05e400b8ddb285704e409d8e2d25b2364a43ec87f10f950a63c180c8a84f38349a58df2a84b4db49bb54239b8e4d2c6e454219be24d2c7054813911e204aa0fc2651cdd506e1a7941b181d50765df941b975a0cd4624476f86aa1dbc3e754199d5611f47595417810e098c130802b01c24cd2a0ac62b25614d2e0e0934a9b9b04fc09d8dcd26fa368aa09c22105f94e3670386591c25373e163938d0eae373c72c8233047239146c89411808e4fb2966d2cd1b094e36161938d0699503e39592c8a71b373c16381bd2719503624580e6a80f0a7414f8e54a7ff125c2e14dcf858e373c9ef93ff280d4f5e23f847b27ad501e161940726c61cfc0cd940d00c24cfc1a6822b01aa006405893d1140950366f593db1c3d501e0e3834ca7ff0b1c9ef82c303860d329f4c23f1c7d4f469e893e91b4605f46d353e9830e05fc6e453d19b9a37fc0c18da8a69f03d46d44dcfa7a24d3c161936327da005c02393e927de08cc6e781391bd14fb602e93eaa7a34f449f693ef80be071c09853eda69e0b0c9b1823927cb361c6c181391b014f4637186e127a2071c9f1c1c302394f469a793c585860d329a7ce4903464d3c02e93c5266a005c99b8e49269e4f140d19335002e021c395817500ba1cfc9ee81a0a78b01740d1940b002e4e9c9e8813127894f461af80ff03c94d3e59c8e4903462c349a8934f27da4f8c9e2808727a203941a653c5a78a37940d28de6a7c739249a781a326964f940d293e2a7db068c71081a5034e381c9a58deca7a3196411c81a30e56360c6cc81ad08a2361401693349c930b1c3a9cb0d27be016415193ed01ea4ffca0393d1010603243bd87530ee250340198045008e01249bb9351278208cc6d58e4908aa027a9e0d3ef278236c2a06d3ff2817017499f8070a7a34ffca0193df0eae1b5c36f862700ba2c34395810300e2005400d8045008e4ddc9e98b3327a250262428450a80f1cac23b84830902500c75f94058396170aa01c05d020650062128078a7ff4f7c11c823b1b3d4ff63958e7525fe39ca9f6d3df27da4d3c9f153fb8e5611349e58453006a02729fcc1f70c1608a29fbc8770f514fd66f68dd3027636329f9c0f301de35fa9e8d3d11c994fc611982391b114fbe139826b1c814fb602e93ed037a0d7c07f81e500e24e9c00b9334a7db01749f493eb820601c29f4c04727cf08cc70e53e5847236129f1c2391b0d4f863958d9925fe365a9efcb0d0eae4f7c02f81c7269e0d3406b80e505763954098934b1c06387c39f872b005a11446e8819b1cc205f432c8a7f0ad6170c73153df8eae37ac9ed934f1c3d4f7607b8070a7b704e46e853d98e5611f424093d79cc24bfc72f47c580ae03243e2812ea7ab22643e753d38c0e182c76053d184ce09a49a88e74a79f041c0f653cd81c60d329e5c72b01164bfc22684631b714f263028d62a78f03d40798d86a78b069c0d68dfea78713bc68153c184d236aa9dfc1bd06994ef6730860b1d794eee4448772a7734d646d653b78e56380c709860b25fe3842959c6d50e724acc437535f8daa4d7c42153b5809602c29d9c8890f654ec62128072a5f7124c97d53af834a05fc064809d275b1dec4438770a757021402280b0a753017c03993a78e7e01140cf5359890a4d629d2c47d09023af23b3c7f701921d9c3c2475b8eb64e8e3bf80c8a74303241f1877f273f21dc3f9539d80b2016c72f539b9d12182c1bf83e6a6b302143959358a71b1cec9c6539986fe13e41f352fb8e56)) (q (ReplayFast.packedGroup 6 0x120ca5281a300aa01fc064877f10ee1fcc03483070f022174417877b110e1dc471d81bb10d2038406a85c9295236ac2b58e7504c2516c13394911b7d36ae71d81bb0346038c06d86df0dae16dc2da84eb0b9636ac7398e77084652ae30f83fe9b5721a4070873f0e56516ca29819d150605fc11a8daaa9531cfc3958e611caa15aca2d819d1b5a05fc54145c9890652940d1805500fe03243bf88770fe601a4183878110ba20bc3be88890ffe38ec0e3872b0dbe1b5c39183dd0c4e52a46bb8e5b1cc215ac1bf844517ee16dc2da8d2b0bb6194418d831709ee13cc2e492b2a953120c0d1805500fe03243bd88870ee2038406a860b27f60984a2d945304ce08d4a488daaa7f71cac73a856b1a550c1e07180e101aa0154395843308a200bc1bc838504ca39c472a94a127f901a624194a50346015403f80c90f0221743ec877f10ee1fcc3bd88870ee238ec0dd81c701c60354395830725fe1134228845306f20e149ac94a91b6e01a46dc817f27f536de03f8e5d1b5a00ec0bf809c80d301fc02a860b07c601a420493af1b6d52a602a8e1f1c6238bca50c60b28f50c1e0d1872b1c8a0c1ca508eaa860f1cac391831d067e2fdc1a08c0f06a215ac2b485650cae194c7308d7d06030c1c18092b29c8b1cac7228e2ca94f19645fa54a59c7606ec0e393bf10d2038439580f101e603ac6ff8e2d1c7238f47138da928b64d647108e459c6a0c7432c856b17e938ee71d8e44a94703cc35d8deea94315ac9ebc6591a594efe71d81c91c8b37ac11e8dfa9c7704fc9eb93bf1c8a38eaa38c72b08fa1204a384e4590d208f470c823504720c147228e2728de0c745a94e45846a08e418280e116a60c74a338e4506ce2d62722ce6d28a63912a4fc6591cdd50c60df81cb1c594efea188e3ba7ae04fc070823d1d624efc71d4871911e21c436a5431a7ae04fca18949f047a3b3aa4fc1bf047a38eaa39ce17037e37faa18d41b060a51cc155834f293e50c42d68b9aa863242c2d5812710d2068c02a873f0e561b5c39e86e11716147429192ff1c2611ec21c8b73294203243e2877f001621dc3d482292862180c2e08474a9431cac97f886901c6033c07080f301d638246d3945b08464e3425786bb1c35527e09385ab28e6068c36b86e100fe04445cd85ad0b5e2e2c3e2851d0a4601b42118b62a7af04fc093886901c6038406a872b0dae1b847018e1f277e06fc72d8e6327ae52742b58e6125fe114472f8523005e13e41328e55063a2fcaa4ec72b28e60cd45fb549b8e5630d29ebc13f1c3e06fc73180e1024e4efc72d86d710d2380c39586e127ae395418e8b5317ee15ac730812d25fe148c5f953d7827e387c0df8e6301c221a470180e301aa1cac132802f03fa114471f8e610ad630d472c836727ad526672b82451ccd525e11c9495847a3a5a19ec31d0679507e07080d503e207dca0f549382fa376aa48c03502fe026aa47ce7d28a6394aa18c86901c208e411a94311c115236040807d010636c4a45d3591ce95226a138e6aa9070a9c14e8e84a8ff04fc71c547581c6038423c847d1d7e3b44a1cc6190d4921a643481c528ea398ca408e4f04863b3a434d43928ea06e4434813f1c3d4f5e11f8e56a6eb00dc6e84e1d8e564f5a434d4390372038c0708869090611fc9a286a50c3204fc71848698386387443482431d6121a670e945510d2520a720c2af1cf921a670e88690fe621dc3bf815502ea06e40d180e301c201540328081054e032407893c71c4e522432c94271c79387643487f310ee1dfc0dc81c303460154a408e411c8e387404082a701e20322434d43901c2036ca3f948b10d2038c06a805500ca1cac72692ff08a2392c1bc838509f24dd41f04e41a8aa5204720548ba8fe522607180e101b60354395822b005e11441218ec8a90f13e45f9547fa8aa05540ba947f0cb25204a42ce412907090c73d548181c2036c434547fa872038406d8055045608c40fd8603273251f472982431da551f630c8e4b04863b02728c23f048a3942a3dc40907c551e6301822ca8eb51d4a1c547789064d12a3ac23d037204fc71d54738e562e3aa38ce3525fe38c2a37ce2128a63872a1cd34b037250e2a36ce85060a37baa35d41b177d1d7e00880c90ebe1d52a34c78304ae1ee641887b8a8cf390c735937181124dc2a2fd45f1c35514e0fe9452a8cb0394257546380be07242858132a8c306ec0f6545f863a39f2a2ec2b11ca91fde3ed87f6a8b702141418260a75b4eb406454598efa03229b7c31d01924dbc0b054579cd60c74742545581121d4aa29c0890502098aa28c31d02c1513e07880eb1c4e38749da8da8a89b0c7412b544b8b1212e42d68570a89316b469d540b80c2502aa23c2b5069151160408256a887091c3d788808ec71a5c3b15441865a0b2c1ad543f8e7a0a6414b943d856209923e8c88f0fa150ee42e87b6a873371c0a28de69a171b5c3708d0a8ef31ee44188778a8633804a10c0fb05120b929dac08501f60a249da4dc990fa1f826bac10503d91f1e10682fc8ea7080c15c826482eb1cfc371873b0ea60ccca0d941d13a61f1c0e6837502ea37240cd8a9927a203ec0a294371b0905d63a987c702ea2eb23b0c7b9002220c43b04175a69635d40ba80cf1b8e021c39d941b283a0ccc0e683750e7e1caca188177034237349a5804b13a6) (q (ReplayFast.packedGroup 6 0x4d1ea3f94189c6338c4a7493a49bbb05eca3e934501c2038c03494d71be2072c6dc81c9045621a4a2a93810346015439580c90efa22243ca87b30ffe4d1c6ee92ff297a04440b3831d027e38b2a5ecdf31bee524ea5e94cc9be301a4a2a8df1268a038407194d71b722c341548e5126fe39b26f8d34500d23944a6b9475045621a4a2a938103460154064949326fe071c714813f1be1524e3c0885d105e1df444487ff0f2a4e040d180e3019e1caca49816502c60034a64831d1d523acc97f94cd1d5553263c0885d105e1df444487ff1ce64ff47108e79087e114c2da85cb1cee108c254549383461e14a4994858e5651fe18e8bf6a68f4d1c71e47859c4239e40e985b484b71e14064422ba9ae3944434806928aa4e040d180e301c2036c06a80550e56096c0dd81bd037e539c6dc94e528ea0c74064877d0f02222442e87950fb24d1411592ff268650c4a3f811102c151fe18e87230b1e51c47638d7d0ad2303c19f83410ca6195c1978302a8e30c74a6054319bf215ac6fb53439da215ac9a1422b8e563afc2b5822b1d79096ea6b806901c60384395947f039607246dc825b27064bfca1c9471027e50c2a38cdfd08fa37da9c1c1c929d536e66dc82a705523aa4a1c8eb29b7351547378e732872390212dc25b28fe07240e594d710d201a4a2a93810346038c07080550e5603243be88890f2a1ecc6dc92ff28725144a3881610016044412e93831bf951c6a3f9451039616ac18e94dd1c5951460349455299238826dccdf51ce63aa4088945084b7096c9a28db9286351c471e4db9a9ae038c0be817f268e11f49e58dde8eb321dc3ac425ba8fe072c03494551b72096c6e3ce4129bd096ea3f8db902ba05eca6b886900d251549c081a3019e035402a872b01921df444487950f661ffca3e8ddd25fe371c71e94311c6a52f432c844104b6114c04c8267016e36a26e3c1c902fa04fc6e34ddd9c6205f46ee547d80d25154a6b8e5127fa532c9da94849b7305eca6b8e5100d2038c07086a5287238c40bf8db9276a51f2a3fd4d529da51fc6fc54eda9aa1cac2b594eb25fe38d409f8df6a9d7535c718813f1be953a60bf93caa9ab01a472894d728ea5154a7288692702068c02a81c729ce0c7415380c929d21df444487950f660584005825704ce21a403494552702068c02a80c90f0221743ec8e51019e0384a6a833ea8eb038c070872b284e51dc75f9475296d53a6034945529ae53940e394e7054e21a49c081a300aa03243c0885d0fb24d14a748e3902fa3782a74d4e7054e0c74395856b26860cfc0e88e3125fe39129a1c72b2685539e3958ea91d5e4bfc2b58eaaa9cb4ff42b58e78a9c7196475554e1822237b2a6fce6f05523acaa6ec13f2965536e6f68e7909f2341aa49d4931c595366229844ca9af4d1403483dd01c2036c36f86d70c3a08c2a6ac34f05c9534e37085ab0dae0f74291872b17ee2fcc2b584f91bed5346034945510d2533e0ba938d1c35533632c8444a99301a4a2a94c8a99701a4a2a8e2110d2381c39f8db1033a05fca638e792993072409f8deca98f1cac2b58a82a98b15ac2db4e41854e3902a3cc77f10ee1fcc1bc802f00aa1024a3c83e2a68b4d1472854c388a239d2a5fd4311d5e06f471c54bba6fe3a8a728ce5129763a140de81c7297e389aa5dc06928aa394473588691c120c7407180e10e5652ec74492ff1d1650e474c94c18cb2303aa5ec2a7063a00340078167087a0972a5dc8691ca2382403494551cd60c7407180e101b60354a5d8e27297a3a4c0e494bf827e37baa5ed4551cd60c743958bf70ad63a2c115c451005e08aaa5dc3dd0dae1b840dd81bf1bde148ca438e92a9730c745e2547188fa1caca38848329710c261348aca86070c2418192b289f70ee42ff44f5822215ac32a865102ce058c2da85b70636165427d84f5256552e624081bf1d4952de97f8ec6a96b0b2c62553a5a74a3b0c23c8ecaa9673abc0e48df2a95f4d6475554a5a8aa091473d5491848a3b22a3dc2451d61519e1a9831d15713a5ea4182a11cdd394603494811ca101a674b949901c60384a138068a77f03cc35d8e269d2f01a411c823d1d2e4d1607180e1284d38ee395847b08fe3aac97f8ea880d338ec0e380690b93172415682af1cb5172673482ab1d6501a6a528e3b0376071c9df80e101aa01a47348e3d1d663b442e48e7d04ca07f411a8e528b9321a470d807f034601549a280c90efa22243ca80e301aa1cac18e934702c20594000856b1d96113422993af060f4d646e24069a94a38ec0e393bf10d21cac0348e631d5e385c1838e79063a172423e84811d4b3a9476345c9860e39e40fb88691c2e01fc0d180e301aa015439580c90efa1dfc44488770f661fcc12e86591d8e4bfc2288ebf06f20e14305947b1d710c1e07080d504ca07f411a8e4e80d3529471d81bb038e068c02a872b0e76120c2e4837500d2524403f80c90efe21dc3f9830728ce387c72d8e61295e395aa58c3531869519e0708239046a519aa57c353295b15ac61a54a98ad63a2aa48c86928dd01a62e4886900d251be70182391c11172624194a510d2068c07180d500aa1cac2e481751c0651bc9c08e07271a032432c92ff08a21dfc9db8e1106f20e1443b8e0f0fe651eaa37c8691b57514c11a8e008b9338ec0dd80690b92387c11a946e8b93) (ReplayFast.packedGroup 6 0x3946718856b05623a2c06b87531c8938c62b580691ca23aec7678e75063a24a449280e7021238c275dc22b0ad63b2c7288e75055251dc0d8807f00aa034c75d80c901e203cc71a8e8b26da3aac18e938305d60d9c7505383890e3af43b18ec90c0a303275dc22b0ad6394473a80691d763b3e1a68eaa9d771e0c418885f0f0221743ec80d31d960aa4a3b81b1063a0cfc1a78ebb1d163b061a981ed1c693aee2438ebd01a63b2c17586a70d2618147644eb59d961b7c36b8eb49ca315ac7284eb58c4e4ef46064e5181121d4c1328e6103fa08d47264bcd81161244395845100462f34350422b8456394415b82c11d263a8e11c8e629ca3122c11586a10d763a4c1228ece9a070d74751422b9a060b0415b829b01ca035c2b581b1045601fc3958e5125fe11349ac845d08a20de49a29383093e2f3c75d8eb5082a3b0275dc40f08123aea9c1c69b0c061d6c9a3ce5f04723a223adc05508fe1d6c72e534581e603ac6d94e5d80aa1fcc1f184091cba08e47434ecd9cd63ab611c8e549ca30b0415b8e4f9d16391611c8e609c771cac045845100462f32633c48b0d421aec63347618112099401087609c633a2c73a83330e761cf408380fd1c6a0dd46df82951b7309aca334bcd8e56022c5e6844c8ec31cf4044826104ca039c0fe876090d30f842758132845708ac6dc80dd058621a47574db980d236e41a68eae9b730c744348e7900420074132422b82ba057c03f80550456340c14d82b705860af46f88e6f1c763a14075803504d64eb404d4d03891601a439586a11a06022c22684510946369601180e69a07122c35086bb0ad6319ea488e8a97df09a46e7422b8ad61cac18e822b0042007401180dd01be0994a61486980d21cf418e8e7901120af4130826503fa122c4344bcd8946039a115c56b00d21cf418e822b29ca022415e826104ca07f427a8ebd090e21a635080e70d761d8607e829889eb022415e8265005e1cac248845084570c742b5815d02be01fc03480550e560f7423f822b020e122c05f8e751bba022c22680eb006a039c229809d05364eb2115c47f07ba15ac03f80550e56122c05f8e751c423774045844d01e200d422993af05360a84a4440bf89161b7c36b80890ea60af4036c6230d4901a607080e310d208ac07980eb00d238246d39359284e5342034c22b01d603cc03480e301c21cac27a81bd037e02fc9e58761179a01b45f78eaf1d8e3b4418e94a697df1d843958bf700da03840718069045603cc05f8bcd0ec203ac9e584f5037e06f40dd872b0dae1b8418e8df31d663aac32c8bef0a3a4f0c7564bef89ea06f407080e300d208ac07980bf179a01b418e8eb301d64f2c75586591b6a3aa43b080cf0e56108c63384a908da3a9c20a8eb080db038c03480bf0ec213d40df81bb28aa036c3958e731bda39e40368d0709de39dc2118c6907f20e0c73884151cf501b6034822b017e515427a81bf037639cc3b0872b0dae1b8428e842300da31a25e6c6a128721aec7444761845603ac07180bf279613d40df81bd037601a4a2a86d70dc2539ca728da5063a1d847638bcd0a3a3b142778bf2979b02fc27a81bf01c601a411580eb037a539c9e587611b7e3af4a2a94e5063a033c2118bcf095211b475b84151d911d8605f84f5037e03840718069045603cc075876126865154a7281bd29ce0c740dd8da50ad6196475f8bcd02863b325e6c22b037e03ac6e080e3019e108c5e684a908da3ae420a8ece8ec336e435040bf89ea06fc0de81bb045603ac03494550e562fbc05f876128fe340a717ced109f237f2681c6e10dae0f74291872b1d5e37cc7598db509f24d64a718d028ec31b8436b83dd0a461caca6d40bf8dc213d40df86d703760f7429181bd045603ac079806928aa37746d28df1063a38bc3b0856b017e3a4a717d4871c534d646e04761a9a63b1a05fc06928aa08ac07584f5037e37740de8df1063a06ec6d2811117de02fc434938101c20dfc2b58ed11b8219643b08e4f276a0784a104df19d5e36d42b594ae9b4b50c49ac8da49bbb39e46d8856b29152fbe37084f5037e1b5c0dd83dd0a4606f411580f300d2515407180e10e561a84a518ddd0d76515c74984f917dd377611580f301c6038435084f5037e03ac6dcc6bb1b663a4c9ac94a889eb08ac07980f11c4e13d49bf8e2889eb08ac07880eb1b524d6471a806928aa388427a8e3d0cb21cac7168db9063a0df45fa8e2f086e11b45ed4db9845603c40758da926b238d403494551c4213d471e865901e602fc43493810e7e38b4722831d1c7207246f381110ec2066ca27476180aa00e40fa876104b913d611580f101c603849df86a0845701a443480e301c21caca6b822b1c224bfca1c94d08457535c728886900d251549c081a301c6038402a822b1bba06ec0de81bf1b7251d4064877d0f02222442e87950f661ffc4179345287213d40b18e3129c113d6395934525fe13d46f894bd0222059c18e93d71d5537c66fe8df11d6513d639587231af239bc9fe8ded1cf239f408881671a5a0cac27a53459bea39cc7548df182220c740b34ddd8456535c434806928aa4e040d180e301c201543958df1039607246dc93451bba4e0c97f94511c621e54444877d268e0322718c16302ca044418e8df29bbb4d146f881cb0456535c071872b02f651f46ee8e3125fe)))) (q (q (ReplayFast.packedGroup 6 0x98417080e6a7af4f5c7374e4b80721cac72f8bf7063a39cca2982351c95514672a85651b59513e2b494398c4e50663058d2aa7ff36d42b28e6ea7bf1cac9ef406d87ba01b29efd2c91c5901b636f86d700d94f2e0d2834d1c594f0e39593bf811611429dcc305270719645a6537b80c20acc0734e898dbe1b5c744534785822f32767c48f0b853b0616094389d7f0c145a94ebb86a62efa0adc1af00fe056a75cc30511c53ace24984971d853a2615b806c9cbb1cac9634e4180d2170a681c48f1a0500e601c8e298912340e034872b0b85246e08480e68ec339f404487531cd208d4a4740bf87ba11e405f443785420aac72b4341857a1d82183c72b00d24ffa05fc0bf1ce908ae15b942682b7044418287c4807308ac01c815b060e0cfc75784371a050cfe1a0807f035e0c7419f434181d638a219fced105521cac97f8ebf0902022c02a80c90ef6221c3b8833f1d264d64242875b1b810cfe39592ff1c823b4475f848105520154064877f10ee1fcc3d4833f1da20aa475f848100d2015436f86d71cc6189c0fb860b0452246c1f2830509d604dc6fc43078072056c73c808b0ea6398c1a083069c831cac97f8ebf08124b0c75c434180d20ac46d2415b845600e47688ec702b603c407980eb1c723a4c6e0936d1d5e15941a04e3b8c0a30226f8ce631da21b7c36b8ebf0c4e36de3058c088acb0ac4a2d415b845600e4763815b1d5e1594681ce6329761d5a2b2c039086f0c1c03482b51a060d220adc22b00723b440ad9455068351c473c415b845600e4768847d00fe06bc02a82af01921df444487b31cc6056c73c8659063a07dc12e415b8072398c1158ed108fa01fc0d78055055e03240ad830784723a4a0adc0890efa22243aa877b110e1dc401c807f00aa0ac4a2d826104ca370413381f1006a195c04d843702b6004201cc22b00d2159401c8341060e36dc0758df1057e36943ab4db7807208ac2b28341060e15a4154808b28ee06c403f80550e5603243bd88870ee238ec3ab8e851b6e37c23adc26b0eb538ee2b28341067f01a41598da4860f06c403f831d1c760acc720808b0e5638ec0728451070a0de401782b3054e093c97f947700aa1cf406483070efe1e043c1887710ba20c43f987d910be0cfc9ac829515963acc3498e5d059e3a22759c0610c0608ba72ec0550d260f8c16784091d0d38ee03582a700c2093c39592ff011651dc03480550e7a03243c0885d0fb238ec19f9359258612147188295089a039c6088acb09420b3c7438bcf08123a22183d477054e0154064877b110e1dc474c808b0e560c1c6dbc26b090a1d6ea6c8656875b034c1754341807215941158db706820eb40758df1056a39021d6c22b0aca00e46db83410ad2022c39580e508a20e141bc829b25fe51dc0d8807f00aa03243bf88770fe60eb415a93470eb6182c73843ad845615a402a94e71cb6528475343418e56039414d86d725fe1b7c3139477036201fc02a831d0682032407593cb060e303430593b886830a6c36b86df0c4e06c43c0885d0fb20eb41a08c0d044e394672f8ddd8c0a399a1d6c78110ba1f6436b86df0c4e0eb47344db78aca01a46db8da51c8136de01c822b1bba15a4154872b0aca4bfc0459477036201fc034805501921dec3bf888710ee1dc4728934726b24b0c242844d08a2114c011837901ce3974083860b1b6e387a738d3df1cb139462b28e3b80d23696045872b1b49377611586d70e56159497f86df0c4e00e40d8807f00d20c746ee8c0d181e1a1c6088e31890a38ea6eecddd01d60c1a6eece69054e1b5c39592ff0dbe189ca3b805501921e0442e87d90759369624281091afb369422843ad981a089c1a0403980d200e41d69455270a39ba1d6c039075a35f415d82b11cb608e47424d7d875a1594395808b1af915a65868eb2875b00e473783ad007239bc15a8ecc875b01a41a640398aca022c1159477036201fc02a872b0e7a00e4072829b089a1144229802f00360de41c2856928aa0acca728e711cd600ec20480f31bba0324046877b052a221c3b887eb013e0eb49e085e9044115a62b2808b0e5600e40728451005e0a6c06e85690562098c7188e41a6b24d12718c26704561b5c395856525fe022c228802d28ee06c403486e126b238c460185ad17e604c42914e3180fe0154064877b110e1dc4045872b089a114c0ae80a11b5a08e46d94569845639f42b480eb1bb900e62b2808b045651dc0d8807f00aa1cac718803900c25154a728e4101924b0c2428e7128f21142718c08b00d203a40758ddd04ca00849bd403984560ccc2e4872b0aca022ca3b81b100fe0154064877b110e1dc401c85691afb099401794088caf00d404f46538d0e2a522b4c22b28ee01fc0d883330b920154064877b110e1dc436b872b0aca4bfc36f86270116539472a860b181a05746ee8485006a536404e4039811601fc3958e7d04c20994133802f03fa113c729845308c600e404f8dc48acb15ac71885651d560afc15a8e4e8acb15ac7288e751c620a6c068822b28ee06c403f806900aa0c742b282b31d1603cc064878110ba1f6419f834f1d811596115856b1d96394473a8e31053651dc0d8807f00aa0c0403580c8860315ac73081f7063a303c32b86531afa15942b481b100fe1c8c3be8781111221743d987d904ae0d0419f832d0601) (q (ReplayFast.packedGroup 6 0x39a436c73f0e5621b26fcc039299d13ce01c817500d203946fc94551ce238a42794e7181ca037c11594551b4a1cac06c806902f200ac11686df0dae0f7430e4e4181021f126d2c03902ea01a470d8da5271938a619f86591b4a121c75e4df981ca01a46d28df89c3b13e468b4df98456039406c80690e5636ac9a581790056378e1328de298cf1b5c36f83dd0c4e34a46334dab807205d470d8e031b564e326f1c03902ea01946ee86591bbf37dc09d8dde9bbb37f409d8de280cb01949fa4dc38cb237b25e9cbd31bed35e671e937d1b8934a673e860b1ca9319e72a8ded17a70c145d44bcd85563952436c08726d205e400f80e701f604140d0422b891608aa3abc03900d21cac7068e6f0887021c9cb8178886b06cc0db8df92696385a18dce5b0ad21cac36f86d70c4e3aa43058d28817f21b43f487e706b500e6035831b088600e405f8b0d0eae0c1c11c93d8817f4acc01cc0390e5602fca3f84348ec30d4c5dc4435888610d4a3b8e411d5d10d605f844308ee01a43b080611d820b045e684351d5211e4755443588ee1a840348bcd00721cac18e8c6717ea245421a80e709462f4a3b0c7611d5a0c6c01c872b0e7635e49648375132135e66bc8ea30ec135e6221876104723872681c26b157d2646a4e949a817f110c18d80bf28ee0c1c1a0848108fa39043a9c72b1d490d0673e80890ea64d6a183d3931d3102fe221831b00d20d0405f93fd08f60c1c73c40bf88fe02fc6818e78868311dc1a04443863626442218d790eae39c26bcd2b308851d6e24586a08887264418d803900fe015439593411af2515474b80c90efa22243ca87b30ffe370c714875b290a15a475492ff1d56517432c94cd08860034007845302c609640bd826704d636d407e80b68eb738a46e1934100fe01544c8831b1af2515474b80c90efa22243ff877b110e1dc401c872b1bba15a47368eab01164d64242875b1b6937766ee8e299b86264418d8d7928aa00e4395873b0e7a39f43608e7b0d5634ba6e1d34100fe01544c8831b1af2515474b80c90efa22243d98795294a51ec1608061007201fc034872b063a24540b3800b04ae09ac24580e701fa09146e14d799c520c6c01c873b0e7a4e446bc8e68a72308e44c84e29932238a46ee8ead8472396a714c48b13220c6c7148eaca68306bc0d293df1c95264618d899126821d5ca4a8e56a6832644959c0692789264618d803900fe015474281af0ec23a6415780c90efa22243ca87b30ffe264474f92b328aa524c73552b39d3200e439d873d1af31b043958d2d0dbe1b5c69786870c3e34aa4c8c31b0ec200e46bc945513211d8618d848b007201a439587609d430c741828b469d3f1cac9c84e71847239c2714c06906811d861a087609af30f7436b86df0c4e1cac72b94191d3126463958761a8ae2fda27bce9309f237ba18dc03900d21cac4c8806105660c6c23b8760863726441598069063606bc9e5936d281e392a18dc991056601a41a6831b13220acca2a8061007201a427b872b0ec3042474f44f7867e52142438ea889e7122c2438ec2867f121c739431b93220acc034834d13220acca2a803900fe01a402a833f0456371c064877d11121ffc27b8e2900fe01544c89455067e08ac6e3831a867f2644a2a807f00aa13cc2458dc701920cfc2448eae867f1df444487ff09162644a2a8489067d13ce4c882b328aa00e403f806900aa122c6e380c90efa22243ff84f309ef39bc2b48da51cda3aaa279c07f00aa0c6e06480390e5651fc3c0885d105e1df444487ff13220acca2a803900fe01a439587230ec235e42db8da517ee34b42da84f709e639d418d83170caa19441bf843f0b264aca714c77d11121ffc4c894551c520cfe01c807f1da239e419f8e6d1d8d3a7e4d080e69cdb0dfca664e4b835e06c47574ddd807252124c8cddd056a01a49a080390e56392c4c881091b4a08ac0738e61161a02244ca86591ca926466ee80391c9608ac58682b500d20d241ae93410e56264474f92ff02123a840738089132a196473649919c96377415a8069268200e439586df0dae0f747448b0d0c4e182c4c8891a9c97377415a806906920d7472584871d3d392e6ee82b500d20d241ae8e590dae122c36f83dd0c4e377458680390e5650626eecddd021200e4034872b1c9608ac2b4944f1d52018c97f8eab28ba039c15893d6a8bb1cac044949f1329513e2b494391cb5392e6ee8e5b00721cac36f86d7090e122ca278ea89bbb00e4034872b1bba11dc2e18e4aa8b70c145c74e418e5611dc7204e4b88ee1cac72594771da2120423e94b728b5392e23b822a9bbb38a401c80690e563774725810917ee26744d080e7063a5172725c1af00fe01546ee822b0b9203243c0885d105e00e43958e4b28fe018c03494871cf252260849466a90f018c0d7822b007201a439586df0dae16dc4d085b509d6042407382b1290e100ca55548780721cac36b873b18d2108c73b87190a6234c2a3ec17f298d392e01c80690e561b7c36b862728fa516a6eec48b1bba121c7254ddd80721cac36f86d707ba189ca438e691bba34aaa43c0390e5651f6a0c80390e5651fc3b054398e561b7c36b83dd287151e63f8947591121ffaa33c0890562039a226c08b0899516e39586df0dae3b0c3138d2b17ee34b44ce8687063a34bc73982b10112) (ReplayFast.packedGroup 6 0x23e2b59431060a398a019c31d0e5623844718b47169a10ec2b58dab0cb210f40888e691da23acc0fb85c709d6056c097878b0f12217443b875d0f6e1e5c008825702c200cc047826702f602c46e24dd39af208aca6786d7006e1b7c3138ddf1b263aac72d8ea90ad20174080860b0cb2374c18d4ddf8dae08ac36f86271af2533c006831d1bbe39846fb8ecb277a0c145a54ddf9af208aca678e5d10d136de1828df51bfa36ac6db4ddda8e239a26e1c0371b16360c9dc8da09af308aca67800d06f200dc3958d8d1cde39d472a8ded1cfa0174080830508fa1d4c1ee8bcd0926171c275815b2592109471080ed1b6234a60228074979b1caca728b8e8ea71b7c36b8e730c4e34a45d444f7863a24a2180c0370e56362c6c18d93259a3a82006c00d0456533c6338bcd001a08aca678d791b864bec1ee8c6702020de439583011d5638b4a7385690cb210949d484f714fe05fc6da4301a5f60f74a6793811bba51c47308e350ea60164a3b94850602109406484f701da36fa6eed2fb07ba4d0ca424bcd80be2f326e1c6d70dbe189c633810100be370c7558e5b1d5215a4a27860b0cb2374e604815d152237469d380709b870c7475a872b0b8621a618e94c110d23b426bcc00d045612242438d791d560c7475a4d799af23abc768831d0cb237c26bcc56b290a0c6c32c856898cf00dc39586df0dae362c6c98d991b420c7432c8bf5259a4bec3138db71b2d2f360988017266d21b62b580370e5651fc6c948698ad65212006c72b0456003496480371b1a0404703805f1cf2500419f44f39cea39f423e8e5500b21cac3bf878110ee21743f9882f10d213cc73c4869806e363473a8e7d08fa381c2b5833f0b6a16dc29992dd1cee109c9d447859cf2121c19fc6df0dae39cc3138d2927f5003673a822b1cfa11f472a8059006e36340808e0700be0de49c08e21067e003406480ed26aa36c227bc0450202017c03a400d9cfa11f472a80590e561dfc43b87f3001a13ce97d85c71ce613ac1bf8d2907cd00363c0885d105e1df444487951cfa11f401b8d8d0202395473c856b0f0a058ca1c800d29910cfe36f86d7067e12242438d291cf2189c9fd4451808a4f721bcc379054e0a9472d4379979a39ba034c257001607dc0b38e610ad6398a01cc4971d1100de01b803900d24e1201cc039011601a439584f302f200b422880e509ed00e601b8069270a00e40ba8379006e13dc15d82c31b4a2c3476686591c8913de034834d006d13ce6338379806e01a41a0c2b5069900de01c80690e5600dc706808702f200b44368039006e3834395808700d205e400f802b02ea38a472d94551cde196494e856880cb11dc23c8ec11d5100de279803900d21cac01b834100c251543ab934700ca3b3c21a40658e564bfc045803900d20de40328e1086f31cac045806909ee019401c806900aa1cac7048de52702386c079848101921dfc43b87f3090a4f0c1bc83851c1e10241f084eb09f2171c70b44f7807201a402a934b1c124e0470d80f3090203243bf88770fe612149e1802d06f20e14707840910d10d0627980370e56022c0348c6700cb05e40169408806f00dc03294551bf24d2c6ef803700ca51546fc84f3269600e40ba8da5007205d4a2a8dab068219646e14341848a3b4a032c4f300721cac633934b1c9e13cc27b80651c8a3a7a032c0370b9213cc6338065049e35e4183847d068135e6a0b8267010601a49b4817b1ba24d2c02a80c90ef6221c3b88d7904724dd404d8dad050a4fa26bccdef0276375a032c0651c3913de01b84f728aa35e46fc4dc38276374a6d5cdc31bf936967458e6b0cb23a6227bc03909ee10d42448ddc89ef13cc01b8c670e56021c034817900564d2c6d285c309e6319c9a58dab006e13cc2e48c6726961cac043806902f2042c6e883dd274a08e4745946d1bde13dc04187c49b4b03946f14037807201a424580371c5e01841608ec11c22021c6d293689c9f06cc0d484352592379a717c4f3293238a627994969b4b039c39f8e28806f122c034873f0e563694043936902f2007c01b82c101ce38a6083806d81fa068201bc48b1b4a37742798dd100da0af401b8e4e9bbb00e4034872b0b8610d26e8c06901e203cc9ca9344806f0dfc23c8083086e4d2c02a80c90efa22243aa8ecd006e36ae6f5813b1ba100de395808700d205e4085805503ee004401b82391bad369627980391c12091470c4c67807251ba3abd4831d2e39aa279c03902ea01a4395822b09e638342b4808702f200b43ab865910db5024755475789e61d5c1588e6e89e708ac03484f318ce5154159886d1b49319e279803900d21cac6338dab01164bfc2288e11005a05e26d5c22b09e601a46d58ddd10d93876734823d1da537761588d79a69635e46ef8065a69600e40ba865900c935e69a58ddc98cf13cc39580690b861b5c11586df07ba189c2e484f3007201a402a872b086a319c219808b08a200b41bc8385266a383c70d93b7081212041f189cb0fe621dc3bf80c901d64d646d34c678dae08ac36f83dd0c4e1724279803902ea01a437093a51c524d2c43685230562319c0408d790cb24ef47638e1d1bed35e6395808700d205e4085934b007210d46fe8e2f1cd20c143e280f101d635e2714c6d70dbe0f74313803900d2386c7018df90212182c04482b11392))) (q (ReplayFast.packedGroup 6 0x4fc46c54257806e363c07b940c811f00340478e611d1608ec764408f811e038c07086a5019e036c00686df0dae095c0dd81bf06361ecc3d683008637003418d878b00e50c6e39e8295006e1cac6c68e6b1caa39e46f6856b060a17245554257811e038c07086a5019e036c00686df0dae1cec1ba8a910392095c18d831d0f061eb602287a9a762188a3c1c0371b16363c6c38d8306a60c145a042578e7600341ba808f01c603843528a91039226443018437035e01fc39f873d052a06743d9831d0fae095c70f8db91b59095e02c81f704ae08a411d83051bf5095e0fb80590f5a1ea441888770f061ed412e8257087609ac9a780c88faf395c713946d168e36ca3d9ce6b1caa08ec73d47958e7a0a5401b8d8d169a363a047c00d006e023c6cc8e75063a1e5453e8e751d161cf414a8dbf04d62b2a3cace75063a3a2c39d83751c6a0d4c5e2408f801a1cac5e692c917a601cc3c58a7d10d901a6022831d020e1cac9648437035e15ac03488890fae4f3c974805d020e1cac9648437035e1b5c370834f067a4d84047406980fe1e543d98a1500d121b639592c9006e21b46ce478b863a003421b81af00fe1cac39e829517be1e2c13580ef157e231c562856b0876398c06481f728d12f7e01b872b259a340c6bf4073863a041c39592c9006e1cf43708d8f1d2601742b58915013e0a4c7218abf04da36cc02280b500e610ac97493331bae3a1c74884d317bd2f4e01b8d8d020e079c9d392d8979b122c39585c315212e3601b8a131b1d2d3601b8d871b7235fa5a5c78101912a4639d800d06ea1d84509873f0e7a0a540ce8a91063a2d2c5a6856b1c7236e46e04b4d8e562ee455f835304d636a25a5c72b1c4e36cc749817f0ad62892548c72b1cd636c47108e7902fe0d4c2b58a3a8ec300dc3958d8d1b1e361c966831d0ec129f602292d8942b099c9d5817b1bc2043c0b04a13808a01749ee478b8e7a0a543958db31b8215ac55f85c9a782027e02392d8801b00dc36b86e1001a035407081a3013e38347098d851c06020c02c82ab0456533c70d94530aca0984132847d1c02369c1338019007e172401980ed28e637fc2d581bb25d2379470a851d060a13bc5c545c9806e361422a842b1c1d027e006809f006e364c06780db0dc650da21ec0472601027e21e809f006e500c6cc443d8456172404f800d01c2035439f86df0dae284c21e81bf0f16514c2b28265033a00bc53e807f006e1cac6c58d831b42361c6c48d7f00b20c1423e803f02fe03b450a93af0872283a3c5c00d087a06fc509822b013e033c06d878b084a34a439f819d15220c745a5865927a228b25a5ce691c7a37146fe8305168f05fc5034a919caa36c46f68e21060a05fc50d443d8dae284c115809f07ba003407080d50dbe10f4132802f10d229f630f92c490d300dc3958d8b1b064b34a2d443d94fa0c7421e886894fb39546f683051799284e115809f07ba003406780e101aa06ec0e48753084a4ea45098019008a09943aa4a13819e036c03a47558eaa0c74a42856b268638e46e0865902fe28b2434c72b169a2d1c32c93428eab36c4710947d1cf11d4e01b873f259a36746c394851b1a15940ce947d1afd0c6e06780db006e4d546c6415f806e4b34a428d8c813f01fc00681a301c64e7474493a50b92027c7558e5b0ad23aa4a0f837f0c16057c6f981110636196473793ff28a6391c01f80110eaa22243be87f101924e6407694be86371b5c72d80e31d1215a4754860b0dbe189c39f831b181215ac0ae8eaf152207c60df819a82bf396c0718e890ad23aa430586d70dbe189c39f872b024e06eca598e2d0ad60c6c32c8e6f27fe15940bf819d14f9027e36b800d01c63a2436f8627013e398476593bd17a6038c7448ecb277a1b5c36f86270e7e1cac0dd8eb51a560c740ae8e75152a15940ce409f801a038c74486d70dbe189c9ce807f01c2035439f809f10d206fc6db8753049e514c2b2826104ca067413381f114262d2c72f8deb1c3e514471f837f022205fc01f80ed0022057c04d4b4b860a37a411b8dfa9427284c72893d314271cac5a58b8d02ba284a3a9c6d70dbe189c3a98d791cbe3954733831d0cb238ea6dbc6d70dbe189c39f872b1cd237f476183051da618245a58b8d28be05742b2819d142521a600680e31d12033c07080db01aa21a41bc833f007209926bcc3051b6e0c746f647538ea6238618e93828f1700dc6c6831d1b85027e00680e31d12038406a81c906f221a404f833f867e39e2006c00d01120ac413280210f161e5e084848701cd027e04f82648f17003404482b104ca0084115878b020200e23c5c3790f1304243acc48901cd027e080809e86f31b5c36f8627006e1cac6c58da11b2e4b34a0c415f8eb21dd204fc021007300640384033a75a027a006c6df0dae003401994cf035e06b47258eab1cb639bc2b48df325f619643138ea90636182c0af8c08806700e470681b3086a00cc6f24039835e06b47258df300674bec01c400da70200dc39e800d0456533c6bc8dd300c600cc6c98eab0ad2040432c8e9d06f2109403a8047008a4e9c9e882971c8e36d413689fe8ebb00dc6c983dd00c61caca73842500ea01149d393d114fd0de608083671ba20792019c31d0066398475f8df680670de41ee831d1b8604040198ddd060a51c46fe443da90a) (q (ReplayFast.packedGroup 6 0x3401c80651d0a00dc6c980ff28aa39bc75580610e7e1cf404f80711c8e0a4c02293a7009209a46ed8db5011e3a9a032c03700ca364a0afc03902be1b8c04f82fc82bf00e400694550e564b240af408f88ea060c22a89f080cb0184032801927b501ce0dd80e680d300dc1b38d9080cb04149c54039801a51549c08061006e1cf401c80731b263aac7428e6f00ca15a432c810300d201d40238045274e0a4c9e093d113fd01a62b48e85006e364c36f86d70e761cf421286c11d62187475486ab279101967428e2d01ea069401b8d9328aa1d5c160806900ca3aa402d837f01921dfc43b87f309161a943018eb107c6101c99c8ea680e71cec01c8375001a51540398e8b1c6a39d41a994b880e7003401c873b06ea01cc12b831d011e01849f5430383f6088212bc1030e760dd4a2a80611cd638841a98257084a34a41818e2084af51547358e2106a6095c73c84890206018439586d70dc20c1c02285bd0b860724973851e860f39ac710835306071cfc0ce85c91b61095e39594ac811f1cfc395873d008a4e9c02493d108ea28945168439144101cea2a80370e5636346c78d870ec21e5418e825706a60b0424b8069177e2ee43508d9708722edc6cf849f08da2ed42038d9480730034a2a8061006e1b7c36b873d056600e411580731b263aac73785690cb20c0c754861d1d6208b4302801903f610ac72385fb1d4e17ac6a74073845600e400682b328aa018401b86df0dae1cf40398d991cea3b2c18e83031d7a1874764822d0c0a00640fd842b1c9a17ec75b85eb180901ce1158039001a0acc030872b0dbe1b5c370807302020c0c30e822d0032009c03a8789085e023a181c48902021cfc39e842500ea011402484750951077e1f8851e80e7515401b8da128e2363201cc00d28aa4e0403080370e56392c01c8d931d5639bc7168eaf020211ec2b5822b0ad2371c32c89930eba3aa473687ff11121df406480ed26aa36d201cc039001a515473a8e35006e366439f873d00e610f46df819d052e39340bf826d140900e6006822b0ea60404159945500c21cfc36f86d700e606743aa83dd0c3a00e41164073820201849aa4069892a3b02006c0691c060034704823b1c3101a6034800d00e6396a0ecc2bd0d49023e2de81c90a3d01ce742823b1d6101a639581d925920764006803700d236640ef80371b32027c039406980d2076401b808f060636740efc0ff00ba022404f81df00e1098607c81ec811f003404781d900d209841838e79063a1964a0d877a860f01a4181c56b1321098601b8da104c23a62034c1d9001a00dc0348d991cc23a2c04f82331c9901ce7268e8b0e7a39d4149831d061101a600681d9011e00dc395806906060c1c6c58e6300ba15ac4cd845100e50c1e181805900e629f41bc88690376018c04486e3026200ac131828505f901ce23e8073011210dc0d7807f0e7a1ea406e80d101c20c1c04f82990072098a183c037259a36749f980c90f02217441785b709d604dc434430380e600dc6d08261813e0d42039c089006e363c07f809f00e6077e00c8045287e098a039c03725ae363a034c00d03b200dc039826103be362c72a878b00d25212130c00d03b21cf406781bb03c20c6c434809f05264eaa0efc00d011e076403981df08fa09841818a7d10d10c0e0ec847d04c203e4042808f001a0b14395805f01ce1e14633831d0cb201a45fa426180b200340ec8073011e10dc0d7807f006e0c6c3c58db11b1a0cfc07780ff090e13cc06441df806e1cac39e8da11cfa517c768809f0ad60a4c7298269157d01ce0398e6a83b3023c00684370e760dd42e381d91cc23a2c71a805906a603d40ef8ec703921e0c6fb41d98b8e038406a873b001a0dd404781d90b56072418382610f520a141818e1f27ce389a181c9910ace15b4391833d06a650741a886550ca210ec6bb8deb16b20c0c18b8bc4887708cc5ac83051bd10d4673482331ca50cf64c8856d1cae35eca368b5906a2506c95a8b531322057450d80af16e50c1e39d8375086e0c1c19e8e1f1c4238f46f3830511c10cf64c881af00fe0d4c07a941d087636ac02b80c90f0221743ec833d0cb239543c1c30516b10cf60d78e691cfa0c1419e43079b4a515ca3541d98e7600341ba808f0f5a395c71383071d2601640ec477b8e562ee45df856b0cb23b422e3c73b001a0dd404784370e56171c7308e8b1c6a01641a980f503be4b1c76341df806e366402e8e35035e01fc39f872b28ee032461a8bc50ef605744438a490f4a4e9c0ce81df01ee172c9738ec48b8f003404787830b8e39743d6c73b001a0dd404787ad142600dc3958d87259a52c23d6c73b06ea1cfc0ce87b306a624e43d647b38e7e067471c93d1298d1eb61a987ad08fa07642e48dc08f5b1cac7688dc50ad605fc51d45c78e760dd421b8e571c4e0c1c74c805903b23a4c5c68059035e01fc3958db301da03243bf88770fe61ea407285c709d6056c6f792fb27351ea6044873d26e609820ecc437035e01fc395856b186a07740ec85b5019250ac41747839cba2a422e4c17f1491095e01b8da11b1a361c32c831d1d75023e006808f01120af413281fd0042006436f86d704ae033c07186a50b921ea418045c98042006401b86df0dae1ea46c742578e7a022415e826104ca07f414c80210032095c9ee8301806e) (ReplayFast.packedGroup 6 0x365a6cccd9921c606d48ad4d99836606bc0db90e49b2f06c40d7911e9b2b06fc08387589b27015c27c885325ee04ba6c8d0550c1641326c7c2b70d76122c34f45b98b72130c2be4d8d8d0611d26c5c11902e136260e081309b0f088417982fa9b0b05c49b3811b0af9360e17480e50955185621780788c1f183c30a86ea8bcf179c3754d8181c207b26bfc5a50e8d35ee5098198871f0e3c1c686ea9af30204153936e9aef11bc0cb80b29a9f0e1c1e94d2986da1d1a685c48707f5340e1b4874698cf0ba43a68372981307240984c05a6420d525fad3ef17bf005c96b4bd3802a4b5a5e6c2b705c901ce02f807297731afc35e8746976f0b945c6c0e509512d3633d8746968f168c3a34abf8dce0bea3c4c2b503961e22555c67b256d28960e58a249523153c25d93328803071c02f840094fb0e1c1eb4a3b8b2e1ce2512c2c325c9288607f81ec942b168c271499b890e0fe24c9c7df06a9264617b86ea9273121c25448e181a2033c1a448c7851e1d1a44cd3d50f59225e1c183d2912b00bc1ea489383fe0882448c4f9025d1a463ec8690911f0e0c0af488d837a07b2445c04725ad2226243815e910f19b43d9487f85860d2243bd2f30be521d61c183d48dab1db436a487381fa11b405a486f820e079a436c7390fce0d5a1c3c389070e1baa047c183011d21ae08384a8811f043c047400581060012019c07d006521a607693ae90c31494685451b8a361472047c2a7011d217e040944c90bb020c736485b890616da0adc2ab02b5215602d93f890a711ec9cc479780c61e5a32bc07d0cad214601b92cc8cc31c94330465d8e4a197232dc7250cb515ce39385728adf1c9c2b745f18dde17c22f9c6ef0be5058603f8160814701f40514259810209620b1c07f02c5059e03f816687c7016c1f1409b80fa026a220c08308810f8602d83e087cf016c1f343e580b60f920b2c07f02c908a602c8228825f015c097443f810610fa04ec07d0139028603e80a089b71bc426d44d98de21362222c08308891c36376870c86431ca419045758e4e15d22b8c7270ae1213e39392a6864b1ca419243238e520c8a388c6ed0e21135e37884d690934a5c94a45f58dde17d22f6c6ef0bd917be37785ee908f21fc439483f90fe2142410c87f10411fe643f87f88f9721fc3e5480990fe211a3d9c88f0f651fa644788088f7b223c3de478790ee1e1a3a8c8870ea11f9e3f487e68fab1fa43ea47c38fd21f0a3d8c7e90f611e8e3f487a28f271fa43c9483d907e20f2416c83f1059208e41f8822903320fc40c480f907e203a3fec83f0ff91e8641f87a0906721ac42d483190d6214a406c86b10191fee43587fa905f21ac424476591321d92402c89910a91ffe44c884e8fb71f6c43047f38fb620ca3f6c7db0fd91f66418885e8faf21744174739912e1ce23dac8950e711ece44687388f5b222c39c47a991261ce23d2c8910e711b5643a86d48ecb21bc36a40118eca00423a8c75100210d460d283508f3301849ed47958e4e512a3c5c701265d1e162d293268893022c22440b9810a02e205ac0850169112e045844a889f022c227422f80c208ba116c061045908c6030823084cb0224132425f8112097a131c08904c515fe395857e8b031cac2c045838e56160a2bec72b0af90fee03183fa8263017c098413780be04da03cc05d00f102ce04280b28163021405840b7810a02da09ac05f026904ce02f813280eb017403a4783810e4a820b9c08702e505c6043817082ef021c0bb45858e5616121fec06307f90ffe03183fe87f3018c1fc4039886600e23c0c089287910d60d784348eff00dc9f0477d8e024caa3bdc38b25e11dce02392d283df01240f74761806e36823aec0371b391d5e01b8d9a8eab00dc6cc4753806e365a391c0371b29172601b8d8e8b8f00dc6c6456d806e362a2b4c0371b11159e01b8d868acb00dc6c144f3806e3602228c0371afd10ee01b8d84886f00dc6c9442b806e367a200c2c328190de678081831dc90d4603f810f02fa058219fc36b0e8e19fc110433d80be06ec098431b8aa61c0c38c425d84ba05fc0be8fe6811f02040d7831d011e058212ed01d030642420bcc183214d057e0318400811f023c12e40c98b8617142618582811f50ec3cc40718e860dc201cc039271d01963ed880480734dfc006c039001a021c01b872b00ca06e40bc801f002e4cdc6cc8d93010606e49b4817b26fa4d2c01b872b1b1e360c9f98d7f1b020a8402b81b3007a01c404d877311121df4064847b25923672038c03704ce09aca0b8d8c80cb0034032815f00ba1cfc03893dd019e023a032d34b006e4f9201cc03900c200340aa817527b600640159335019e01c401c945500c90c2601683d884af021c0e2878880730034043872b007206e40bc802b287a003401c872b010e06e40bc8017003e055412b8174860f00dc6c84257820a01c4032c0371b32363432c822b1b4100e60068039006e01946c9415f810e1cfc3959434811f06849b44039801a00e4032c10100ba021c39f872b00e24d5400b9432807f015c02c8dea807305540ba934b006e1cac6c58d991b0e360c02c82ab010606a4182822b1b4211f432c8d8d282e514c2b282671b1235fc076803f006610e45c7400d8072003401b8d852822382470082411c31003601c800d28aa08aca67403982be))))) (q (q (q (ReplayFast.packedGroup 6 0x152c2e94f55810a02240438199033e0d9c76fc74505290c7e18f89289d7f021404385a5033d077e25d870503bd23e634987d928510c7e18889e71d4a23e418f80d50196079c86f4bd381962f4a18fc31f1d4a0c444f388f901ae009c9ae826704a23afc1ae8e7d11fe22dc7568ecd810a021c7668e929d7f0c7c3a18ea50622279c47c80d701aa3b7c94a4ead8b0e0ca439486ed11fe3afc37c859d0b3e3ab44aa86771b4b36943d24edf81aa032c0f3431f9d4a0c444f388f906521ca41339143002a0c7c1b392d91dbe3d541289005253a3fc27aac0d7004e4d740448087228a454c11c8f2a9dbf005496c836711f2035c013935d0112408476f8f551eee3d9411f91d89eef08d41198f769eab035c013935d011246a48db82391ea93b7e810836b0e8e005496c835f06ce035c013935d04ce02140448221067e19e481f922720c23f6c76f813b1fed41860428089010e060c04c9061213a0c144755227811222e432582cd244d40fe044921f23ba08e47bc502186be0d9c194872904ce0214128831d207e408494ec8ff116e1be494e503f84da09a481f529d86d61d1c3318015004e088419f867912aa273c838c59b1bb10c7e752831113ce23e4838831f21bf3b244624e01859a260680f8e0111010c7e128831d063e260286cc0d901aa022c0438eb10b8a160283ac6e905f926064d188ff1d7e152c7588eb7025a2602838c0cb002a021c83a825125ae22dc4d181d321b241c409d8f26a0eb022404390df0112021c899813920e94016042808704da09a48025021a04209ac8de4dd98dda376294bc5d90bdd4a561a683749d930224764929502fe060c84252959d9202140448fdb02fa40528a1c0d701aa022c8a0c34d001937666ec901f8c961c3275fcebf116d23e6042808711f2450c2d3819e9ba316446e848f981ae009c9ae83290e521bb404280870cee450476885a50b4248b40cc835f11f214f43d2887d263a1be448648f98116022447c898d203e268a6e8c6ed0a7a1ed43d288191ba148b637688ef12c6456e6ec92baa28302140439140a2870ca439486ed010a021c4758951257621f488f87a52283161c0cf511f8cd62552872c4390add438e25b84d89da7022c043859d1da54186830905906be419a82cd0591fa205fc82d5061a0c20c7482c50a78dfe4c62848c4b50a5a136283bc5990dfe04b4296812109fe4c4c26c501f84a210e49169103060a477a7ffc4390cc13fc60428089010e3ffc8a0826b22853b4e25e85829da30214043819e9d9b3814182905921b2061c7f84e05810a021c8989073030e400244cc7290112021c1928e0511313b2e33e82948fa720cc3e94ec9810a022404390032266061c83a493f927e2432762c29501ae3b12763c5d91d2d3b1606582ea9d83086c14b4dc384a2370c32e4ebf82ba265275ec6e705f93aee75d89cf0ce2235275dc6650cd6235a74bc6450bdd3a4e04280871d263a5a75bc6f91d6d3a4e749908b0306405a49fc335127d3a5e74b91369d6f0c3498e8eb58eda2212759c66b11fd3ac604580871d5f130c2c14ead92d214f44d14eab91de14f447c4ea98ed61362753c7030e393a9601280d502613a8e3b487a8902b20543d24ea19bf2135a74fc6ed0e1621ec74cc8450f661b2c2f74e97a0ee061c8044e9382fa05fc7f04e918306407a745c2b9040608b2105c04d01690826104820b0dd53a2694685310b5a3a1e3e788370b9d3a16040829d2851111623c837f07ce51e4222475180b207cc3a84e7d820a0d9c1724e7b88fa0dfc30583e69cf3182c1f24e77848a47fa73ac0ef01ea3b6a141c0fb050602d2739c1bd01cd39c608281bf01cd39be24a83fe9cdb0ac412f4e6b8c8618f463c4e698c6218dc3158c729ccf18f42fa8e63a55e1c32728c05f1ca139862ec85f29cbf013c53e4e5d865a0b3c95f4e5b8d62395e3b488809cab3fa40a18fd09ca708e487e4e5180c614823bcc26b01361de4a224e4f835a04440b04e4d907a1ed2725c0890576039a723c471016a19f4256411982320d1a722c04f0061390e06980d10d4138fe240860507c538f60e08113026538362468e0c9c7716442e688371072204c43e84db09b2101c364870a851b0a34176c0fb01690b9e17680d105cd0a3e14782fc9c73169c71ac0af034138be2eb85ee9c5b12d429384d89c531d2c3a34e27898615fa710c3bd09d1387e36b87469c3b138470cc6e50bf1385e25e93329c2b12f42704e0f81fa12b2706c38b07f538260dc93ce87b71d243a343d187a2006c1ed4e018ed21ad26ffc0fd0169119e0268467070a0f4a6fec7190db217ea6fdc6e70bfd37e640c87b49bef1b6438c4df58b12173a6f9c59d097a138a6f8c813108a17b436784d69bdf12f42734ded84360bf26f5c3c31bd312ec2724de78f5220cc3304de58976138a6f1c3c90bfd37863d087b49bbf20dc2e64ddd87864c1a6edc5e10061205640a84d89baf0aec1a44dd38e9a1d1a6e8c87d09b21b2498e4dc98cde11626e3c3c909cd37162f085df0061370e40287ac9b8314f40d08db9839a174a6dbc4bd0af936862c58da09b6b37241ab4db39bb21c2a6d6c80d105536ae2aa932a9b53020c03e84589b4f21f442c418d83ae06326d2c87d2639368625b85749b3f021407c80e69b3b167c2c14d9b8706107c1fc4d99809a02ca6cbcd99035a) (ReplayFast.packedGroup 6 0x33425784a9225a1d245a35135827e461a896c0df019a12bc893c67b095124ae47285590e0624ac85ec0df019a1c6c3a484ae9257239485e91a9062224ac09f91349257018c02f912d224e43cc207892aa353017c02e916f9e4245bc7a750bd81b603348d448e581be036c06685530b8a42f48db831111c945be09c8f0491cb036c06f85c522de03741a588e52436017c02e8f21060a3e9a90dd16f00be486c913c23d225942f606d80df0aa6171402e805f1f36445c09d90bca437036c066813f236f0c440f69134a2df036c066806100be01747b890ff027e47f48b791a9862207b28add15b24324844302921aa2b7456c93f86072501456e304860b251123de1198f8e91cb23dc0ee88e492874244986492b928607744955157847248628aacf3d04763d028a9c23d048a459289ac06100ba45bc7a7823d2349447e2d08746a20b42dc77b823d213d438611c8235237537ee340821b1bf60be286fc06300c242b62ee8622a123207441a5071a5ae00649ae4357a6420d5a830c5a10341401e0229006885b0124216479b8036008c014802f252613923bbd2f507f51a3e8bf823922e115de07180d303d9110606980d10d490a762bb834682c34cc49ae400388821a3c3ec880280030c74135800302c20004005829c80071e6c9c487b90eee217c001809a8ef315ac0b3429d853a1de282cc1ad022204ba81fc3930dd540de1528228a04306cc097500781ee01d2802c1dd106736d4388482b906620aa444c88908613fce2ec85ec89a31b3c26885f29eab0cc47aa4ff18bba17e2407c457101e212a7aac67701321ea4406845a9da30bd417e4ecd8d0e176c32d4ec78d0602bc14a4ec1876a0f1c0184309802e0c224e0c04d017123fe38188de8d3f277c06b802726ba09747fb81df0d3e240c75d89c28d3f277c12e8ff703be036406b808b011223fc91592570d3e270432c925a91ff277c06b825d1fee077c06c869f01ae009c9ae8ebb24b61a1c47f4ebb844e47fa4efc25d1fee277c75d863513993aee12e8ff71d761c044ef864b13cd3aee12e8ff703be237c75d89d90c8a3a5c4da4ebb8c96077c46f825d0c823a5c4db4eb38e02237a756d22b208e09ac91a425d84ba24a2486c5990242424212ec90d04ba279a753c5fb0dce0be2486c1df0e96243438d87031315257e2a98ea6921b257c48685ab12e6374604580870b421602486c90d09d6077c75280d901ae03541a685c51ba13aae380871a9ba30224043915724a20c74096910492bf13ac0ef80d901aa021c4af85bf12e6455c4d0815d118925ce4d685ad134125a606b8961804e4d724afc1df09d6226446fc74b0e35226606c80d50116021c36d85c50b0909c672685ce84bb243475281df11be09744af88991da623144c686ed01ae02140448027010e163c0ae82f106521ca48aa900721c209c439c87d506460c149ae91469133237c12e81df12be23144b0897304a219ac1788329010a02242cc8899206e060c856496184ba268a4afc08b01123b442d385a112a226344d18251087248a2477c81909ad0c7e33c874684bb237c12e88ef063e3b4c19486ed0e523afc4568589257621ec3d9866b116d0c7e47786ed0116021c462831f0b0e16442c4896125763ac42c0858310f2257c2d584b3103a4c3218fc3290e5225944b4853d063d25a6916866b12d10c7e0e6831f12f720f42e94965810a021c0cc48ef86521bb43948eb3113e3afc75588ef0b221ed441e8085010e23ac0e6819891d716442e9425d83be23ac4b288ef1da623d40ae817b01aa032c043825c92cb237c475859512ca1bb446f83290e5219d48ad49658b2a0ca4376872922b6022c04286630cee19ac88f89bf12d2168c1e4847491d7165446f83290dda1ca40ef91430a7a23ac4b286f9263a21ec3d98675137d259675981211ba123ae044853d0b2a05ec19486ed0e52021404388eb253221ec3d986630cd63aec3a687471d5a4554138900691d7022419486ed0e523acc47f873904a21f0c915864b0c9e18e448188e711fa19e42ee85fb0bf208341df827d013223aa18fc3290dda1ca444187b525323aca12ec1e703a644d20efcea50622279c18f825d11be24344b2897b01ae009c9ae836706ba0b1c74b8f5503be198c4b586f9116218f44c041df8df202140448297041a077c43d884512d622c43368ec7116d3a5e04280890d023b024bdc0d7004e4d741b3835d1fee240c0428087033222e44b5cec91d260c7476649659fee1ca40428089052a0a4433187450d061a044b28903139e1be417889b50bb208343768ec70c8a210c4178765110212cc38585250a8a138c4b54965841a1ca43768ed112ca1b1c37c88eb11f6227c74b832b0b364bca4b2c72903be21ec422897b1d8e254c4b288b092f71ca445b895512cb0cac83848e38df24ac20efd31d0e1a149431e86310c9226c44a392a30a8a25ec0ef896484bb0c7c18889e711c6232437c8ff71242097443d901e84bb0c7c4648ff712423a9418889e711c63d5445086f901ae02140448027010e21149ae864b203e22043d7876904ba08347f88295058e0d741b382471d263b34182905902fa060c7f94ff7810a022416f8eca9fe3198c340891d1d8e246212ecf551142022c042808905220a5c163835d06ce0b7c3318ec91d9a248448e825d0c9619643584f7783a6)) (q (ReplayFast.packedGroup 6 0x1d1c35c8ffb220244bc31081870c1622ca4d7c05f08d2448a4bac4030812103c02f901b2245259e20180df019a12a400184ab00be01744ba8ed7030e073412f840301be03344bc912d095e26bc2348966935f017402f80611e1e159403187470d723c8c3108609116525e62d381a092eb12ac12f805d00be100c80d89679e32101c79144ab800604ec25546518b46139a255c4ab0006194412f813912ea100c02e86252682101c7a348e58b1612dc26b44ab88063e54328825f0006037c066806100ba484c09d89752682259c47284ab1e923cf430489c5266626ba255c40300c6018431090df095625e286fc0df019a1ae425749798276100c4b384df12ea1d1a4b3c9750046004c1eb83d325ee25e44b385dd21be42c438a855c92f31c5c2b0497580ba49d42b3496780c201749a089670c12189479e496792ce04848c348e588061544472897509f24cdc4bc8647268301743128f50a66f037c0669333879212a2909c1390005393672685d2a2d7158c2df511386ba0d2a7cac00302763e52808c18702fa40427cac003027a3e52875c35b0ba61f9641e87e49f2b01743ab86510006100c06d80cd02723d347ca81eca19b19fc95b4f9586d6037c06d80cd095244b495b81e68ca343ac02e830704be100c02f8f951e2a102432891129f2b000c09d8f9500ba100c18390eb0ca3037c06d80cd225a12a432884ae9f2b097c02e8f94a037037c066846d09513e5e11c921284bf097c031805d0ea63d262018624859f0b3c196835a8c4b037c06d80cd225a079c25484af0b4e189212fc25f1e92018c030916b047a467a7a4c25f028a000a12fc05d00c6017c78d80031f2e097c031805d0ea6100c06f80cd1e92406c1b584a9225a4ada7a4c0db019a079a77fc5f91dfb1b94273425f82723d22001c06300ba000c12f8eff00ba3bf402e84071e0d43262b0855f218f168c25d84e6a163018c0308e7b8e0a188a4bac5ab01be036c031805f00ba008c00f86e10dae1cac2b293c3266a148c27c885112e9269e95c85a709cd097e4d3841504be018c86649a780c6000c12f90c68caf2204388425f8006102420790c88007000c029c40301be0334254400380ba269c001805f00a613e4776840f20dd014e00189a708064ccc207933308a611fc06f80cd00c2017c855906f08ba11b425781b5219e3fb40298e7b21ae1aec11c90b680a703ac04180612156037402980210fe24e7c9dd93a30cae0a94133825f21614cce02e84f308a611fc06f80db019a018402f8053003e3bb477a84ab08d2117423684af1e020dfc783860910a61fc4a3a843f0ac615ac77781730c4a0682997c251251d4c86031805f0dca1b6429149a7880612ac06f80cd095e12a423489a6a0d316b44c349a780c6017c834805d1dfe1d4c31289a6a6331ba436e8522a4ef1bdc98e4fad8472485a208cf8b1ede08ec7e4440b881610447d6527581be037401193c326c6003220bd31924ea105c93b53198826105493e52c98812103c20692788957037c066846b259212aa989cfbd080a3ed2983c67d0e8d2fbe5f785c6a60300e43aa50e38b16438a97bc02300260f5c33f83d29f2b3e742038f94934f04fc847400380de239402e8f0500064bdc2a689a6a5ef017497b49858e161d9443c400380ba000c47289851e0a4bde781840301be0334254845300ba15842af85a325a612ec273845d1e0201740308ef500c63bfc78392f70c1226bc4e2498591ca037c06d806300be14942a3853b0a5e25b44c285211be6170a97dc5d90cce17ba978c5dd0bf526be31b8643135d4a7637286d90a3d23de47b8f7290d301fc4344e3ba8ea1e9a32ac5d70bd919460f684691ba518966e9901a8007100c47280df019a01849788409081e103485590d5219212bc254912d08ba11a43538453219e11e41bf92f70c4a435c156860b0006271432886551c761c444b3887b079221142f689ae8c4b4a7431252f786fe11e406f80db0c0617142e184eb0ac64ad41f352f180c60184852823d2199189635c87468c43189436c8620a5cf168c6f2501b81b603340f6500da01a44ec0c1901aa01b061c0be900ca5cb17dc4c852d38976168c6e352cd8af2170a964c023002619ec33c83d4a56b51e421f52b383ba3d1a953c5a509cd4a0606f802325014a861bf843ea53b037c06d805d0e56170c3ae52899db63bc476a817f1ddd3b6e9448edb03063c9a944c18702fa3b62940c67b089549fe11390f8a4af19e42fc522985be0dda875c05f00ba43aa094c12b02521d7a90ac4b509ad4846168835a925708cc11a8f8a91cb484490a88e501be036c031805f0b8a24ac2e152279e2604f477b521581be036c38185c4a4232394908922924ae018490a823d2509484647292292422495c02f8061244e43fa92dc7010e31484691484f111ca495c0308063242208f493f525780c6017c02e8fc71e4213c47dd522991ca48a402f80630a42037c06e806111e2089c4be877d0e0248b63508624a453017c030805d242a3dc40a190fea17b25f411388f09257130c28f48e591ca42f449550eba11243ac77c805f00ba486e09c8f14a1d7017c844805d1e854226844813f028a4192844d089027643aa8dbc2290f5604ba8c3d2b7116542f606f80db0b86171428490bd0e2e1cac06f80cd095244b498d492b925601743ae88e501be) (q (ReplayFast.packedGroup 6 0x1624a54452998d614a4687452f99a614bc62e54ab8df21bd45d454a98f2a16b46ef54a78dda3692a52c0cd01be12b2a51c5390a9a3182a50c1ed0339527e07280d305d14ef697f844d277a148a130c19b04c2067aa4ed3d108e9526e3d68825255552661c2844aa92f03542e15495a92a19a43358af8a92b2ce433b8cc6966b2cd4335866516792cee2d68ddf25192bce57986690cd6199457a4b37966e19ac3328b3aa9271d0438c54918db6137438c548f8c46187c24a83f8a75719fc9d5548b82aa15d2a43c7271a5935b60e6819a99871ecc3ef835a966f35b43388b36966b35bc3388b3895e72bcc6618677166952162ca859314bd520e1c2844e95e719bc3388af2a76312ec9d8547d904220a2593d47d0ce219b4593547f8df22eb2a3ecd570cea2cd2a3dc1310a4551de2d68b8aa76315449d854738e921a6431082b30d812a065408d210b1e2a2a540c5890b2a2a02a38d4710b12164c6525471996216346914db38dda36caa37c39709cd51b61cb8e62a8d74abc38540538df2014aa34c6791fe1517e38286ea994f329c2c9859514b928de51b8c1d0b3628f251bc5930b2a28da653cca70b362a12a2ed45d1962166c546545d8b261654532545b9a76164c65d54578b3a12f4a28c04f09cd513e66c858d192d2bf657e858915fd398e3338e631fe5513633a87b2a8973fcc477c8ef1095341625a8d04a87f065414b543d890a1132a1dc673074e3a82a1cc8090fc150de02783d6a86b1bd46d25433874e37c2a18c2230c4550ae10892b0a83f162c2cb8591193d39e60808e78a1334264425541d8c4217943cc541b8ffe21e2a0ac5d70dea50526edc6010bf60f346ed54198fce5102a0bc70326553a863788ea0a81f206c3c98152a81304b440d8793029940fe1c8903ea80b14aca00c53d1a114fee33393faa7ff042417253fd901241c265accb50cea19cc5794cb5964e19dc65a53fb8cd619a45774a57a7f64ff452b859314d14ff62ca859b19154fee2cb85910b32296a9fcc04b01654fd60eb886ca7e30b1c14953eb8cd2199c65353e98cd2199c65c50999032136a840d081213205fc7f753e7890a112a6fccdf909b54f96382861ca7c30e2c246844aa7bf14ac53953dda5e617ba9edc36725ae0c1a9ecc485095d4f5e3828626a7a74a4c27153d1890a4efa9e5c1d3147d12c6258870aa793168c1e584e6a78b0cd49be53c1800625329dec0e30261448e37b9122a77300ac016826501ca4efa709c0e101c6384a6efc7cf1bbd4e6e336939aa76f14f46e08710894312840734dc18b4e220c41e8dc0a7631c0c28c53af9032212a709c265005e4efa6d3c6f51b4e384a9d6c6e50db214629d5c3bf1fe14ea60e0811302e54e9e08384aea74b1244350539b8c7a4e663d9939790f61c429cac5dd27194e4e42b88650d5d4e4608482eaa71b1c0430e4c578a62151c62b538b898e1baa93dcd311ad6321468e83df0b5a49ea9c2cdf110f500ce1578032a707174441ac82510691c3e090870e9b4320946d0538185ba0a6242cc68719e9211e42388590cc14df66da9298a6eb0f3410e85fea6e706e4073536f83ae39329b4c66d0e714d8e3328d5ca6c30e94716535b85620baa9acd37105314d5643d870a9bcf1bbc6f3534788461882964c53b0a7a149c6314de78e4a199c6f35229860a48026f3c5d91bcd454e6b6866d1ab1448e2988da480030a840004f558b363d52802c54b200935e60d78d788d1f454c3474ebb8c723aea6c9c1b51b2521860938860a0e3199c8914e918dee3a420c5c32b031539e61599070882f4b2420b477983621de2723c0fd1c8d39ae2408e788c5718ac7355077896a41da766c1bf0b8936a63378da890bf0a9c42f485d88f2217242dc1b710b52156154885490a7016c4294e75840a08ba4bac1c512e939863a6922891331c0c44c4e2d8cce398270dc1c72709384e3328ecc9c2303cc73a4e078b2238b26c4c1131b1135de07c8d769c0701fc39580831c264bfc70880811c0e515470184f51c361b7c36b9346a2831cac0bb802d26ce038c9df81c30019008e06e80db00461cac06f93bf22814aee37692ba853b071414e534f889a112c25e838509cd4d1e305862713954d1624985071b354d0e393899ea5471dac951534183f64d7213dc7bf04f54cde2a784e09c5f18bc10886751c5d4cce1598230a5ef07ec11752cd8cda17b26d3cda7263949d636984d69caf1ad472b8710a42703f405b5187892e501281bc1f7206d44be53b832b17e544b640984d8a2470e9c7305011a022448c337866d1969448e8088d570ce6330a808c6650cd2199c65b4e918a5612d42804649a0223a4489f46338c7e18cc3248d52a1bf31f43438c7ea037192c31a8c7a9ff719343258c749f2b31f41d08cc09e9318a431f863d18f539a663a8e6918dd0a7608d829c9e8f12f42bf418b8b1e062a4e2c5e5006126be1c1899a8af7046c2bd834692eb123c966496782264fba459c2e50cfa0baa34ec61d0e0a04ca34dc69b01ca1a7235cc07f022206b43af46258a5a14cc29c8ce2895701e403b80d300360fe212fc6730bd9014e33992b08007017c02e84ab0aca097c201800300a6189478540538806103c02f805d0aca189487a40038956097c0018403039a259c204840f00a625d44bc89af00be01742b280df019a018c030912d095e) (ReplayFast.packedGroup 6 0x1684042804b042e155c95e95a11a0a05b426588cd0336029c0f6543585861a9293dc49307f523360b495bf0335155e46680032b550d4e60b95b72b76029c2d3804b290e55d42849469010a19e49e08d212a4a50d495e95a10bf21b9436f86d90e8e1afc685849b06a652c4ad58557023a51840cd45579a42044c0b485c30a46155c327927a86a70d141a9819103da56fe0dd811c86a734840cd811302d2170c29183530aae562c1659248ab4b569459f55bd98260cd45d955bbab6e012c60b8dfeab73072408e55b78cf21424adacebd0bfd56ce3769398aaeb19e428485df0bf150d656d8c49185e31345e28c47065219ac3789434982f305caa6c6e71bd9532e2038fb89a0b16846824c178cf2142460b4d05899605b468294cb0b0534162d095750afe112c0b692f499af55346828cd6ab6305ac2bf527b8b7a49eaacdd59b0d815606ac090c0ab5f0ca41968bc4ab5b568417d55ab84ce317ca708c7f18fa31b464285910e4a19ac37a86391b6556a633b827eab4f18e463e557f900a1972a93c3832b414386abf8f5921c246b2a51c54b29452f1e2a38bc6aa4b5494a9355a59ae209446094509a49621ca281c5030a1207faa58d4b1167d568e75e85faab430bcc17a8030ab3f0eecac84da58dda52ac6d24873809a21caacec4c32ae92b7e56f9582ab172c9458c85ad162555feac5957eab37122c2545599891212a2925c21b2b0947b691c8fa90472482a7c6cf8d23da09147b84f8d847608f47c651579f9a455c925559789121712acac1dd2b27164c2e941f183e20982ac8ced105fa0bcc018558f996210e4691558d8b22164c64b558b847e08cc7b45589866a0c9c9be5069935241a44ce55879f3a48d411c91fea34b05a40cc4353a49649c41a991a4a7a716949e94d219a42560aac2c31305fd49ee93d8d4cab07321467f853b1a99560688e813b1f4955fe8f290e11f0955f60cb8746aaf70c9c1925567aace479411e8f84aaf3169c6c6501b868e066263cd01b18f218e464055778e86066aabac5a10af955ce0f68198aae3278c31c89c8aadf2ec419a8c10aadb045428f4d41844e3502ab5c4cb0afd55a637b86f51a2d559e11d82451ed137663378dd8982f086c2ff4c15982a150c60b4c15985214dc60a4c178a5a305aab2c04b0169558e1ec843095bf15142a68ade98b715142a68c5a9a4315146905561874a5442a71c4b70b16538aaafd55f0a8614b4632555f98be14dc66a4c098a3e302428c555d8df22ec2466c0031199556e36d84e0aab318b46b35557a42e492411c8fc8aaab04b488a55538e4a33e29cdc6ef273554aea9588e4a9c7538c3d644a18b1612d425081550335554618982f8aa9f0c441b95291908a2194948554d896e12e46694d098a723422aa5c531199d448e3769122a77b53ac9de549b8e4a1634a4d55498dca12fca4755478e0a1bac4e2c5e31389551637c92aeaa870edc273554189763794273854f2a7f013c1ea942b805e0882957c5d90cce50aa32bc6570bdd2bee298853d15f538b633392ae8ae738b421c8843104a15caa9ec54f1bc950ae322942aaa770b341265539898a178ca2f5537874e42648385535a75e239232bc82f0cad238e2ec88e2a52f084494b8710a7fb1bbc39293fca55f1c2c94bd2af252d1f1e42287c7252d54ce18982fa89431bfc25055318dfe3442250c12d094154be2aa8c688ae34ebc83844a1894215c2a96c84d0f624a2aa95d3af1c5954a6037824caa4f348c2c58ce49afb022c6be54d1a9a2352aa92c5910b1233623fec7fd1095548e2d39512aa430e9464b4e878b1214cc743928caa3f1c0c2a9932aaa370b44a8d551d8aa61c7aa8dc6410d61546641b85d2aa2f04ec8854b27964e19943358667165154562c88afcaa2719ec1ed55118e4a4bcc7f9550f84fa1f0c42647e38fc61ad205fc0bf0d695436096806f02a2174c420c7931081542e07f81a09c43155471055098bb61bf4343947d844e1832250d47d09fd126624c84a0905720ac32d5507825a05429fed3fd0f494fee42587fd083532d69fd8cb4aa0b0e9c47293af0be9540e1d3944aaa03147428f84930b8553fe16081608fc71da43f154fd81c612a2a7dc64b05a2395aa7cc1170269250e4a185cca9ef1bc4a0c54f5820e07b4a79c0e309592b361688acca9e3219c35754ef886613141f48394a9db152ca724ddf8b12377c2b75419865a0774a0c8738a9d7123c22654e9859a1ac2a73d2991735539632582cd1cad538e4128570a9c3306c1968ae6a9bf087c17e54dd8e361c843818558a9b752cca6cc04d033d535e25c85ad261953561e385fc90c71ffc43154d38b2e32b2a68c6871a85533e0fd8622a99b1c946b854cb891e112aa64c5dd298135b60aa8d6ca9771c14a5d54c785824d72a61c5dd0bf953061f893e4a97f19e497854bd8cf21802a5dc3f10c4552e60ee835aa89f507ca275309a6124c72a5bd4b70cee19a458254b7992219ac57454b38336067c07c80b4a9632b9c31b8b32a95f12dc95543d3803200bc1e954878e4a521aa56d4ad0cd219ac57654ad995619dc58f52c9a5fe1462690cce50a8e317a630c54b19c9315e2c8858b1a41150616583548a6b123c2e2452f8196036425745298a524b2462b852e8a5314d42a0852898b3162466b4535999a338c29a8c588a8314ac2a08c60a953)))) (q (q (ReplayFast.packedGroup 6 0x359e31786411acd586e3238d5c92c325840735619847240cab0bc2c30d41585601483d48ae716342b94fbb9f7615ac7db41738ac605ca93ed27d048a49021c4c38907a926be20e89aea9331214a4c5611802e5842191c2f1064556de0e28170a0c7072409b4ef7a0c656dc77b5613810201fc8015611805a0f52b07c1391fbd18560818614a8c303fca30560d83924b1ab05d17d0462045c0708130ac1308c40708136ac0f0984b02c1bb0335123609b8135019e005c03a438b891a0e2c0af560383ba074c51c5601abfe30fc0e98a48abff07740e88a8cabfb0adc1d692d0abf7120c2e655f98cfa0a4aafbc2c1046157d60e38136abe715142cc94a69beb16b46fa476b8ed649daaf8c59504e15476381951c89b7166409084daabdf178c1fa86229d3f18f433686ef1d3e1b1c36293dcabdb1cac2d083daaa33204ca8c540fa81e136a591c6e90dba1472584cb090a7e2c8aaf5c54b0a8a2bfaaf4c4c70a3d579e2c7944586561eca9c9c2df0f3b1d341ba418d85e21654195818d066a1e749ea8322a6371cac98d52efa726196a964d2ef2591383e2318e0e9ab30cac7264cc59ab219cc66240a186fe11e402d8083035a096ca2c806527664eec21f944502ba02828d4c67b0d060b9a8bed331045d44d623c837f07c10d961b28746912306d444843ab86f6101426983aaa0c7051409f9062a1e745f48bc84f921d13d1e2ce8f46a12b1a047f8506d80be46a48799095027e41b2879c13b028a43ca7cdd117226a3e6aaf2c5930b99578e178830aa5034a0423094a4abc30f0c92b52f3a5e6097aaefc13b02723d42aeec2ef0ec93aa6754870aabb70bc419a830aabb319f43a682df0d81575e0969100abab21ec4099214aba704a418755d18cf255e61e18ff09d131624744556b815e55e29bac68326e93fce3338ff29bc719fc6f14da98b2636a2956c5a125593b0e340956a9c2b167470a4b0d8e563b0c58692ff001904a602b81288fbb011c3ee544d8dde513274cc6ef1d31573e16892beab9b0bd417d55cb820e5032ae4c20d0be936d66da870c8f3f163c25b812109b21e7c0c55381814a4e02ae3c0e101c61a82139c087010a09caae2c085011611d2a65c0870116160a7d8c4171f62532c7e455c3a4f61472ab9c087010a032c06a9572a7cb0fdc34b93e4ab830b0436055bf8db61b7408e55bd81ee02d2addc5df077617e2000c0ef000156de0a281391e2556b62a5854d1289567e9b6800c8c2f185c375559b890a12a221ac3cf2b3d0d4e1a9821b086a5612891c5932245563625e84c1068d560e227800caad7178410a85faa9fb1a6413254a181a236029f9c1b9068d4e2eade8c4ca52b06f40cc5225a3aa3f2411a9216a4370a5c14c82d904c946e610f95ac9917152c645427784a209da844d0891e86486c77c4b8d8b922e342284e098e521c946074adf8b122cea1a9c43515be0d4c0cf8e090341410e1dd84bf09cd40ee382938aa04b40946718593192940962c88597195d2fbe33c85fa84e7032c06a94a084db56346728597196109ae045929484d309a4912904304da46fa134c26b04d209cc81d426ba04a09ac8dc45698b9200345f785689d5f3abcacb8580a73b032c06b82e4a55b05b4ab5448f81ca123a56fd2ad0b4e1d0c33c8adf020e566a9b2c6791b9d4d460248076a55b19e456f85a70b4a16843a183532b36373c0679469260a406a718c0cf29f9373eacd8dc788821b026bec4412b35316e165824c979b0bd480d4adf886a169c56f4bc781c24d925dbc32715952b7e0848bb689eb11045e6448f81a60b9221ac74d069e0d4c33c86a7091e16943a3872b15be099c16f8dff26ee0a5410e8215001a515413284f5277201dc21992ff1c2612149ce829b0ec20d1c2e484370efe170c2408e0327e610d416a4adf8e9a19e42d287470e561b840d081e303c201e42288adf0b922e340068dc728792e369a88dcf04d6171a56fc2db26da38c4006448f8e9a0d4c33c95ab171a1d1c10d81a103c21584247809f0eae17242288adf04d6171c0fec1fd04c5123e39586d70dc21dcc17182db26da00343ab92ff1afa14a42478518971b56ac1a986790b4e4ab40f18bc705be085414a8b8d04c92f1e95681e30b4e2f1c33c874d2b352f1e95685612b56027c0f085a70b42161c1b39487178e0bec17a95b6978f2b7cac1854518b62f1aadbc13129bf3e6485d813b22294ab669094de98b70ca4376820d058e316ca5b825125592f1e5e38be0a9bf56ac1a9821f00ee15840cc8d8921e14f460688b8ca573070c1a35295870a00c25e3c53d178d43c687890931e0604fc8354dff85be0a621a9c3530e9a4a5433c85a50e8e1b8437184e729be0bf41e48dfea52b0d4c3a690070cf256ac025821b252a078c0f081970ac202d43a3875725721b5c371872b0a520beca80835f067a003401693d0a52b086c025874d0cf24a543a385670ac21d5c3a686790e8e051c27952958e9a169c05a80d1019e03ec94a55ab8cf2568a6ffc21b1bfd43c67a68f1f028a43c27a6c13902763d32abac74d05be0a4c1ba94b1857609925f7d35117dd096632c8258a69300bc015872b068e4d240718c17a7860032284c39108910d4e28483530b4a139c27484bb0abd150619685408aaf3e64919823923f514d629a858286a734841a99575182e1424a3486792b6a) (q (ReplayFast.packedGroup 6 0x13e4153876722690cde752825301ae03541a58245047a007406c80cb12c2022c27b920521f6480c8f3856b09f2103c17589412a3e25da12ac0d701aa0d2c044808723c2482427b914e84a7077c759869e82f308f41228243235505664918065047a27440ac805501b2035c06a801d0196022c0428089010e258475281df23f240ac8a391f723b643e4075803508f20dfc12a82530d71056649b815913a20194122823d00aa035c065808b010a01ec04480270692248c0bc82e511b209448ec9223244240d490f822d081e11e41bf80eb06720cdc30193a082f30354042808702f235d40cc434981ae03541a44179810a022414a86810cfa23f20acc92313a2019411e80d7004e4d7445e806500aa035c06a808500f6021c3fa815902f211e41bf875f04a6095448381df068624dc19a902d229203ac01a81568ebf02140448087228a409c0c1909c82f3022c0428087206205e48a64159810a021c817914b030642920abc15702b21d7a3fac0550116021403d8089010e47e4815914723ee476c075803502ae056423c837f04a609543af43e5922a09444ca417d8c123efa050ce0520e605f4048c1832025019603280910142036406b80d5003a032c1f2825d1fee2584222c6a10c410f9674b939c814302440508e9700c9028606b80cb0d3e0b9204bd00d20f5024604880650116021403d8089010e11145e983e51136241c4e889371d4a248c3fa83351e5e3de47718fa31f0e3c5c129825104aa03bc23c837f035a04440508b4b0ebe10e49c4809702c5200e2ca936e87cb01945e987b9139a035c06c86a5004e08b41f289488f73036406b93950f7219e435047f58112021c7bd897f1e610f9630483e48f731774380862326824bc23a9c8b50c762292222c085011209743408294887f0214043819911f622c44b5891880cb2f4c03241659ed608dc7ad406580ca1d4c0b283e581ae009c11680d50112021c7b28f29069a13dc7b541658c122732094c0d901ae48b2032c09100c9024e1bf8479080e115495a83e28123035c06a834c80cb1d4c02d808b010a01ec01480150112021c4f38ea5088a04a46cb80931e123b5c7888f211e3a15ac23f837f00ca217421f8f2508a61154b2b8f1908520f52032c2a70ad60c74401880100ca1ee49c4825b0ef20594048800b10bd0de606c949681273a942228603010a022404380931dd23cdc7c0831d054e0de43f893791c9e060c782437981163f0c1bf8479010e3cdc0428ee900b6036406a80cb005200541f18403080e3ecc1ea8453095e3c14b22803d03da21a47a740938c06022c01480150112021c23f84f901263ccc7be831d06f20f9c1f2837b08063ebc1eb93b113150de6043808b1e6602143f8937906f2393a049c603010a021c42987f126f21fd40498ed9063a04443bc47f590a61fd43eb84f908fe06cc0448087298a3caa049c60310a64e7c23f81b300b6036406b807b010e0a9c04993a301de3cb44b494270c411116301808b010a01ec04480871dc63e8c7978f7902523c5c0498fa68253022c06c8029182e035406580870192170c2e287430b3e0c6c2544093835a04441bf847909f215ac6c98853088a1fc49bc94750ef2058c21f825304aa024c04b81289207035401281310c82191c49a89031242252c19a831b1e2e04b44c148fd91fa26da46bc8d7139e094449048fd8c8227623a9c8fd0ea6279a4bfc31d1f411d4e0438f3101123dec0458fb70ea6036406b80d50e0226c40ef80d7004e4d747b680871e6202247bd80d5004a04c41a18f1b1f420c7475c48fd92fe23f24d8c71b0e861d2435080c90b023efc7dd8659132925fe06c80d7004e1a9411689499f7e181c7b648fd938e26c406a80250c8e19044a489c32a3e04cc4bf8f1b025a23f2b2bc0d901ae1a843be86a49bb719fc6ed56558cfe17e277ec67d07b5378e2d183c91dfa378aadbc7250cd2166c3d94d9d805a13246ce95b70af951aea358ff2aca729bc2c88a8aaca32a0c2ca8d22ac9f0edc2238d8cac9b178410a8de2ac971c9433294a6ac930cc42ca87b2ac8f10f41bb56459fee0972733c66d1ccd4d7e9af85ec9b3303f42368d98aa23199ca884db58df236d2b21c54b19b90eae34c86c0808301041d5564184a20c92a3ec6fd28f94fc6afb93330d81093e1938335251e0d5412793f0ac7f0b44b1ec3352c771ca419392beaadb55b46045639857e4cecb1bd35d040a0be2b1ac21125f509de19482769be337c49aa489580322252b19c02f26b958c617982f8ac5f0b9cb16c68104364bc2af1c6810bf546ce2d183c909c13d8611395e291ef46cc47b8f60a36746cc11c8235238146ce8d9823f23dd15a639e82930ad14c2e37b85ad261556f602295bcac57305c1c2800ca1cb12e4872501f8df2407ab14c67f0c014cde25d9336ab97022415e95caac4f061c0be9000ac4b111c1ca5623857a0992b10c6fd044e576ab0fc48707fd1dbe94783350edd46ee8dd91c7246a08cc8ff51bba376090411b91e4a37746ec11d91aca273168c27450938742097a80cc6f10b321eca805d00b030605f480c500ba016061c89c507ba0f63f92839d0731fb141f600d80749fd33fa483e817f2125587683c817f211941ee847817f20f541ce839817f2105359eb0e8d66811f07dc047561d8c7219143258d509acf359c6ae86351aa5) (ReplayFast.packedGroup 6 0x640fd92d71daa24747eb490392064d7249ac28105d124c696b8ed4925f4d740158134925b1f647f6809f1fae090473c8fdc91af109483e92c48fb33f647f688f70d27235c7ee42b98c060ae47ed82b31fba0b047f7805705363a143ec86930d563fb2005c1b300ae0c1400493a30f8a4fdc00582288013001c00491b692530a6c15982b51fb23f840fb8305124308a43d59058923b090c7f649198206245e76a8915848a3fb2489c05d0202039a152c081054e4e8a14fc29f054a3f74a448fda92230e1c722490781a2034c351490383f6081417e48fd9fae09047ee48fb80924b6247bc23b1fd923d622e949891cf3fb446bc237087a3f5a46ac60b06f612041f348d38a8a152c66d48d1848a233e11f91d49197311c6068335175123165d28c43066a301a286c50d0a0a1baa45ccadb156e0cd456548b7a5322e9245acc2f187e14f462648b3828605240a5905a916318e459948afabd62c221ecc5a12b61081e017820717de0f62456c37b1c7d22a60dd81b90239229e197859521d5200e1978802914b22848e391ff046a3e72450c8a1047a08dc7ac48a1a35a090c7b4489f913e2284770823b1db9228611e82452051227e82296191dd5226eab395868d1f1a3c8aa8f50913308dc11e8f6290d321a48af823d1e7521a612182371e791dde37382f705e60bd41ca805100611d7e2e190d901cd160688285811e0e08e485545818b0208ec77a417991ee1ddc0bc875f11ee1ddc0bc8f5690a7214c5338543149d214e29b852d149920ae0a48eda8feb2e045f68335185d1eee5f98b8b066a30ca3bbc8f70482090c11b8f668ebf08ec7a9475398420264520456f8e522f3a27bc66929350d2625d945e82231bb495f40d78b263932064c4b50a56136200ec3490222032400e8e970c96035a1f2c67f0ea50446064811086f312dc1a1c12109b1035e0428087033222e446b8ec881930d240428087033203241a489df1252035c06a8343127e3a4a064c01d069203241f28ed3114222a41938545113e0cd41bc937c887f4a6498a928e87cb277c4518ec9121e0f9474b893104a2232a1f2c90f087e1fd4128893081930d243bb84f707ca1d7c21f87f5019222b445088b1114e22dc12883290872379a21fc01d1fee10fa064c7f50ade03244c789190f7626ca3fac01d0c8a234a3afc4f707ca00742b7875f06920074322808b010e263c48c89b302ba074421c913c8f7709443dc43e589ee0d2474b83e5118a0d2404580870f762be446a88c90872057489e81d311a11eee1a4808b010a1eec3fa80991056247421c901d03a6245a415c349010a021c0ae82511ffa074c4d147f5922609444aa47bb8112021c3dc891302ba44cc0e989508f73022c0428089010e026481c90030872057448e43e5810a0224456894f119e02641f2901503a6263227bc01d093e13dc327894089ef007424f87b92b5a19ec1a48709010e1eec452891103a6057489f85610ea613da3ddc64f003919263248fe88f73007432789448eef02142c387b90eee06844568589115d1ee604280871da606643dc85990b2a258a3dcc8a90b2222ba3bbc5950b1e26323afc64511611d4e2d183c92b891ae61e193368adf0074322895289ef00743228946887f1914497434981aa032c4ef81ec82230074064864b13690326322801d803a279a050c4390cd220ac2b7401d802a009400e80d9005204440af80270eee0c6c27b80d701aa154c3a5873b0112032c0f5808b2a3e021c3a180c9069208b496b843f139a18d40508f8d11ae26947bf85cb1e7d13de3a583388223032c08880d5069607b44b243398e8609ca088c0d701aa0d2c013935d0222005419c80cb00ea07ac042808701423b6c462443f8196035c175802501aa021404480271d2e0a543a0813126ba0d0c21f80a11205044600a8339019601d41a580d503d60364014801d07f213dc25780d701aa0d0c013935d004a04c43be85070142022c04280871e023bbc7788ed51dda3c1477d847b01da05fc02b81111af1160611e8245213d13de06a80cb03d60224764908511460de60ee88ae86730ce41a5c3111d650ce600e83f108460ce2050c23d01410d268a180d701960bac45983da86731c0406c80d701aa032c0458015004e021c38c877d0b8a1d0c17592d70b024d747c6897313150cde34192b684ab1b74373861c84a709dc128957f0f7505663388e5c825302140448eca80cb04ec85c401d80ca00740ac40a181aa032c0f28085010e028406b80d506863a9445188a1113e0cd487d813b2145007612980d701aa0d2c00e80d9019625840458027010e3a9412a837911320cdc4e6929f0f7204a42c187490b4217140f5831b087e191c473891112d6229219bc3791d4a035c06a834b003a036406589610116021c301863b066e160c3a185a10b8a07ac18d88e7122225ac3a9433786f2036406a84c30b890956122823d003a035406c80cb01ae2584129808b004e021c12a8dd10b0a1ba494f86a5139a18bc19b91f10c0a47a219bc0d5019607ac75280d70696007406c896105ca37b421f425584a6007406a80d90196035c4b0823d04aa0d2c0458089010e0cdc8a291df23ba15ac48a892d066a23d219bc253003a035406c80cb01ae258411e82551d4a021c1a58d9700aa022c042807b066e45348a5900121ba452423d840f01d6))) (q (ReplayFast.packedGroup 6 0x14c429e8c2880130164004891680b33f7402c8fec81d30ac449a40c1a8aa502c14b405980123b5411e82431fb2502c7eb4009801203047ee4009820600247f78fed003a0174349848b00b103060048fef1fda007402e8693001d02f602492d680b3039c160894e80133fb400486030c0a3f9408188d680131f640048fed26664bdc47e4009a8063f942408fed26723f8c203837b07c64e7c02d8685003a24b47ea805d00121a4c3108059008e07ec01885e30d3a3f44a0594552676069c7ee8fdb1fc224dc15240598d0a500c31094551fda4ce47eb894728063f942408fe3080e0dec1f187f12766040c00e86931fb623f40fa937b0566121424e8fe705d2099c12c4057881e38fa007c10912a100261c58fe5001e3f4c004847f08f23fac4ba8fe6801300247f58057001e3f4c00f80c102c623dc7ec405780ae058c7ec838b1fca01647e8829b017a03a47f7860b001606b47f040bd81ca015c0b18fd900123fac1c58fe500b23f4408580bd126e3f742da82b7056204bc7f78fdb0f1a182c48e40e980ae058c7ec80591fa20a6c08582c3057a3f847ed81b3060a390202bc1631fb200247f5838b1fca1a4c2758057126e03a47ee80e50b6a0adc15885bf1fde3f6c30590371c76044a02bc0591fa213ac0048feb003e009402b81a71faa36540728ecc80af058c7ec80571fc2059c0d6c2b50551059e0b18fd91fbe015c7f0869311ee1de202bc0591fa2058c7ec830500ae058c7ec80091fd6003c7e9801f11ee030612b8fdc80af015c7ee80d102c63f6400b80c080af058c7ec838b1fca01647e8805705360adc1588fef1fb6182c0409353206d058e308861305663f7449b80591fa20afc7f081b30571044e0078fd307163f942b1857910ba3f9a074c01f004a1a4c0748758801300247ec81131fba24dc02c8fd1036a00ac11782b926b9002602c8fd100120c140d68fe0801323dc7ee838b1fca058c7f7860b02ce01647e881b509f20a6c085861700121f120d6c8f71fba0e2c7f281631fde182c0b3869303e5059e1c58fe500b23f4408582b1056a3f6c7f08305093222420b1c8f71fba01647e881b507163f9427c829b02161a4c15b81d502c61f140b383051faa0d8c7f04163805602040b1416791ee3f7415b81d500b23f440da838b1fca13e414d810b0f8a583c18289551fc1003e23e8fd90552003c7f7801f004a1a4c15b891b001e122c7f7400f88fa3f64154800f01ca0e2c7f2847d1fb2182c02c8fd1035a042c34982b1056a3f6c7f081f712520c74182892109d621547f587a726f245ac0b3400f87163f9423e8fd90c1601647e88693001e24dc30b8fdd060a3f840f9d1131fbd003e23e8fd9055201647e8847d1fb2003c7ef830512a63f82007c38b1fca120402c8fd1035a0a6c03f805704b61fdca14935708fa3f64305822911ee003c0f98fdd07c63f5c201806f0ee63b5230bc38b1fca01647e8810b003e009434980e901ce12242428feb1b263f9a23ec47d0c2700ac117447d80b20e2c0aa847d0582184223ed5bf04aa1874372811c871701647e8838b0c263f647ef83051fc2185c76a86930c3611f43bcd1131fb911f630b847c8c370ad44a546138c2e3b5401587990c25185e212801700ed16d602c8fd1003e0094349878902123f849bd83051fb10e2e24380170b6a0e2c03b8ed487170e2c309c9151fb916d602c8612871701647e8810b005a0e2c15982b505623f647f08fdb0b6a184e21184251caa3b522dac3f907f613ac301902109331eac81b438b804a1a4c3cb411385661842060c2391261016602c81131fba0acc7ec88e701823b52089c91700b203445ef4059804a007c349811301ce01647f086111fb223dc7ee8fdf06ba2382089c0d300b23f843088fd901822fd476a40c1847a3fb202cc1131fa6042c01580c100b24e241c5849709223fac7f38779063a058a1c5c6111fb200947f68693047608f47ee89131da9016606081131fa606bc03f829b0c223f6402c81d51696009400f869308ee0e2c073447d84723b521c5c10912323f720eac01f004a1a4c074940c8183044c7e981af0216007c012802b0d263fbc1c580e901ce121c24484851fca3fac7f3856b0182200442e816384ca3f6a060c4891fd612147f3856b01824e243eb81630b6a05ec0ea92f91fa90e2e7f781131fa606bc3088fd900b201fc14d861307162d2c9d187d7273e11f427584991fca23547358fe308064d4476a840f1fd9126627581131fa600b400f80250d26145c7f5885b0ac615ac7f38d0b09324b3a23ec693026d0e2e08a81130906120423e8feb1fca3f9c981838a8c271a4c3098705026d184e7f781131fa606bc3088fd900b2045c08a80170056368c37585dd04ca3f6c0fb831d0c26217c13382211fae0844603461380fe0a6c08587b727664e24a2c8167090211f42b18fe525fe3f9a14fc6130c361baa14dc29f05361846015935c855b184430b429f803e3f641568fef0d26122c14f4921855a13e4305892092ab0b0c4a9c6932225254615b940c855323dc7ee4259855209624a3c10300f124769ab90368d2724747ec89471daa3fb43498fed123a253e11d8fd8928f251c7f6494b84723f724a4c0e3019e12ba4a3c91d047a3f624a2c6bb095d1dbe193876e92830824132493781ea03cc7ea892d1da9247606780e126ba) (q (ReplayFast.packedGroup 6 0x75c05f480b8e520bc4438480390ce20fca3e47fd8e960c444af476780b61d9a3fdc53124ed1fe629382b68fa73214636853118c91e76988879c8df718fc31e8c848d1b06842d091868cbb199cab0465b8e96553a321c3bf2c5118de31b89ed064e27aa31bc32d065228722e8c331065e2b4a2d8c33106562b222d7c0632a4d12c63788df888af0e3c1fc43d3805600bc1e98ddb07ad106e394944488330cd460d43998096067a190c0cb01aa07aa125c65d0fa60c820c5c6730cd2356a0c4cdc504360e2a0c0c32b1bc2062a076c59d0b4606040c4824b073203b421c8d310aa2341a076c5a30302092c076859d083234742a783e7287a35340e98c8500de18547a544198312168c0c0824b073219a4076859d0aa2149420c874306220bec36e871a883334440e9948703d230cc401943d1c650e6666585511939092e07685a30b3a14941258ca5196212e42d681d316e64c3441088391be9092e2ce8189030203b412583990872106c20c8d4c8837155463684198b5a074c7434399aa5e34c2125c18909d603b42ce85a30b0e1494201824b0732348c69581d307be2e3c0968e312c3e04dc87783e7a5f221aa1ccc43909720e642d68d4307ce15d40ae8c0287cf0f7c41487f900de18ec20c43998972439441487cf104220dc37d932d1a85092e0c480ed09be168c2ce85870e8a19a42928ff10496563c69d83a108ae176440588090c8e424a125c1d30496349c2ec83a100de191c20d87fd04bd092e21c85ad27064a320c4c18101da16742928d471a5a35c42a88d1903a616b42e888370f9e1e540ae8c0e830303b42ce94870b46161c37681811a8e274c6638d2d13ae074c1258837181e579c33994950312356a125c5250ba5060607685a303020f9c1cc8525263a16742d1948707ce3294376887b10fa092c65d86672bce2f72125c5a312ba25642ce94870b0e092c3d2818929290f9e21c859d0a4a2e3c2ce85870b46563c0e98185a57625ec44141818b3a168c0768181030a19a4a4385870a4a0f9c636854f1a221bdca53832b18050f9e2ce80ed0302521c2ce85a3030a19a42c3852503a60f9c258854f225e1bb472644b18a4a19a425886f916c513f63228c768963161c42a8bce87cf074c334859d0b0e1bdc744885517ed06166528cb118aa153c64e81d31d1106062ce94870b4606044ac895d030a199ca4a8189197506162d184df0b0e14940c28cbb0c860e646d983a386562f721ccc6f916e506162d1859d194a1bb42c38745030a092c3da8db3105a1b242ba815d17b9092e2d1895d12b20cc40c48af8830b18dc2fc85dd19810606376859d290e161c2928669030a06041258d270732074c72643998b3a26744d0833103122c620c2c6690309092e33488e6830b26b44d48587030a115c22c83a1013234ec5928189843623520c2c80b10fa539a0c0c59d290e161c292864f0cd21bb40c08459030a1b243858db3110606244bd41858cd20614726817f293506160c481850ba620d495541818cd21bb44058807101a21f4412883b0f521c2c2e981810d924aaa076c59d290e168c2c38a6515322a0c334843911fa2a740768a8f0bb2092c52a86430742203a125c5a314ca16745418439151a161c292854f11ed03b647e8a9d0b4629942ce8a8308722a342c3874501da29542a7957914ee2a5425c85ad0bb613f405040ed91fa2a7437685a314ca167454184390cd222fc4618a8d09be161c3a285251676193c25885b10b5e01bc388939910f6220444187e910ae1ebc3fd883d08ae116420c85d307320e8c07681dd04962a541f385dd0fe217fc9dd88d70135092e6d385db0cb61984346860b04de0b5412548fd8b4629942ce8a8308722a342c385250aa223de59d8a7691cf190c1d085d9101f203c84948d78b4629942ce8a830872137c2c38745080608345418a8d11ae2a747f88551152a216c2de8a770c7601bc2d68fcc91af2a3429286ed2536193c9cc887b11021fa43d7845904ea54a246ac745086a56d244cc9910e35224626584c9257918cead08c170dd5058e0b186331122190c31b8d50912318cc6ae85e90c66556227ec5310dee12e494685ad105221f4410870b0c0a13f242fc53d1b651d9e45684810ecd217601580170441216e023807690ab1ca419594a69067168ca894801900248748eb82351f9d200644c8f75048646d23fbd1b1047a3d7a3ecc33503a236d2123c7af048d17f675e85fc8f8b0e9c12f47b78d964ac23d5c5dd29a91e9e0e888328f13178c1fa861c8ef3494c915831d22b11dce1f890ac8eb331a434ec49f194912c62c48ddf0b9a1b2425846178c4a185c2a2854b19991a4e2428463089918ae2a296428c371d041b846178c4a343c312853f19a5184e69d866d1a951846a6f861120ca052478a4611828604f477c45b585be0dc2089c061022515e625d91b289330bd46f6447d877a44e21f1c3c309ca1b9492b438b8d0217fa1b1c3972b910c162af84e2857316942718429254d0ade25a83a70b2e135a154c3bd0abd0a96196944c8537191469d4259802e52ca12bc21905f9094eb2985990b2a338a114c03125260edc95341f798ae316467141f38e861d0423a80b181fa02c20eac7270de2538a0dac6710d0e176c12941b3858639ca0d6c7430341059e0e1929482c739a43158f491901044e0fd891080b3) (ReplayFast.packedGroup 6 0x18449282271cf62722492c81300c6017c78a947d13921c1429184b31016249278ac06100ba1b3c36884d9061e04e409d8f3c928b26a472985250b56278c48486f9128a25ba19dc67b1ba50896178822506760c2a729c9a91ca6152c29f896c9e2315140908cb89e130b9402f805d1e1124ee02f805d12763c7a784c36721e1195631786549e0b14b490a4eff80be04b4090906a9bdf16746f74ee9aa2e42d2729c05f00ba43c249dc06100be394c88542e581ba033449d82e51dfd24ee77f80db1aea3c247748f05135224ec16388a711813c1606e8eff01b63c146ba8f091e2a508433e801f1e220664af683469e2b018402e823590d2458c7a8823522e13c4606e8eff01b635d400f9585284206840cc85a1068d3c2649d81dd13513c1606e80cd05d63bfa780c05f00ba04e40a28f22830f1a3c0c3889e9dff24ec06d80cd00c201744d481ed03ba1a3a77cc05f00ba3e3c09d910e9dc31644a7b41258ab6133409246318c623b82777c56308913bb637484e69dd702d40cc4d7f8d0235fa064c0c911393ba602f805d11663b8e785813d1de13b8637a86650d0e24a276ec0af0d060a6276ac4f922151f963f2835892d719cc4b5476b8a561dac2cc8ed49db319cc2eb92f29daf4aa495347c78cce1f1a76ac52b2429354e11f8f6e8f0712f43c14c7b86520cac5014c7598ea354c3238c7a98eb18ec3178c749d971b9c36e86e30dd2188ca7f82549b0f013c6c34ec986520cac4f74a07953e0cc45034eb98cfe0f242d18efe9d270efcb2a4e1d8786155438c87410e863872744d3f1044e3dca431c62f25151ac641c88630d613a1e2d284e89d0b1b6436d85551bb903262cc8121019139e61178e778bc207ec2fd4afb95f62c3c2958afe9903515414847c3810e4dca13bc7c304ed31ce64086451ff6193c6394c819cee586c6404e778c823fea739c07d0106403a410c64b104139aea5a8b3c97df1bdc5f74e698e12185a72ed29309cd396e1bd848089e313c427792428903016c24093a083030cac0c04e558e561bac265c4cb099200c26bcc6e51af1393e8d3919f0c1645c2725d39101ca3882032c0651f253576a688d44995b357453085951959382e3768e0a9c8b132c08e4cb398a2323c1d28cb299f733ec5194e418b5a31926cecd9d25c538fe261851c82c7058c92c4abd86622af2633ccff0a7e35320e3c0e1019e071c0dd8c67178d38ce71981989c7706640d085a1257138ce83081c09c4304242574a6794ce51e489a45098d0214247618ec09973165c1d390990f892cae36e86e70c3d2bde57b8cb90cee2caa57bc6750ce62bda70dc66f0f591e7e0e9853f0f3d383e377866d0835381619a8c052c4137fe0bb93672752046c01680e307f6148a40ac6ef2a2107560e29366830312dc0ae872903aa20542e581809bf3122c2574df1802a58526f0c6f50c721c326efc645151d37262ed947c9b6f3bec0a190669b4f05047764da38cde19b465d45098a1217e26ced27b253914266e2821d0c01060e96785090a3d00060c1800099f733ec5244d978b2a4fd26c9c33510d935e608e89c49abb164c2cd8a889a9335cc1688c4c9a0b29c42ca8ce499f70cd450d4c8ba12e577c87a4c599b164c3c0b84c5799fa16446a54c3b8a8a322a614d2d708612fd66a4853f19f50a9e15582a723b525ce4b98c3b03a22a1a51aca3503ba2942104c6e70dba1b8c374820928aa588c30f4bef8df22e2a5efc5a316992f4e37f8bb2924319cc4904917820e245a1bcc58b06f103b62d280ec971b0c44ab94b3b8b3a593a586c4471b3909de3358276961316348724ac9837e07b24d2c02b134900060d7800094ef08e473b4a6788f24a824c1c423130516ee08485ba949f1a0c98d47898e0a1e22526c1bb279d29062d19542943b4ddc5c649e78b4638824efc2df2bf1276638295ee93af121470749d38a9e37aa4e7c67d1bfd27362ce8db6938f01f4b0941c183824d324e1c6d70dbe1a6c31184950e564bfcb0b800c90c31b7c36b861d0e7a1cec212861f0ec61cac24f844d001a386c1f885bd0eba1b04acf856707ba1dfc58694550b8e1964211875710c21592250c52d09411f7602e87dc936f19f4aba49b58cfa486a4d9c6672a0526c633993fc935b199ca2549a5802e34124d1c6732a0926862cb9536932b19c4a7249918ce253b24c7c13d1e9926362c98dc893170e0c1c684e69307121c435497f883a24e24bbc1c31c9522b620388ac91f306dc47c48298e9620a215fc2bf046125ce0e981dd148525ae2c983a70a7a37c24b4d3850e21229e0eb88a692cb1c0c2a8871892c719f46bf4961866a24c24aec6fd1ec125562348d0292a7169499b4951a1260e849fd494f8e024e5485692f105824d024a5c6f70a7a25162c89308926f122406785c4926b38bca1c94408d5f19bc357487185de21c2498c2f1214d24b637888149253396c38649218b2e50ca48ec3f10e0a12ec28c491b82423aa248cc5d728f9245e24581b2922b14e4aaa4913865e573a47ec59902424a8c06448f7872e51a2473c72b097a515c44945b58e9a16d23dfcd6b1ae61a1c6b845bb891625121ecc5bb07b109fe19880990b361efc13f48d78bca099245fc3bf24ad0af615e86a2907704b418748398c6a5422416c345249d20a618882f90dba1c72410c2d12469203e2eb87c4817f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c6e3a287430d8123f667788fd151d3c6629c854b1a213c5624384569b7319146dc4eff8e523bfa686c54b0a723432784c6e50c3d39160b68e449e031694a9e40d78cde035a356c6ad21d53be63928d5a9b73192c6af44c5898a26ea5dacfc9244a23443cc9248923702a41ea463d8a8a246a092cc8516c61be4092856f18ee29545da8c6d0b2a18f43338c7e8c7b191470541258c7a04943768bcf18ee2d8c63f86f90bb24c7443d880b0966169427383970c8a51aa31ec63d1df22d8c37c856f179e31dc62f8d2118da164498e887b11063bfc41e8ae71b724e4c16f874d0c8a097c62a8337015e4dda77fc32928993be65b18bcf183631b42a58ec1864e07749e2451b8986389cace85611b12148428d83f51c192aae05785a703391bee3958aaa8c7b32146398b630df218f437d856f18ee320c52a866d1c161654636463d98e62d8c31e85a50df63b042928de50fa53b0664186f918ee15bc336870b1b6621ec4228c771d7e31b42c4859318d2315425e93c9148219441b1897c96ab278c27147878e9e4ada37dcbb50c7a3afc2d28b630df22f3c63b86fb06522b9c6f683971cc631fa31ecc8518e6348431e8c77190619b42b78b6318be1be46d9859118d918f65da8c8518e62f3c5aa832918ee2d8c6418c5f15ce18f437c8c550e1621ec422878718fd2ed65e7832b14a92d562a28c5e9177169c45d46fb98ee1bec64144199d522d54754841917693aa65e7833516c53a7eb0880029cf719d4a0c4e71aa5a38ba423c251108d39762ca8e0a9cab013c4844c6f8c7231ba602cc0512c1394648484e29c9f294c2a58a509bdb139c08684c1097e086410980309bb758444884dc5837604da6cfc0d301c607926cac5a51be6138c260806094cf15ac533406180c2067a6c6c21312110d5e19a81dd06ae24c26bcc589261528966c4960693c71ba4a994863842238bc165884d0f62218a001c0031cb91f0e00187c293b7000c72a44cb8006132a4e4c0031af114260018508922f000c48b4977800625da448c00311210626001818887a7000c1e949c5800627124ddc0032a8d235600188d48c67000c319479d80061e724d4c003270d24460018910801f000c00741b3800606ca114c0030451268e0018dc48ebf000c3af477780061dda4cec0032b9509ae001826a932f000c8dc499180064f4a4c3c0032b4110d6001843492fb000cac8496f8006376a4b6c0031d8125ae001946692bf000c73849598006367a4a6c0031b29252e0018a24928b000c988493b80064af2492c0032581039e00180e68063000c018490980064a4a482c003253d23ce32288da8f0f3fcc97d8397041a1e1a478c32f03a20d6a31ec63d0e6e0e9c46d86c70d9223bc96648ed8d0638a212fc597074e25ac36386c911de097a46dc92126a923062a282e4917702bcab5819f0866522a455c6750cce2b9213bc27725f5227634180af052d1e1eab58edd02124f6235ec6f91c1509de13b884c8b7f273c9b8829485cb24849cb418586521e92092c54b18d9037e490886481b71f149d782b680c34fcc0d0405f800602bc76e82d905c2169c71c819f09361f0a02ec10526b5004e18882fe80070b9400983110006253406d82e500261d2c4af88f11d6625f4030805d217a017c7b480dd8276428206dc909025a004c1728eb31392017e030805f24fd033638e80c98dba0bea01ec5951d3d008e36286cd1d510086366912c803f086c3408ea680274f04011802113521fec441883d10f6204c29884eb002600f400f855b019a23cc47685a10191033602f812d222a3c2449d401f8b0e26a42d2859d003e22aa01ec7fb110620f443c881d0a6216b425c932d261a252c44e85a511d9008e01084eb002626a417280df01b6018402f805d120a04b401189970b7e16b4790911721fe08e4886836720d9008e4d4853309d616742d0896d0ab63bfc45d402193c6004c2c389a9130e24242a586f9257621ec4418813107a00842d58e51264224942a78e7b12de008c4ce85a1003e2302011c54b06f22394460839705fa169c1068959134626ec6f6925711b626444ed40218a96161c984401f83a6174a009c185007a037406f80cd00c20174452894500260ef4256401380be00f403082e500ba226c0118185114a004c01080dd04420a2c69480df01b6007c99b8ed70b8a05c47a390691f35037617280231c8e00f40c283c31bf60374066806100ba0ba444d410d9dda0bf2077c2fd0dd24a9a031c2fd0dd2138a01ecd8d030a0b9401180db019a018402f805d00260084031854f0d7a05e42c08e4f0442099c77c8f010d1e079c1b5817b118e227c01e80ef01361dd43c38125021a3c8c729c2392201393e17280231d725294723c74d063d36360c280630a9e061403180df01b6018402e86bd0852139c25e85bf20d23e3235ec2e500c6008c35e8d0280c7008c06f80cd00c6018402e843107860ef42568945177205e24a2c2e50e9a008c0098021260e088235ec0df01ba033400984290d7a391c94082e91b1a12b2492c06300be4c620c2c96f121226a42c889e30a9624940e68184825704ac0db8eb6924b394c2ad85251352018c03089452642278c484896f1cf6249434293d71392089c031806100be01747b99101027e393a73dd0b12ae1249694c8879263e2204418887b0b221be4376932100c6) (ReplayFast.packedGroup 6 0x1640b785a509fa54f45f795d1089632d47048aa1294e1914a2d4059853652fc27e9469076a05bc9d58059003a513c4d2893a9683309c19a8bdc95f732ec2cb8cee953f2a7c5b5859716e92ac65ca859116f52a7e2c9859116c929a661f8591185d0f661ec84c3255a51ea14dc0590536164479648b58c424f8454f42078dd255b2088cb9b0a7a2e0202cc207089638245a08a69116a3d5c02c8afb065a0b2c0888b9f15612d6ead78bb715b52d06103844b09fa1c2400e8b4128d252fc1da8fe09683382465a8b6f0df22a84a534207889605bc27e801d01a6081c33c849d28d252fc7a983b5041607848d2893a840f081c550cf2b0652377a54fc57d0db63c223cec1e106e90c2635d941d0c39081e704844b196a13f437687b310f6081a069c0d1019e034c0f1834d0f39081e2528b6f0df24c742928cdb0e0a0fc410383091b85081e2528206916b2f6414d420787e21c141848c090dca24143118019040e30a2448c891065a0c9c54f489196820ca4550444b893e13f21d5cc650b2a166c5b5416f89fa05bc1d595d1093e191465343ab82de13f424f8a5684ff16642cb8a5c82df05bc31b84fd16b64eaca4a816f1eae52fc10695d11c122fbc38488b5294e22bc7e982cb04fd05be5ad84fd2ba24eac00e94bf28d20f1c1da849d089619e42528f53042e1d341d58773130e3f5438492d702de156c30b85a90eae374a0b7c89102de56e42c24faf930e0bea5cfc3350fea14f46014ab18fea14f45cd48f9890623e245ac70916b21be445a94a6955f2e7c557866715612e7e3358675173d3d9632288c49bbf19146034b5b9bbe3ebc27e849f196a2d6c5b786f91eca529a7d7c3311e553d5617982fc9b8730243728c71a99e241248bc52519b61c141f8929d0c4501c678d8071122e0dda632ca0b0b262842543d485150d314e1d38c2698431c945d647738e0a1dca5ecc53d1e592dbe3228ba496b7191477c44fd89fa3eba423c2f1108d2cbe10d954d2bc52bc633b8669165d2b7665e8add16dd2b963428dc295bb2bc4610843f17b12a8e7e8829289fb319427e40f981f20a52504c21712111a5e2d2904300c6138c260893a89fb193c809869709fa51a41e7801d297e085c48486792b76261c3278fed15460e5c38483530bba1bb450486f918e214943e987051e79282638483530dda2822551caa315ba19a45724aa38cd619dc6294a098ade2a8c5048f5516b531c698e887b15c315bc6368a552c922b9a455c8ab15c219ac63850278d062d1a7f6c5dd1fd9408607e93f8943b28741ba4b698b36163c5b4501d94f6163452e501586622b52650c58f19413f8618989968d2f1a5c7f050138c96320a5e0cbc1064e0cb45634bc195b20ca45e0500f8cfe4c6a7fed5c7069929866a28c3d172e2c8421f8bfe8ed716642cb8a608d2f1a5c3278c5e8d2f13f434b8f5728d20e5c38483530c9e1daa7abd4bf042e51a4027801d0bba1c147fe8f57068a58ac37584c7122140362cc859115191a5e327869718bd3196b1684fc8d2f13f43279469072e1c241a986970ed731943b58a54a00726bc310469789fa19e4a5f874d042e0eaca349339009e177400e870513b21a5c7fe89db12764efc26386eb0ada4c04800c23b0b910eaea0583ab26b910fe128843e8d2f1a5c1fb86209ffb007476583f5130d2c56340821b0c0121fe2fb887e95fb545457e858b16293a2e1dc965485673a2c1594ffb8c7233ca7f7c6391661337602581a0997f17748568383291d2cc666e8b30995318e46548d630cd232fa7f6c3c92ca93fae48484e09fd3132c2be4cdd8cca19c45974ca98cca19bc65e4c8f991e32a42cb8cdc9fcf1c946b24ce19fce33842c98c929fcf1644a694fe58e4a35ba7f1c5450a9633827f0c64b0c9e320a7efc0e1019e0ba2159c22d05660a4a7eec10505d13f6e325863919e6164469f4b319ac619ac5984e4381a203942564df99c8637e27ecc63915293f5e71e86489fab00744b689a30bf114ae2958639191d14ae29585970c7232a2525c6391a8514ae31c8cdc84ff1bb429e852b149609fc64c4fd399ca14c466a405980b230c42958c2a94d352b429e94b694974f7c53449ef93de19dc525487f89ba1baa0e1c1c310fd3f469fc82949f873e6485d814523093efe42d93510c0138661e48e1923653eee2d68d429f6f576448b85b49b3b177c6ce4fb38946126c0734faf8c9e569a7d1c469063d333e29c9401199d3e6e196832f13f53c762cb94a6991f16442c98c8e977b2b5c1948bbc957316b455c45d38b2a174a55cc32f2be118de31b8f1d06560cc455c4f81805e006c1104c8d8b3632327bdcb33065230327bcc6450c723552699c6391a653d9e0f085a102d6066a1ecc4c307b13d962a5829a9ec318e43154f5f89c610a42734c6f8c8a193c6374f5993363ec27abc69707ee18727a9c74d003a25141d580e69e9b25141ba4f4983c6066a79fc59d0b79363612b8d8c9e7b1bac39f84e29e7703b42734f378c3e3cc631086e51e613cce37282b89e634d1c20e84e49e5f0cbcadb4f29893a3ca2796c64519dd336e79686452a96336a796c64528090c2600b830918510f0622783c1015a5272795c64516593ca625280e691fb23f47904f258c8a310a47ec64511f93c863228d148b0717140e285829e3f1b942714f1d865e18da27ec64f09f9)) (q (ReplayFast.packedGroup 6 0x189a58dd4872b652c0638283f10976153c6044a8786b62a1c1aa436386c63b5a267c6ed0bb2398c267876495cb2e5c2c88b7c887f30b45be8cf7160e10fc5f44add9d7e2b060778aa105f92a5e09d912a93771cac75884c313752a4e106946f0be92a1e0e88cfa94ff351c2c88cf894f733bc2c88d3a945359442c4858f151928262c4859514f528063748a410c7927ee5bb8591172126d658d85911601202635e8b908c7b4f244c345ed803e1ca436286cd0e4a28b431e8be687570eac53f858d14bd0eae2c7859b1945008600f8397077a00841d58ca70df2398ca428a870b3632aa27ecbef1c15008637687a51c16202436386f70df217b45c3401f89fa2cbc325801f004225ee60883291679245e9f68430920b027cb2348bb872e22ea3f6c7ed14520cc456047ed86520cac4fd44fd803e36e21eec5d507ba50c2264c4c9145e0ca450044c986560cc456343098a963422176c5e307d60ec426496248043192c01042d98ee6531ca644021803e13f401082d91e020c243f6802105b2169400f84fd003a0bb48088b27077a37b2176c4fd003e008416c87ed0b4a54f46868b6b122e25ec39294a7224616245b783bd1bde0bb23f6c01d00420b6427e83c30a5703bc953821f14111466016813485b3008400f82d91526146448b86f90e4a15144bd8591257614aca538b27015e3702295c9170e4a007c28c86f920223c745b742ed8c8a349216cc01f09fa0b649d58fe319c2007c5bd962d1fca529c00f8fe509fa1bb436386f906122eac5598b4f15ca5322144c28905d90b6600f8ffb05b214ac2a286f90e4a2dec7ed94a6871b046c49d80c1805e0e34482402195ba008400f84fd078617f410b821f003a24244da87ed0a9e0c242928b7b0182529c392852a936b161c27347ed87861392295c01f0c72358a060c4fd078617f410f801d042e24245bd801f0bba4eac6ee8cad0a4a26d2010cadd16f6007c27e955d004229b454b852b0a8a1c949d580c1294d008600f955d15ba2dec3f68ffb0b32151409095f300424c723f6cadd16f6007c27e93ab1712240c3f64b89803e0304aae89b492071dcca6482c112052dee00f84fd16f632a47f7821b0c852dee9d5962d15e50086010887a96df191465b4b6b8c8a344a56ec01f0c8a357a48ec54f12392a4e3228cea942f285c54b8a01148a4cbc5174a4b803a23f23d5c21f0f5526d67f294a692f7191469b4917803e19146ab48fd9d960fac4c3452b8c9614aa430d01d0b3632823f6c5390a8a33421d7c67f1c31004600887ed075d1dae2c48a5a81831dac060482da9921dcc3c4c2c10eb514ae31c8a928a3319145d0444b8a722e1a184c6f70df22e2216cc639174d0306649859b14d9007e27e801d00b2007c06085a51bda0f141d9897d042610a44c840c189fa016406084a5093a2b7406088fd00b105be2a78de882270f0ca5e40c1803e016427e801d018216947998ded05720f141d9841d0db61b8437484c112fa044c31140c180b213f4252849f003e19f40b782d90d760c24430820904ae02cc0608f37268e400c36d84e484131ba436e8161165505be252849f0cfa2a8ca2a820904ae02cc14c821329fa3cdc3828f1b1e6218849a3861f135e556a00fc44b003e016427e849d0a561464aec81d9295650d47b089df263a4e4c10d8883039a25ec0b7451980b216fc7bc801f89fa127402c962d003e19f427e801d094a146416f95d91ea61a640f08b7b27260ccc200894b122e2dbc6ef82f11d6e04b4790870507e2292c311451989fa0164b168519061220b228cc059003e13f425289b5043258b400e851901ce1a64a0887890a4a336c1f88c288f13129400e80e70d323d941a28b9316d63ebc3c48bbc98531e24ab14bbd84462fbc98e8879263e2dbc79295db1bbd2e4e9a38b93246d146627e801f00b258b44da82131eca0d145de80e126ba149466d89170e0a0fc40e489050a312ef602c821301c24d7410c8709003a2dac7d7924f13b2156a4dac05909fa1c2400e955105e63b2c4da83eb0152261a184c70507e20c2200fc4fd094a007a47ec5bf1ef1007e27e849d003d16fe384924a803f0164384801f0b7e23f2416c7090626336c2ad882c972718849a38425048a3e925bdd45526ba084c14945bf80b21c242df801fac5a007c56e83128b7f16fc7bc4add803a2e4caec45bf80b213f438483f11d9654cc1f88ecb0cfa0b7caec8699093e095c05985be905b3d944164ac3977a0cb41938ac294971b9429148b19fce2b74a534091a0e6589c048913087c70dc41b981e1128909fe13f88b080b313f41f18b7b17b2292ca4a826d1c1201647b08da50c723dea5ecd5e107861b949534bb78cd632f25cac6e705e60bd44b6925694972dec1f184fd0e1200742d38643117e1b7c2ef8e471fc122c66468a6a87c7292c27e8b7b07c614944584b938d4a50d40708b9494573e6c80a8a3e93fb28ac4fe832b158528ae19883291455292e5db88b180b213f47ec8a4b0b2a127c4584b79972614f45bc48b19fb22f6419888b097b352546d286391fcd2b765788adc976f01647b04b9f86622b2a5cac74d03ce3d325bdc0591ef10a6e017801b282505be3228d3280b313f40b780590b4a1c2400e829b0a4a127c5ba84e301a6278a5bace87041636525b5c70906252d9676b82fb15430f141d989868537) (q (ReplayFast.packedGroup 6 0x528c1848a73147219ac152858f00423854680430d80460c34313c54518c10c36011854b0a9a14e418686f90a4a007c376836302261c3443d86270436378c2848c4f1e5e2942313cc6d0df21c94313863715224fac35e8587194e51b499b46378e1a21ec3768a732b6e11f464c4627865e289a1b1c0230a96153429c830d0df2007c61883631831142610d83c303110d8e5488a37183a19a43928b891c150c36186801f0046044c2a287090a4a0c2c5f6430d8e12008c292830b0a8a30ba185c5a516a9044e37c870d10f24c7c19382f1066a0c340a08db48047008c5d6811306c6008c5b78626840b280417d411380460d8c089801f0df21c2c44287e7040a51042a081dd066a2ff2102cac51d822c7a089c7092496008c08982051ab619cc66380af0616351c00f8abc840b044c284802306c6007c10280af06162af46a3430b804633e2102c01f0df208141858d351df2217a185c01f0df21c2c441883d10f624844518caa840b337c0ee958917cd044e384802306c63afc102830b022619cc663450980460d8c00f86f90e16220c41e8b928227007c37c870b10f62114384831302260c2a21fcad318dd0d8e0118c48840b2804a99411386c60bfa011c01f087e1c4444287e7040a008c165854111e233ea011c01f0046044c102843f151227a445c87a6840b044c01187090626007c21f820505ce142416592348a13208455942058e1214243358aaf0cd2081455245098e4a007c384850915a62244ad98353093e2a7a284c725003e31bc55b832d04e627ecad9443f80462d62139c66b252d044e384924b0225081624f83528227007c011870906261c4443d884505fe083497d8ba48047081400f86f90e1622143f38023022609cc1688637150d044e0118205003e09cc38483130cca1be4385887b0e4a1bb40f4843f0226592461f443f932a27b2011c2050046007c37c870b110a1f9c43d87d104e610fc00f8a1703a21f6428445bf8bba0d22284d441158d10fe102802304e6212400f8725148a296448a8c3c86ab07441c542738b7e0d52102cad706aa008c3848313040a16fc173882100462f0421f420595ae0d54011801f0df21c2c44088310e120c4c2df82e7185220e42848ac32c96161c1398997124a00b46238705040a0fd4568c56118112b0e1898ac3040a1584a70806f1f32216cac242058ee60b6410282172aa1142638483130ab6142491982cd15a130ae194885e985330b45e08c2896ef1b742b0820680bb38e476e805d11392b5e1aa870906262b4e76b8ebf0776265a4f1c2970f020a62451c1dd11d5174642d82fe885b01e4803950a8047008c38483552496007c216832f0df21c2c44287e703a21e9ca2088b8885b10b4011870906aa492c00f8a8d03ba1be438588850fce5624a2089ea8047007c3848355085a008c9258709062617442b092588ba31c241898a490df21c2c0f488810f5e1c94089866b0662245460c806f0ba228dcad945d19bc60f2410694690492089c61c411395a6074c8c44023885a007c0118709062607a4aff918880470d543848313085a492c00f811311461c2418981e923121be4385887b03a617445698c2b0cd6008a451c8a30ea72e5417d41138226574424f821f25ee02e475d90470ea62b5a458c3bb130d10b61aa870906a61c241898355093e2d9492586f9085a085c00f92590ab60b6497b8ebb1586323c458442d8cf21c241898ea686ab319400f870906260d1446292528617007c37c87090e1622143f38883107a21e498f887b108a0c4c2d28ebf05fe54cc76b89e30432138c1a282ef130e0e5c21683b7118a2ddc7c9830b04720d52637c2ff1b0e3b5a632c6f90e120c4c00f870b10f6211400f92fb041a0bfa48ac5952b6514263848313122a142471e94611af52986648859319bd008e09085990046406252cc66b0cca2b6221fc7250df2007c530843f10be19ac52c8ac698531c9400f8ad914c219ac42f4c238dba081a5edc1371c7a5812246d12b026e12340dd8bd7a1a63f240a291a097a704dc71e80cf03763baa284c915026e06ec7e144999d2e12642844a89865e0cb44f44a59866a40123b5c76b14b10e2e52281dd15110626768818907161b9c12b4a3f947e07449e58c368c7b1ba431e4bbf8bba36721abc32706ad097e29e825e977b31bc63a46f78dee2f4a1e9c6c507a50aae01382aa977714c46bc496f975625ba21ac4350a573afc2954b659d7e2d9234bcebf0d2d018e2d28062961b167c5864ac9820e2b224d2c02d13492eae2ef8e8a974f01fc7394a41897e290255ec591276d055e03f81568eef1ba43bb47d9864e1f6242fc59110bd1ede33292ee87a71cb43db42ab80320f4a005c2ab001502862c680a09367165c4d949b18b2e26c20c4ce970311265e4cb82fe947f28fc0ee8a849447288c1958abc9447288c19489f2945b573409a49ff93fe0cc41948a2c96f70cac4f449ff958a0cac4ff4b77864e2ddc7f98bf92b2a2f5a5bbc32717fa56545bb4a3996f614e451c45d18ba228f251ccad1066228e25bec5d916f92e4e1938737285e2ff25c4ca3d06562eea21acebf08692df625a95dd0f8d2dee196832f0a7227d25bbcc23064e2f6a521cb6f177e0cac5214b6f865e0c9c5164b6ba4d23ea420492628c4f007c54c8bad18921f6460743958dce1b743748395274a) (ReplayFast.packedGroup 6 0xe1425383b70a5e3eba1c2ce1505ae27ac55942d78fa629bc2de928484d303242af40d981b2016410c808b1f5e0e1413482df05ad09a602c82130432022c7d7838512120e542af895904d2186c0de874513e90e5670a84e10f9a11343a192f906ed0b5e16b82130432022c484877b1bde0bec3288799072a113a06cc0d9140739845b385b481b3036412ac9af1bf2095206cc05901b21d1495484e693eb079c0658dec81b3036410c821313e925662af874b04d20dc454492f9037a2564a58829493eb016442084a704d2168cae2855f1fd5095612a82fa93d7528c51b428ba552139206cd3b500b20b7c14582dd094e12bc2d1847501b2008a4e7c9cf0c0e182492a49cfa3ee1814900417d82fa3db43028f74936f2ef4aab455d98e62ed2246cc732aad0a6e068946484d30c443a5837682a7089c048405982a6123414d9007139e3d543a685d100f20c4417e80cf05c603fc2ae85291b16098c1ba864904d20ccc50189e913ea27ac02c86f90e163ad4498429b96be054c24680130aba14a43a68f55125626dc5538b61091a004c14d8152954f1234ad5815287ff46845538fc8853714a42ae81250eae1aec5dc8aeb1f62121c1ff8b2b05352d7e2468f550ab220a42948b5f06ce22a45b7ca8926b92d7e24682fe92571e649b58374915322a44958f5d047246fa454d1eb1aa646ba246c85b16be0bdc0ef848d16de2e0c56b85290eae054c3a68b851726087c92b886f0dca22a44d14b93891a2dbc5c18ad70a52054c3a6875716be2e1417b829b17133ec4092429b9336121c1ff946905352e160278ac3063e21bc2348e309707237c2ae4b6996d208e47744b69a15204ec87e4b5f82a612343a68b5f16d103363a6831101992dbe2ac8b5f091a054c10982190cfa2dbc29487571ba635dc54482651dbd2dbe0a98b5f091a1d341888b6986e22d9e0de886e96bf12341b38a2d0ab21842246c15316be0c442ae8529091a1d345b0c3752bea43c258dd4b1069a0a542378e30891b2d7c18885290aba123400d804f043e1c1e7ac8124891b2d7c0a982df28164ed4188855d0a521d5c17b8bb91636587c3838b551f6243c40938fd7091a01645294b1b8d76188458d900313361b6492b829a96bf28b48444b5d9fee3eda5aac4691a9d2c6e35d8f150c412c3e3bd930095db117cacd417d8c0e05f2575c46907a12b8622f93e6955f3f2455790d295af0c4496f4ac793fe2c6a562d47f1b652b0ea1583d6957b502c99d837082a7251c0a94ab3ac3e3ec2557c13b09192ab67d884a71756266a553c13f2255054e0a987090a5215744a48841154b04dc87847a594461e92544c0d115110dbe1b789ed12924cf42574a8981c2079a543c4a70a5e044a542c4871c410e3e1c792f508ad29e61618ffc83031bc40c04a6f98d2390463646599efe3f2c32c8fc094c3013c17f4a5b9f8a3e0c32c8fce94b3105c9894a518dca1b6c6384a398212360a011c3b7004528de2a485371a1d28ae0ef897c944f0f242534a178cfe2d1a508c85b26a2283e17e86e909c927ee7d884a713f311ac5a34925a1be320a129c21104ed054eaaf89fb062227e41298a0f124a054c54e49f9aabe318c5298c5d18d62d840e9890d02425022492ca8b13f22434090892484a7094c5378ce303a6338c669950d16fd283e687815314e927ee4fd955f0ab221048c28a0d9a9a074c54e49fb8ab24b7a4fcc12d173127de71093a706ed27b607293cc8cbb1bbc32e4995a122535a46fc3110193032446f496f82ba05d24a9c12d21f123ae188874b10820ddc1b989490681210697c93a682a7074c037812111d621040a9492590361e4c037814e9007200c35749158c52175c65c40b18162378a47bc5930b1a166c53c40b187ca0f242d1867f2086527402580032c9a02c22c7ca710b1e336229cc539162523c6478859b0b1a27da478c9f10b1e2baa44ec58f0b1a296a158cedd113a0ac44a042a99be60aa46f748bb96d2282c2c68a0e91572e042cc8a1a91472a9c2c88aac9123084459c488594c2165c2c88caa90e30f4c70548498112021476248218e521af2404c53d11d51f6645d88e489f7086c34182fd0fb21b9c27d47d984363a5c17e897d0dce4dd23e3c6ed0e1621ec2ec872510e21f1a3a7c3530e9d1e9e821810d079e25f235ccd1f0b1e2a1231ec59715d918de47b92148af3164c5e8444b84363a5c6fd82f9076a0f1c4c34363842625f2186c7250bb24d7a185c3c91bdd0a961dc898682272eac49d896e804718f417d40218046152c6a38021004615145c080230a961534010852502260a946f58b5e854b152c29c8b8482270a94011854b0a9a14e40108525003e2d641858b911422044c1978587102a0e5c6f4430b8a9a14e42928a0d16ba0c2c2cd858f16ce385c5c1430b865e112c333872509f90a960118545054a00845c04113970a54f45af4021803e0c2c01180210a8a152c0898be08617008c2a28021185d0a9601185250e120c2a010c023061a14e42a6854b00420d8c00f8113003e1c942928bf10af252b45e483c30d72254c2c386bd065e0cb44fc40218e12008c292830b0df2007c1b1870d10f6152c2a68539061a1bb401082a511562b82152c725003e2a4465a82a51456329c40442a58df21c3443d87251cc60e5c99b8587054a1af419789f880431c940118525161e)))) (q (q (ReplayFast.packedGroup 6 0x4574079847b02b5042e0bf805905ee077c18880230216087c10b867f25a6044c5d585bf0ac2348426392f70586555c1dc8c79081e342c93e43b99f1608ec7b742c38e9a0b0c1ba43618ad63f12085c02306c20dd4188848d0ac205fc02c90c9076e013c3a68c7308a6077c6cc845d0772084c018810b082e3624285812500de3ea47e68f391f1e3c1c7e28edb035e11ec2b58e110542001220bc31106c20dd43a68c730713105c1c48c8a87732524639885d060604c41dc8416891b0c441b083750e9a31cc0bf802325ce34845eb4389828a04fc837436186c205fc1888389219227e42b0441791a23c1a1c4c05926760d840bf82f703be0c4401192e71a420e24263885d0d061234161c6c10946126c161840127c6039a1c4c31102fe008c9738d210711023e7818f351ede3dfc773808f1f49102e7d8841708162962048c82b012e024400490810c16026462845298a86153467f4187830e1602286c50d0c4505fe1f3831102fe158469080590aba4bdc4db8529094d1576188817f0ac234843ab805905ee077c011855d043e085c2dfc5dd09891576188817f0ac234843ab8059094e1d342ae83750426576433e93070d322c6a2aec85d1a4215843a6837507134fbc878417f87ce129c02c802305ee05fc10d821f01720e242df85298e9a4d921c4c73b143905fe02c802302fe0e24253874d0cfa373a1c4d5410e8a1d0c6e784a682ff008c25d805905ee077c382838902fe5844a9f8895009e137c48889bb0f9905fe02c82f7004612ec273870501da0e22068c09725121024805800901a205fc83c438989ca3cf40278388898b40ec262803087730ee409d814521ce08e487443b98772421c11c908287733bdc09f823920bd03468468409211d01660ef805901a258a41dc83cd12f9034602c81df06220bf41798a010ac23484068874d0ab90346188805903be0bf450085611a420bcc06843d7805a0f5a02cc0590a51183e46a87a68a530bf4179895902f103464ac88a8819b1c144ec89c50c6501663a684a68047008c02c807700f2401c00b81e30202029e0d68e3b06e9008e02c80a7019a034418885591d7e008c76b40cd8abe029e56b80a7145a1842053c0a705ee077c02c80d10b4e033430d87570a524334089836b254a233455245298c3631cc55743af8b4e38e41b592d4814f03441d780a6892b25e471c8872875f19fcad140a780b2018c29480a7055603342ae42d784d20f446f8889500c6395427140a7814e033416b8dfb04ba0e161c2899685af029c02c8e870a521d5c0ef83af0bfa086c10f821705ee03442d3965502260cfc37288cd033604dc0b682d6875f03345564385805a2a1a16bc5bd14de3f1c894813b21a1029e02c8e8705ae14a406687410e862e24253877b090e11d405384ae85af0e1402c80d11d0e14a43ab85a725aa0b5a1c2c0cd00b23a1c29481251f62121c7108c73075d034625380cd80b21d34066855f0622034456994dc81a3034402c80cd0abe156413483111d7e0bfc01182fb2a7e1b8c77e40d38b4a066c75f874d17be0edc0118e392692088451540cd819a034a134c5a50b4e0f42069c0d10e9a0164069835304d2018c3e984e284d301641a980d10e9a14a41e887571699034e06880590b4a169c1a983d080e31d3403840d181a201642af83111dae1562068c05901a62b5c1a9874d01a23a1c2948757260e0b5a068c05901a62b5c1a9874d01de14a43ab8747024a3ec417e867b2c3e24e435b80d10411034e02c85a50ab201640698ad706a5034e134816315ae034c02c85a52abe0b5e7c0870684d32b5c06980590b4a557c2d385a10e7e077c17b8269024a3ec44cd87970182183a145c2650529034e17f882900b21694aaf85a70b42077c43a8fb10f2e125406984a884d32ef455982d681b3034c49c405980b2036418882690abe2842134c28b04d223ac02783850e9a016443784e30dc212fc5ef831f07a921be02c80d90622168c30d8e31026e21bc87848eb80b20364188855f20ea23ac271495996de24aa475c05901b2077c1c2826906221d1446a82fd0c36157c3a689af1d964fc45de922491a3577c791426981b223441c2831100b2157c3cd84e50dca495c4cd8a5104d1234606c83110c360164086805901b20c442ce855f10ea3ec43cd899a8f2f3c6c16d8e310f2d21d62de855f14de0b5c8e982431f8d1f4e37084bf009e2f7c1ea47cda90600349bb933f27f10e1606c8311070a1f4c3e6821702491f4e02c80d9070a0c443e6821703f631cc21587d3112a168c145846b1a06186caab47d381b20c441c2802f0516186c7ac47cd81b20e14017801914550ebe924839591a23f221c2c0d906220e141ca8124870b016406c838503be0c441ca8c7308560ebc02789090516138c30d87430b4621d44fd43af80b203641c281df1da20ebc01883cb094d0ebe02c8385076e129a1cac385144e01621c2c059051644e4253428b81b20c442af40d98ba203620b1cb5d1cc1036617f816300b21d34064855f0c361d5c5ef80d90516013ca9f83bb04ba3eba145c0590192157c14542559c6221bc1bb4163870a0164475825502c60ebc25341638c36058a12ac2550729186e4f587d2872b0e14145805881b3036417f438591d6157a06cca0301b109a656b8bbd0709036602c821b01b208641348ad7177a) (q (ReplayFast.packedGroup 6 0x59e0b38d42869333f43388b0a85d31af45d242e391b2094449142dd8bd628fa161c595193d0aee37793dc84ab3e9420492648453512469342059a3a33fc83b8a9c838f0ca449641b38d0e35520d4c5350afd069e3a1836d033906960d286710cde19b457741a5834a2ca433b8cb6834b19cc33a8af482cf34ac2d68d1682b7353469885ad1a3903f636e86e92845034e2d68c9c80db52ac386405990b60bf2000c9470001008e4a08290800300049c780590002008c036874d260e0b7c73085b5032e3b7c0f082bb069901b629780010046042c03680fd01a5042e17f82191f5d03f602c81e3004600bc2538ec7095e039413240d380020dba036c02300b201b43a1836d1c6a129a036c337094d008e02c8001004601b406988ff06a5034e12e8001070a01b612e80590002034c036874d06e20ddc0f189ed0366449c360406d80020bec17a86dd0dd20164000802301fa23fc56884a70b4e121c25793a700d9034e00082fb0002016412e810b01a63e044c3804b02b6038c37386dd0dd2217407e802302624f9447f85612b862b420adc74d128a059c1f1406580ca444207ec059000231ba069c00105fd016600083070002016447f80228123074c541405980b203f404880d3000201c419d412998f616c451840d382520972048c09101fa0b7c02c81a501a6342c5d58f8081a700040ad409181fa0b7c12e82db0e9a0694048800100461c141fb8945038e0bec06986e906e615844af851c81fb069402c8001034e383424385c113ee12bc3a0874301fa11d20d3c1a7034a000401183f7274e0dba0d3ca85034b0244000802316ee0bea048c0590002008c2d1833b034a14bc17d8091218d069602c8001034a1a7c10241a580463b2c55f834882ff32b42648db282b70be445282f30f31016602c84a681e30fd476540d9927656ec3a2904281a7072c2b08b22812329842d7405980b20b8c71881e700b238c43a6800106820dca02cc74d00020952019c1a5034e10ec9a585648003016401980010622008c048856101a64b4c639842a81a71b8495383b727921b7c36b81df06220d4c069835f093618ca048d3251a421d5a02cc03300461cac37086d7007600344f6933f095100ce01980010622008c02c90cd06d6125433f85a70a5615840cd8d8901e1016601980010b4e0cec02c8369066e042a02cc0010066169c0ef8311004602440ad856100b212ec9e483af10ba08a4281817f08e6119406c417f800200cc95b836b0929056e0488311006600042d3833b18e6008c9928d2124923f241d7815b119d024618880330002169c19d8c73004602442b08d211f9249240bf81a9024a102c2388487040f4e9c4bc41a9875e169c95b836b19ba0c0c7d6417f98e60e52078cbbf0bf103368698a971f9100ce0008033094e0c441a94033800200cc1349611019903664e68060819b008c2538e310e9a4c1ca6d887311ea0d1c0d085b910d500ce00080330622008c2b0809189764a9a019c4a70002077c06c831102fd0006188802300020d7401986e10dae1cac006803b012211748644091a5fe302401692c880774ef4016844e80670004048803b006501662b08a0105f9014634d8800807711ac4aa4033812200041b48311004600cc5d58a17201e59542b085dd177e342cb0693ac80670244000836906ce0c4402882df0d0631cc5a385611a4249e48d08fc901e2015401d836723420d7493681a905ba0b7c1338453095e03342dd847720ae00cc943405180a20244000836906220164085d49f1c4101665ef856080a3014442e800128164ed4048835d06ce0c44084810b040e362409880e128a6049417486bb00b1081e000802306ce0c446f48d2121e105fe205812480a30244000835d06d20d9c0ef831100460bf47aa86dd040e0494495848700a20336238846f1a05014617a86e91bd201440668bbd0a524892085c46108be340a048c10b165e0004085809106d20c4451c831f01da1582085c0010122042c1e884df02fd042e000841706220004085940b06ce077c42e8a3917721aec3cb8e310c4204c45de83888217000420b80010212077c51c921317721aec3cb8aed0eee0bf2048c375058600040ef80231b3205fc3a295a305ee087c10b85bf0b82000401187452b46086c51c86bb042e502c2c3810906ba0d9c188959915da14847368d8900b2042c727809115cd016603780588587000416183752a7e105e16f84a686eb0b0c0008109004637a4a0593b506ce0c4452b8d211272129c2dd959908160b7c31085211b12042a161c00100460bf436e82c3040d0cfe084897e8587042449c417f9772129a089c0992b51042e2b78649143e27bc5298ec91b49023e52e8a5f13e2298caa28a0a80b34a2402c85490a9a2a2a02cc659011d0006188802300b205fc08586df228210ec2e484f30856044c1af800d086e0b0c10d92d32caa07f423385c700021142161c4330efe10ac092840711ea1c8a089c5c90e760dd499d823b0ad9042e0bf805903be0c44011810b0226087c10b821b25a60cfc544856110823ecc234894d03764b8cb2a411382262104085415b809e2b0a089c10b06d60d7c0bf805903be0c4401184eb0cf6374c5ef8a8925f2128c234845f0ac234849a0894d25b61f0c09281130772105491e8239241d044e7e4924924da485c94192852256) (ReplayFast.packedGroup 6 0x37bc468912f2b262eec04843d3951a106c60142efa8ba2a3c7bb8d3a80d70b9405c806b01722e945478d5f1a7633bc80f8883107a074c40442e580ce3d544ef82df0e9a19f4b1186c0840b52ac2df8bee80d701ac10286f9170101ae52b806b16e633245328bdd0df2368c2a2885480d7295c339806b074e25a437c82ee830b114417e415d87a6132c7054067803e1c2403380b9196a09b40c2869104220f4c1728ce50a960574ad942e587a6151417295b306522f720c2c26d017232d43768b2d11a61c4443e8c070e520612348cb2515f2097c58543a1874e0e8462f40678002097456080668c870ca4596459b84d63fa229cc5a5002e018226cc00d06ba0c1a21ac1c91e8d0eae0aa88588703122c0ec41f982020a620c4c7bb08320f7c46540b98172062405c8e9703f10bbe2a2820594ae2fb464b8a7119fa1ca41958dd8817302e410294c282ff2c2c0aec32917d902e610294bd02ba10d400f8ebd017205fc0ae8435003e09b45798e092b660aee4bd94ab1ef60aec194860d0d0e303a15dcf7b167209fe3838ab6840b053c0fcc02100020f1c1da897c82ff52acaf58fe30c1a15141a6415d829e1c2403380210c8600020abc6910f19053e12e802080d7286c5c08f110a8a1b1c46d406780ce007c05b8cb500d6517404740b7829e2e7c519408f811e1ca470586c70df20aec1088ab6811f2d4c56586f9042221c2035ccb50fda329c60388211749019e033806b004200040478729029e295c7aa82d92956525405b414f86520cac50240b79c163d84a53408f94ae2fb45a98a3317ba2b2c37c83310cee151409084d880d7019c01089d30001019e04794cd02520bf417a82ef18262a746658b3f0b3602640358067026a14e405b89c11bde0572035c08f153a332c59f80990b36304ca66812905fa0bbc30780679a3a33fc25a86f117661bfc4f08a9d082a0814090890d0a5a204440d931f103a1d943c987a3044a0c3c2808381029e063c0fc847f00ce01ac0ab408f82fe0eac5f7808f0e5239a46038bed11e62f72047ccb504fe19147348a5717de529c51188db011d09fe5f787ed04fe333ca5343ab85fa05fcac28001154237bc1d5417f85fa00840008777172a05fc37382f505e600044b685ff0e8a3bb23fbc7f7048608dc7b8486199ea22a467744d9a63a529c43d88130e521b3426c8bec8a732a746658b3f082a22c404c8ff482bb304c54e8d31082a22c40ae90da875732d45f783ab0e6e1fb44ff92af0a722b2c42a8a0487572fbca438cb5119e22ec47888612a8a0eaa468cbef290e233e70594a70c8a0c22458cd6104222cfa454ce2f161521fe11e91ea90ef033ca79487585fa20a447343af8732018402583ae8a9b2c842c88b068a0b0e1c2f3429f8a0a0a7a297c47d0a5e242205cc67f0bf502de05c80b7002e1532437c32f1b2d09e616682788c1b19c430645e783fe179a1ccc399296509662d0816d04b10d8e75f8ded078a0ecc1b1803090b30bc41949640908f164c2c88ae886331f3c42b87b3063252ba32fc3f11d950c162d283050cbe018442080cf068e3d22420c0b504162102144c04b0511210602580ee8cbf217476843198632197a415c82b192619dc583482b8ce219bc5744305800210d42d286970a9e0c12414c43515a61a5c29582f710fd12c625895b28fab4fa466247d385e211da3e3c4b70f8d12c62588e0a8f9b32bc29f8c948f4f089c4ae831722a11e96503832916f51e5e0e98883107a564a3bbc7ab11f91d5e37389c8811f023c198832b1575155e2ab82f711511ce610882ba8e0f407ca0d88388d7b12d429389b2817f0b4405f4655845e4bdcb18462d8caa18b442146b98806000235bc33512251a7e1d38ed88617089caeb40b1861602c232ccb110132326a319c109095118c633588468c5b4c7c4ae461183ae2ae2306c2cd125117b62cf833a82ff2bcc52b86170dda55a400f870b10f6220443e8813106217b43d294a702fe27f44ff86870bb618341138631059a2aa448689e88c0f282435c4305842e087c001890907860c1228dc7050b420f641f8851a8947018425194da8b7f3b44580455d8aba291c1958bc28b73454c33393628b37332c2cd8a9c8b6b1bbc43b45b1a016587400445af827246822c7d61f081515fe04b840f251114d609a86170a69157619783271461153606781708a6b156c87845299dee421c7a0813b21d1140e09d800889a304fc82e44cb8d8e0aea264d00d1a09113e2c78599089d12c637a86f916f1128e02683ae893716445fc449597fe16445f4448d8b2e2f8223bc6ed0a8a12dc4c24473978a0cac52444679e8a04ec87644658c5a0e22127c3270f661ce43ef87d5049d1186386887b1c1651343368b3c88bf165ca1d445195421392227c58b150510ee89081392329105e9a789cc882b34740968bb28827138c6f286db2a9110360a290c0881304d487843cd94de0f321fbcb6b07ee3e7c207925c87ef10542038fa0879b430c8c981451f4d09561fb83cd04a90fde92e8f9f081a497a1fac3cf11610f3620984051f410a961e682a487c7367c9d343b79ba2132c2bf43af80c202d40678346872b0d342c894d114fd0e16303860524050dde20c892524dd0dd6395911e86e71ea42588ea1105e13421b7cc03187e0cd45cd4369803600bc04589db08990d3667e885919f1))) (q (ReplayFast.packedGroup 6 0x17fc17a8745026a10b433a961f04aa232c3fa87bb07be150c7dc90cb0276449232bc6c50cad1b1e718813726ce0472058c0b10ab103460688cfb07ed02c605884a68d8b17f410b821f0ab203b4001465780020c4c32b86a58e9237dc92b46578bfa087c10b869f10b6000432b8691ac3e0d1434846578d3600042fe821f042e1a7c49283450cad1a7e48484e48d23095467d88cb0fea1eec1ef81210a86432a33ac69b068a249420c923b239e08fc7d546578832557c93746518e82180231ed0f1182a22cc42981d11dc5184629483890b021a3c122823b02723c3a2f9ca3503a6074460c45b18e8606b40cf81b9144111fe8fb847f23f9097e25e825e85c70b8c4e8440585964ca219dc5a70675025e2d88649080a025a07cc0f9154517b6395859f11d916fe0dc8d748a8f1c9c30845358ce23a8ca7441b5841a06d2298c1d114e5133e1cb85b4899718bc6b544838f2a20d46fa44778e560cda239c921106e5652172c6ef05c911869d7890c84bf097c13944518b4a53649534435876255aa1dbcd4d0b2233fa0d4ce3d03510e8e71e843504e50e6e25b845e86e71bbc2cb869e86db26441e584e8860b28541ea84e485cb0dcc36586cd11de17ca161cccb074e33fa154c8470c7a2bfa14ac3a12a4109ce2ce8272841f23dc1074273897a06a2107c39b05ca0b0a0f1cb250b222c2a0aec089010a0a52053c0e101c61a92048c3130215023e010803d8c8a023c3a68001007a1c240488525014e3afc2d28add1be604442718d95060a1b8446340a78c4e02460478001007a02442d28add2a7a2fbc385887b10f2211440e8111041a4bec66380a70ce612f454941118e9a19ec1de89a68123023c22c8090811f023c03381110432084c1068001007a078c75f85a51212000ca9e839717de399c386887b108a057454941e38c4e023c048c067041a1c4443d884525f602420aec6731991044612e8709011e019c106803d02ba14940888df3060904462f481a50122238c088415d807a1c2404785e9034a0974033820d0cae1c442ec887b108a17d41cb80911bde0c12047c03d011e000471c81e302ba0dac1b68edd1d8e027ca2a889a82bb02bc34185a7066e293ca12800d041e4b5c215408f82ba21e443d803d0002023c2928273077a3a1a139c709115e04441d186f905e23bfc70483b7099e29fa047c03d0e12057443c881d10f62114000808f15222b74154820d25f6029e68c8bad1a8e535c696408f811e057443d8879076e09cc22880a7156d114642296351dfe303a053c6f90e1200f41db82731c121bbc5658b2516720bc42ec8b7d08ee2c4c0538b1884e7164453f827316490ede4228b0b2c6a33e2047c15d10f621140478b3d1c5e35a2047c15d10f621142288881106238242f48b27011e11cc9cd8461076e3dea239c591072a29fc6e48d4288c33deca0a86871121116e2d3819b2b1a19420aec7110e1a1be40ae44518bd221821d1c54b0a8a2f821a1c967033502460488cc682bb2e6c08885470a622d8c5488b8a815b19d439c408f975238bc55b403d807a0082029d2690c16482a01ec5e9007a11446dc403d80a6000401e86c90df22fbc50d8a9111562e04088871110f6204c1a1403d80a61c3443d884502ba398c97d8397041a1184029803d0e1a21ec0ae884525f6083405686670e4a116c39b85d90cce1c94386887b0dde0e8c0478a3314e21f4c54140ad8b3e436458686831eaa278c056897c82bb014c01e8683000205742d183bd2b8a37b20aec70d10f600040298a9914fe127c6b78e0f181d023e20d8bf70e1e2fb201ec08f007a176433380531cc64ac41cb820d02ba11862d1810c82bb199c39280b708b5023e36386c50df22adc5cd8a1b0f4a19d42ca8738807b0004029808f15223c640ae80b716722a646a38d6f042200f20aec08f0002014c5488f190e9a0bbc5ef8a29181e2a640ae8ac6811f02dc0474459893e0002047c45108b2116c397808e88b7382c8068a711cba339222cc72d0e6a1182228c001093e014a1d1cb81171e15143e3415d8cce19d44b78b1680a719140ae8053074629920aec3d3041a05740298667198d014e322805287830f04239415da8ba0572029c3d3041a014c22c86c70bb21c342288a9880a72e6c0298d4688b319cc2a5865688a3152c3cb43d38e12019cac243c1865e0c9c51943b78c5e24621d4c5a1076d0e6e47b876a85df1cac2f642e58b122272164ce851c39097e8a08c58841f006c1e04205855e23e20c2c4070ecd014e2ec80528123351c12f8cf880d719cc3368cc880cf007c000806b15ba019c13682e501222dcc65892bb10f6325c3848cc90a8a21e45ee87290df20bc43768cc70bb22df43838477193a330465280a78a3616ac984409195ba19cc460897119ca33f45c08bed2576152c37c82f1110221e472b93090ed24c7c16482d30d5e120c67c8e631c5a0e6c1d4820f0466574a033c70905ca00040358add04da019c05c8ba5137e32ec6af8d3b11a6368c80f887b1106395c3f4883d058e564c0e6800115ba0bf437382f5014e023450980a908b6116429a897d072e53ba035c00101721bb4a2e82e500d60814386887b012233245328bdd1b46106a048c0b900d60004102870d110620f4177945d0ce61bb400082050e1a21ec1e98883107a0bf417f86e903be061455085250a9e) (q (ReplayFast.packedGroup 6 0x3060008313002a1c0406082f70e321d0c0b2841307b6138c0fd804f14a213041c7416580020c4c00a87010e321d0406082f710b605dc0b28e5f03133c54205417785ee1c0478a894e82cb557c000825e827f0d1420c82dc8183000418980150e021c643a182fd03d21ba417a8ecb09c604d4255863c816309041228f5a812f45dc883813f1f0d016637580c1291d009607283ac802b000400a86e300b20d140068433086e06243bf401580020c4c04b8b8d012e03540008025026a005403b801d019607941c4409780020c4c05881f90e92059404b952302ee258c2d2953f10ba37bc1d741778ab207e40b280010626025ca9180b107a2216c2c7816510b64bdc0008419068a557c7d29207047a49b204bc16505ee07e405880010626025c38a8177009e0e1c53e883307a905de42d80010ab220cc6f781e907ee0ee204bc16510b6000418981f90162025c0bb88331be6584409a83b903d20ea4204417787ae04d42c2409782ca216c000831303f209a44198df309ca1e6c26083fd03d205dc1dc9021012e0d1467d8254877310641a283b884d3059442d80012abe1a4412fc1e908320d140b8d191081a3e920b2c001062607e43a480b104d20594a9180ef12c616947688895094616940b881a11082013449b859a82e315dc766841682cb251c134825f00020c4c0fc80b10a0a1c5423284dd22fa20cc6cc961f2c2238c409a8171068a07a41c4857f19f60592232c001062607a4134825f03f202c441983f7ac3e38c409b834507ee232c23288c48a0b00040f48269062607e43a480b1141e141428c8409ac221022282c269141e097c000831303f21d2405885050a33524450a4505ac2204d41d443cda1e20ea61a284690a6e1eea134c001062607e42ac830484bf000418981f90e92097c983826905fa10641a28e7505c20ea42d085bd14de19d21d4c2f5026a00040f485590c790b8633e8a1300f20b8414c42dd88d25602134c001062607e43a4825f260e1694134935109be10641a283cc84d3000418981f90e92097c98385a5016210641a282dc84bf02c4000831303f20ea49a8825f2a4609a417e83d129b639d40bc8bc7091e171420b811884bf0ea4058825f07ae04d42ac800126a2161212fc00101620d1420c83a926a20c4c0fc874929220f3438a917d02f22f1c24785c50cea097c53744699b6e052409e8f16879b37cc00083b983d216f41e643a987520ee40778558877302c41d4800108320d142ac82dd9bde07a42de8a6f24c2464c93882dd23950e8663b83a118a90ea6000831303f20c163a482fd0dba1c620fcc0b100020c4c0fc830507720db413483a886db0bdc027821306da1c5c38a83371bb50db613482d706da0cdc3898a7c877307e4058830500020ee402e84a688b706842df819e877309a400083a990e6195c0d0430583f20004182885b0752163c2ac84a712924f3c22d43a983f20c1442d800108d2084c10c83b91b12418c09b95f508320ea40dd83cc877307e4182846909f6000497b83130ab20ee227dc5a51bd90ee642d800107b6557c1dc90f107bf35d407083de88d302c40fc830505ee216c97b800106260b9c42e86a5026a0ee438a85590aee21d49708a6f1f1a455a1dcc58106ee0ee409e81491e2608ec78743b996d20ee21bbc0cd027a0524791430581de03fc182955f0ab22aca182c0ff01de000406cd55f0ab20362148d45526660a4207fca1300f210b417e80cf01fe16845e641f98162000418981f9060a013c17b837707a22b0c53e86830e2611a470f4377860a0bdc0fc804f25ee02c4000831306ee084c4848505142a129a1bbc00105ce217409a935109f50c1605883050d8a07e49a88377055608bcaaf855924490f5e00b83d6860b07e49a880b100020c4c1828519286e0bdc0168387026a1c542c2c1e90c7914669a88001055608bc0bc95fd124a2002182c1f926a202c400083130b52013c17b81e90d4a084c4848505060a14642c245058e2a14122c2c00103d237cc2de85848d4b4bdc173885d026a18422d4c00103f24d4420c834503d20bf473a96010d4907e60fc85a90ab1112681f84488d8b193431d86471aa11a9643491948ceb1fdc93845a980020c4c0fc871706ee4bdc42d84a712922d1c09b91a909f5155e9048fa7047a49c21bbc2fd1402129a0fcc001062607e442d83db0b1e557c1bb43df820a0baa1edc4e509d21b6c3a1871883f300041898a0f07b60bf436e82f50e3204d43a081e90c7a284c0fc807887b7283c00082e72abe0bf473a89470aad03661a2841924da47241218fa48163000418983df016219e406c95ed2a462cbc1ed85a5260a21cc718901b079f15dc43540d980020c4c1ef80d90e2a0f3c2ac416580de05941c443cf89be0fd41dd83cf0792137437589a327ce38c409b95971b0a047206cc001062602c406c83de8b0b29bc87888b322dd13ee0f4861081b319e41ed87491bfa1c6436e86db11ea11a406c93050b5238c40b895970b09036606c8df30d8d02c605884fb094d02c605883df000221cc25389790caf15dc9d345ff9d7a0bf42fd86dd292502c605883df26a2000451381e9129204dc31e4377868a1a6c1bb4187830e33ea1efc6570a56156400083130d4a195c29580010d360f7c42d961f2abe102c1a2837687bf000458a82e70cae14ac75e82fd068a) (ReplayFast.packedGroup 6 0x10bc03c810982063da4084825994ee47920fbc145214106d673b94c682671bbc33687ac812304cc0da809114fe094427882cb0edd04ce0998a6883c71d2475541b5980616445f6413384da04cc01e81b514f64eac00041b5836a04cc01e8a7a836b161ca92872b1c8e315ca9285870e56391c1ca81330122192c204886710fa1c446f0862a82670edc0f195250e5602442c381f706223acc64781331c8e33844428013059a06d2099c3111d66323c22b84c92a4a024413382591ece04cc397873315f6175c7178a9f0caa210c17886fd044e1d9413b82a90b2e12d464c42a984ee254c66642778b22164c4a98c8683ef0c440f18587099254943958e290cfe548c0488eb303ee09dc2518ab10932126c125c2cd042239c20fbc4c91d6619542c395250e5638a433f8457145a548c04887350e6e09440fb84c315ca1764178869b072a446c914824a83ef024409285872a4a1cac714867f14f5078ea92872b099202442c385151c521234a91867f092a0aa40fb831109223acc0f1963510861ffc41c82ec894734d42c88ce88937190413b44999a7a164467844918c821252176cbe50b222fea154cbe70b222ff213bccf70b2235120f1cb450b222d22092c2cd0422190413b40918122078c597812514f600f41db41f789362f8a092c12503ee126413680910e96132457e872b219a26d4154854d0922228c34386290e6a20e441f94f083ef024475983110121049613680910bda5492048c26d03c61a0c25584c90122128c3c34091aa4a1cac0f18587260e13240f184ab01221afc24f8ec71dba216c690856128aa555a048c505165e024467685911a7102462829025165e07dc00e862f0c8e35ac09282ed012114565f5859118011416597808f14f512ae0f184ab165e29ec28285150b2233f228acd4b0a0b09b439a87370c8229a4168850506de1f8ca1645058c82132439a87370b221fd4a1687df108a01742ec8a7e89e32e042c88b9a80bb17bc106805c891b13c42468bd489e316442bc44c399d6164469b44ab8e920aa42c38efd09471caca9242a989922bf437d82a889332c742c88b0289232c7c2c88b04806700cc2b344839c264cd2232c49900010e8e2ce800106c63c041d182f51c891176299848288af1ff4000441788ba129a206d38b011e2312203c6fd17650c7637286e7023909ae0e985d282eb252c042868c80ef158c2de4039803601dc01c8175003600b4017843304d61dfc3918407085505d6209800c8073006c03b802f0072320c36f86d7085605d44e187610c3e437a0bac79926ba172416086ab0ec100e600d8077060e105c00d8077005e11942b6803908ae103201cc01b00ee00bc20b84650ada1cac36f86d709224dfc3c09301007210dc2e392ff0efe106418e86230c120b7c0ba825115c5124620b801b00ee4002232c73b0e7a1e64ae0935c88af1b7c36b8223047627643118b0f0b91105e00d80770855104e0008344881b2d0c1138bca881700040104029805203c426244098ce253a21fcc5dd0e02523c9a080e505820fe49ca4405843602e21fec64b0c190fde3a480150e350f5e2028c41059a2b5210ec1e90b4a130425e8060842b087410a8030879b3e4c8f9823d24a50ee63138c66875b46547a2823d22d10ea60c38386871f0e3c1d48fbd04763db21d4c2451f2d0e3e9228f89047a47a21c6c0ff24810e2e0008312870f47b41c1c383048a08f48f343839f0e08ec7b54355a4ae177c9f342ad858208c476582ac85e708dc8de41418c2a050409f82f31846504417e42f386aa0bcc189842500010d5685c81470c2a493a179c61505e6284c1aa436d8a3e148426192fc86ab0734719814085e7073432d960085d704fc2a9807900ee033c00b81308557051c0a58efa82830aac09c814121810aae833814722390a5e1c581d306aa30f2134d177047645a212fc74105ce01344b5829684ab16946f993231d0e13042514229845234520a1c14102863d42100cd0b081507e63d98241132507961e1852a83130d140064065868a01920bbc5150a1e07fa0b2c7030e3d04fe09a8137002e033c96b410da48e03fe278910d09da4422077c577120e3604351404d81c2013206cd0f1116603644c781471e1503664598da71de1030606082d1059a2b3a060cb07059630b202cc5330a5a3392026c0cf05d500560008313002a1c0402686df068a00343bd938d0c4612441609633278501360008313002a1c040608b8d009a20a42ee80d905ee079402c86eb0e8652041c6826081b305942ff404d80020c4c0608b8d002a03640268b8d0e020bdc077804f06da0884181820100b103be95383db0dca1c5c0f2404d85fa03bc0318ed105e63b2c1c1934500621dec4e6804d0a7103660008313002a1c0406c82f71cbe216c06085590e3206243a18a25027d03660608001002a03fc17e82f5026a156406c40b18162473491c823f1f5102c60588f87048646f206ccecb06261df406c8487274e0f32060c0010626005438080c10e2e04340f286e50bba178c0bb81f9009e0f54813889283f30004189801501821c5c08681e50dca3cec0bb41e585ee1c0444c805914a24d040728456821b05dc00083130182005438082fd0dd21b9c765810d0706366ca4780e502c10436076810c82ef156406041658e0217f465f82ab26ba0b040728d9b2729))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec8b142b39b56154400a42af8a66250a154c745287d0a9e75f84fa85431bbc44340458cca18d4022404f84260a62025c67928d2012c02741ff8dde07fa148c72b09050a0ea0892f085034bdc14842778b4a0d8a08ac1150269053e74b814e84db1c9418c4269803e2b1212cc52f142908fe39486b6842b1c9431842058c6a200a0ffc667061907560ea8dfe8303162c0c041f78cde1ad20fac63f12a107ce29f87c5074e54d20f3c72b0072560a0c7cad3002a0426993874312c9013e33c818f28d204241dd804e836f1d0c6be8f1a83630a041c086c0835f35045cc41a990b60b820d1d3f11ee5064e40987cf00b5063ea5f8bab07f105de3348ffe82cb3f7c09b4163876a3fc208bc6710f69044e8878f8f027642da087c65500e104261fc92f081e7196453a40eb932a37d2074c5d90b69037632085f481ab15541898b648197515499d8292817b04840e8940e81571b7c18f409d989a35340eb8a9c81370cc404c8113031e1e843e0408b87e21c14580854f2bd101e61f887050a4603f437086e5098901c6113800480b712dc3ec405797622ea43438bac80a31954002404f9fe24bc44a7804f112d012e20f894e808b1a1c16886b0808757543fd4035ab5620b402180170069010e02180450d36011a022c0450086527c96893331001011e023804b1f9e08fc8eb404b848a09047b14047a49a3e4412191c2808b005c02186811d86578c2ee82b301721efc0284043a822040c05e85fc80831bd420340178aa60c6c381873b0082010c00b84c72bd2045437582fd0bee245a021c0410e06154c18d87410086011494e836d017a17e2022c31b0e82010c022804725ae033c09840458c0217ec1e380bd0196268a021c0410aa6547c381831b0e821cec0218431078e0efc24484ad01960db44b689a30a2207fc2fd40438082154c21883b506361d049d685210bf63a9449d40418aa60c6c3a187030082010c71f8d891c4d010e02083e906361d04381874b0aa60594021851d25c6131c2fd85f9084224ec5c6832101b1010e021855306361d041f892ff07d21cec38181650a2607048be80450dce0bdc2fd404586361d2c2a987031c3a1fd41b783330e861ceca8f86eb008a005c17e8b2f144a14fc2fb81f3242607a43248cfa808b178475287430e761d2c19e89a312da066c32887dd042a012c17383a88087547c2a9831b0e820fc402087031c3a1d2c1a28045165e010c17384211cf20e1a022c345290e1a6c04881e9008a25cc5218e2b232a465c6b786a90c6a21b4622404583d20d1434d8045052e46448cb834d0a7e3572022c3450d361994022834d29a2194c34386f10782365c623404583d258048cb40438e861d043a585f9144a4b8a020c041043e010410d831b0e82547c2a981650e061d2c39d83e90a1e010497285f90dce05dc28b83f107da1d0c8be826300865404a658031063a39144ba81f324260d14173869b058a1d7c081804480ab09a48ca404583d20ea2021c0d5038a0c74018404186361d0420e8600806b02e43df40118b0616f2007c563258500160088f690362001481580111ed203ac02a807d00f2459c084800f03ce4b2c0d181bd037647f48f990f9006a100c211842923fe47dc23f91f509f20dec1f0939f27460abc15082a72402479445086bb01d100d603c916703ea003e002902b00223da401a80eb021205ec0078041095e129c24384850916114c8fb91f9240202741bf8775273e015c8ff4041801e01e48b380111ed2396402080451306169c0214045a40247fc00e86a7000a40ac0088f6901d6015403e807922ce273c44d936d23e608148fe8ac905b62532020c0111ed216ec12c400f8022108c214800f00821aec44d4041893e47d48fb91ff02f6001481580111ed200d40759201115a1fc49dd809d0136115413388a123f20d547c093e6801f10a48fa842323ee0dec8ff801d080601e48b38005205600447b480eb00fa042453b91e511420f7c9b6804101d207848f99147054e003c0c992012142061409d81b721f2045c8fe4041803a47dc002902b00223da4075807d00f2459c1ef936d03c247cc00781af2402273c15784808023185485091fb267247d403c9167021204f426990f903764b74a308e8700221d0c2d385a10326451c02091f9011626a42428e43128a01c2020d1fb000a40ac22a8c89187615ac3e691fd25da1c72008c07922ce47ec09e90f925ba00146c4819e800b01e48b38e5901ba06440cb90a10022114c055846308e211b48fc91f506fa00147b4900725d2100c21291fb08fa47dc09e8479008243e43f596070fde38a431283e0800b004423191f908e2114c03c916701ba06448a390a1021e065c0bd8e590276052487c91fb149a06a408b83651a5247f48f991e508f615ac15080f30009010e5dc82588023004402182891149010e44d801180f2459c06e8191228e01fc850810f032e04248038045267256f4201842f084a47d474391fb23fe47dc269813d00b60dec87c80110376581c8f28163095a010c24586ab2401037603c9167021203740f341b1a3f6052485040dd94263da403c91670376037487c41178376045a0d4c07922ce06ec0d891fd022f518c2858117035216f20fac00103d1010e0f68fe325be2fd2008c43d050646b48ed80430bd607d4008407983ee3da4850814723f6) (q (ReplayFast.packedGroup 6 0x9d41234119859a510c80f40d5807a349c05c821700024eac16c80d481db00f469380010446089c69593ab0ee603566838bf7080a2c6465286770e520ca48918d2280a30c441a58050818f031c11c8245242d031e43f9248818b08f487b40c39ee63ef43058fce8177077467240ad8a1207940568ed307ca236445e899912ae0b8c3dc40ad8786183c10f82170007000c076869e8107176c34386350f6d02063ef82ce80ff1bc451d407daa1e41c203dc3290a6901c619680ac80770cc4056403186d60682003c00700620d3c0104031921600c400392bb135500c649e80310076001c01e89bc807721ec00384050fa21ef44938007000202e410688dd00fe01f40408329064a09f417886771202127c4744031927a001c01e89bd000e101446e887b0f7a19c401d820d006100ee003803d017226f2018c07d010209e2003c927000e230c4d5803100fe01f40c6890a806301c449e400b8dde4da2003c9e500e2001c49388dd127a2d6c03f890b066a0c8c3e887df0a81001e0a3803b02322e9c03e8083010240e4003904911c225da003c083023201f401d800b20aa04cc0188ba703823fe403d90511b7636f400380c70186031403f80d509d61e1449e8927133e256ca38897103620cd419384b7025e386c27b8156801704cc0a38031007604645d381c100f6020c03e81c32092052c381800b0a42148c2a984c70175002e275808300fa2e9c0e08ff9010240e400582bd2a3e0fec01680bb9c620d1a005c0bb018e020c03e86030c32002c818414b807601f40418119174e051c01881c11ff201ec828898909f213bc826904f1b36412c0c1814b212a08a20c1c07d010639bc21385031dc9052e03e8083010240e430c903120a617ac811945304764102099c03b010601f408c8dbf2a462774597807b20a236f401880d50f0a24f4493899f137a024419381950265051e018803b02322e9c041807d010240e407280e30885046608c807d0076020403d903d138e36bc6d8803101aa26ac49e8927133e051c1938589032a2cbca9189bd0266277208cc0310232375c0a5803b00fe01f4804893d124e0cd448541198062384a06ac989135616b44cf407b806200ec976807b019e038c0e281bf03922e9c555819d0b7a060c2a98aec80f700c401d8ecf25da020c03e8dbf174e0d1c08c829d00561bac2e1807d0106020481c80e5092e124c46b89cb1b2208b481840318b4200ec03d80d50d0607bc3c28b3b097a06449e4816d070200c20f7cb2f01060204048893d124e26f44ea83271bcd035639585a11dfa26ac4ee80d512b506462d0819d1e8e06fc139403b832219f4af693430076380c3a48963012202bc493893d12b625c40d883270de21eb43398b2f1379064605781ef13ba01fc04189ab133e256c0c88da90f0a201c6d0897083df00ec05785a113ae21dc757403b80761d244d580af12b60354499891f015e01fc0408729064e27744ad85931b5219bc403880d27aa1ea436183248363267c0cad3d5104a01fc04180810aea249c49e86d32af5064603f808300fa27744cf8989131a36b43ca414783824b3c38193190a461124071857a81ab2754041807d131a201c40293d50cde01fc0408661124e24f4368957a807706440ca80a9015e01ec06a8efd0e8e231c143814703624f844be82fd05fe25d41c886dd002a0f6401d41b1810602048b98083010242bc80381451ef9051e14380830102051c2a98e3d13ae42bc8b981392205051e14389d7010602048579173028e48ba0a5ce1327720d1a06ac08300fa02043958e03029636c406a8dbe8297380c9a4872b015e5234a588265001a039422640f783fa3d5413140d5a7720a42038c9e50e960c441a582bf139601c448540cd867a027c066407581aa0952024c08b0f0a0e2c2d284bb011601240cf80af02964c8c22892a700ea0c1c07b414b89764a9c02485a5033e02bc045932308a201d43c28313144a07c4183820f0296262c98c82fa81ef0dfc253407583de01d407b81a08093022c000808b036201221c0c45b009d012601085a5264e0c4c1a2938b1d3a083c0248683015e38e422d94a126b23b1a107c5a5264e022c3a78d7e80931694993831309764a9c04583d502965144024845b190243820d8c5a5264e0c4c6c48a4103620f3c0d041b18322401c84441539a7e089c5cb408b82de153c20e8c2305fa153c0b7841d18463c046cc933907660f0c1c08a910976084c6f992c32a7a0bec08481530116583448e41538626179c37982810e861d140d88edf058e0d9c16f8d8f10ee4d9c0a98d671ae21efc52d91a7028a435a0a9d011290e083c01e801f0e1a21e498f8e0b1302054c5d087a71aa106c60d88e4304c90e062a786d709761b8c36f8f3c86ff1d344b1414b92364a9a0a1ca3f0c820a5a044c3ff0286052a042c01d010a022404387791d5a2322056c5d70c5e02b21bec5b9165e2cda1bdc03d11a50dc637b8d1c86db3bd411b8ef286cb53e408a86ea82973c8c0a590f486c711ac25342bf857e4ccc1b843558072305a1a6d10b02763e2a19ec1a114260e22190cc83059a2b3208bc3290e52045a18cc21b05f10c361a5962e85db15442aa801485c30b441658b2085b71ca41938d92858b0c9c9084153969e302c0a98a2e84670b141199165048245c2119c237046645fa162d16122be) (ReplayFast.packedGroup 6 0x15ac8ae404b8e92014c24f8001009602cc33c80c3201e02aa029c0a70096014c3a4959709120c6c04d40a78096014c05987490cf203840e581bf0cb6029a025c0530cf2012c3be8507129d030e07080a7814e06c2055d2c700a5026e3a48679095218cc6e3405391be014a049c17d0185014e09780b3178e511c9ce82c70e9219e46ba81c30c0251a42fc820d281610f436c85df09ea1c6c38c82b30a4a24ec0558ae101a20c6c24f8423026e03ec18e80932bda026c0c3805302ce155a029c053241a1824939409b8f76232c1b7915b0b5a00f2049c15501224d9c2b180930fea0dbc45c8cfb114e048404d8c26812758048c69017232e463c8ca918b00a6024a068c679038617e42ef812f0166123c3a494690db21c6c0558ae10c022f1ca23843d1aea0704319801508a6167c2d3846f09d6075406884190be6464c0db918c838704bc0598bc7288e123cb15874903863e8c31941c38e9204bc0598bc7267235d418d8429026e03620dbd18f14ce44da039c57700e5061e935926700a6059a097c6790e921b04097877d282e2b5c38c87210db217e400a9339094a029c09b81ed01b104be33c87490c2a1b040da812f030e02ac2148015113502ae3a48679015617e20c3c6790e9204bc360848b0aa6115c1a28355063d04be33c87490d8206d430a81c30aa6115c2a8870329ba05e417b821f030e51a409741878e7e2d52097c48b0cf217e4a1a80a7088206dc1c381ed025e11bc0c341c38cf21d2436081b50c2a012c44d801506221294053813703da1842025c04b0ef902ce10d95aa809f2a8cb1180190166013a029c38500a50706b0f8d0b07e62eac31940c7818e10420d8d3ff0d8103ee14480fb041618020d4c3772256027c2d741a3844e180c37186dd0dd245f431780010832482a097c6df025d001e0038e5a830b001c0c24195800e1d420c8c00704b506360038b4a8307001ca2c4181800e0b520a5ce6b059a0b4456d41478002306a099c2111ac104be25795230ac103b6000865681ab4d04b1b405f99fe353454e8181182501766218c53185d004e3a58905002501462b887f8807b04bc06a8b19171e00f461a80ed1a62017c634870100a2348c693805d19b21e2c2aa808b1b561cec3a18f1f1a0e34bc1b2812d0a661904895412f971e34ac01e8c3501da34c402f8c6917ee0cd419396210f961f84a168d2f2a3e341c1ab8d2281ab2e3c01e8c3501da34c402f8c6902660352076c0ed0df22e3a076c0ed041a02e40478d2681db03b469386450e1a21ec42292fb1a59046612b890881db348c376805f18d2101458c80ed1a5e521c696801f0cd61c3443d964915062f6466c8c2b17ed03b62028b190c9619c4700405f80be349c076814680bf03b4698864f00be1c4444087af080601bc05c8001080a083461a8c5b163103b6201800101da0464028d62d1632014406a411980be100c69386ef023234bc33686b9186a017466c812f002a0bb43c28a83145207a4b008d23065e38dc726412f80de349c35c8c35023234bc32382d1080617447258f8e8233100c08c80ed03c61df4380805d05663362076c06f1a5603b42018b8f025e34ba076c74901da2c640a58d2b0c76100c5c782270352068a076c0ed1a4e34ac31d8403042238bc42687b1049a0b2c08c414b9a5603b469385d70306052c58c418380be19f43418d2f03ea32920a5cd2b01da349c2eb863b00be052c697867b12a232920a5ce2f109a1ec4108953a81db03b46978b8f1a56100c097cd2d008a04660008c3481db01bc695863b08061d2433c8fbf1d122e3a02fc5491a45017608c8c69025e083402e82110c8e2c64691853b01da11cc02f8ca48233017408c814b0305046602e8147171e0634a8f8d07096a04bc08c85eb09ae206c3c982431a460774a834183823201740a3951f1a0e12d40c1818d80ba051ca8f852d1a0d060e4d68d2c825f04bc0a3c08f1a6104be02e84cd0bd2051c63483a50c8e04bc5418c690e9201bc0ab83d123a2216c7da41578cf64adc4a3842a82970e9c34e414780ba2e3c099d51f1a0e348c1ab8bf6825f01741d2812f0266205c41793611a5904ce29283a509b504be323877d1a562e3c2eb82270be221343d8806f049103b602e8a83065e04640478d31290e34b40768d2b0c5e0dcc32e875882331334048405d9a5e0174698866d0a8a53ea02ec1191a5e19b41a78641025e1cc43658d2302662a0c0ee80d524222c643ef884500b904ce691834f02f6075c0f481211b9504be2668091025e0c9c5fb412f9a4634bc16882a10fbe52e208ccd2f05a2507c33686ef171e58f45fb40ed95061df429280dd19b2113c0768c692a3e341c691890d03a6048440d8793029a04b45c740ed8d7230d41d28d2d065e191c40a40dd8efa0bb40f140818ce2075cb24808081ab30d413382e71a5e348c338832d05960774a5c87df01aa037451481e91c463894a0c40dd971e0cb41658d2329721f7c42281dd0ce2037466c80910de20b6c5fb40dd85da169427480630d2e0e5c10680dd1a4d03567408e7f22ea1ecc0f4843f0121014661a81e30efa0bb4a438d2d1a46024466c866b29ed00f601e8d31069601441138d2a807b000401e8d27080a02e410f8b19041a03b406a92f71a5618e408c8d2f093e12946528d2328e2399405a86772576152c6d290331102))) (q (ReplayFast.packedGroup 6 0x10e0038021003e102c05c93ab0086024438895b3110221e444180b706521da498f883d042e2be455b8b2505b21abcaf282f11626562c34285ab030e168411188b48087007c6018acb17da0b3429e8e5680631c940188091003e010caae806c8087001c01085dd0cf2102c45f9495008653040da87728087024400f84fc806300840488007003e102c05c821705b23c64388887b102600c41948b3d161618dc589403198222fb431b8bf28043024400f8e090042010c01881ab1662023a021c021000e1014a5581ab00ce2ce40218b3c80cf3824a558091003e019c607832900db2cd47054067a9560244335804309620ca460840219c1202440108007003e02e497b80670cf2102c232874d094a07f4040806d015619ac258832916a6067411380b523c609bc81940ab81223824a558c0f003e0ca4a4a8e0a80db382400f8b3901222b2c57c86690962176c0368879263e21ec42b86ed083628141ba803d02ee0c544ae8ab681032ccc7048091003e0204047cf7b096102065788bb680cf3824048801f0dda01b443d80670f66101400f82ba80cf10145794043808609fa024c20100c9010e34383fc80631014003c007003e00c40478d3b151e074c2a58711110620f40478d3b08160444ac98cba8063007c0478d3b19de2a3c29e8711110620f413540078042023c055801f0346356c6af8c07011e2e9480f887b0f9e34ec2058403006200f40038cef0222012465d81bb1a29001e2c4808f174a407c43d8181000d00c60478d3b137e102c20183a319de024400385a1001a02bc19b80310101001e29e808f174a1be480f8879263e08941788883107a207444087690e0e32ec03381f70d5e579468a82d3025604b402180071d21068e0478c07011e2cb41948b270816023c77c801f037e56cc0d1945a8157102c24f83d3015606ca0dfc08f0a4a3c6499288d2815700840c9837b004219f43a68375007a064c048800d066e083404788b710f621140558021011e1bb465d8d5b180e33bc13686852bb102ae006874d066e007c05541b3881606cc205808f1df2007c0e08add037d0706205808f1df2007c0b581bf81220ba40478643180d05ae42e85a502220e641d7816b2b1a0ae20d9c49f196906ae24f840a833b087c05c4193801a0dfa0c6c8e519f106062c4853d032502962be803c80d33d1c01e40619bde00f200cc39f00c90036006873d00320a64509800d0e7a006414994550602172200cc73d001a4e0403089e3007e00649ed4061815e284c0348a13031a159c030934b09e604e42b240618e5600f43498850807f1cfc39e89e326920672006c00d00671cfc04f8a13034100361838033001a00fc39f8367104d00fe395943d0e7e1cac0578ec727720182019c73f0e56099c1a7835f03420d7499d83430066029405782850b9200fca038e49278e05d43ae8a790d4e50f40c0847b0ea9063639594eb09b1043e0878d6a83070484486852d281102060008081021501e63a68078824f00ac74f40639d0e018c991825505ae2a846c640f585de00f203cc67d06e9019e275801f0816019c5d289b919761be42a5870b10f6220444188130f9e1da441e86af03ee5794ac981b30d121a2c2d581ab01ea24740c1818d19de4de43eb85b721c60d44a574067803e1994392945b00ce2cb419482e880cf2e9417886f9137e32ec010840b003e1c243328725011633bc42f853d06561c2c547887b1102220c3e78769107a1abcaf28067036616ac10982190a3601e401e8127295e0c5c75b41bb807a08a45844147828e073471c41b790ca1ad20a3cd4d165e35843778c4d028e0ee404894cd1ae2199c60983271c99051e0578111028e36520d8c2131ea9068e0888090831f11dc01e418b8dde39ea088c9e70221061e37f883a8223063c0478111030e2a445f78eb90612181c0c593091a75063e0888187007a2a4454080ad02b6127c6a68d1d0a66347425c85cd055e20dc5d78ba31432383c5a8411183ca168c1de84e7098212cc27485251522061c01e85bd0316063c0888061015e068c6a6858906e234746b98d61082a2cfc60984ff0dde208c08b41a3811e22dc43d88830f9e20f469d8589109e35b42e7418f868a063a0c5c18b02b5063e189840d24a1062e0478228830f0ef46f7417d837606620b3c59f0079056614a806482331ba408c41478092157a097c141230103ee02584a681a3152403240c3874a0192055c18b19764bec66340a7874e0b92040c5a10d0602bc22383b108e901960008c1b18da2d8c0538c770dde019463f866703ba0b6c5e7406581020d3c2c380911d520192053c081018602ac2b7804b031e58b4641809118be2b9c3788ea902b10206636834f018602ac2b78a5503ae029c63b804b2c5a0c346418ae7064202040f48e22814f075c06885950ade17a4377800b190603ec57380a72831002e90887e7001503ee0eb859501561c043a4877d03c61494159951918be136c1bc83a1149e00f201cc18900721d8c9e1406581561e14216801517b60192061c0c318f9034619781468187000460d80c318ee180c5b1862f044e10641a280fb01a1030e00080ab00962f3c6418c1b05a20c9c06140fba5ee482a068c34f068a2d8c0d182fc818738145b140b3844e42aa055c40b1909029e63f866b15cd026e2c0813b1ca6044a029d283250a) (q (ReplayFast.packedGroup 6 0x7240d98109037601a40528815041a05bcaa886e90dba0ac40fc819c82df06cc0dd80a082d302040bb8133165e07f42cb86f1036619f40848327136208341278030826700840d981770122042405a94f7016d01f6128807c8213042409586690101042608481fd024f199c0404109810219ac084924b0041042622c81f081e707843a3409d83d202748c240e59f76345a06ed539297e177481d893a814b02040d980e88077042401d8001068a06ec189894700de3e4a045d1811f26051485c403b815a00ec1f88ecb01160bf442e8b008077042404581fd0a9e07bc99280a50e6200ea052c109011600ac08481b30a9e4c9407e81fd03de175c088808b0382133c0b7403b81fa008401d808e80f310e42ed821480d30c9c0bb4035806a0d4a032d0cf21aa15ac83f402b8266008200ecfcd06c23ce2008c0790022012c114401180f200ac0f6870100220074072848b271a188436f8160802301e40088785135d007603c801101e600ac2d281ed003a01944e28f5f024e11b403481cb040d01a64e2816902fa1d5a032c079005607b438093390c3a188c160935d005e4cc410181fb278608ac2b4402b83da01e438086e5292212ec3a489af0c3a1e243114011802210a403c81ed24b61d0c20e87011b560444721875b1e3e4e32008c0790056122403284dd09be154447a801080cb00ac244807903da1df44a481090b8900ae03c802b021226ba015c079267200ac03480a500ca0f9c2d1846b1c5207a2052c8f510a10196032800101ba07aa015c079276200aa032c07927620194015c0010055019699c8069001e085c0528065233215ac89d40a59e4e15ac7a5402b935e01e406e84a707c60d8c4a480f3228202940b9802b04b24ce40f58b470e2e460c0328f42842f3d3c032919c814b03744a48783082e565c05241eb947e07ac14b40dd80f203740f641cb88d651cc7d940f380f207b438083c50796129c08483f680f301e40a78079045219040fe40a583b2029203cc1ed003a0e5c03c81fd042e04441e283b3083a086407e81b301e6013c4be820d010207542ec81cb0b6903ce0f68217078a107452580f314a20bf2079c1ed00f2085c21483c51496086c2f2841d043236640889339043e0c0ca5d86210d760e3c44f80c701e613b47af8f3f1f19087e0f68217078a292c17e421b878a504a10ccadd14a20ae210bc21700f307b4ae8800103da57441e493d11c620d4ca5f9339003a01e404e93410d1e16ec19f862083db08640f781ed041e0f0c0fe4219846a08643178d42843308d410f842915ae08643178c468433086c11a82190c5e0d5c606421b846a086c3a489650c5e345a11ac21b043e10a456b82190e9225940258d15188634ec116c357180d087e10d804b041e082c6aa421b8452087c10d42298786289a10cc21f04322ea410783c30c5e357a10cc04b04522b5c2aa821884531d24a48896500962ea42e08235043208a4116849f085236ac25286d7047207a44b18b74847314cc0ee919b0c0a18248d182ad22d908d6025862f172108b63178b56845318bc5c3421f84020f0c10f4007800e0764271421f8c8218d46aa421b9abe18bc6b44219841e082c5ce4217841607f2109c0b70b5a02e20c6c5890b1a0632032c40f00c901be0378064841f18ec032420b8c8e0192104c54300c90806326806483d718fc032403d888e00f20f0c5a1007907662ce803c83931cac01e40638d2e018a039d4a100e5065e1938e04832719b4a8d40ad859202b202dc58b00b505d631a824a82db1b8c104416b87260da20adc00102d62b72081c27b04a2020207ec0b70b2a023a07cc1030c2a222c18240e7846a0e24073814502723c3411b8f0e81cf0db412184d0819745fc87991650c12345a024c8890091028605b817710de023a03cc1071e520d4c0f5404f8002020424f95d9009e0b7c3a6867d093a50d49c9807903b203e203cc00d0e8e1e740cb899d1dbd013e23281fd0bb23fdc16f874d0cfa576424f84a5093a1a1434c80e7009e064c03c800d0f3a0784200817501420fc438280fd0a42148c37280cb0a19028601e815b03920284095404f8cfa1294aec82df093e013a087c16d0079000e001810e83fb000c6b041478006051a0fbc003141904ce001813280bf000c02f40ad800602b20fac00306e107c6001837c835f000c0d740f3800603ca04ec003013907be0018d6a83db000c26541e580060b0a0eac0030fa9072e001855c8393000c66b415b8006056a0e2c003082904a600181288387000c6a441c180062bda0dfc0030f7d06ee001938a836b000cad241b3800653320d5c00313c1068e0018b70833b000c612418d800632ba0c0c00316fd05de0018c4c829f000c6b9412b8006332a066c003182502e60018d1c816f000c6a640b5800633fa055c00316a1029e0018ab4811f000c54e4081800635c2036c003074e2cbc6b040438b2614fc053403180062eca010c003167d007e956803c800f12f401e4003800e007c20580b90786067410b814f0005007e00384050086001c0a7802100621c24a3f840b0172085c0338f192756007c386887b102627fc0368ff10e8a2f6c2ad80cc80db0e5c4b689a5031a00f2021c007004200c420580b900ce3c649d580911c12525413440318e4a001c01080310cca102c05c80431e32019e16c81fb0ee5) (ReplayFast.packedGroup 6 0x25601981e8811f00cc173408d80662b52045c03315b502260198ad8810f00cc5ac40858066312a041c033188502060198c4880ff00cc623407d806630fa03dc717000101e6019814a80eb00cc0a14073866e06843a380a9051901b60218a6c80d3010c535406780660414039406580662232030c20901a2339202fc03b0029014e000803b0aaa005600a8004806300c406b8c9d009f0d5c5ee40318062346a021c033170230bc672804306ae2fb2021c04319de00040198cd5002e012c61784130fea013c1688033003607a47259176809f00040258cfc8087339402180330cda30bc1978641017d010e0198c2f03ae00040198cd519fa547c0f48947082601bc3fa8f44808308040378f06807b2d4c0968bf2806b050478b403391be0002010d0c5048a3bea009c00104620584372938c800b000406483450026008406a803d0009004e0199639006a0ad4009889a806b0d14019c001006a0d2c019403da4a6088c11b823b079a471421e9230806b0004019874b057e004c01083cc80675284010812f0115004e0098000805f51dc5cd402180020324010402b9982089c5b94021800200ac0258021128e112c173802f0caa50448dd402f80023aac3a0828280430004015804b06660084037844b05ce021444d86550eee0bea010c02b004237ec22583191d2e0a940174021800200ac02582e7117200847c2402f800203ec015c8c50056082c4a3806f1f3900ae00088c506de54743dd802f0012190446581e30056312c018c357182100be00090bf2a3a0bfc17d82f5026a446409d81391f3a027c8c4402b8002231400486411196078c5d84029a52238ba010c2cd2969006e05d8c2e802308cc445868e801f0034a7c84e2801b000456b85a503d200ec0ec80770e861c6436d84e52672004400780891c7a019400e814900a5002631788c48007000456b814a8003000c01d800d00023a5c0568b1507ea005418c4001801a006c00180ad000200ec189861b0011006e0108002801b0034001803b0052006c21f4029819a000c0068ebf036616940fe800103620a9c08c83970052044456e817704ee2a841068327119a0984087808103aa06340744029801a000c75f81b102324c8c01d855e804310fc01d801b802a0004001811100e9003600681b303fa1bbc09380010141003600081ba80130004001803b0abe0272000c00900060004056815b025203f412e81fd010217640d9811103aa1bbc01d87ad104a02e4006806115420bf4030820d099d0036001803b04262c2409540098006000408880ad03aa02040fe86ef007606c400485a51d7e2b7413b8b65054e2f6c08c820d05ee04741cb8155021e084c2b9812a801306cc07e8003007602e404781f7016e03342998d5880070334001800d0c6a07bc02f80010c8207f49d5812b016e177405a86f100120084166809102121ca4194811700fe1ecc40c88230eda219435986852982040c01881f50172071404a83b9044a12d41578f050a0216cc0c2400d803602d437880090042024400680028037017c00080290036240c001800900420b3435381c5005602d402f80010052006c48180b90a5a07149d587ab001204842ad808f17a644aa015d0b702ca41ba014c00903fa000c01082cd019a094c040400d836601ec06640098062000c006962d03fa190400480b5025600a435783b901bd00a605a80090256165cb1681fd03ca180c1dc80290d9226b40404029800602dc05a8597035604241dc8921106e2194af295932bf61ad40ed81cf054603340c882f10fe61f6c34a81ff0d7a12dc2db400d83de006c00680308037000c35381be801b02440018635001202d409583b90d5e081443286cf102601b426b400980121bc405a4009819a002404780fd021202dc20d8837077209aa004c68300be0004001800d066e02bc0348009021600bc00d803d076255ac2198393010202dc1dc808315be07bc01480b88013021c0d3815c8007053c00480030c2e000c516855b038a4452001c03500be000417d865f093e017c027802b03fa08343a68abd000a04240d780030302029c01980aa806b017c00082f90cbe000c018402b80be013c000825d0ea5002605a80b7029e14fc004812100560262019c3290086068a015c05f009e077c000808f004200c40668081036a03dc015803300820cec0f783f11d960bf406e820d00fa07f2015c05f009e0334018802104a203dc019833b00ce00d40fe802b00f9019e02f833b0256013c066803100421bc4000874d041a01f40fe867900ce03cc0f784b700f100ce6e680330b8d01f6194810902560794838807d2a56210c04681e127aa0eac0cf409980be053c00481210a7e164402781f5011e00c405c80cd0132207ca6b81c901ea07840958e47010207f40158050813312d43788813101648542ea839724ae07f42ec80808013002402f853f0b22013c084808f004202640d980cd096e071a04cc04f0392078407a8e47025602040fe802b1341002602f804f02f60084066879f01ea04ac04c9213001100f601e843480d30dac0d6405f819a05dc04883450376017c08483131d36070cb1d405f819a017c0348133165e07f40d98177016a051c1dc812b064e0e6a02fc069021202d4047812100bd01a60998b2f03fa02d40b480690186127c0954069810205a437881330122)))) (q (q (ReplayFast.packedGroup 6 0x34010809d001602a403e853f00be005c0438143044e00ec03192f72bee4ccc02386870101018e006800b010e008404e805f002e02cc0a1403b94260a0490b817b01d200ec880405f810e017c03f8635044e482c0638a130501017eb1680830c82431201ec0e921a5005e3208635028e58b40a1400b8042002c6018165064e005c5cd8d1105a2301200bc0170063000c67286f101222e6c309963e8017000c048802103ba00c4aa98033002e2fb46778327001500ce0018cd517da0d5c5c0403183ba008429f80330062381c40d87e70f260b1401e814c8067005c07480030a7e1bc40ee8091004200cc603864121a500ce168809d0e520c9c661800b0d5a051c936403180061bc4048802117162fcc168963d0cca3462013c00300c1008604e800f004e0134042816f001e027484581dd1a9500360188021001a023c041807900bd0036047800d004201e4001803300be33ba019c0030122017c69d8b2d0a7e0774338832d0066049c0748d1480bf190485b403b825a02aa006c08f00190086018803b00bd00364a38413001a0084166813280bf251c0478079001900ee001808f0062005c01d80a9015601e40df805302ba00ca029c003012100ee0ae8031002e023c03c803b156e2c4c0998c05159500ee001809d002e19c401d8dd5216604bc25a852d012224b201dc09d02c242ca019c4b50a5a37544964031813a003c04780278042050485990c52116090404f909a80430084859400faade0212006c06f04023e3a001c03b002a000c066800d09c5000e00186db00a6037a003c12b0169000e3a1807b09d2017c1e280c901e201ec044803b001e00cc08880ad0e86001c27180770dd20bf4110830314a2009c031808f000600c408b80ca81e3017c3a180c90e8201ec0b480f1078a06c472840f18e8601ec27440cb819645e2019c07b01e2121c01940f180261d0c03d84e9007601ec007805f0842036206ec1dd0fca50ba063d20b26664bdc05840c580de3ea2053c387018e0266097853f02c9022600684e30db603d40888180800b0374002407b80f60012021c04313e500c61c6810d01fe3b52009c005011203f40de810f034e025403d80d10062108c76580a7093e026408280f10cfa004c35d81b10515029e044809501fa06f40188423021e069c222935d0d42179408140998112025407e81bd0062108c765861501ee127c04c4013884603440099346813300140d38e7d00f603ec0ce81bd05fa0834a40809902ca0e1a04cccb51c120e1c099812f02c2051c770808100a206ba018c10f06aa03b408481aa805f1c9c0d28031018a1ecc01784b70fbe05940af80a708be0262018c6ef0de233ba017c727034a031413884b71d4200bc018805c820f284c08c81b9033d031605480c11985026e2c0809b0276091406240f1851e55f2057cecb01e202ba082c6e3031205ac60b40f78bba012c04480d1034e043c03280f7002a0d54350861f020a05b414f40f78bba012c06886a10c3e04149a0841f0bf902be1f580148113034406f8095021e069c044874301ee060408380af0f86067a044c0d101be02243a1817309c621cc0c641279d1a3a3c661408d812a1d0c0a7408982c602a406880df038a0254093811b038e03dc0d38fdd0112021403282cd011a14fc0a39236811b0b34320853f24910226032808d011214fc320813324d9058e06880df038a0254093811b01ee02440e6816316160cb4a2087df19de33f41a482110c823a620b1c1c5012a071c07b81a71fba02440e6815d01a2037c093811b01ee058c0c286f100f2072c66141858a7e2cf433686ad030a49220b1c6f101ee0b2c1ad87df03961ecca268671039d046e3a1873b0e82034497885dd1d26058c49d811b0731073e57993ab1abd072e29f8e8e838f03dc04881cd19ca1bc403e8b9b164a352c33882db1805071606880df0e7603dc9d3829b0387122c24380130c4107060668ce4822f02ac08b8530837f199404041bb83c204a2039c025011e25ac1548072836b01341a04065a67e019208dc11b262d06ce0218a70835f06bc5b9415f85c20d6207cc12f0186051a052c0a90186006405240f3884e03ca019c00d0076057c44784bf09c1006e019801a801300cc004400181f200020d7c033168100e601980388097012c00041ab80660f3a02ec03300b9069e01994a08347496c000419d85da00020c4c0330311005e00b8000832300cc12f418d806608720c2c03307ad060601994f482fb00cc1ef417b85d60002012c033004903be01980ee818300cc060404d806601320bbc0330b6105ce1ed800082df00cc6ba4169806621220b2c03306dd058601987ba82bb00cc5ad415b806628fa0a7c0331449052e0198cfa828f00cc46241438066232a099c033117104be01987f4825700cc49f41299dfa0002093c033067104760199600823300cc51041178066580a087c0330aed042ea8f80008213548c0004105a72a0002081d38d000103f601993ce81f70c6c00040f78efa000207ad32b000103ce975800081d3154c00040df8e32000206ec71500010356381800081a31c0400040cd8aaa0002064c749000102fe0198c26817700cc51e40b980662f1205bc033149102d6019890e815700cc61940a9806630ba053c033183902960198c1e814300cc522409d80660d1204cc033186d) (q (ReplayFast.packedGroup 6 0x5c0a3808d02ca082c0378f511f6a074c021804c802f00e40258017008e022200bc0390096104c4a3803502120134048400f8826003c009801903ce006c025804d004e4f4400b86330826251c0589341070d009e4a3808d02ca01bc959401b894e006600780050026012c33d803900a6009c02d8019006a02340a5806f017900662098063003601a41059194801f104c4a38019001e050c21b8005008f19ec02d80358096104c4a3806f00f60254105815b1e89003e01a8047041e003c03d40478096083c03280c3008e083c03dc413128e0312032c413128e051c062404780de082402980bd008701e40a540358826251c0318023086e19ec02d803c8033010c00c80230096018c016802f004200d403d86730c5900660218005128e012c0268019001202340378fb48033012c0268413041e006406192628033083c20989470032089c0634019809a104c4a38b6d00de00647cf40438286104c4a380650086012c0378047009a3e547cf40658286104c4a3800500960134032809180de3e7a032c01900c9005e06881c2801b005c00640038006029a047c003013101a60018068811b000c07c40898006029200dc00300350166001805880f7000c0ac4079802e055a02ec00300b901d600b81a280e7000c6724071800622aa036c0032aa501960018cb280c7000c0974061802e4fc202fc017066d016e00b92b680ab005c07d404d80060f42024c0030151011e0018ce68087000c679403f80062c2a01dc00319e900d60018c96805f000c5c0402d800633ba012c00319a9008e0018cfc8043000c5f6401f8006005c08580ab012202a40d18525242a2044412807d251a02fc21c8080803b042c68a40178192001200ac1c9021100460258004801707240dd400782e20aac84581491e89001604e802300160084090802f001e052c00380050022053c00a8947040203b41c4401581d200d2008c74300910016005800f004204840a580051b12371409b9063022a04fc09a8e33029e009407080cf01c60bf4016801f0b4e24bc00895651dde051400b801c800b0054011800f000e001400b86410c6a023c099814702860b343bb801305fa504429440058016003c01081210296008c0038015006a00141c4801300b603bc0be81430136108c0494005800600140b0801502ca026450984270076027c0cc81a102aa52a40f0403b9b9a0bf43748ecb22fa050c1858086806b000c04c803501be00ec01f83768077005c3208635028e046c0a1403581a21b740a182fd0c6a06a2017c0030046002c0108121006a018429f803b01f602ec017803f942605da01ac035005e284c4a38141008500be017802300160084090817d00aa00fc050402f8046002c0108121070e016c01780b6806b00d409b813f01c201344978386806b008c0558087025a005401a842f2239010e07d80e902ee02548c84035801600d4021805b02fa0e0a021cfa902764482011c00b0042048c090811f00460b4401f80430026016c032804700be05e40a18a1311f618d482285fd247e3a548f791c1028e13541ce8071074e06543b880a280bf016c03280470026027c02f86350285017e7c7811300de023407d8dc480b7004c73a92f705f9011e91c838723ce027c1794043804600fc01086f100860274023800305a2016c2948d89033607842d3816501321c9c0d781dd01ae45fc19680170265016e5098947034206b40cc816503c203ec0aa81dd08ba0582021c02305a200fc0058021024202740a59177028a05047c3403f80160084090804d036a023c597817d004a00fc17e814b05ea04c421d8641151d00fe005808f03621e6459781b50042048421e814b075a002c0a280751f51009604781b10f32013471c8025007e0a2402a8e33002e0e22011c043001e008c0be80558016023c0d88799009a027471c8025007e0a24719803588ce04e40a28034807f039c7688130804b023c02680251426040421e8191007e01cc0cc4023801e02740118047805e011c1c3402f805e0bf40588e751d96284c4a380af07de06b4079402f80165044a40802f1b12053c09b95770093169c07d84a6805f10ec2338097048a04e401a4023801e0274009802301624bdc1c34023800607345098947013e23ec17e85fd1b9a1ba436e8091034e041c0bb802303c2169c07d80df12f61494017404782820152021c00b0042048454d4041800602a41688cfc8043000c0108b2f0152024467281dd19fa2e0467786ef0cda0b6c5f6403d800606ca010c0030182023c054800b19ca0774021803d01a2035400286dd05fa01040108dc5069a05249134041827e027c8bd813d21d100f60018043018200f40208a1302ee10bc06f4043800602a467281dd012203040478043012a01b47128e230ce25062020c003015233940ee80c1011e002c02085250292489c06f808d1e81010600180c1011e17240548ce503ba000c04880c1011e02a4097809d2aa605fc91b8e83257e45dc03d866310564adc04a403d800602a4013812f01220374672403b800602a429680aa8043036471e8137026a0664016887708da0122006c7cf1026016c0c7400b8042002c4a380408017000c04e8021001a002c05486f100fa14fc04380b90e520bc402f80170076034401e80ab096a381c09686ff10224c7c40e8765030e0f74280403b8006) (ReplayFast.packedGroup 5 0x54645cd401f8c5e089c08e809522e1006e007803d0036218c5028b3d03a2042c0c18b128037003c01e8bb114362adc0858e2f08c22e2a006c011001218bc0018037001a006c00f8049010e1bf411381750116017c05f805d0b2e245440789210276212c3e4881924ea0c3a00fc62f05a2007c0148ab7032e2b2a00fc6a70c5e017c00f802f16e6248443280570325007e1688045032e303a00dc01b0d4e0124020802f032e008200dc0110d4e14fc03e8031180500360068007004614fc6a54007801e042c003801a801b003c004862f0bae000c01b800d0092021408581090156036c05f400d800600dc004800d0c5e175c00180371a960424039800f0216344406d8cb0801b18bc2eb86ef03ba014c49a800d17622cf402f806b05b63042006c00f02160424019800f0216003433e800b00c201dc0f980d300564862006cb1301b62be2004c011001e000c01b8ba90076355403f8027001a35a408580090212345c66084b5025a1bfc15b8811103620743f384ff1a8603940ee800b28822cca006c01100fe355433682d10c82007c0db80111aaa1904013803b124233040068b331aca0494606401f803e350a013c011001e00ec378807f1aaa2ea454a859903a2060c68b810b1ad219b411f8c0c8013003c08580091a2d007e29280750a7e00ea004c52500ea00ec2938d42800700240478009013a000c234400780b214fc0124003801e001c004809d1d4a023c00180671e8a172c7d3805520c5000e0078009013a149403a8005021658240014007801e00242928075003e03540858027013a059421b960b1ed6054c0038f8705a201f2003c09d02fa001a013c09d001214940b282dc803f002400dc0730a5a344200cc16518060bc436a89308013003c008800500120056041801d1a7608b45d240098022003c004800501d2006402480ab00fa021c00a81cd023a006c2d6807709423f342d3862f00ba007c03f401b809207240058109011602fc040821100a10056043812d0092060c0a880b70f221e3c409881d056e535c00a80be803300640078009038203a40194019801e1bbc004805301d2006468881dd1716005e00b8c9d0ce60b6c5f9401980a6001400b8019074e0adc05e88111036204c98f87e70f2620dc00d8b9b14360774a208df500162ada00dc12d12c205440ee8c0280332dcc0278cb0802f003c24f80048013002403a809d02863e92004c0111f9202740048fa4801f003c009c6a70009003e00780050826251c0248013002e10dc0258019021201340448090803301240098035002f012c4a38143001202340378fb5009a01e40a581211e0d004e02589470026))) (q (ReplayFast.packedGroup 3 0x1540ee801703ba0034003800900a601d42928357030603ac0058acb1c12062a005c005001628ca006c00f000e0024002805300ea149402a8025007a00bc03680730316077401f80eb001500260078011002a0012003c011000600dc004800d174a006c5478013000e042400f800f00220074041800b1a760774075401f802200b465d85970de2020c5968cb51a763be4a0c401380222e9400980828037003c0088ba5005a020c0e88183003a004e6af82d1032e301a006c00f001a00f4009801b010a021c05b810b015604740c1401b801e004c004800d007a006c0d8822f003e2ec450d80710216001c0e88b8b121a) (q (ReplayFast.packedGroup 2 0x21c055808100fa004405f867b00b604740c180b6800f003c00486ef00aa00340038b9b1a22351ca9884b50e4a176400c4007801e003400380090dde001402980750a4a01540018037001630845d68b8b0316199c55b812900222dcc08481670a8e286a008c00900061af412180508017003c00486ef00a6) (ReplayFast.packedGroup 0 0xa0004007800500aa000c01b80070092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37522 : (runProg 6 (evenMask 217) (s37522,get4 s37522 0) p37522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h63 h64 h74 h76 h84 h90 h91 h93 h94 h104 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s37522 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,Z6919,(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z4934,(R Z7596 u28 28),(R u65 Z847 65)⟩,⟨Z1817,(R (R Z5570 u93 93) u112 112),Z1817,Z1817⟩,⟨(R (R Z2612 u116 116) u122 122),Z6240,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3862,(R Z7067 u74 74),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,Z5034,Z7831,Z1103⟩,⟨(R u7 Z1996 7),Z5705,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2816 126),(R Z6495 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4359 u91 91),(R Z7225 u116 116),(R u71 Z366 71)⟩,⟨Z1352,Z5271,Z1352,Z1352⟩,⟨Z2213,(R Z5789 u112 112),Z2213,Z2213⟩,⟨(R u121 Z3046 121),(R Z6742 u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z655,(R Z4608 u117 117),(R Z7444 u28 28),Z655⟩,⟨(R u1 Z1675 1),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2345,(R Z5960 u74 74),Z2345,Z2345⟩,⟨Z3386,Z6826,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,Z6950,(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R Z4968 u93 93),Z7636,(R Z913 u84 84)⟩,⟨Z1848,Z5603,Z1848,Z1848⟩,⟨(R Z2662 u116 116),Z6304,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z271,(R Z4068 u93 93),(R (R Z7097 u28 28) u74 74),Z271⟩,⟨(R u7 Z1137 7),(R Z5209 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2069 104),Z5726,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6548 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4412 u93 93),(R Z7263 u116 116),(R u12 Z453 12)⟩,⟨Z1469,(R Z5295 u112 112),Z1469,Z1469⟩,⟨Z2240,(R Z5821 u112 112),Z2240,Z2240⟩,⟨(R (R Z3123 u116 116) u122 122),Z6761,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z4648 u63 63) u127 127),(R Z7484 u116 116),(R (R Z704 u74 74) u94 94)⟩,⟨Z1724,(R Z5496 u91 91),Z1724,Z1724⟩,⟨(R u126 Z2384 126),Z6028,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3456,Z6849,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,Z6986,(R u1 Z44 1)⟩,⟨(R u20 Z983 20),Z4986,Z7714,(R u20 Z983 20)⟩,⟨Z1894,Z5640,Z1894,Z1894⟩,⟨(R u20 Z2679 20),Z6356,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4118 u63 63) u127 127),(R Z7141 u74 74),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R Z5229 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R (R Z5746 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2926 u116 116),(R Z6648 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u12 Z553 12),Z4484,Z7308,(R u12 Z553 12)⟩,⟨(R Z1579 u63 63),(R (R Z5418 u91 91) u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2256,(R Z5845 u112 112),Z2256,Z2256⟩,⟨(R u126 Z3201 126),Z6782,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4696 u117 117),(R Z7520 u116 116),(R u71 Z742 71)⟩,⟨Z1751,(R Z5518 u93 93),Z1751,Z1751⟩,⟨(R (R Z2450 u112 112) u127 127),Z6092,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3533,Z6870,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,(R Z7041 u74 74),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5009,Z7773,(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 Z1953 104),(R Z5673 u112 112),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2744,Z6428,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4313 u91 91) u93 93),(R Z7178 u28 28),(R u71 Z330 71)⟩,⟨Z1224,Z5252,Z1224,Z1224⟩,⟨(R Z2183 u122 122),(R Z5771 u112 112),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2959 121),Z6720,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z620,Z4560,Z7400,Z620⟩,⟨Z1639,(R Z5452 u91 91),Z1639,Z1639⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z5862 u63 63) u127 127),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3325,(R Z6804 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z787,(R (R Z4729 u63 63) u127 127),Z7575,Z787⟩,⟨Z1787,(R (R Z5544 u93 93) u112 112),Z1787,Z1787⟩,⟨(R u121 Z2542 121),(R Z6160 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,(R Z6892 u74 74),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3672,Z6923,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z4954 u91 91),Z7602,(R u65 Z854 65)⟩,⟨Z1822,(R (R Z5577 u93 93) u117 117),Z1822,Z1822⟩,⟨Z2623,Z6252,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,(R (R Z7072 u28 28) u74 74),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R Z5039 u112 112),(R Z7852 u116 116),Z1114⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5709,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2828,Z6508,Z2828,Z2828⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4366 u63 63) u91 91) u127 127),Z7241,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1360,Z5275,Z1360,Z1360⟩,⟨Z2221,(R Z5796 u112 112),Z2221,Z2221⟩,⟨Z3071,Z6748,Z3071,Z3071⟩⟩,⟨⟨Z666,(R (R Z4619 u63 63) u127 127),(R (R Z7451 u28 28) u116 116),Z666⟩,⟨(R u65 Z1695 65),(R Z5478 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2351 62),Z5976,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3425,Z6832,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,Z6960,(R u65 Z30 65)⟩,⟨Z943,(R Z4973 u93 93),(R Z7646 u28 28),Z943⟩,⟨(R u104 Z1855 104),Z5608,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2667,(R Z6312 u28 28),Z2667,Z2667⟩⟩,⟨⟨Z290,Z4084,(R Z7103 u74 74),Z290⟩,⟨(R u7 Z1145 7),(R Z5213 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z5733 u112 112),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨Z2879,Z6576,Z2879,Z2879⟩⟩,⟨⟨(R u12 Z496 12),(R (R (R Z4420 u63 63) u93 93) u127 127),Z7287,(R u12 Z496 12)⟩,⟨(R u62 Z1509 62),Z5300,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2244,(R Z5828 u117 117),Z2244,Z2244⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6766,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4670 u63 63) u112 112) u127 127),Z7489,(R u7 Z713 7)⟩,⟨Z1731,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1731,Z1731⟩,⟨(R Z2396 u112 112),Z6044,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3501,(R Z6854 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,Z7003,(R u65 Z65 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z4990 u63 63) u127 127),(R Z7728 u116 116),(R (R u20 Z994 20) u28 28)⟩,⟨Z1919,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1919,Z1919⟩,⟨Z2683,Z6372,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z317 7),(R Z4200 u93 93),(R (R Z7150 u74 74) u116 116),(R u7 Z317 7)⟩,⟨(R u20 Z1189 20),(R Z5233 u93 93),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u121 Z2126 121),(R (R Z5751 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2940 57),(R Z6668 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z561 12),Z4496,Z7323,(R u12 Z561 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5424 u91 91) u93 93) u112 112),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u12 Z2260 12),(R Z5850 u112 112),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 Z3301 126),Z6786,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4706 u63 63) u127 127),Z7535,(R u71 Z749 71)⟩,⟨Z1755,(R (R Z5525 u93 93) u112 112),Z1755,Z1755⟩,⟨Z2458,(R Z6108 u74 74),Z2458,Z2458⟩,⟨Z3574,(R Z6879 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3829,(R Z7046 u74 74),(R u20 Z157 20)⟩,⟨Z1077,(R Z5014 u112 112),(R Z7780 u116 116),Z1077⟩,⟨(R u104 Z1961 104),(R (R Z5686 u63 63) u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u62 Z2780 62),Z6448,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z334,(R Z4327 u91 91),Z7191,Z334⟩,⟨(R Z1231 u84 84),Z5258,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z5775 u117 117),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u121 Z2963 121),Z6728,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z626,(R Z4576 u117 117),Z7414,Z626⟩,⟨Z1650,(R Z5456 u91 91),Z1650,Z1650⟩,⟨Z2308,(R (R Z5867 u63 63) u127 127),Z2308,Z2308⟩,⟨Z3335,(R Z6808 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z4922 u91 91),Z7581,(R (R Z807 u76 76) u112 112)⟩,⟨Z1793,(R Z5548 u93 93),Z1793,Z1793⟩,⟨Z2560,Z6180,Z2560,Z2560⟩,⟨Z3620,(R Z6897 u74 74),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,Z6928,(R u1 Z18 1)⟩,⟨(R u20 Z877 20),(R (R Z4959 u91 91) u112 112),Z7615,(R u20 Z877 20)⟩,⟨Z1832,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1832,Z1832⟩,⟨Z2652,Z6268,Z2652,Z2652⟩⟩,⟨⟨Z261,Z3876,(R Z7076 u74 74),Z261⟩,⟨(R Z1123 u94 94),(R Z5047 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5713 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2849 u63 63),Z6520,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4376 u93 93),(R Z7248 u28 28),(R u1 Z398 1)⟩,⟨(R u90 Z1433 90),Z5283,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2228,(R (R (R Z5801 u63 63) u112 112) u127 127),Z2228,Z2228⟩,⟨(R (R Z3097 u28 28) u64 64),Z6752,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z680,Z4632,Z7457,Z680⟩,⟨(R u65 Z1703 65),(R (R Z5488 u91 91) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2360 62),(R Z5992 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3433,Z6838,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,Z6965,(R u65 Z34 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4977 u93 93),(R Z7688 u28 28),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1868 u116 116),(R Z5618 u112 112),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2671,Z6324,Z2671,Z2671⟩⟩,⟨⟨Z294,Z4100,(R (R Z7116 u74 74) u116 116),Z294⟩,⟨(R u71 Z1158 71),(R (R Z5218 u91 91) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u104 Z2082 104) u112 112),(R (R (R Z5737 u63 63) u112 112) u127 127),(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨(R Z2900 u64 64),(R Z6596 u116 116),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4456 u117 117),Z7294,(R (R Z540 u76 76) u91 91)⟩,⟨(R u62 Z1520 62),Z5304,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2248,(R (R Z5837 u63 63) u127 127),Z2248,Z2248⟩,⟨(R u62 Z3183 62),Z6772,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4676,Z7498,(R u7 Z720 7)⟩,⟨Z1739,(R (R (R Z5507 u63 63) u91 91) u127 127),Z1739,Z1739⟩,⟨Z2405,Z6056,Z2405,Z2405⟩,⟨Z3515,Z6859,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3787,Z7024,(R Z87 u74 74)⟩,⟨Z1032,(R Z4995 u112 112),(R Z7738 u28 28),Z1032⟩,⟨(R Z1923 u117 117),Z5658,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2722,(R Z6396 u116 116),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z321 71),(R Z4228 u112 112),(R Z7167 u74 74),(R u71 Z321 71)⟩,⟨(R u20 Z1200 20),Z5238,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2145,Z5758,Z2145,Z2145⟩,⟨(R u57 Z2946 57),Z6708,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4528 u112 112),(R Z7330 u116 116),(R (R u12 Z571 12) u28 28)⟩,⟨Z1609,(R (R Z5429 u91 91) u93 93),Z1609,Z1609⟩,⟨Z2271,Z5854,Z2271,Z2271⟩,⟨Z3317,(R Z6791 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z770 12),(R Z4716 u117 117),(R Z7544 u116 116),(R u12 Z770 12)⟩,⟨Z1759,(R Z5532 u93 93),Z1759,Z1759⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6120 u74 74),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3591,(R Z6884 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3835,(R Z7053 u74 74),(R (R Z188 u76 76) u84 84)⟩,⟨Z1086,(R (R Z5020 u63 63) u127 127),(R Z7794 u116 116),Z1086⟩,⟨(R u104 Z1966 104),(R Z5694 u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u62 Z2787 62),Z6464,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4334 u91 91),Z7198,(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),Z5263,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R Z5779 u117 117),Z2198,Z2198⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6733 u74 74),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4587 u63 63) u127 127),(R Z7421 u116 116),(R Z646 u93 93)⟩,⟨(R Z1654 u94 94),(R Z5462 u91 91),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2318,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2318,Z2318⟩,⟨Z3372,Z6815,Z3372,Z3372⟩⟩,⟨⟨Z811,Z4926,Z7587,Z811⟩,⟨Z1799,(R (R Z5552 u93 93) u112 112),Z1799,Z1799⟩,⟨Z2584,(R Z6196 u28 28),Z2584,Z2584⟩,⟨Z3644,Z6901,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,Z6938,(R u65 Z22 65)⟩,⟨(R u90 Z907 90),(R Z4964 u91 91),(R Z7630 u116 116),(R u90 Z907 90)⟩,⟨(R Z1843 u40 40),(R Z5591 u112 112),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2658,(R Z6288 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z267,Z3881,(R Z7081 u74 74),Z267⟩,⟨(R Z1128 u94 94),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2057 104),(R Z5718 u112 112),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2858,Z6532,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z430 65),(R Z4400 u93 93),(R (R Z7255 u28 28) u116 116),(R u65 Z430 65)⟩,⟨Z1455,(R (R Z5291 u63 63) u127 127),Z1455,Z1455⟩,⟨Z2236,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2236,Z2236⟩,⟨(R (R Z3118 u116 116) u122 122),Z6756,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4644,Z7468,(R (R Z699 u74 74) u94 94)⟩,⟨Z1713,(R (R Z5492 u91 91) u112 112),Z1713,Z1713⟩,⟨(R u62 Z2367 62),Z6008,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3446,(R Z6844 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,Z6976,(R u1 Z38 1)⟩,⟨(R u20 Z976 20),Z4982,(R Z7703 u116 116),(R u20 Z976 20)⟩,⟨Z1879,(R Z5633 u112 112),Z1879,Z1879⟩,⟨(R u20 Z2675 20),Z6340,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z298,Z4112,(R (R Z7128 u28 28) u74 74),Z298⟩,⟨(R u71 Z1167 71),(R Z5222 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z5741,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u104 Z2912 104),Z6620,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4465 u63 63) u127 127),Z7299,(R u12 Z547 12)⟩,⟨Z1556,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1556,Z1556⟩,⟨(R u12 Z2252 12),(R Z5841 u112 112),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6777 u116 116),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4689 u63 63) u127 127),Z7508,(R u71 Z733 71)⟩,⟨Z1744,(R Z5513 u93 93),Z1744,Z1744⟩,⟨Z2438,Z6076,Z2438,Z2438⟩,⟨Z3524,Z6865,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R Z7037 u74 74),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,Z5004,(R (R Z7764 u28 28) u116 116),Z1046⟩,⟨(R Z1948 u40 40),(R Z5665 u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2735,(R Z6412 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z326 71),Z4248,Z7173,(R u71 Z326 71)⟩,⟨Z1212,Z5244,Z1212,Z1212⟩,⟨Z2159,(R (R Z5767 u63 63) u127 127),Z2159,Z2159⟩,⟨(R u121 Z2955 121),Z6715,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z605,(R (R Z4550 u63 63) u127 127),(R (R Z7360 u28 28) u116 116),Z605⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5442 u63 63) u91 91) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z5858 u117 117),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3321,(R Z6796 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z775 12),Z4724,Z7567,(R u12 Z775 12)⟩,⟨Z1763,(R Z5537 u93 93),Z1763,Z1763⟩,⟨(R u57 Z2512 57),(R (R Z6132 u28 28) u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,(R Z6888 u74 74),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3858,(R Z7060 u74 74),(R (R Z192 u76 76) u84 84)⟩,⟨Z1099,(R Z5029 u112 112),(R Z7813 u116 116),Z1099⟩,⟨(R u7 Z1990 7),Z5699,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2809 126),Z6484,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4344 u91 91) u112 112),(R Z7217 u28 28),(R u71 Z362 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5267 u63 63) u127 127),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2207,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2207,Z2207⟩,⟨(R u57 Z3022 57),(R (R Z6738 u28 28) u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z651 u93 93),Z4598,Z7437,(R Z651 u93 93)⟩,⟨Z1659,(R Z5468 u91 91),Z1659,Z1659⟩,⟨Z2336,Z5906,Z2336,Z2336⟩,⟨Z3378,Z6820,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z827 1),(R Z4930 u112 112),(R Z7591 u28 28),(R u1 Z827 1)⟩,⟨Z1813,(R (R Z5566 u93 93) u112 112),Z1813,Z1813⟩,⟨(R (R Z2607 u116 116) u122 122),Z6224,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3654,Z6911,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,Z6920,(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z4935,Z7598,(R u65 Z849 65)⟩,⟨Z1818,(R (R (R (R Z5571 u63 63) u93 93) u112 112) u127 127),Z1818,Z1818⟩,⟨Z2613,Z6244,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3863,(R Z7069 u74 74),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R Z5035 u63 63) u127 127),(R Z7838 u116 116),Z1105⟩,⟨(R u7 Z1997 7),(R (R Z5706 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2818 126),Z6497,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4360 u91 91),Z7232,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1353,Z5272,Z1353,Z1353⟩,⟨Z2216,(R Z5792 u117 117),Z2216,Z2216⟩,⟨(R u121 Z3047 121),(R Z6744 u74 74),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z657,Z4612,(R Z7446 u28 28),Z657⟩,⟨(R u65 Z1689 65),(R Z5473 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2346,Z5964,Z2346,Z2346⟩,⟨Z3388,(R Z6827 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,Z6953,(R u65 Z27 65)⟩,⟨Z917,(R Z4969 u93 93),Z7637,Z917⟩,⟨(R u104 Z1849 104),(R Z5604 u117 117),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2663 u116 116),Z6305,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z272,Z4072,(R Z7098 u74 74),Z272⟩,⟨(R u7 Z1139 7),(R Z5210 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2072 104),(R Z5728 u117 117),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z2876 u127 127),(R Z6560 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u12 Z455 12),(R Z4416 u93 93),(R Z7270 u116 116),(R u12 Z455 12)⟩,⟨Z1470,(R Z5296 u112 112),Z1470,Z1470⟩,⟨Z2241,(R (R (R Z5822 u63 63) u112 112) u127 127),Z2241,Z2241⟩,⟨Z3124,(R Z6762 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z705,(R (R Z4660 u112 112) u117 117),Z7485,Z705⟩,⟨Z1725,(R Z5497 u91 91),Z1725,Z1725⟩,⟨(R u126 Z2391 126),(R Z6032 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3458,Z6850,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,Z6988,(R u1 Z45 1)⟩,⟨(R u20 Z986 20),(R Z4987 u117 117),Z7715,(R u20 Z986 20)⟩,⟨Z1895,(R (R Z5642 u63 63) u127 127),Z1895,Z1895⟩,⟨Z2680,Z6360,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4119 u63 63) u127 127),(R Z7142 u74 74),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R Z5230 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2121 121),(R Z5747 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2937 57),Z6652,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4486 u112 112),Z7309,(R u12 Z555 12)⟩,⟨(R (R Z1600 u91 91) u93 93),(R (R Z5419 u91 91) u93 93),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨(R u12 Z2257 12),(R (R (R Z5846 u63 63) u112 112) u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u126 Z3202 126),(R Z6783 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4700,Z7521,(R u71 Z745 71)⟩,⟨Z1752,(R Z5519 u93 93),Z1752,Z1752⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6096 u116 116),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3534,Z6871,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3826,(R Z7042 u74 74),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5010,(R Z7774 u116 116),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 Z1954 104),Z5678,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2772,Z6440,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4316 u91 91) u93 93),Z7179,(R u71 Z331 71)⟩,⟨Z1228,Z5253,Z1228,Z1228⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z5772 u112 112),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u121 Z2960 121),Z6722,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z621,(R Z4564 u112 112),(R Z7409 u116 116),Z621⟩,⟨Z1640,(R (R (R Z5453 u63 63) u91 91) u127 127),Z1640,Z1640⟩,⟨Z2295,(R Z5863 u117 117),Z2295,Z2295⟩,⟨Z3326,Z6805,Z3326,Z3326⟩⟩,⟨⟨Z798,(R (R Z4730 u63 63) u127 127),(R Z7576 u116 116),Z798⟩,⟨Z1788,(R Z5545 u93 93),Z1788,Z1788⟩,⟨(R u121 Z2547 121),(R Z6168 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3617,(R Z6893 u74 74),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3674,Z6924,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z4955 u91 91),(R Z7603 u116 116),(R u65 Z856 65)⟩,⟨Z1826,(R Z5578 u93 93),Z1826,Z1826⟩,⟨Z2632,(R Z6256 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3873,(R Z7073 u74 74),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,(R Z5040 u112 112),Z1115,Z1115⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5710 u112 112),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2829,Z6512,Z2829,Z2829⟩⟩,⟨⟨Z387,(R (R (R Z4367 u63 63) u91 91) u127 127),Z7244,Z387⟩,⟨(R Z1363 u28 28),(R (R Z5276 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2222,(R (R Z5798 u112 112) u117 117),Z2222,Z2222⟩,⟨(R Z3092 u64 64),Z6749,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z675,(R (R Z4620 u63 63) u127 127),Z7453,Z675⟩,⟨(R u65 Z1698 65),(R (R (R Z5480 u63 63) u91 91) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2354 62),Z5980,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3427,Z6835,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R Z6961 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4974 u93 93),(R (R Z7650 u28 28) u116 116),(R (R Z964 u84 84) u91 91)⟩,⟨(R u104 Z1857 104),(R Z5610 u112 112),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2668,Z6313,Z2668,Z2668⟩⟩,⟨⟨Z291,Z4090,(R (R Z7105 u74 74) u116 116),Z291⟩,⟨(R u7 Z1146 7),(R Z5214 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2079 104),(R (R Z5734 u112 112) u117 117),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2885,Z6580,Z2885,Z2885⟩⟩,⟨⟨(R u12 Z499 12),Z4422,(R Z7288 u116 116),(R u12 Z499 12)⟩,⟨(R u62 Z1510 62),Z5301,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2245,(R (R Z5831 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6767,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4671 u63 63) u112 112) u127 127),Z7490,(R u7 Z714 7)⟩,⟨Z1734,(R (R Z5503 u91 91) u117 117),Z1734,Z1734⟩,⟨Z2401,Z6048,Z2401,Z2401⟩,⟨Z3503,Z6855,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,Z7010,(R u65 Z67 65)⟩,⟨(R (R u20 Z995 20) u28 28),Z4991,(R Z7730 u116 116),(R (R u20 Z995 20) u28 28)⟩,⟨(R Z1920 u117 117),(R (R Z5651 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u20 Z2684 20),Z6376,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z318 71),Z4204,(R Z7154 u74 74),(R u71 Z318 71)⟩,⟨(R u20 Z1193 20),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2128 121),(R (R Z5752 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2942 57),Z6672,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u12 Z564 12),Z4504,Z7325,(R u12 Z564 12)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5426 u91 91) u93 93),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u12 Z2261 12),(R (R (R Z5851 u63 63) u112 112) u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3303 126),Z6787,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4707 u63 63) u127 127),Z7536,(R u71 Z751 71)⟩,⟨Z1756,(R Z5527 u93 93),Z1756,Z1756⟩,⟨Z2461,(R Z6111 u74 74),Z2461,Z2461⟩,⟨Z3575,Z6880,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3830,(R Z7049 u74 74),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1079,Z5015,Z7781,Z1079⟩,⟨(R u104 Z1962 104),(R Z5691 u112 112),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u62 Z2781 62),Z6452,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4328 u91 91),(R Z7192 u28 28),(R u7 Z335 7)⟩,⟨(R Z1233 u84 84),Z5260,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2189,Z5776,Z2189,Z2189⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6729 u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z629,Z4580,Z7416,Z629⟩,⟨Z1651,(R (R Z5457 u91 91) u112 112),Z1651,Z1651⟩,⟨Z2310,(R (R Z5868 u63 63) u127 127),Z2310,Z2310⟩,⟨Z3337,Z6809,Z3337,Z3337⟩⟩,⟨⟨(R Z808 u112 112),(R Z4923 u93 93),Z7584,(R Z808 u112 112)⟩,⟨Z1794,(R Z5549 u93 93),Z1794,Z1794⟩,⟨Z2576,Z6184,Z2576,Z2576⟩,⟨Z3632,(R Z6898 u74 74),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,Z6933,(R u65 Z19 65)⟩,⟨(R u90 Z895 90),(R Z4961 u91 91),(R Z7616 u116 116),(R u90 Z895 90)⟩,⟨Z1833,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1833,Z1833⟩,⟨Z2655,Z6272,Z2655,Z2655⟩⟩,⟨⟨Z262,Z3877,(R Z7078 u74 74),Z262⟩,⟨(R Z1124 u94 94),Z5048,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2021 71),Z5714,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2850 u63 63),Z6524,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4380 u93 93),(R Z7249 u28 28),(R u65 Z424 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5284 u63 63) u127 127),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2230,Z5804,Z2230,Z2230⟩,⟨Z3104,Z6753,Z3104,Z3104⟩⟩,⟨⟨Z682,(R Z4633 u117 117),Z7458,Z682⟩,⟨(R u65 Z1704 65),(R (R Z5489 u91 91) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2362 62),Z5996,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3439,(R Z6839 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z35,Z3757,(R Z6969 u116 116),Z35⟩,⟨(R u20 Z971 20),(R (R (R Z4978 u63 63) u93 93) u127 127),(R Z7693 u28 28),(R u20 Z971 20)⟩,⟨Z1871,(R (R Z5624 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2672,Z6325,Z2672,Z2672⟩⟩,⟨⟨Z295,Z4102,(R Z7119 u74 74),Z295⟩,⟨(R u71 Z1161 71),(R Z5219 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z5738,Z2083,Z2083⟩,⟨(R (R Z2902 u40 40) u64 64),Z6600,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),Z4459,Z7295,(R Z541 u76 76)⟩,⟨Z1553,(R (R Z5306 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u12 Z2249 12),(R Z5838 u112 112),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u62 Z3189 62),Z6773,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4680 u117 117),(R Z7499 u116 116),(R u7 Z722 7)⟩,⟨Z1740,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1740,Z1740⟩,⟨Z2408,Z6060,Z2408,Z2408⟩,⟨Z3519,Z6860,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3789,(R Z7025 u116 116),Z88⟩,⟨Z1038,Z5000,(R (R Z7739 u28 28) u116 116),Z1038⟩,⟨Z1924,(R Z5659 u117 117),Z1924,Z1924⟩,⟨Z2723,Z6400,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z322 71),Z4232,(R (R Z7168 u74 74) u116 116),(R u71 Z322 71)⟩,⟨(R u20 Z1201 20),(R Z5240 u112 112),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2151,Z5759,Z2151,Z2151⟩,⟨(R u57 Z2947 57),(R Z6712 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4532,Z7332,(R (R u12 Z572 12) u28 28)⟩,⟨Z1614,(R (R (R (R Z5430 u63 63) u91 91) u93 93) u127 127),Z1614,Z1614⟩,⟨Z2276,Z5855,Z2276,Z2276⟩,⟨Z3318,Z6793,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z771 12),(R (R (R Z4718 u63 63) u117 117) u127 127),Z7561,(R u12 Z771 12)⟩,⟨Z1760,(R Z5534 u93 93),Z1760,Z1760⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6124 u74 74),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3594,(R Z6885 u74 74),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3837,(R Z7055 u74 74),(R Z189 u76 76)⟩,⟨Z1088,(R Z5022 u112 112),(R Z7796 u116 116),Z1088⟩,⟨Z1969,Z5695,Z1969,Z1969⟩,⟨(R u62 Z2789 62),Z6468,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4338 u91 91),Z7199,(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5264 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2200,Z5780,Z2200,Z2200⟩,⟨Z3018,(R Z6734 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z647,(R (R Z4588 u63 63) u127 127),Z7428,Z647⟩,⟨(R Z1655 u94 94),(R (R (R Z5463 u63 63) u91 91) u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2319,(R (R Z5872 u63 63) u127 127),Z2319,Z2319⟩,⟨Z3373,(R Z6816 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),Z4927,(R Z7588 u28 28),(R u1 Z814 1)⟩,⟨Z1802,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1802,Z1802⟩,⟨Z2585,Z6200,Z2585,Z2585⟩,⟨Z3645,Z6902,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,Z6939,(R u65 Z23 65)⟩,⟨(R u90 Z908 90),(R (R (R Z4965 u63 63) u91 91) u127 127),Z7631,(R u90 Z908 90)⟩,⟨(R Z1844 u40 40),(R (R Z5597 u63 63) u127 127),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2659,Z6292,Z2659,Z2659⟩⟩,⟨⟨Z268,Z3966,(R Z7086 u74 74),Z268⟩,⟨Z1129,(R (R Z5055 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u104 Z2059 104),Z5723,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6533 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4402 u93 93),(R Z7256 u28 28),(R u65 Z431 65)⟩,⟨Z1459,(R Z5292 u112 112),Z1459,Z1459⟩,⟨Z2237,(R (R Z5815 u63 63) u127 127),Z2237,Z2237⟩,⟨(R (R Z3119 u116 116) u122 122),Z6757,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z4645 u63 63) u127 127),Z7470,(R (R Z701 u74 74) u94 94)⟩,⟨Z1718,(R (R (R (R Z5493 u63 63) u91 91) u112 112) u127 127),Z1718,Z1718⟩,⟨(R u62 Z2368 62),Z6016,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3447,(R Z6845 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,Z6978,(R u1 Z39 1)⟩,⟨(R u20 Z977 20),Z4983,Z7704,(R u20 Z977 20)⟩,⟨Z1885,(R (R Z5634 u112 112) u117 117),Z1885,Z1885⟩,⟨(R u20 Z2676 20),(R Z6344 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z302 7),Z4114,(R (R Z7133 u28 28) u74 74),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),(R Z5224 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),(R (R Z5742 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u104 Z2914 104),(R Z6624 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4466 u63 63) u127 127),Z7300,(R u12 Z548 12)⟩,⟨Z1564,Z5310,Z1564,Z1564⟩,⟨Z2253,(R (R (R Z5842 u63 63) u112 112) u127 127),Z2253,Z2253⟩,⟨(R u126 Z3195 126),Z6779,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4690 u63 63) u127 127),(R Z7512 u28 28),(R u71 Z736 71)⟩,⟨Z1746,(R (R Z5514 u93 93) u112 112),Z1746,Z1746⟩,⟨Z2440,Z6077,Z2440,Z2440⟩,⟨Z3527,Z6866,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R Z7038 u74 74),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,(R Z5005 u112 112),(R (R Z7768 u28 28) u116 116),Z1047⟩,⟨(R Z1950 u40 40),(R Z5668 u117 117),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2740,Z6416,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4250 u63 63) u127 127),Z7174,(R u71 Z327 71)⟩,⟨Z1217,(R (R Z5246 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2162,(R Z5768 u112 112),Z2162,Z2162⟩,⟨(R u121 Z2956 121),Z6716,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z606,(R (R Z4551 u63 63) u127 127),Z7367,Z606⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5443 u91 91),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3322,Z6797,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z4726 u63 63) u127 127),(R Z7568 u28 28),(R u12 Z776 12)⟩,⟨Z1764,(R (R Z5538 u93 93) u117 117),Z1764,Z1764⟩,⟨(R u57 Z2518 57),(R Z6136 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,(R Z6889 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z194,Z3859,(R Z7061 u74 74),Z194⟩,⟨Z1100,Z5030,Z7827,Z1100⟩,⟨(R u7 Z1992 7),Z5700,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2812 126),(R Z6488 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4348 u91 91),Z7218,(R u71 Z363 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5268,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2208,Z5786,Z2208,Z2208⟩,⟨(R u57 Z3032 57),(R Z6739 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z652,Z4600,Z7440,Z652⟩,⟨(R u1 Z1663 1),(R (R Z5469 u91 91) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2339,Z5910,Z2339,Z2339⟩,⟨Z3382,Z6822,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),Z4931,(R Z7593 u28 28),(R u65 Z840 65)⟩,⟨Z1814,(R (R Z5567 u93 93) u112 112),Z1814,Z1814⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6228 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3656,(R Z6915 u116 116),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3670,Z6921,(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R (R Z4936 u63 63) u127 127),Z7599,(R u65 Z851 65)⟩,⟨Z1820,(R Z5572 u93 93),Z1820,Z1820⟩,⟨Z2619,Z6245,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3864,(R Z7070 u74 74),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R Z5036 u112 112),(R Z7849 u116 116),Z1108⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5707 u63 63) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2825,Z6500,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),(R Z4362 u91 91),Z7235,(R u71 Z368 71)⟩,⟨Z1358,(R Z5273 u117 117),Z1358,Z1358⟩,⟨Z2217,Z5794,Z2217,Z2217⟩,⟨(R u121 Z3058 121),(R Z6745 u74 74),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z660,Z4614,(R Z7449 u28 28),Z660⟩,⟨(R u65 Z1692 65),(R (R Z5474 u91 91) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2347,Z5968,Z2347,Z2347⟩,⟨Z3390,(R Z6829 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,Z6955,(R u65 Z28 65)⟩,⟨(R u20 Z922 20),(R Z4971 u93 93),Z7639,(R u20 Z922 20)⟩,⟨(R u104 Z1851 104),Z5606,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2664 u116 116),Z6307,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z287,Z4076,(R Z7100 u74 74),Z287⟩,⟨(R u7 Z1141 7),(R Z5211 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2075 104),(R (R Z5731 u63 63) u127 127),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6568 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z465 u26 26),(R (R (R Z4418 u63 63) u93 93) u127 127),Z7274,(R Z465 u26 26)⟩,⟨Z1472,(R (R (R Z5297 u63 63) u112 112) u127 127),Z1472,Z1472⟩,⟨Z2242,Z5825,Z2242,Z2242⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6763,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4664 u112 112),(R Z7486 u116 116),(R u7 Z707 7)⟩,⟨Z1726,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1726,Z1726⟩,⟨(R u126 Z2393 126),Z6036,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3469,Z6852,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R Z6990 u116 116),(R u65 Z62 65)⟩,⟨(R u20 Z989 20),Z4988,(R Z7716 u116 116),(R u20 Z989 20)⟩,⟨Z1897,(R Z5643 u117 117),Z1897,Z1897⟩,⟨(R u20 Z2681 20),(R Z6364 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4120 u63 63) u127 127),(R (R Z7143 u74 74) u116 116),(R u7 Z309 7)⟩,⟨Z1177,(R (R Z5231 u93 93) u117 117),Z1177,Z1177⟩,⟨(R u121 Z2123 121),(R Z5748 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2938 57),Z6660,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4488 u112 112),Z7320,(R u12 Z557 12)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R Z5421 u91 91) u93 93),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨(R u12 Z2258 12),(R (R Z5847 u112 112) u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3207 126),Z6784,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4702,(R Z7522 u28 28),(R u71 Z746 71)⟩,⟨Z1753,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1753,Z1753⟩,⟨(R (R Z2452 u112 112) u127 127),Z6100,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3550,(R Z6872 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3827,(R (R Z7043 u28 28) u74 74),Z141⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5011 u63 63) u127 127),Z7778,(R (R Z1075 u93 93) u117 117)⟩,⟨Z1956,(R (R Z5679 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u62 Z2774 62),(R Z6443 u116 116),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4318 u91 91),Z7185,(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R Z5254 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2186 u74 74) u122 122),(R (R (R Z5773 u63 63) u112 112) u127 127),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u121 Z2961 121),Z6725,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z623,Z4568,Z7412,Z623⟩,⟨Z1642,(R Z5454 u91 91),Z1642,Z1642⟩,⟨Z2299,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2299,Z2299⟩,⟨Z3327,Z6806,Z3327,Z3327⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4731 u63 63) u127 127),(R Z7578 u28 28),(R Z805 u76 76)⟩,⟨Z1790,(R Z5546 u93 93),Z1790,Z1790⟩,⟨(R u121 Z2548 121),Z6172,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,(R Z6894 u74 74),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,Z6925,(R u1 Z16 1)⟩,⟨Z864,(R Z4957 u91 91),Z7604,Z864⟩,⟨Z1827,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1827,Z1827⟩,⟨Z2635,Z6260,Z2635,Z2635⟩⟩,⟨⟨Z247,Z3874,(R Z7074 u74 74),Z247⟩,⟨Z1118,(R (R (R Z5041 u63 63) u112 112) u127 127),Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z5711,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2838,Z6517,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4368 u63 63) u91 91) u127 127),Z7245,(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),Z5277,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2223,(R Z5799 u112 112),Z2223,Z2223⟩,⟨(R (R Z3093 u28 28) u64 64),Z6750,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z676,(R Z4624 u112 112),Z7454,Z676⟩,⟨(R u65 Z1700 65),(R Z5483 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2356 62),Z5984,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3428,Z6836,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z6962,(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R Z4975 u93 93) u117 117),Z7654,(R Z966 u84 84)⟩,⟨Z1859,Z5614,Z1859,Z1859⟩,⟨Z2669,Z6316,Z2669,Z2669⟩⟩,⟨⟨Z292,Z4092,(R (R Z7108 u28 28) u74 74),Z292⟩,⟨(R u7 Z1148 7),(R (R Z5215 u91 91) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z5735 u112 112),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨Z2891,Z6588,Z2891,Z2891⟩⟩,⟨⟨(R u12 Z503 12),Z4440,(R Z7290 u116 116),(R u12 Z503 12)⟩,⟨(R u62 Z1515 62),(R (R Z5302 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u12 Z2246 12),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u62 Z3181 62),Z6768,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4672 u63 63) u112 112) u127 127),(R Z7491 u28 28),(R u7 Z716 7)⟩,⟨Z1735,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z1735,Z1735⟩,⟨Z2402,Z6052,Z2402,Z2402⟩,⟨Z3505,Z6856,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,Z7016,(R u65 Z68 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z4992,(R Z7732 u116 116),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1921 u117 117),(R (R Z5652 u63 63) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u20 Z2685 20),Z6380,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z319 71),Z4206,(R (R Z7156 u74 74) u116 116),(R u71 Z319 71)⟩,⟨(R u20 Z1195 20),Z5235,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2136,(R Z5754 u112 112),Z2136,Z2136⟩,⟨(R u57 Z2943 57),Z6692,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4510 u63 63) u127 127),Z7326,(R (R u12 Z569 12) u28 28)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z5427 u91 91) u93 93) u117 117),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨(R u12 Z2262 12),(R (R (R Z5852 u63 63) u112 112) u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 Z3305 126),Z6789,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z758,(R (R Z4708 u63 63) u127 127),(R Z7537 u116 116),Z758⟩,⟨Z1757,(R (R Z5528 u93 93) u117 117),Z1757,Z1757⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6112 u74 74),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3579,(R Z6881 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3832,(R Z7050 u74 74),(R u12 Z159 12)⟩,⟨Z1082,Z5018,(R Z7792 u116 116),Z1082⟩,⟨(R u104 Z1963 104),(R (R (R Z5692 u63 63) u112 112) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 Z2783 62),(R Z6456 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4330 u91 91),Z7193,(R u7 Z336 7)⟩,⟨(R Z1234 u84 84),(R Z5261 u112 112),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2194,Z5777,Z2194,Z2194⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6731 u74 74),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z632,Z4582,Z7419,Z632⟩,⟨Z1652,(R Z5458 u91 91),Z1652,Z1652⟩,⟨Z2313,(R Z5869 u117 117),Z2313,Z2313⟩,⟨Z3339,Z6811,Z3339,Z3339⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z4924,Z7585,(R (R Z809 u76 76) u112 112)⟩,⟨Z1796,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1796,Z1796⟩,⟨Z2581,Z6188,Z2581,Z2581⟩,⟨Z3641,(R (R Z6899 u74 74) u116 116),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,Z6934,(R u65 Z20 65)⟩,⟨Z897,(R (R Z4962 u91 91) u117 117),Z7627,Z897⟩,⟨Z1834,Z5588,Z1834,Z1834⟩,⟨Z2656,Z6280,Z2656,Z2656⟩⟩,⟨⟨Z263,Z3878,(R Z7079 u74 74),Z263⟩,⟨(R Z1126 u94 94),(R (R Z5050 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2022 71),Z5715,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2851 u63 63),(R Z6527 u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4392 u93 93),(R Z7253 u28 28),(R u65 Z427 65)⟩,⟨Z1449,(R Z5285 u112 112),Z1449,Z1449⟩,⟨Z2232,(R (R Z5806 u63 63) u127 127),Z2232,Z2232⟩,⟨Z3107,(R Z6754 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z687,(R Z4636 u117 117),(R Z7459 u116 116),Z687⟩,⟨Z1706,(R (R (R Z5490 u91 91) u112 112) u117 117),Z1706,Z1706⟩,⟨(R u62 Z2364 62),Z6000,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3443,(R Z6840 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,Z6971,(R u1 Z36 1)⟩,⟨(R u20 Z973 20),Z4979,(R (R Z7695 u28 28) u116 116),(R u20 Z973 20)⟩,⟨Z1874,(R (R Z5631 u63 63) u127 127),Z1874,Z1874⟩,⟨(R u20 Z2673 20),Z6328,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z296,Z4104,(R Z7124 u74 74),Z296⟩,⟨(R u71 Z1163 71),(R Z5220 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R Z5739 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2904 u40 40) u64 64),Z6604,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4460,(R Z7297 u28 28),(R (R Z543 u76 76) u91 91)⟩,⟨Z1554,(R Z5307 u117 117),Z1554,Z1554⟩,⟨Z2250,(R (R Z5839 u112 112) u117 117),Z2250,Z2250⟩,⟨(R u62 Z3191 62),Z6775,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4684,Z7500,(R u7 Z723 7)⟩,⟨Z1741,(R Z5509 u93 93),Z1741,Z1741⟩,⟨(R Z2425 u63 63),Z6068,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3521,(R Z6861 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,Z7026,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,(R (R Z5001 u63 63) u127 127),(R Z7753 u28 28),Z1041⟩,⟨Z1931,(R (R Z5662 u63 63) u127 127),Z1931,Z1931⟩,⟨Z2731,Z6404,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z324 71),(R Z4240 u117 117),(R (R Z7170 u74 74) u116 116),(R u71 Z324 71)⟩,⟨Z1206,Z5241,Z1206,Z1206⟩,⟨Z2154,(R (R Z5760 u63 63) u127 127),Z2154,Z2154⟩,⟨(R u57 Z2948 57),(R Z6713 u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z599,(R Z4540 u117 117),(R Z7333 u28 28),Z599⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5431 u91 91),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2282,(R (R Z5856 u63 63) u127 127),Z2282,Z2282⟩,⟨Z3319,Z6794,Z3319,Z3319⟩⟩,⟨⟨Z773,(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7562 u116 116),Z773⟩,⟨Z1761,(R (R Z5535 u93 93) u112 112),Z1761,Z1761⟩,⟨Z2507,(R Z6127 u74 74),Z2507,Z2507⟩,⟨Z3596,(R Z6886 u74 74),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3841,(R Z7056 u74 74),(R Z190 u84 84)⟩,⟨Z1090,Z5027,Z7799,Z1090⟩,⟨Z1975,Z5696,Z1975,Z1975⟩,⟨(R u62 Z2790 62),Z6472,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4340 u91 91),(R Z7200 u116 116),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5265,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2202,(R (R Z5782 u63 63) u127 127),Z2202,Z2202⟩,⟨(R u57 Z3020 57),(R Z6735 u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z649 u93 93),Z4590,(R Z7434 u28 28),(R Z649 u93 93)⟩,⟨(R Z1656 u94 94),(R (R Z5466 u91 91) u112 112),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2320,Z5890,Z2320,Z2320⟩,⟨Z3375,Z6817,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z817 1),Z4928,(R Z7589 u28 28),(R u1 Z817 1)⟩,⟨Z1805,(R (R Z5562 u93 93) u117 117),Z1805,Z1805⟩,⟨Z2586,Z6208,Z2586,Z2586⟩,⟨Z3647,Z6903,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,Z6940,(R u65 Z24 65)⟩,⟨Z909,(R Z4966 u93 93),(R Z7632 u116 116),Z909⟩,⟨(R u104 Z1845 104),(R Z5601 u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2660 u116 116),Z6296,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z269,(R Z4062 u91 91),(R Z7095 u74 74),Z269⟩,⟨(R u7 Z1132 7),(R (R Z5056 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2062 104),(R (R Z5724 u63 63) u127 127),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6536 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4408 u93 93) u117 117),Z7261,(R Z436 u74 74)⟩,⟨Z1461,(R Z5293 u112 112),Z1461,Z1461⟩,⟨Z2238,(R (R Z5816 u63 63) u127 127),Z2238,Z2238⟩,⟨(R Z3120 u122 122),Z6758,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4646 u63 63) u127 127),Z7471,(R Z702 u94 94)⟩,⟨Z1720,(R Z5494 u91 91),Z1720,Z1720⟩,⟨(R u126 Z2380 126),Z6020,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3451,(R (R Z6846 u28 28) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,Z6979,(R u1 Z40 1)⟩,⟨(R u20 Z980 20),(R Z4984 u112 112),Z7708,(R u20 Z980 20)⟩,⟨Z1888,(R Z5635 u112 112),Z1888,Z1888⟩,⟨Z2677,Z6348,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z304 7),Z4116,(R (R Z7134 u28 28) u74 74),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R Z5225 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R Z5743 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u104 Z2920 104),Z6632,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4467 u63 63) u127 127),Z7301,(R u12 Z550 12)⟩,⟨Z1574,(R (R Z5311 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2254,(R (R Z5843 u112 112) u117 117),Z2254,Z2254⟩,⟨(R u126 Z3197 126),Z6780,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4691 u63 63) u127 127),Z7513,(R u71 Z739 71)⟩,⟨Z1749,(R Z5516 u93 93),Z1749,Z1749⟩,⟨(R (R Z2448 u112 112) u127 127),Z6079,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3528,(R Z6867 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R Z7039 u74 74),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,Z5006,Z7769,Z1049⟩,⟨(R u104 Z1951 104),Z5670,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2741,Z6420,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4251 u63 63) u127 127),Z7175,(R u71 Z328 71)⟩,⟨Z1222,Z5247,Z1222,Z1222⟩,⟨Z2164,(R Z5769 u112 112),Z2164,Z2164⟩,⟨(R u121 Z2957 121),Z6718,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z609,(R (R Z4552 u63 63) u127 127),(R Z7393 u116 116),Z609⟩,⟨Z1637,(R Z5445 u91 91),Z1637,Z1637⟩,⟨(R Z2292 u76 76),Z5860,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3323,Z6802,Z3323,Z3323⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z4727 u63 63) u127 127),Z7569,(R u12 Z777 12)⟩,⟨Z1765,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1765,Z1765⟩,⟨(R u121 Z2535 121),(R Z6144 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3614,(R Z6890 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,(R Z7064 u74 74),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1101,Z5031,(R Z7828 u116 116),Z1101⟩,⟨(R u7 Z1993 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2813 126),Z6492,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4352 u91 91),Z7223,(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5269,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2210,(R (R Z5787 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u57 Z3033 57),(R Z6740 u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z653,Z4602,Z7441,Z653⟩,⟨(R u1 Z1666 1),(R Z5470 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2342,Z5930,Z2342,Z2342⟩,⟨Z3384,Z6823,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z843 65),Z4932,(R Z7594 u28 28),(R u65 Z843 65)⟩,⟨Z1815,(R (R (R Z5568 u93 93) u112 112) u117 117),Z1815,Z1815⟩,⟨(R (R Z2610 u116 116) u122 122),Z6232,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3658,Z6917,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R Z6922 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R Z4952 u91 91) u93 93),Z7601,(R u65 Z853 65)⟩,⟨Z1821,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1821,Z1821⟩,⟨Z2620,Z6248,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,(R Z7071 u74 74),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,(R (R Z5038 u112 112) u117 117),(R Z7851 u116 116),Z1112⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5708,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2826,Z6504,Z2826,Z2826⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4364 u91 91),Z7239,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1359,Z5274,Z1359,Z1359⟩,⟨Z2220,(R (R Z5795 u63 63) u127 127),Z2220,Z2220⟩,⟨(R (R Z3069 u91 91) u127 127),(R (R Z6746 u74 74) u116 116),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z663,(R (R Z4618 u63 63) u127 127),(R Z7450 u28 28),Z663⟩,⟨(R u65 Z1694 65),(R Z5475 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2348,Z5972,Z2348,Z2348⟩,⟨Z3415,Z6830,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,Z6959,(R u65 Z29 65)⟩,⟨(R u20 Z926 20),(R (R Z4972 u93 93) u112 112),(R Z7641 u116 116),(R u20 Z926 20)⟩,⟨Z1853,(R (R Z5607 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2665,Z6308,Z2665,Z2665⟩⟩,⟨⟨Z288,Z4080,(R Z7101 u74 74),Z288⟩,⟨(R u7 Z1143 7),(R Z5212 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u104 Z2077 104) u112 112),(R Z5732 u112 112),(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨Z2878,Z6572,Z2878,Z2878⟩⟩,⟨⟨Z493,(R (R (R Z4419 u63 63) u93 93) u127 127),Z7275,Z493⟩,⟨(R u62 Z1504 62),(R Z5299 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2243,(R (R Z5827 u63 63) u127 127),Z2243,Z2243⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6764,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4666 u112 112),(R Z7488 u116 116),(R u7 Z710 7)⟩,⟨Z1729,(R Z5500 u91 91),Z1729,Z1729⟩,⟨(R u126 Z2394 126),Z6040,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3500,Z6853,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R (R Z6999 u28 28) u116 116),(R u65 Z64 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z4989,Z7727,(R (R u20 Z992 20) u28 28)⟩,⟨Z1902,(R (R Z5646 u63 63) u127 127),Z1902,Z1902⟩,⟨(R u20 Z2682 20),Z6368,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4197 u93 93),(R Z7145 u74 74),(R u7 Z310 7)⟩,⟨Z1182,(R Z5232 u93 93),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2939 57),Z6664,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z559 12),Z4492,(R Z7322 u28 28),(R u12 Z559 12)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R Z5423 u91 91) u93 93),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨Z2259,(R (R (R (R Z5849 u63 63) u112 112) u117 117) u127 127),Z2259,Z2259⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6785,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4704,(R (R Z7529 u28 28) u116 116),(R u71 Z748 71)⟩,⟨Z1754,(R Z5522 u93 93),Z1754,Z1754⟩,⟨(R Z2453 u127 127),(R Z6104 u74 74),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3572,Z6878,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3828,(R Z7044 u74 74),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1076,Z5012,Z7779,Z1076⟩,⟨Z1957,(R Z5683 u117 117),Z1957,Z1957⟩,⟨(R u62 Z2777 62),(R Z6444 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4324 u91 91),Z7189,(R u71 Z333 71)⟩,⟨(R Z1230 u84 84),(R (R Z5257 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2187 u74 74) u122 122),Z5774,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u121 Z2962 121),Z6727,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z625,Z4570,(R Z7413 u28 28),Z625⟩,⟨Z1649,(R Z5455 u91 91),Z1649,Z1649⟩,⟨Z2304,Z5866,Z2304,Z2304⟩,⟨Z3328,Z6807,Z3328,Z3328⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z4732 u63 63) u127 127),Z7579,(R (R Z806 u76 76) u112 112)⟩,⟨Z1791,(R (R Z5547 u93 93) u117 117),Z1791,Z1791⟩,⟨(R Z2556 u117 117),Z6176,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3619,(R Z6895 u74 74),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3677,Z6926,(R u1 Z17 1)⟩,⟨(R u20 Z868 20),(R Z4958 u91 91),Z7608,(R u20 Z868 20)⟩,⟨Z1828,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1828,Z1828⟩,⟨Z2651,Z6264,Z2651,Z2651⟩⟩,⟨⟨Z259,Z3875,(R Z7075 u74 74),Z259⟩,⟨Z1121,(R (R Z5046 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z5712,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2848,Z6519,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z392 1),(R Z4372 u93 93),(R Z7246 u116 116),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R Z5278 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2226,(R Z5800 u112 112),Z2226,Z2226⟩,⟨(R (R Z3094 u28 28) u64 64),Z6751,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z677,Z4628,Z7455,Z677⟩,⟨(R u65 Z1701 65),(R (R (R Z5487 u63 63) u91 91) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2358 62),Z5988,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3432,(R Z6837 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,Z6964,(R u65 Z33 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4976 u93 93),Z7674,(R (R Z967 u84 84) u91 91)⟩,⟨(R u104 Z1862 104),(R (R Z5616 u63 63) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u20 Z2670 20),Z6320,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z293,(R Z4096 u112 112),(R Z7112 u74 74),Z293⟩,⟨(R u7 Z1149 7),(R Z5216 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5736 u112 112),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R (R Z2899 u40 40) u64 64),Z6592,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨Z519,Z4448,(R Z7292 u116 116),Z519⟩,⟨(R u62 Z1516 62),(R Z5303 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2247,(R (R Z5836 u63 63) u127 127),Z2247,Z2247⟩,⟨(R u62 Z3182 62),Z6770,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z719 7),Z4674,Z7497,(R u7 Z719 7)⟩,⟨Z1736,(R Z5506 u91 91),Z1736,Z1736⟩,⟨Z2403,Z6055,Z2403,Z2403⟩,⟨Z3512,Z6857,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,Z7023,(R u65 Z71 65)⟩,⟨Z1023,Z4993,(R Z7737 u28 28),Z1023⟩,⟨(R Z1922 u117 117),(R Z5656 u112 112),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u20 Z2686 20),Z6392,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z320 71),Z4224,(R (R Z7161 u74 74) u116 116),(R u71 Z320 71)⟩,⟨Z1197,Z5237,Z1197,Z1197⟩,⟨Z2141,Z5755,Z2141,Z2141⟩,⟨(R u57 Z2945 57),(R Z6704 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4524,Z7329,(R (R u12 Z570 12) u28 28)⟩,⟨Z1606,(R (R Z5428 u91 91) u93 93),Z1606,Z1606⟩,⟨Z2270,(R Z5853 u117 117),Z2270,Z2270⟩,⟨(R (R Z3315 u112 112) u127 127),Z6790,(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R u12 Z765 12),(R Z4712 u117 117),Z7538,(R u12 Z765 12)⟩,⟨Z1758,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1758,Z1758⟩,⟨(R Z2477 u64 64),(R Z6116 u74 74),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3589,(R Z6883 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3833,(R (R Z7051 u74 74) u116 116),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1084,Z5019,Z7793,Z1084⟩,⟨(R u104 Z1965 104),Z5693,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u62 Z2786 62),Z6460,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4332 u91 91),Z7195,(R u7 Z337 7)⟩,⟨Z1235,Z5262,Z1235,Z1235⟩,⟨Z2196,(R (R Z5778 u63 63) u127 127),Z2196,Z2196⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6732 u74 74),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z638,(R (R Z4586 u63 63) u127 127),Z7420,Z638⟩,⟨(R Z1653 u94 94),(R Z5459 u91 91),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2316,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2316,Z2316⟩,⟨Z3341,Z6814,Z3341,Z3341⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4925,(R Z7586 u116 116),(R (R Z810 u76 76) u112 112)⟩,⟨Z1797,(R Z5551 u93 93),Z1797,Z1797⟩,⟨Z2582,Z6192,Z2582,Z2582⟩,⟨Z3642,(R Z6900 u74 74),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,Z6937,(R u65 Z21 65)⟩,⟨(R u90 Z899 90),(R Z4963 u91 91),(R Z7628 u116 116),(R u90 Z899 90)⟩,⟨Z1838,Z5589,Z1838,Z1838⟩,⟨Z2657,Z6284,Z2657,Z2657⟩⟩,⟨⟨Z265,Z3879,(R (R Z7080 u74 74) u116 116),Z265⟩,⟨(R Z1127 u94 94),(R Z5051 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),(R (R Z5716 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2857,(R Z6528 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4396 u93 93) u112 112),(R Z7254 u28 28),(R u65 Z428 65)⟩,⟨Z1450,(R Z5288 u117 117),Z1450,Z1450⟩,⟨Z2233,(R (R Z5810 u63 63) u127 127),Z2233,Z2233⟩,⟨Z3116,Z6755,Z3116,Z3116⟩⟩,⟨⟨Z693,Z4642,Z7460,Z693⟩,⟨Z1712,(R (R Z5491 u91 91) u112 112),Z1712,Z1712⟩,⟨(R u62 Z2365 62),Z6004,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3445,(R Z6841 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R Z6972 u28 28),(R u1 Z37 1)⟩,⟨(R u20 Z974 20),Z4980,Z7701,(R u20 Z974 20)⟩,⟨Z1876,(R Z5632 u112 112),Z1876,Z1876⟩,⟨Z2674,Z6335,Z2674,Z2674⟩⟩,⟨⟨Z297,(R Z4108 u117 117),(R (R Z7126 u74 74) u116 116),Z297⟩,⟨(R u71 Z1165 71),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z5740,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u104 Z2907 104),Z6608,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4464,Z7298,(R (R Z544 u76 76) u91 91)⟩,⟨Z1555,(R Z5308 u117 117),Z1555,Z1555⟩,⟨(R u12 Z2251 12),(R Z5840 u112 112),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u62 Z3193 62),Z6776,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z725 7),Z4688,Z7501,(R u7 Z725 7)⟩,⟨Z1743,(R Z5510 u93 93),Z1743,Z1743⟩,⟨(R Z2427 u63 63),Z6072,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3522,Z6863,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R Z7032 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z5002,(R (R Z7757 u28 28) u116 116),Z1044⟩,⟨(R Z1945 u40 40),Z5663,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2732,Z6408,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z325 71),Z4244,(R (R Z7172 u74 74) u116 116),(R u71 Z325 71)⟩,⟨Z1210,Z5242,Z1210,Z1210⟩,⟨Z2157,Z5766,Z2157,Z2157⟩,⟨(R u121 Z2954 121),Z6714,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z602,Z4548,(R Z7359 u28 28),Z602⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5437 u91 91),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2289 u112 112),(R Z5857 u117 117),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3320,Z6795,Z3320,Z3320⟩⟩,⟨⟨Z774,(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7566 u116 116),Z774⟩,⟨Z1762,(R Z5536 u93 93),Z1762,Z1762⟩,⟨(R u57 Z2509 57),(R Z6128 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3608,(R Z6887 u74 74),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3854,(R Z7059 u74 74),(R (R Z191 u76 76) u84 84)⟩,⟨Z1098,(R (R Z5028 u63 63) u127 127),(R Z7801 u116 116),Z1098⟩,⟨Z1977,(R (R Z5697 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u62 Z2792 62),Z6480,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4342 u91 91) u112 112),Z7216,(R u71 Z361 71)⟩,⟨(R u90 Z1316 90),Z5266,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2206,(R Z5783 u117 117),Z2206,Z2206⟩,⟨(R u57 Z3021 57),(R Z6737 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z650 u93 93),Z4592,Z7435,(R Z650 u93 93)⟩,⟨(R Z1658 u94 94),(R Z5467 u91 91),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2334,Z5902,Z2334,Z2334⟩,⟨Z3376,Z6818,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z823 1),Z4929,(R Z7590 u28 28),(R u1 Z823 1)⟩,⟨Z1808,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1808,Z1808⟩,⟨Z2596,Z6212,Z2596,Z2596⟩,⟨Z3651,Z6905,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,Z6942,(R u65 Z25 65)⟩,⟨(R u90 Z910 90),(R Z4967 u93 93),Z7634,(R u90 Z910 90)⟩,⟨Z1846,Z5602,Z1846,Z1846⟩,⟨(R Z2661 u116 116),Z6300,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z270,(R Z4064 u91 91),(R Z7096 u74 74),Z270⟩,⟨(R u7 Z1135 7),(R (R Z5208 u91 91) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2068 104),(R Z5725 u112 112),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R Z2874 u117 117),(R Z6544 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4411 u93 93),Z7262,(R u12 Z444 12)⟩,⟨Z1464,(R (R Z5294 u112 112) u117 117),Z1464,Z1464⟩,⟨Z2239,(R Z5817 u112 112),Z2239,Z2239⟩,⟨(R (R Z3121 u116 116) u122 122),Z6760,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z4647 u63 63) u127 127),(R Z7472 u116 116),(R (R Z703 u74 74) u94 94)⟩,⟨Z1723,(R (R Z5495 u91 91) u117 117),Z1723,Z1723⟩,⟨(R u126 Z2382 126),(R Z6024 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3454,Z6848,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,Z6983,(R u1 Z41 1)⟩,⟨(R u20 Z982 20),Z4985,(R Z7710 u116 116),(R u20 Z982 20)⟩,⟨Z1893,(R (R (R Z5637 u63 63) u112 112) u127 127),Z1893,Z1893⟩,⟨Z2678,Z6352,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4117 u63 63) u127 127),(R (R (R Z7135 u28 28) u74 74) u116 116),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R Z5227 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),Z5744,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u104 Z2924 104),Z6644,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4468 u63 63) u127 127),Z7303,(R u12 Z551 12)⟩,⟨(R Z1577 u63 63),(R (R Z5312 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u12 Z2255 12),(R Z5844 u112 112),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3198 126),Z6781,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4692 u63 63) u127 127),Z7518,(R u71 Z740 71)⟩,⟨Z1750,(R (R Z5517 u93 93) u117 117),Z1750,Z1750⟩,⟨(R Z2449 u112 112),Z6080,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3531,Z6868,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R Z7040 u74 74),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5008 u117 117),Z7772,(R Z1072 u117 117)⟩,⟨(R u104 Z1952 104),(R (R Z5671 u63 63) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2743,Z6424,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4252 u63 63) u127 127),Z7176,(R u71 Z329 71)⟩,⟨Z1223,Z5248,Z1223,Z1223⟩,⟨Z2173,(R (R Z5770 u112 112) u117 117),Z2173,Z2173⟩,⟨(R u121 Z2958 121),Z6719,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z615,Z4556,Z7398,Z615⟩,⟨Z1638,(R (R Z5447 u91 91) u112 112),Z1638,Z1638⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z5861 u63 63) u127 127),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3324,Z6803,Z3324,Z3324⟩⟩,⟨⟨Z782,(R (R Z4728 u63 63) u127 127),Z7572,Z782⟩,⟨Z1773,(R Z5543 u93 93),Z1773,Z1773⟩,⟨(R u121 Z2541 121),(R Z6148 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,(R (R Z6891 u28 28) u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,(R (R Z7066 u74 74) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1102,(R Z5032 u117 117),(R Z7830 u116 116),Z1102⟩,⟨(R u7 Z1995 7),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2815 126),(R Z6493 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4356 u91 91) u117 117),Z7224,(R u71 Z365 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5270 u112 112),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2212,(R (R Z5788 u63 63) u127 127),Z2212,Z2212⟩,⟨(R u57 Z3034 57),(R Z6741 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z654,Z4604,(R Z7442 u116 116),Z654⟩,⟨(R u1 Z1672 1),(R Z5471 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2344,Z5956,Z2344,Z2344⟩,⟨Z3385,Z6825,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z845 65),(R Z4933 u117 117),(R (R Z7595 u28 28) u116 116),(R u65 Z845 65)⟩,⟨Z1816,(R (R Z5569 u93 93) u112 112),Z1816,Z1816⟩,⟨(R Z2611 u122 122),Z6236,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3663,Z6918,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37522 ok37522)
