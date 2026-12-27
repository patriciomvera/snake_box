import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s21139 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15302099044) (lf 155653) (lf 155653)) (node (lf 11879702695) (lf 1044916486537379848) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882121) (lf 1044953871946547238) (lf 66526426882121) (lf 66526426882121)) (lf 3293455)) (node (node (lf 95118293049477) (lf 8486511174787770613804) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362575917) (lf 7231790286609372577804) (lf 4362575917) (lf 4362575917)) (node (lf 15504023779) (lf 1044957173836922968) (lf 15504023779) (lf 15504023779)) (lf 3375445)) (node (node (lf 14295474325) (lf 7896161332227578953792) (lf 14295474325) (lf 14295474325)) (node (lf 56630151028807) (lf 1044926382947483668) (lf 56630151028807) (lf 56630151028807)) (lf 7584194605) (lf 1278091)) (node (node (lf 2885984291) (lf 117661971955796) (lf 2885984291) (lf 2885984291)) (node (lf 7449731143) (lf 828753601236353050) (lf 7449731143) (lf 7449731143)) (lf 16712130791) (lf 1117015861950873696))) (node (node (node (lf 1597579) (lf 1116998268757737512) (lf 1597579) (lf 1597579)) (node (lf 91882494582086001678942224) (lf 882780298318970888) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711885015) (lf 8191327243009885143088) (lf 16711885015) (lf 16711885015)) (lf 3178785)) (node (node (lf 647215) (lf 109963377180726) (lf 647215) (lf 647215)) (node (lf 140750441873584) (lf 8781343810401557757964) (lf 140750441873584) (lf 140750441873584)) (lf 1062977070778040516) (lf 3408225)) (node (node (lf 14564139159) (lf 136352327729216) (lf 14564139159) (lf 14564139159)) (node (lf 48933166948361) (lf 8781532965983954173972) (lf 48933166948361) (lf 48933166948361)) (lf 13503521126143398363182) (lf 1080958477629521964)) (node (node (lf 30239724216359) (lf 126458199326806) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430150867) (lf 107764488110112) (lf 14430150867) (lf 14430150867)) (lf 1153058410315055288) (lf 126454307012648))) (node (node (node (lf 13221568645) (lf 15033172008) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 8191102041038283653128) (lf 1466531) (lf 1466531)) (node (lf 6241869909) (lf 972886383511928902) (lf 6241869909) (lf 6241869909)) (lf 3211569)) (node (node (lf 3288604689) (lf 136351656640566) (lf 3288604689) (lf 3288604689)) (node (lf 1613893) (lf 7231916387398939181068) (lf 1613893) (lf 1613893)) (lf 9076870068535266394310) (lf 3391859)) (node (node (lf 85772310036618) (lf 9150548940839411433544) (lf 85772310036618) (lf 85772310036618)) (node (lf 15638143177) (lf 127553415413782) (lf 15638143177) (lf 15638143177)) (lf 16175177961) (lf 918844280247222283)) (node (node (lf 26940786647049) (lf 136355548954736) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311307415701) (lf 101166881308708) (lf 119311307415701) (lf 119311307415701)) (lf 17249018049) (lf 109961632350266))) (node (node (node (lf 900799099506311300) (lf 7896071249239915102252) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015642841239) (lf 127555697967112) (lf 105015642841239) (lf 105015642841239)) (node (lf 15034212566) (lf 8191246185913173721150) (lf 15034212566) (lf 15034212566)) (lf 3162439)) (node (node (lf 14161240211) (lf 15033172026) (lf 14161240211) (lf 14161240211)) (node (lf 117111478853765) (lf 8781559983183671934988) (lf 117111478853765) (lf 117111478853765)) (lf 1117024664621465828) (lf 3539325)) (node (node (lf 2080595991) (lf 8265105227498765598796) (lf 2080595991) (lf 2080595991)) (node (lf 14832738507) (lf 999900282413105174) (lf 14832738507) (lf 14832738507)) (lf 2023635) (lf 1026937272333533268)) (node (node (lf 129754184655018) (lf 6493884492663606050824) (lf 129754184655018) (lf 129754184655018)) (node (lf 122610110881943) (lf 855785095410728998) (lf 122610110881943) (lf 122610110881943)) (lf 3178761) (lf 1026930676673052744)))) (node (node (node (node (lf 286731) (lf 864785690750451752) (lf 286731) (lf 286731)) (node (lf 12819226795) (lf 7231799291609604079624) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769417) (lf 972878686393663536) (lf 66526963769417) (lf 66526963769417)) (lf 3227925)) (node (node (lf 7526974222789667537028) (lf 9150611975841031946284) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105565935550622) (lf 7231799293808627335180) (lf 105565935550622) (lf 105565935550622)) (lf 1892579) (lf 3359063)) (node (node (lf 10256777031044682629126) (lf 9150539929242110165056) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 98531217821735768159698950) (lf 1044931880505704468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1974509) (lf 112159246352424)) (node (node (lf 3422871587) (lf 123159530176596) (lf 3422871587) (lf 3422871587)) (node (lf 16175079629) (lf 1044942876024799258) (lf 16175079629) (lf 16175079629)) (lf 16577781943) (lf 1080989263955099748))) (node (node (node (lf 7158066364012550996100) (lf 1026930672914726952) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132504104607917) (lf 999873890375434248) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711885013) (lf 909831590682116158) (lf 16711885013) (lf 16711885013)) (lf 3195173)) (node (node (lf 1302673) (lf 8486421108292781178934) (lf 1302673) (lf 1302673)) (node (lf 5033746499) (lf 891789696731185164) (lf 5033746499) (lf 5033746499)) (lf 1892455) (lf 3391845)) (node (node (lf 14564139145) (lf 8412634141893413404744) (lf 14564139145) (lf 14564139145)) (node (lf 13490512069) (lf 8781541973183208931348) (lf 13490512069) (lf 13490512069)) (lf 16040911023) (lf 12214255627)) (node (node (lf 88858040197222780681601030) (lf 15435874394) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430134419) (lf 130854232637472) (lf 14430134419) (lf 14430134419)) (lf 1007675) (lf 864785696924631084))) (node (node (node (lf 1105927) (lf 16107044904) (lf 1105927) (lf 1105927)) (node (lf 12416606357) (lf 7010555456314998652936) (lf 12416606357) (lf 12416606357)) (node (lf 6241820749) (lf 999910180299456586) (lf 6241820749) (lf 6241820749)) (lf 3359035)) (node (node (lf 11879456905) (lf 1116998268757737530) (lf 11879456905) (lf 11879456905)) (node (lf 55531042054213) (lf 891813890684928012) (lf 55531042054213) (lf 55531042054213)) (lf 9076870068535266164902) (lf 3424633)) (node (node (lf 121506572230797) (lf 9150593976835685220424) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663051) (lf 7231871356900223533078) (lf 1663051) (lf 1663051)) (lf 141303419314353) (lf 1008916276754251848)) (node (node (lf 11745468587) (lf 891789700288266252) (lf 11745468587) (lf 11745468587)) (node (lf 972894631594852500) (lf 122058139484196) (lf 972894631594852500) (lf 972894631594852500)) (lf 1157561459784024256) (lf 900825489059938368))) (node (node (node (lf 352267) (lf 9150449846254446313516) (lf 352267) (lf 352267)) (node (lf 16711622839) (lf 7453367386077380771848) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 8191246189211708604484) (lf 1843297) (lf 1843297)) (lf 3293511)) (node (node (lf 151738241949700) (lf 7822320312737077985344) (lf 151738241949700) (lf 151738241949700)) (node (lf 125907840311429) (lf 7231799298206673846292) (lf 125907840311429) (lf 125907840311429)) (lf 1117024664621449416) (lf 9060024331)) (node (node (lf 10671579287) (lf 9150593979034708475980) (lf 10671579287) (lf 10671579287)) (node (lf 14832738501) (lf 7305793441184017317910) (lf 14832738501) (lf 14832738501)) (lf 1728691) (lf 14227767307)) (node (node (lf 1433647) (lf 7453115184498247565320) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571270) (lf 972878685722574886) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293449) (lf 954875281658249292)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864791188308672552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040583343) (lf 8191029983444245594120) (lf 16040583343) (lf 16040583343)) (node (lf 119311441764553) (lf 7305793455477668479024) (lf 119311441764553) (lf 119311441764553)) (lf 3227927)) (node (node (lf 385041) (lf 954863182198292534) (lf 385041) (lf 385041)) (node (lf 1581121) (lf 6125012663782550487052) (lf 1581121) (lf 1581121)) (lf 1859747) (lf 3359067)) (node (node (lf 14429905047) (lf 12885639232) (lf 14429905047) (lf 14429905047)) (node (lf 1035937878814244998) (lf 972878684514615316) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16175177957) (lf 125353386082344)) (node (node (lf 15235080355) (lf 9150666041026793046100) (lf 15235080355) (lf 15235080355)) (node (lf 131956429390024) (lf 792724797103849504) (lf 131956429390024) (lf 131956429390024)) (lf 1693419988264583256) (lf 15436144742))) (node (node (node (lf 4630585349) (lf 1026932871938015272) (lf 4630585349) (lf 4630585349)) (node (lf 1080969475564880044) (lf 909801896485879816) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9150593986187843240136) (lf 1071961177267748926) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3260711)) (node (node (lf 1433735) (lf 8265105215404137693238) (lf 1433735) (lf 1433735)) (node (lf 13624713411) (lf 828753600296828940) (lf 13624713411) (lf 13624713411)) (lf 128108608643271) (lf 3457383)) (node (node (lf 972878684649324680) (lf 954873078205808712) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15638012103) (lf 1044953870738587668) (lf 15638012103) (lf 15638012103)) (lf 1657386792662171696) (lf 1105978)) (node (node (lf 819750800901554310) (lf 125359358771296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933972254741) (lf 127556502716448) (lf 48933972254741) (lf 48933972254741)) (lf 761917) (lf 963864888726962220))) (node (node (node (lf 581639) (lf 100067101294636) (lf 581639) (lf 581639)) (node (lf 1507476) (lf 7969786148149640167432) (lf 1507476) (lf 1507476)) (node (lf 14832804045) (lf 1071975470918910040) (lf 14832804045) (lf 14832804045)) (lf 3408193)) (node (node (lf 1812111379) (lf 954875276826345530) (lf 1812111379) (lf 1812111379)) (node (lf 117111478853827) (lf 7305793435686459179020) (lf 117111478853827) (lf 117111478853827)) (lf 128108608659657) (lf 3539321)) (node (node (lf 120956816408716) (lf 126457259802696) (lf 120956816408716) (lf 120956816408716)) (node (lf 13758980291) (lf 828759098526138390) (lf 13758980291) (lf 13758980291)) (lf 1007735) (lf 954875280248963148)) (node (node (lf 26941055131685) (lf 972874284387729456) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775721031) (lf 127556502716452) (lf 52232775721031) (lf 52232775721031)) (lf 3219847) (lf 105563585986624))) (node (node (node (lf 1400971) (lf 109962706092076) (lf 1400971) (lf 1400971)) (node (lf 16711688377) (lf 7969885227341442498568) (lf 16711688377) (lf 16711688377)) (node (lf 15101321437) (lf 1044957172494745668) (lf 15101321437) (lf 15101321437)) (lf 3490121)) (node (node (lf 14295408787) (lf 109964048269376) (lf 14295408787) (lf 14295408787)) (node (lf 8412634141899923931268) (lf 8191048004439824875540) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 130857723248842) (lf 116558702633044)) (node (node (lf 14966579351) (lf 125358016593996) (lf 14966579351) (lf 14966579351)) (node (lf 15906480269) (lf 1044942875756363798) (lf 15906480269) (lf 15906480269)) (lf 958549) (lf 1080981567373705302)) (node (node (lf 7449485359) (lf 5534689829625983565832) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061472918) (lf 7969876236634862157862) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244301) (lf 13691486284)))) (node (node (node (node (lf 1335429) (lf 918839882200645672) (lf 1335429) (lf 1335429)) (node (lf 35737416605737) (lf 1044919785072312328) (lf 35737416605737) (lf 35737416605737)) (node (lf 136904298930391) (lf 1044942877501194288) (lf 136904298930391) (lf 136904298930391)) (lf 3162395)) (node (node (lf 647179) (lf 7822284278442500816950) (lf 647179) (lf 647179)) (node (lf 106115691389105) (lf 7231817308207136849932) (lf 106115691389105) (lf 106115691389105)) (lf 13134604257418382426148) (lf 3277151)) (node (node (lf 12416376981) (lf 123158187999296) (lf 12416376981) (lf 12416376981)) (node (lf 1646665) (lf 7305793440084505690132) (lf 1646665) (lf 1646665)) (lf 15906676909) (lf 327691)) (node (node (lf 55528357437477) (lf 9150593984532266614870) (lf 55528357437477) (lf 55528357437477)) (node (lf 131956429357200) (lf 127554489204768) (lf 131956429357200) (lf 131956429357200)) (lf 141303956054201) (lf 16644104312))) (node (node (node (lf 4630683653) (lf 1117009263874179112) (lf 4630683653) (lf 4630683653)) (node (lf 1080969475564863632) (lf 828753600028393480) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 104576584825608357357961242) (lf 999906881764573252) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3309867)) (node (node (lf 2214731789) (lf 8486511180285328752694) (lf 2214731789) (lf 2214731789)) (node (lf 14161600707) (lf 8191102043237306908684) (lf 14161600707) (lf 14161600707)) (lf 135805324288199) (lf 3441009)) (node (node (lf 10404224882845061103626) (lf 116561655005256) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 14564270277) (lf 7305604289999667413014) (lf 14564270277) (lf 14564270277)) (lf 16175194345) (lf 963875882702389312)) (node (node (lf 8486322024707295297670) (lf 126459138850916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102762974726248130400518164) (lf 127557845057568) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1941725) (lf 1008906382558887990))) (node (node (node (lf 1630343) (lf 11543199788) (lf 1630343) (lf 1630343)) (node (lf 65424633159703) (lf 882806691161735176) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690034775) (lf 7305793463174249873470) (lf 53332690034775) (lf 53332690034775)) (lf 3547567)) (node (node (lf 12013707411) (lf 1080980466318344250) (lf 12013707411) (lf 12013707411)) (node (lf 125908377182403) (lf 8191246158425383026700) (lf 125908377182403) (lf 125908377182403)) (lf 136905372803301) (lf 3391869)) (node (node (lf 2214846491) (lf 8265096220299510841420) (lf 2214846491) (lf 2214846491)) (node (lf 12249124504285601153092) (lf 855785094336987158) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 811091) (lf 1080976069815566412)) (node (node (lf 90673421238059478307651620) (lf 5460866824533992112136) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 103367511432038939215151174) (lf 828759099599880230) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3318163) (lf 1116998271174115392))) (node (node (node (lf 9887797105876965343236) (lf 112161729380396) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 94905178124558541550665754) (lf 8191327221019652587528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821465) (lf 8191327255104513048646) (lf 17248821465) (lf 17248821465)) (lf 3342667)) (node (node (lf 14295408773) (lf 8486421113790339317824) (lf 14295408773) (lf 14295408773)) (node (lf 1630279) (lf 828753600833699860) (lf 1630279) (lf 1630279)) (lf 130857051963562) (lf 126454307283046)) (node (node (lf 1297071879269629968) (lf 136353133035596) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 5302214727) (lf 1044943975268007958) (lf 5302214727) (lf 5302214727)) (lf 8121147447) (lf 136348502523994)) (node (node (lf 4228243495) (lf 828743704423596040) (lf 4228243495) (lf 4228243495)) (node (lf 48934106603593) (lf 7969885243834116915238) (lf 48934106603593) (lf 48934106603593)) (lf 3162383) (lf 14362574934))))) (node (node (node (node (node (lf 286725) (lf 15436316774) (lf 286725) (lf 286725)) (node (lf 12819243183) (lf 8781316786604770230280) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332425) (lf 855785096081817648) (lf 53332287332425) (lf 53332287332425)) (lf 3326223)) (node (node (lf 112710479093893) (lf 8855446056262632734764) (lf 112710479093893) (lf 112710479093893)) (node (lf 35738356244535) (lf 7305577262904345001996) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876195) (lf 1071984269159415896) (lf 1876195) (lf 1876195)) (lf 3391829)) (node (node (lf 14295408773) (lf 8265096213702441074752) (lf 14295408773) (lf 14295408773)) (node (lf 56630687899719) (lf 8781397857995132813332) (lf 56630687899719) (lf 56630687899719)) (lf 7315693645) (lf 94567060045864)) (node (node (lf 3422855203) (lf 14227816532) (lf 3422855203) (lf 3422855203)) (node (lf 7449862223) (lf 855785094605422618) (lf 7449862223) (lf 7449862223)) (lf 16712130775) (lf 15033491552))) (node (node (node (lf 1335443) (lf 12885426216) (lf 1335443) (lf 1335443)) (node (lf 106114751783085) (lf 891787497707929608) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622493385) (lf 1044953872617635888) (lf 123709622493385) (lf 123709622493385)) (lf 3211553)) (node (node (lf 81605370723245044590002182) (lf 7822338321638029361206) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1597507) (lf 76968230125580) (lf 1597507) (lf 1597507)) (lf 129757943210210) (lf 3440993)) (node (node (lf 12416360585) (lf 7822338331533634011208) (lf 12416360585) (lf 12416360585)) (node (lf 1477229061188665412) (lf 7453376399873705295892) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 1648379043718479918) (lf 11543085067)) (node (node (lf 56628540153895) (lf 136353804124246) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295916739) (lf 108863999754272) (lf 14295916739) (lf 14295916739)) (lf 1121531562716496056) (lf 1277992))) (node (node (node (lf 10000375941) (lf 15301640232) (lf 10000375941) (lf 10000375941)) (node (lf 1466515) (lf 1044926382142177288) (lf 1466515) (lf 1466515)) (node (lf 6241869901) (lf 999907981276201030) (lf 6241869901) (lf 6241869901)) (lf 3309873)) (node (node (lf 9731940489) (lf 900825483422728250) (lf 9731940489) (lf 9731940489)) (node (lf 46734143692867) (lf 7305703363693911605260) (lf 46734143692867) (lf 46734143692867)) (lf 9076870068535266394278) (lf 3252619)) (node (node (lf 86871821664394) (lf 117661166649416) (lf 86871821664394) (lf 86871821664394)) (node (lf 14564270217) (lf 891795194289356822) (lf 14564270217) (lf 14564270217)) (lf 132507057856689) (lf 954873077803057159)) (node (node (lf 1400875) (lf 747674511809495052) (lf 1400875) (lf 1400875)) (node (lf 121510330671253) (lf 972874282441244708) (lf 121510330671253) (lf 121510330671253)) (lf 17248952545) (lf 116558702215226))) (node (node (node (lf 1138699) (lf 864785692495446060) (lf 1138699) (lf 1138699)) (node (lf 9076626847213796245654) (lf 1071957875511640072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269340830) (lf 1044943977952362558) (lf 123160269340830) (lf 123160269340830)) (lf 3211591)) (node (node (lf 1220629) (lf 15301640250) (lf 1220629) (lf 1220629)) (node (lf 125907571875973) (lf 8191327223218675843084) (lf 125907571875973) (lf 125907571875973)) (lf 1080992019110461640) (lf 3383707)) (node (node (lf 6375596059) (lf 117661435084876) (lf 6375596059) (lf 6375596059)) (node (lf 15906480331) (lf 127555698081814) (lf 15906480331) (lf 15906480331)) (lf 2023603) (lf 1035944471588290644)) (node (node (lf 1062946280693907596) (lf 828739306377019400) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804250415303) (lf 882806693175001126) (lf 135804250415303) (lf 135804250415303)) (lf 3211529) (lf 1080973872201597000)))) (node (node (node (node (lf 548875) (lf 1008900880973791272) (lf 548875) (lf 548875)) (node (lf 16040452267) (lf 7305586267904576503816) (lf 16040452267) (lf 16040452267)) (node (lf 12691792317210438565960) (lf 999900284157935664) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3277077)) (node (node (lf 7527046280383705464964) (lf 125355869110316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105565935485086) (lf 7453160222693544607756) (lf 105565935485086) (lf 105565935485086)) (lf 15504007363) (lf 3424599)) (node (node (lf 10256777044239291965446) (lf 116561118134336) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 127008023060679) (lf 855785094202769428) (lf 127008023060679) (lf 127008023060679)) (lf 1941733) (lf 116557292929064)) (node (node (lf 6644097059) (lf 9150611997831264501844) (lf 6644097059) (lf 6644097059)) (node (lf 16175079625) (lf 7969885237237047148570) (lf 16175079625) (lf 16175079625)) (lf 16577650871) (lf 1117018061242564708))) (node (node (node (lf 872488965) (lf 13422362664) (lf 872488965) (lf 872488965)) (node (lf 132503030833297) (lf 127552475889672) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101272265) (lf 972881985465417790) (lf 15101272265) (lf 15101272265)) (lf 3162407)) (node (node (lf 1433745) (lf 112162400469046) (lf 1433745) (lf 1433745)) (node (lf 5570617411) (lf 909804095509102604) (lf 5570617411) (lf 5570617411)) (lf 61029808136231) (lf 3424613)) (node (node (lf 101165137297544) (lf 8855355999663247949896) (lf 101165137297544) (lf 101165137297544)) (node (lf 119310502125765) (lf 8191264177221939052564) (lf 119310502125765) (lf 119310502125765)) (lf 131957436235950) (lf 125353386082362)) (node (node (lf 88859811084653856798556166) (lf 16107044954) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 963886882651390098) (lf 891817184522125344) (lf 963886882651390098) (lf 963886882651390098)) (lf 1007725) (lf 900814493943660588))) (node (node (node (lf 73735) (lf 16643981352) (lf 73735) (lf 73735)) (node (lf 1507506) (lf 7231916385199915925512) (lf 1507506) (lf 1507506)) (node (lf 15101305045) (lf 127556906319946) (lf 15101305045) (lf 15101305045)) (lf 3391803)) (node (node (lf 1187977) (lf 12885426234) (lf 1187977) (lf 1187977)) (node (lf 55531042086981) (lf 127555697999884) (lf 55531042086981) (lf 55531042086981)) (lf 9076870067985174806694) (lf 3449251)) (node (node (lf 121506572181645) (lf 123158724870216) (lf 121506572181645) (lf 121506572181645)) (node (lf 50033081294923) (lf 7305658333195195957270) (lf 50033081294923) (lf 50033081294923)) (lf 16175145137) (lf 1026930675263766600)) (node (node (lf 11611234467) (lf 909804098395127820) (lf 11611234467) (lf 11611234467)) (node (lf 990909030104334484) (lf 15570763812) (lf 990909030104334484) (lf 990909030104334484)) (lf 3162371) (lf 918839887569453120))) (node (node (node (lf 614411) (lf 105564659515436) (lf 614411) (lf 614411)) (node (lf 136902151184567) (lf 7969876220142187741192) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018337) (lf 1044943978355015748) (lf 53332690018337) (lf 53332690018337)) (lf 3342663)) (node (node (lf 1220755) (lf 8265042170506912530496) (lf 1220755) (lf 1220755)) (node (lf 125908377182341) (lf 7305586274501646270484) (lf 125908377182341) (lf 125908377182341)) (lf 16040878251) (lf 117656804573195)) (node (node (lf 12819095707) (lf 123158993305676) (lf 12819095707) (lf 12819095707)) (node (lf 15906480325) (lf 7453367393773962166294) (lf 15906480325) (lf 15906480325)) (lf 135255098540210) (lf 117656804606038)) (node (node (lf 3288719403) (lf 8190984947447971807240) (lf 3288719403) (lf 3288719403)) (node (lf 8191327264458147414166) (lf 999900283486847014) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326217) (lf 963882480913006668)))) (node (node (node (node (lf 1106053) (lf 12214255656) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 1044917586049024008) (lf 1450033) (lf 1450033)) (node (lf 136903762043093) (lf 7453367408067613327408) (lf 136903762043093) (lf 136903762043093)) (lf 3277079)) (node (node (lf 647185) (lf 12214288438) (lf 647185) (lf 647185)) (node (lf 35738356162593) (lf 6272586616372495335436) (lf 35738356162593) (lf 35738356162593)) (lf 1876069) (lf 3391835)) (node (node (lf 118209782210711) (lf 8486511185782886891584) (lf 118209782210711) (lf 118209782210711)) (node (lf 8486466154191170060422) (lf 127555698065428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175177933) (lf 131950455947304)) (node (node (lf 12013887651) (lf 136353669906516) (lf 12013887651) (lf 12013887651)) (node (lf 123158994157712) (lf 101166210138144) (lf 123158994157712) (lf 123158994157712)) (lf 206716307161204) (lf 15435874315))) (node (node (node (lf 1409392645) (lf 1117004865827602472) (lf 1409392645) (lf 1409392645)) (node (lf 1080961229026328720) (lf 972852292208590856) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232909905995) (lf 891820490707484740) (lf 52232909905995) (lf 52232909905995)) (lf 3309863)) (node (node (lf 1433759) (lf 8412679167994082541622) (lf 1433759) (lf 1433759)) (node (lf 14161584323) (lf 7231871351402665394188) (lf 14161584323) (lf 14161584323)) (lf 135805726957799) (lf 3285391)) (node (node (lf 118759605059720) (lf 8265096218100487585864) (lf 118759605059720) (lf 118759605059720)) (node (lf 13490512009) (lf 1044957169273520148) (lf 13490512009) (lf 13490512009)) (lf 202317723713584) (lf 475147)) (node (node (lf 1035923583015338118) (lf 126458870415456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102762974726248130400632900) (lf 972886377069330464) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14020074998952721350716) (lf 1116987276057837612))) (node (node (node (lf 1122439) (lf 918828887084318764) (lf 1122439) (lf 1122439)) (node (lf 1499191) (lf 8191147077034557440008) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 127558248497246) (lf 14832803997) (lf 14832803997)) (lf 3440961)) (node (node (lf 1812127763) (lf 963882476215304250) (lf 1812127763) (lf 1812127763)) (node (lf 125907571876035) (lf 1044942875085275148) (lf 125907571876035) (lf 125907571876035)) (lf 136905372803303) (lf 3187075)) (node (node (lf 990878240020267148) (lf 131954818023496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112163810721930) (lf 7231916392896497319958) (lf 112163810721930) (lf 112163810721930)) (lf 974947) (lf 963882479503720524)) (node (node (lf 26941055131661) (lf 972874284790382640) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 972886377069330468) (lf 52232775720983) (lf 52232775720983)) (lf 3227907) (lf 1008911880117026880))) (node (node (node (lf 1663115) (lf 8412634126500250615852) (lf 1663115) (lf 1663115)) (node (lf 2039993) (lf 8191246156226359771144) (lf 2039993) (lf 2039993)) (node (lf 15101321433) (lf 1071984267817238596) (lf 15101321433) (lf 15101321433)) (lf 3162443)) (node (node (lf 1286293) (lf 7822338327135587500096) (lf 1286293) (lf 1286293)) (node (lf 8412670170696942895236) (lf 891794094777696276) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 130857723248810) (lf 117658214260822)) (node (node (lf 14966841503) (lf 126457528238156) (lf 14966841503) (lf 14966841503)) (node (lf 121509793800333) (lf 7453376400973216923670) (lf 121509793800333) (lf 121509793800333)) (lf 2023543) (lf 1117010364392734806)) (node (node (lf 3154468903) (lf 666607513789169672) (lf 3154468903) (lf 3154468903)) (node (lf 9076798001593970114710) (lf 8191237165519779430438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260685) (lf 116558702264404)))) (node (node (node (node (lf 1597573) (lf 954868679756480552) (lf 1597573) (lf 1597573)) (node (lf 62125695672361) (lf 747672307484590088) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101272279) (lf 7969885249331675054128) (lf 15101272279) (lf 15101272279)) (lf 3195163)) (node (node (lf 385031) (lf 8486367065097252634678) (lf 385031) (lf 385031)) (node (lf 141300197695665) (lf 7305604284502109274124) (lf 141300197695665) (lf 141300197695665)) (lf 13134604253569890156580) (lf 3318163)) (node (node (lf 14563860629) (lf 125357211287616) (lf 14563860629) (lf 14563860629)) (node (lf 48933166964805) (lf 7453367392674450538516) (lf 48933166964805) (lf 48933166964805)) (lf 15906480301) (lf 900814488306286603)) (node (node (lf 10773096719422698307588) (lf 123159664394326) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5839167571) (lf 882802288551657504) (lf 5839167571) (lf 5839167571)) (lf 136904835801273) (lf 16643981323))) (node (node (node (lf 4630814725) (lf 14227767336) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 7231871349203642138632) (lf 1466419) (lf 1466419)) (node (lf 104576584816600607743361050) (lf 127556503666756) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326251)) (node (node (lf 3288473613) (lf 123157516910646) (lf 3288473613) (lf 3288473613)) (node (lf 15235342531) (lf 1044926382410612748) (lf 15235342531) (lf 15235342531)) (lf 131407143526599) (lf 3457393)) (node (node (lf 10404368998033136959498) (lf 963880277460566088) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15638012101) (lf 882787994900365334) (lf 15638012101) (lf 15638012101)) (lf 132507192074417) (lf 12886007872)) (node (node (lf 26940786663461) (lf 131956697071716) (lf 26940786663461) (lf 26940786663461)) (node (lf 117112149942421) (lf 101166210138148) (lf 117112149942421) (lf 117112149942421)) (lf 17181802716) (lf 1035927980323160118))) (node (node (node (lf 1122313) (lf 7379562415175108132908) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578662) (lf 891813890416492552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105784551419033653416149022) (lf 8191237178713918963774) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195205)) (node (node (lf 10403111059) (lf 14227767354) (lf 10403111059) (lf 10403111059)) (node (lf 117111747322053) (lf 1044943974596919308) (lf 117111747322053) (lf 117111747322053)) (lf 132506789388489) (lf 3416479)) (node (node (lf 2214846487) (lf 8486457149184428113996) (lf 2214846487) (lf 2214846487)) (node (lf 12249124504285601153036) (lf 882806692101259286) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 679987) (lf 1117004866834595916)) (node (node (lf 90673421238059478307651596) (lf 5534653800828964536328) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 103367511405016791359471638) (lf 7231916401692590342182) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3482023) (lf 12886179904))) (node (node (node (lf 81000834017446539126980612) (lf 8855392013067104190508) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 94905178115550791936065562) (lf 1044953869933281288) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1153045214564942040) (lf 1044953874094030918) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375437)) (node (node (lf 1745045) (lf 8855355995265201438784) (lf 1745045) (lf 1745045)) (node (lf 47833655337027) (lf 7231871355800711905300) (lf 47833655337027) (lf 47833655337027)) (lf 1941613) (lf 136349911933048)) (node (node (lf 1297089471455674384) (lf 8265105231896812109908) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 6375989323) (lf 8191327228716233981974) (lf 6375989323) (lf 6375989323)) (lf 7986798679) (lf 1106010)) (node (node (lf 7449468967) (lf 7305577260705321746440) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882133) (lf 8191246172719034187814) (lf 66526426882133) (lf 66526426882133)) (lf 3211535) (lf 1278042))))) (node (node (node (node (node (lf 155655) (lf 16107405424) (lf 155655) (lf 155655)) (node (lf 16040468655) (lf 675614713043927048) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 882806693846089776) (lf 66526963769429) (lf 66526963769429)) (lf 3178773)) (node (node (lf 112711552966797) (lf 123156845821996) (lf 112711552966797) (lf 112711552966797)) (node (lf 864796144030826654) (lf 8191020978444014092300) (lf 864796144030826654) (lf 864796144030826654)) (lf 15369789635) (lf 3473749)) (node (node (lf 1237015) (lf 8486457142587358347328) (lf 1237015) (lf 1237015)) (node (lf 98530627489893313900199942) (lf 7231916391796985692180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7315693613) (lf 9060171816)) (node (node (lf 6644080675) (lf 8412724220483030745172) (lf 6644080675) (lf 6644080675)) (node (lf 15101173961) (lf 882806692369694746) (lf 15101173961) (lf 15101173961)) (lf 16712130743) (lf 15033171979))) (node (node (node (lf 1597587) (lf 918844280247222312) (lf 1597587) (lf 1597587)) (node (lf 132503030849709) (lf 909801896485847048) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272277) (lf 882809992917844030) (lf 15101272277) (lf 15101272277)) (lf 3244321)) (node (node (lf 1187979) (lf 7896125297933001785398) (lf 1187979) (lf 1187979)) (node (lf 4765294659) (lf 747674506507845644) (lf 4765294659) (lf 4765294659)) (lf 129757741859012) (lf 3490145)) (node (node (lf 14563844233) (lf 918844281186779208) (lf 14563844233) (lf 14563844233)) (node (lf 12101460469257547055112) (lf 8191246162823429537812) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16175194343) (lf 963870384875814966)) (node (node (lf 30239724199971) (lf 15033172058) (lf 30239724199971) (lf 30239724199971)) (node (lf 14295916691) (lf 122058139484192) (lf 14295916691) (lf 14295916691)) (lf 1153058409375531192) (lf 819749700650844204))) (node (node (node (lf 13221601413) (lf 15435874344) (lf 13221601413) (lf 13221601413)) (node (lf 12282388643) (lf 8781397851398063046664) (lf 12282388643) (lf 12282388643)) (node (lf 6510321749) (lf 127556637884486) (lf 6510321749) (lf 6510321749)) (lf 3359031)) (node (node (lf 11879456909) (lf 918839882200645690) (lf 11879456909) (lf 11879456909)) (node (lf 46734412161093) (lf 8191147079233580695564) (lf 46734412161093) (lf 46734412161093)) (lf 8781695141208057757862) (lf 3375481)) (node (node (lf 86322065875085) (lf 1026930672914874440) (lf 86322065875085) (lf 86322065875085)) (node (lf 15638012041) (lf 972859988789985302) (lf 15638012041) (lf 15638012041)) (lf 16175177905) (lf 954873077803057163)) (node (node (lf 32438747504683) (lf 747674512212148236) (lf 32438747504683) (lf 32438747504683)) (node (lf 990910679573217476) (lf 127555160375332) (lf 990910679573217476) (lf 990910679573217476)) (lf 17248952513) (lf 125354795368506))) (node (node (node (lf 106507) (lf 8265006130714777223212) (lf 106507) (lf 106507)) (node (lf 12953526455) (lf 1044939576281907208) (lf 12953526455) (lf 12953526455)) (node (lf 15034212510) (lf 1044953873557159998) (lf 15034212510) (lf 15034212510)) (lf 3227975)) (node (node (lf 151734014066692) (lf 15435874362) (lf 151734014066692) (lf 151734014066692)) (node (lf 125908377247941) (lf 1044957168736649228) (lf 125908377247941) (lf 125908377247941)) (lf 1117020816129425608) (lf 10470121479)) (node (node (lf 4228112407) (lf 13690945612) (lf 4228112407) (lf 4228112407)) (node (lf 13758980237) (lf 1071957876451164182) (lf 13758980237) (lf 13758980237)) (lf 1859795) (lf 1117009264881107028)) (node (node (lf 129753983303820) (lf 7231754255613330292744) (lf 129753983303820) (lf 129753983303820)) (node (lf 119311441649815) (lf 891813892429758502) (lf 119311441649815) (lf 119311441649815)) (lf 3227913) (lf 1117002669220626504)))) (node (node (node (node (lf 286739) (lf 1116987273641295912) (lf 286739) (lf 286739)) (node (lf 12819226791) (lf 7453160220494521352200) (lf 12819226791) (lf 12819226791)) (node (lf 12691900407449987498056) (lf 127555698294832) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3162391)) (node (node (lf 7527046286980976582794) (lf 9150666019036560490540) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 864796144030826654) (lf 7969669056758351577100) (lf 864796144030826654) (lf 864796144030826654)) (lf 15504007331) (lf 3178841)) (node (node (lf 84023517546408279781031942) (lf 8265105220901695832128) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 127008023044291) (lf 882806691967041556) (lf 127008023044291) (lf 127008023044291)) (lf 1941709) (lf 117656804573224)) (node (node (lf 11476983971) (lf 125358553464916) (lf 11476983971) (lf 11476983971)) (node (lf 16174882961) (lf 91262015537184) (lf 16174882961) (lf 16174882961)) (lf 1117028512710705334) (lf 15301640203))) (node (node (node (lf 1409359877) (lf 954875276826345512) (lf 1409359877) (lf 1409359877)) (node (lf 132504104607889) (lf 1071931485487104008) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711950553) (lf 999903583229689918) (lf 16711950553) (lf 16711950553)) (lf 3211559)) (node (node (lf 1433739) (lf 8486457137089800208438) (lf 1433739) (lf 1433739)) (node (lf 6644359235) (lf 747674506507878412) (lf 6644359235) (lf 6644359235)) (lf 13208400242012121219142) (lf 3457381)) (node (node (lf 118757323341960) (lf 112163608428616) (lf 118757323341960) (lf 118757323341960)) (node (lf 128106595147973) (lf 1044946174157078548) (lf 128106595147973) (lf 128106595147973)) (lf 1974385) (lf 126452897726522)) (node (node (lf 88859811120685952352403462) (lf 16643981402) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1744981) (lf 127556100014112) (lf 1744981) (lf 1744981)) (lf 1007709) (lf 918828892453175340))) (node (node (node (lf 188423) (lf 7084369473998944649260) (lf 188423) (lf 188423)) (node (lf 12349489300) (lf 7305703361494888349704) (lf 12349489300) (lf 12349489300)) (node (lf 15101305037) (lf 999917876880851032) (lf 15101305037) (lf 15101305037)) (lf 3522875)) (node (node (lf 1450129) (lf 1026930672914726970) (lf 1450129) (lf 1450129)) (node (lf 97926090784102505085681668) (lf 7453340366678639755276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 132506789404901) (lf 3473785)) (node (node (lf 86321998758028) (lf 8855464086054305038408) (lf 86321998758028) (lf 86321998758028)) (node (lf 99739700883462732043010058) (lf 7969741119849947774998) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17248952497) (lf 1035937874518523976)) (node (node (lf 783720904639398026) (lf 909804098797781004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990910679573102740) (lf 127556100014116) (lf 990910679573102740) (lf 990910679573102740)) (lf 3187075) (lf 954868684588482624))) (node (node (node (lf 1155211) (lf 8265042159511796252716) (lf 1155211) (lf 1155211)) (node (lf 16711622839) (lf 8191237149027105013768) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457348696) (lf 8191327254005001420868) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424585)) (node (node (lf 14295408787) (lf 8412616123096857378880) (lf 14295408787) (lf 14295408787)) (node (lf 8412670172896167502018) (lf 8191029990041315360788) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040681643) (lf 136348502523915)) (node (node (lf 14966579355) (lf 8855464088253328293964) (lf 14966579355) (lf 14966579355)) (node (lf 13758931085) (lf 7969876227838769135638) (lf 13758931085) (lf 13758931085)) (lf 991349) (lf 1008923973335646294)) (node (node (lf 3288719399) (lf 1044912088490803208) (lf 3288719399) (lf 3288719399)) (node (lf 9076798002144061571222) (lf 127555698212902) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178765) (lf 112160655753292)))) (node (node (node (node (lf 1138821) (lf 116553870164008) (lf 1138821) (lf 1138821)) (node (lf 26941189365801) (lf 693629111553441800) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564384981) (lf 7969876242132420296752) (lf 14564384981) (lf 14564384981)) (lf 3293463)) (node (node (lf 253963) (lf 7379562420672666271798) (lf 253963) (lf 253963)) (node (lf 1441187619047702576) (lf 828747003226963980) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 59930162520133) (lf 3473755)) (node (node (lf 7896026205551422750854) (lf 8855446067257749012544) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1035945575462789254) (lf 7305766418486741418004) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16175177901) (lf 136348502523944)) (node (node (lf 15235113123) (lf 14362034262) (lf 15235113123) (lf 15235113123)) (node (lf 131955087179920) (lf 882796790993436704) (lf 131955087179920) (lf 131955087179920)) (lf 1693419988264583256) (lf 16107233392))) (node (node (node (lf 2483134469) (lf 13690830888) (lf 2483134469) (lf 2483134469)) (node (lf 8855301943827497320592) (lf 127552475922440) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232909840411) (lf 909834889216999492) (lf 52232909840411) (lf 52232909840411)) (lf 3162411)) (node (node (lf 783713206245867654) (lf 117659958689846) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 15235326147) (lf 7305658327697637818380) (lf 15235326147) (lf 15235326147)) (lf 131407277777095) (lf 3309935)) (node (node (lf 118759605043336) (lf 8412670170690432434248) (lf 118759605043336) (lf 118759605043336)) (node (lf 128107668906183) (lf 1071984264596013076) (lf 128107668906183) (lf 128107668906183)) (lf 202317723697200) (lf 900825483422728203)) (node (node (lf 1035927981061849222) (lf 131956428636256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102762974726248130400632852) (lf 127556636950560) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2105581) (lf 11544002604))) (node (node (node (lf 1237127) (lf 954857684640153644) (lf 1237127) (lf 1237127)) (node (lf 30239992635415) (lf 1044931879700398088) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832738461) (lf 1071978769453793374) (lf 14832738461) (lf 14832738461)) (lf 3473729)) (node (node (lf 10134659219) (lf 1035940071326974010) (lf 10134659219) (lf 10134659219)) (node (lf 117111747289283) (lf 7453376395475658784780) (lf 117111747289283) (lf 117111747289283)) (lf 132506789404873) (lf 3219847)) (node (node (lf 120956816359564) (lf 136352864600136) (lf 120956816359564) (lf 120956816359564)) (node (lf 1679437) (lf 7305703369191469744150) (lf 1679437) (lf 1679437)) (lf 974931) (lf 112156226453515)) (node (node (lf 24741897609229) (lf 107764488511556) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106488855) (lf 999917870841004068) (lf 48934106488855) (lf 48934106488855)) (lf 3252619) (lf 1026926278626541632))) (node (node (node (lf 1155085) (lf 8855355984270085161004) (lf 1155085) (lf 1155085)) (node (lf 34638576050203) (lf 1044943974328483848) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248821471) (lf 7969903275824812474438) (lf 17248821471) (lf 17248821471)) (lf 3195211)) (node (node (lf 14295474325) (lf 7896125303430559924288) (lf 14295474325) (lf 14295474325)) (node (lf 8412670172895966150788) (lf 999880487445200916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130857723052202) (lf 10470088794)) (node (node (lf 999903581552459926) (lf 9150666036628746534988) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 130305886822541) (lf 7969885235038023893014) (lf 130305886822541) (lf 130305886822541)) (lf 8121147495) (lf 14362402902)) (node (node (lf 4228243499) (lf 6124985639985762959368) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 1044942876830105638) (lf 1777753) (lf 1777753)) (lf 3293453) (lf 14228357204)))) (node (node (node (node (lf 1204359) (lf 1008911876090232872) (lf 1204359) (lf 1204359)) (node (lf 62126769446957) (lf 792708304429383688) (lf 62126769446957) (lf 62126769446957)) (node (lf 136903762043081) (lf 8191246178216592326704) (lf 136903762043081) (lf 136903762043081)) (lf 3244315)) (node (node (lf 385055) (lf 105565330604086) (lf 385055) (lf 385055)) (node (lf 106115624272048) (lf 7453178237092054122508) (lf 106115624272048) (lf 106115624272048)) (lf 13134604257418382180388) (lf 3342687)) (node (node (lf 12416376969) (lf 126456722931776) (lf 12416376969) (lf 12416376969)) (node (lf 40136939708425) (lf 8191237155624174780436) (lf 40136939708425) (lf 40136939708425)) (lf 1957999) (lf 963864887317676076)) (node (node (lf 1368103) (lf 9150611998930776129622) (lf 1368103) (lf 1368103)) (node (lf 6107603027) (lf 891809487940616224) (lf 6107603027) (lf 6107603027)) (lf 1153058410315186392) (lf 16644137080))) (node (node (node (lf 9463472261) (lf 14362001448) (lf 9463472261) (lf 9463472261)) (node (lf 3959873587) (lf 7453232278088559411208) (lf 3959873587) (lf 3959873587)) (node (lf 1810525) (lf 1071964475802632260) (lf 1810525) (lf 1810525)) (lf 3457325)) (node (node (lf 2214731785) (lf 125356540198966) (lf 2214731785) (lf 2214731785)) (node (lf 14161633475) (lf 7453250294686092181516) (lf 14161633475) (lf 14161633475)) (lf 135805726941383) (lf 3482023)) (node (node (lf 711654513434574986) (lf 8265105225299742343240) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13490495625) (lf 891795194289324054) (lf 13490495625) (lf 13490495625)) (lf 17248952559) (lf 12885426187)) (node (node (lf 22542605918217) (lf 136354743648356) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510599237829) (lf 972868784883023908) (lf 121510599237829) (lf 121510599237829)) (lf 17249018097) (lf 12215091254))) (node (node (node (lf 9740061023700435124228) (lf 7527136367765052981292) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11437512784544503578646) (lf 972878683709308936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913153249393488019486) (lf 1044942878440718398) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227973)) (node (node (lf 12013723795) (lf 14362001466) (lf 12013723795) (lf 12013723795)) (node (lf 125907840344261) (lf 7969903243938975268876) (lf 125907840344261) (lf 125907840344261)) (lf 136904835899593) (lf 3441021)) (node (node (lf 4228128799) (lf 8855392030659290234956) (lf 4228128799) (lf 4228128799)) (node (lf 12249124504285601103884) (lf 891813891356016662) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 111830139851395718072385586) (lf 13690830859)) (node (node (lf 97318390292621) (lf 630578716770140168) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441748167) (lf 7969786164642314584102) (lf 119311441748167) (lf 119311441748167)) (lf 3514795) (lf 954873082634993736))) (node (node (node (lf 86321394720901) (lf 117659287601196) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362575931) (lf 1044957168468213768) (lf 4362575931) (lf 4362575931)) (node (lf 1859683) (lf 1044957172628963398) (lf 1859683) (lf 1859683)) (lf 3391821)) (node (node (lf 10537312389) (lf 9150503900445091135552) (lf 10537312389) (lf 10537312389)) (node (lf 56629748359235) (lf 7305658332095684329492) (lf 56629748359235) (lf 56629748359235)) (lf 7584194661) (lf 1278087)) (node (node (lf 10625756967207516225552) (lf 8412679184486756958292) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7449731147) (lf 1044953870872805398) (lf 7449731147) (lf 7449731147)) (lf 7986798647) (lf 737291)) (node (node (lf 7449600047) (lf 7453151213295266594824) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348809) (lf 1044943976341749798) (lf 53332287348809) (lf 53332287348809)) (lf 3244303) (lf 1035951070067343456))))) (node (node (node (node (node (lf 155659) (lf 16644276344) (lf 155659) (lf 155659)) (node (lf 11745452199) (lf 828744803935240200) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865737) (lf 891813893100847152) (lf 66526426865737) (lf 66526426865737)) (lf 3195157)) (node (node (lf 6346382602072256233604) (lf 8855464070661142249516) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105565935550638) (lf 1044916486805815308) (lf 105565935550638) (lf 105565935550638)) (lf 15369789603) (lf 3490133)) (node (node (lf 10256632915856606773254) (lf 8855392024062220468288) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 98531217785703672605851654) (lf 7305703368091958116372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315497005) (lf 105562176487464)) (node (node (lf 2886000675) (lf 9150593983432754987092) (lf 2886000675) (lf 2886000675)) (node (lf 16174915785) (lf 7305793443383040573466) (lf 16174915785) (lf 16174915785)) (lf 16577781975) (lf 1035953267681312868))) (node (node (node (lf 1597603) (lf 954873077803057192) (lf 1597603) (lf 1597603)) (node (lf 132504104607919) (lf 972852292208558088) (lf 132504104607919) (lf 132504104607919)) (node (lf 14564368585) (lf 891817192172601406) (lf 14564368585) (lf 14564368585)) (lf 3277089)) (node (node (lf 1187975) (lf 8265060179407863906358) (lf 1187975) (lf 1187975)) (node (lf 5033730115) (lf 792710503452639244) (lf 5033730115) (lf 5033730115)) (lf 129757943210180) (lf 3514795)) (node (node (lf 14564139157) (lf 8265060189303468556360) (lf 14564139157) (lf 14564139157)) (node (lf 1477229061188665352) (lf 1044943975133790228) (lf 1477229061188665352) (lf 1477229061188665352)) (lf 16175194287) (lf 12214919222)) (node (node (lf 56628540137507) (lf 15301640282) (lf 56628540137507) (lf 56628540137507)) (node (lf 14430134467) (lf 15570763808) (lf 14430134467) (lf 14430134467)) (lf 1007707) (lf 94568469446700))) (node (node (node (lf 13221666949) (lf 1117024657037197352) (lf 13221666949) (lf 13221666949)) (node (lf 12282388627) (lf 828759097586614280) (lf 12282388627) (lf 12282388627)) (node (lf 6510321741) (lf 1071965575314260038) (lf 6510321741) (lf 6510321741)) (lf 3522871)) (node (node (lf 1187981) (lf 954868679756480570) (lf 1187981) (lf 1187981)) (node (lf 55530505183301) (lf 855785093665898508) (lf 55530505183301) (lf 55530505183301)) (lf 9076843046387410583718) (lf 3408249)) (node (node (lf 121506572230805) (lf 13422510152) (lf 121506572230805) (lf 121506572230805)) (node (lf 8560262138234951729288) (lf 828753600967917590) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 17248952553) (lf 963880280480464968)) (node (node (lf 10994466657705893576714) (lf 765688910721662988) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 990910679573217428) (lf 104465953177636) (lf 990910679573217428) (lf 990910679573217428)) (lf 17248821441) (lf 1278010))) (node (node (node (lf 221195) (lf 8486367059599694495788) (lf 221195) (lf 221195)) (node (lf 1515703) (lf 7305793433487435923464) (lf 1515703) (lf 1515703)) (node (lf 123160269340830) (lf 1044957172092092478) (lf 123160269340830) (lf 123160269340830)) (lf 3260743)) (node (node (lf 1243039678052057092) (lf 16643981370) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 117111747289221) (lf 8781650055176219508748) (lf 117111747289221) (lf 117111747289221)) (lf 1117024664621465800) (lf 10470088715)) (node (node (lf 6375596055) (lf 8486511192379956658252) (lf 6375596055) (lf 6375596055)) (node (lf 112713566560397) (lf 1044939577221431318) (lf 112713566560397) (lf 112713566560397)) (lf 1859763) (lf 14228185172)) (node (node (lf 129754184654988) (lf 7305541231908302716936) (lf 129754184654988) (lf 129754184654988)) (node (lf 122609976533143) (lf 909828290939273254) (lf 122609976533143) (lf 122609976533143)) (lf 3260681) (lf 13423050824)))) (node (node (node (node (lf 548883) (lf 11543085096) (lf 548883) (lf 548883)) (node (lf 16040452263) (lf 7969669054559328321544) (lf 16040452263) (lf 16040452263)) (node (lf 123709622509781) (lf 1044939578966261808) (lf 123709622509781) (lf 123709622509781)) (lf 3211543)) (node (node (lf 139275) (lf 136350985551916) (lf 139275) (lf 139275)) (node (lf 105015575691422) (lf 8191029985643268849676) (lf 105015575691422) (lf 105015575691422)) (lf 1859779) (lf 3277145)) (node (node (lf 14429708439) (lf 117660629778496) (lf 14429708439) (lf 14429708439)) (node (lf 963880284776317062) (lf 891813891221798932) (lf 963880284776317062) (lf 963880284776317062)) (lf 1941677) (lf 123154362794024)) (node (node (lf 12013854883) (lf 126458065109076) (lf 12013854883) (lf 12013854883)) (node (lf 16175079569) (lf 96760244764704) (lf 16175079569) (lf 16175079569)) (lf 2039929) (lf 1117019160485757030))) (node (node (node (lf 2483101701) (lf 1008918473160097832) (lf 2483101701) (lf 2483101701)) (node (lf 864788446912544912) (lf 101164196855816) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885001) (lf 127556101013566) (lf 16711885001) (lf 16711885001)) (lf 3227943)) (node (node (lf 1302663) (lf 116560447045686) (lf 1302663) (lf 1302663)) (node (lf 13356277955) (lf 792710503452672012) (lf 13356277955) (lf 13356277955)) (lf 13208400238163494748198) (lf 3506533)) (node (node (lf 118759605059732) (lf 7896161336625625464904) (lf 118759605059732) (lf 118759605059732)) (node (lf 14564270279) (lf 8191327227616722354196) (lf 14564270279) (lf 14564270279)) (lf 202317723713644) (lf 131950455947322)) (node (node (lf 127005875298467) (lf 9150612004428334268512) (lf 127005875298467) (lf 127005875298467)) (node (lf 46734814781461) (lf 999906875724562464) (lf 46734814781461) (lf 46734814781461)) (lf 893021) (lf 954857689472204844))) (node (node (node (lf 319495) (lf 8264961094718503436332) (lf 319495) (lf 319495)) (node (lf 1458324) (lf 7453277314084833198088) (lf 1458324) (lf 1458324)) (node (lf 15101304989) (lf 127557845844056) (lf 15101304989) (lf 15101304989)) (lf 3350935)) (node (node (lf 1543675923) (lf 13422362682) (lf 1543675923) (lf 1543675923)) (node (lf 97926681079912863791333380) (lf 8191210129628363997196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136904835916005) (lf 3506553)) (node (node (lf 120956816408724) (lf 125357748158536) (lf 120956816408724) (lf 120956816408724)) (node (lf 12175202411205714526218) (lf 1044926383081701398) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 9445818464107210014896) (lf 13422878792)) (node (node (lf 1417261) (lf 855780694075883568) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 972885277557686308) (lf 1761367) (lf 1761367)) (lf 3195139) (lf 963875883843240000))) (node (node (node (lf 1269899) (lf 8412616112101741101100) (lf 1269899) (lf 1269899)) (node (lf 1581241) (lf 1044942874816839688) (lf 1581241) (lf 1581241)) (node (lf 1585320401323098144) (lf 1044953873959813188) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3457353)) (node (node (lf 10537312403) (lf 9150485886046581620800) (lf 10537312403) (lf 10537312403)) (node (lf 7822338331541218279556) (lf 1044917586854330388) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15235375275) (lf 10470088744)) (node (node (lf 12819095703) (lf 9150611993433217990732) (lf 12819095703) (lf 12819095703)) (node (lf 14832738445) (lf 8191237156723686408214) (lf 14832738445) (lf 14832738445)) (lf 958565) (lf 1035945571099918422)) (node (node (lf 4228259887) (lf 8781280757807751200776) (lf 4228259887) (lf 4228259887)) (node (lf 9076770979996205891734) (lf 1071957877524906022) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195149) (lf 1117004868243882060)))) (node (node (node (node (lf 1204357) (lf 475176) (lf 1204357) (lf 1204357)) (node (lf 35737416622121) (lf 828747002958528520) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709622509769) (lf 8191237171017337569328) (lf 123709622509769) (lf 123709622509769)) (lf 3326231)) (node (node (lf 385035) (lf 7527136373262611120182) (lf 385035) (lf 385035)) (node (lf 1441187619047702560) (lf 7010456379322219577356) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 13134604257418382426180) (lf 3211615)) (node (node (lf 10134659209) (lf 9150593972437638709312) (lf 10134659209) (lf 10134659209)) (node (lf 1035945575395639430) (lf 1044939577087213588) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15906676941) (lf 1105960)) (node (node (lf 1017911383730471075) (lf 8412724221582542372950) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 131956429389968) (lf 891803990382395424) (lf 131956429389968) (lf 131956429389968)) (lf 206716307144792) (lf 16107044875))) (node (node (node (lf 4630618117) (lf 1026937269984591912) (lf 4630618117) (lf 4630618117)) (node (lf 1080969475564880016) (lf 6494001586253917896712) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 104576584825608357357961290) (lf 972885284000301124) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195179)) (node (node (lf 1140957193) (lf 12214550582) (lf 1140957193) (lf 1140957193)) (node (lf 13624729795) (lf 7453232280287582666764) (lf 13624729795) (lf 13624729795)) (lf 131407277777063) (lf 3408241)) (node (node (lf 1269787) (lf 9150539933640156676168) (lf 1269787) (lf 1269787)) (node (lf 128106595147913) (lf 7231817313704694988822) (lf 128106595147913) (lf 128106595147913)) (lf 141303419363561) (lf 963875882433953856)) (node (node (lf 1035927981531652230) (lf 136354475212896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102762974726246480931749908) (lf 999917870841004064) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2105565) (lf 100066027585590))) (node (node (node (lf 1368199) (lf 1116987273641410604) (lf 1368199) (lf 1368199)) (node (lf 34638307581975) (lf 855785093397463048) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 130857454469230) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 10403094675) (lf 13690830906) (lf 10403094675) (lf 10403094675)) (node (lf 125907840311491) (lf 7969885229540465754124) (lf 125907840311491) (lf 125907840311491)) (lf 136904835915977) (lf 3375485)) (node (node (lf 1302559) (lf 7896161338824648720460) (lf 1302559) (lf 1302559)) (node (lf 42336231399437) (lf 7969786155846221561878) (lf 42336231399437) (lf 42336231399437)) (lf 1007715) (lf 1026932874287022156)) (node (node (lf 26941055082509) (lf 107764488560708) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 828755801064947750) (lf 52232641372183) (lf 52232641372183)) (lf 3260675) (lf 1035933477881299008))) (node (node (node (lf 9887652990688889487364) (lf 9150503889449974857772) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 94905178124558541550665770) (lf 1044946173351772168) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305049) (lf 1044946177512521798) (lf 15101305049) (lf 15101305049)) (lf 3293515)) (node (node (lf 1220741) (lf 8265060184905422045248) (lf 1220741) (lf 1220741)) (node (lf 8412670172896167501956) (lf 127553281196052) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 129757540335786) (lf 125354795655268)) (node (node (lf 53330676293649) (lf 131955086458956) (lf 53330676293649) (lf 53330676293649)) (node (lf 8707854107422429315212) (lf 8191246163922941165590) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121147479) (lf 14362001419)) (node (node (lf 7449468971) (lf 6493920521460625080328) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348821) (lf 8781532975879558823974) (lf 53332287348821) (lf 53332287348821)) (lf 3326221) (lf 1117010365802020950)))) (node (node (node (node (lf 1597575) (lf 1026926274868150312) (lf 1597575) (lf 1597575)) (node (lf 62126769446953) (lf 101164196823048) (lf 62126769446953) (lf 62126769446953)) (node (lf 14564384969) (lf 1044943977012838448) (lf 14564384969) (lf 14564384969)) (lf 3277083)) (node (node (lf 647199) (lf 8412616117599299239990) (lf 647199) (lf 647199)) (node (lf 140750441922744) (lf 8191048000041778364428) (lf 140750441922744) (lf 140750441922744)) (lf 130307766132933) (lf 3375457)) (node (node (lf 14563860617) (lf 9150666030031676768320) (lf 14563860617) (lf 14563860617)) (node (lf 48933166964745) (lf 1044942875622146068) (lf 48933166964745) (lf 48933166964745)) (lf 62129856897071) (lf 1035922481355735084)) (node (node (lf 30239321546787) (lf 125358687682646) (lf 30239321546787) (lf 30239321546787)) (node (lf 6107619411) (lf 104465953177632) (lf 6107619411) (lf 6107619411)) (lf 1153058410315186360) (lf 123155772080168))) (node (node (node (lf 10000343173) (lf 737320) (lf 10000343173) (lf 10000343173)) (node (lf 1499315) (lf 7969741112153366380552) (lf 1499315) (lf 1499315)) (node (lf 6510321755) (lf 909835988728627270) (lf 6510321755) (lf 6510321755)) (lf 3178801)) (node (node (lf 3288473609) (lf 126456051843126) (lf 3288473609) (lf 3288473609)) (node (lf 15235375299) (lf 8191120057635816423436) (lf 15235375299) (lf 15235375299)) (lf 131407143297191) (lf 3359091)) (node (node (lf 711654513434574986) (lf 8412679177889687191624) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 128106595131529) (lf 972859988789952534) (lf 128106595131529) (lf 128106595131529)) (lf 16175194289) (lf 918844284206678088)) (node (node (lf 26940786663433) (lf 136354877866086) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510599237781) (lf 127554489204772) (lf 121510599237781) (lf 121510599237781)) (lf 17249018081) (lf 105563585773626))) (node (node (node (lf 9740205138888510980100) (lf 7822284272944942678060) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105015777091763) (lf 999900281473581064) (lf 105015777091763) (lf 105015777091763)) (node (lf 123710025162911) (lf 7969885257028256448574) (lf 123710025162911) (lf 123710025162911)) (lf 3260741)) (node (node (lf 12013756563) (lf 737338) (lf 12013756563) (lf 12013756563)) (node (lf 125908377215173) (lf 8191264172823892541452) (lf 125908377215173) (lf 125908377215173)) (lf 136905372803273) (lf 3473789)) (node (node (lf 6375612447) (lf 116561923440716) (lf 6375612447) (lf 6375612447)) (node (lf 13758980293) (lf 972878684648833046) (lf 13758980293) (lf 13758980293)) (lf 2023651) (lf 963886877550231636)) (node (node (lf 130304007577741) (lf 6124949611188743929864) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610110881991) (lf 1044931881713664038) (lf 122610110881991) (lf 122610110881991)) (lf 3547567) (lf 109961632497736))) (node (node (node (lf 95118293082253) (lf 11543461932) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094124077) (lf 1071984263790706696) (lf 4094124077) (lf 4094124077)) (node (lf 6913040483) (lf 1071984267951456326) (lf 6913040483) (lf 6913040483)) (lf 3457357)) (node (node (lf 117108525670533) (lf 112163071557696) (lf 117108525670533) (lf 117108525670533)) (node (lf 47834058006599) (lf 8191102047635353419796) (lf 47834058006599) (lf 47834058006599)) (lf 7584194637) (lf 1277963)) (node (node (lf 2617548835) (lf 9150548947436481200212) (lf 2617548835) (lf 2617548835)) (node (lf 6375989319) (lf 1071984264730230806) (lf 6375989319) (lf 6375989319)) (lf 7986667575) (lf 1138778)) (node (node (lf 11879702699) (lf 8191020976244990836744) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769431) (lf 8191327237512327004198) (lf 66526963769431) (lf 66526963769431)) (lf 3260687) (lf 15033663584))))))
set_option maxRecDepth 524288 in
private def p21139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x340202ec04b00b9017e025805e886f169c21b449b8ade126a03dc06500f5071e03481c68277019c09d430780a20c1a03bc06500ed0d3e035834e860b0144182430980a20c220d6c04f035906ae02781aa821b01340864109809a0422085c04d0215041e0268106869b01ac1a6407980ca01e21dcc57107710ede2b883b6876b15c41da45938ada164a13bc5a904ed10ee2d3843a84f716a413d42798b5209e22cbc56d0b2d0ece2b883b2893b15bc24e44978ade125a24cc56f09311a2e365868a8cdb1b2c33646a78d961aaa33ec6db0db119ce36d867c8ba71b0c2e946098d8618222fcc6d30bf1172e36985ca8cb31b4c33946578cb2195a326c6590c991a9635386a48d0f1a9c34346718d4e19c2356c6bd0d6119fe35e867e8cdf1af4337469d8d7a1ab22aec6e30ab9193e327869c8d371a6c35a46998d661a62347c6b30d1d189e35986268b9f1b542e7465b8daa196a314c6d50c5116ce37085b28db31b642d946d78dae16ca35fc6df0b65175e36e85b28abb1afc2ae40118bae00422e9c5d30021173e2e780108b97172c0084d0d817a012c686466181a60134330413982b204e268cc0571a3110e62d384388827114c2094cc78b7a331a651c059194532860658ca0811701b404541b180ae06c20dcc057037106d602b81b48367015c0d941b780ae06da0e6c0710399326e0388c9a86230164188411580aa0452044c06d0111021e0368086811b01b4046406180a6018209fc06f027d04f6037813c828301bc0a0431380b20c4a18ac059062933262c08cc89a9b0adc6594c8980ae32226a5c2110169352628b85ba9a1b343402e413980ce034409c4d1d891e00a2324c02d017e3474324463d8d7a18f26a3c0bf0c9135162e38c948b3b160c2ce4d438b8e325a18bc059062d350628781e28cf3193c33c46198da6186269fc0650176075c01a80769a7b033c08345ff89aa0182051c5ff014534ee06480b49a0b341403d460b8d66182a69cc29302f134de31885e09a6b0d541ca46758daa19d2699c07103fe02d2115c22b0169183630686d30ba9190e0518643021134c61028d2f819a02d2696c257000534ae015807a8c07180c0514d2980960422693c2d70949349610d821d104517e62fc80a299d333a40d54d2382020f2a360c6db0d82157267ec04b037a00bc02e45e58096017c2f286c30c4a05ea679c3df0c6711cc23041a9817a06fc0f68003809633f434d8633035200340018cf299fb012c2f4861519f934862a582368cbb1b0c32e466b8c9e19aa682cd05014517ee2fd80a29a3f00b402580bd00be347630380e49a1b34340bc4d1b9a1617c221cc43f073e116421c464b88b226c231cc6db0c9517d631c869b0be9194e36486529a3308040d84d178b2634562d986c70db61b622eec5dd0d0d344e137824a8d271b6c3494d1186620e52687c21f05291b2636586c88c03180405146838db61a0a0a1c1690285181e30386d50bc518d636986348c5f1b0c3174d0d8c4a342e36185e48c93013c0df8d0a8c8301340518643021918de3718648844318dc32082209a1700b402e45ef8daa17ba31fc63f04413406034804f030e34040e3862d1a131b5431b4d0782b2028c03c8d058bf21b4c2f64d038176075c11045fd8bfa028a332c6c30cc934060c381aa99ff0aa41eb830899fb017400081068c831b543204cfb80e602d2308c6c30c21190e30886c30bf917662ec864299f31b4c30645cd809a173267bc05d19cb028c67285e08c3f1acc30f4cf586520bc2330c161020d18ae369862a8c371b5430d46318da619822eac62102f51746054822e8b9b034c05185f90bf617f42e685d10baa188430d861102f604ec22c81088c27184c359863099e7041c02e8cf18c1a1b4c2f04cef8c4633b636a860699d717643194ce98c66028c2ec860099cf17c42ea860901c9050e03780db028518fe051863f19cb1b4c2fc4ce3815232a6055828e8d7709a42cf45db8bb61aea653c0591951191e0208ca6851301bc0a14287851202cc14345df8bbe191a0c8c18f032215aa2eec5dd0d9d332e665864899c308fc1264cdf82e6119a66ec2690b4133262de8cc8999f04441f744138742104c6674cdb87423342322c6e30c893366139824c99af11b434186db0d41335607a814e99a70e8420a8cd188a6333e07a83c6999b160c21085c104e21682348c6e30d21332e37186c49993134c2ce4cc789be1672344c6e30d11331623686c90d961a8a661c57107f20e6c1d94cc1802e00941774cbf856e0d4a65ec0a908c932ee0b883e708c50c3e02c83110b0e0c3a65cc667196f1acc30944b9862212c625884b90ad532d62d986ab0d961b72659c059061d32c62c18460995f16042d14cad8a3616ea1f8c4e909c616042b5433f80a60cfc030435380e60d4a1f5c3f10ac20faa655c47508e216ea652c07305623292654c2af0621329e02980cb067a0182652c35f06a5328e199830e99430ccc1cc4c9f8b660a5436c86db0ca1327622a85ba993706340e64c998ada164c24c86c70d531b6c35441d983b216cc31e86bd0dbd325e28d8c95889a16ea649c5bf04da324621685a0827f038409f45958ada15e42ca4c8f920e0a0443d4c8d87460e940144c8b8b5208f4141827d04ed32260c682070371321e21f85a708b20e7c21b45918ada1642642c3030645) (ReplayFast.packedGroup 6 0x2d845f5831f07aa1d1c60585810b0a1dbe3b7872503461c32605cc4d00b2310c02a8b6107aa0fac05885a10b46331c2e087710e6e3484386821f181539b60578464877f0efc2dd4791814e0e6428983928e9b10bc21087910b3602bc02b846717d61e443a680af08ce166c02c8e311cd7310c2558c548e9b1e442cd80af085e10a42108467014e007c009839909a613643a687630f0e0bcc1648c388f2309cc73680af0842119c21787911cd539b602c80570b02122426347918e9e1e4418187749cd701646214e6983762952733c05700a628e45ec81c117752f060df81bd1781399628c8e639b9a092a131c05700aa08fc1314e6180b2015c24084c69cbf01640298a5b037e301a718c0a71c61397600f836106a5396e27684ef098119a60f686688dab07b436a40d981be03640a74e59854a0c6c1824e578036007c0108027191a0f2272ac3671ca70ac41a94e5183e202ec2fe4191832206c233bc34f0a421a6c33b42bf857e15aa727c0c300c1393636386a9092d391e2818e469c970e8c1784e4984ce3382723c2c7092d39162dc8151029e010c0454e37890238da078c24301e2093a721c51b010a078a720c2d305c600a26b7c07300e235ba61ecc3d14c60c746234e3f94722f8c18e8be49c7b1a9c35c4e3b8b82167a5a8cb5117b2095c6014e39889a171c3714e3789a21282716ce2d094538d60cc849c9ac705646b14e338b02167a718c539073138be26c8398883310647054e2380e601c46b0806d004200542868e229c5b159c1254e2b8d0e0eca714c5110b75389e33e86c70b2d389624084a29c470ddc1c282f29c4301b4038851903c9387e036806f08a604040a9440f8896103c6de4d178ada345a70ec39d0769386e35f869d092d386612e85df0b25385e2b3824e9c1f383c38045df8bbe1b4270ac02b00be346c3584e138b720542708c06d00de113c0a84e0f80da01bc079814c9c1b17741da4e0b8b061682704c6a90cfa155c24c41b3840e06340d94837808a022a413c837105a0b1c41345cb82220e841e28d8307dd064e0c981950ad5013e027817f0b95360e1578d829c0f0df415484ab0611381606986429c0701ac1bd85f89c0302ec06089dc9bf703140ee808a8eaf152c1ca474b80aa37ea39fc74b0e7e0b243ab474b85960b143a54dff8502087464f4dfd8bb61b326fdc05907d52c0e0f681f1160537e621a834c9bef187c2f980789beb15c464f4df39a3601da68fc0391a3d37c60388209016937be65f850d09e5083610681b09bdb0ec4205460786420ec402f860701cd37ae06f82889bd3173c2f14643809a190a6f3c48b0b1215aa0e8c1eb030207440e34de582d2036c08a46a387be0c5211cc4450d4611b2118c239015608c26f1c455010a05526f0c47b08560e526efc203051d377669782a09bb711fc24c4dd9889e11ea6ebc0d70279375628485ba9ba70adc18842f78b7a16ea176c2ed00360bda6e8c6bf0bb614d26e7c0c7011536ae26c8daa9b9b159c2524dcb8b7e16ea6e4c6830d52125c2ac83b29b8f136c2504dc584de09426e1c1111b83162c1f94dbf87420f2216fc2df079936f61d083c69b770b942524db98b8616ea6dbc48309e136d62e3829e8d431a842364db38d0e1b3c2c8428b84120a2a351c6a10d461a0c36483b50aaa16421adc4ff06b536c607f83ca8457121c2428028844b08941154ceb888233aa329c653052d36be080824e9b5b049c0a74dab8906128a68acd150b211a5633f86949b5301ac032835a9b4f171c2dd4ceb873a10ea334c04f0cd219946758da58bfa00240d54da380d60df42fc4da1808a02226cfc48909e130562278154860f00c418e83071a6e017a608cc1518360c846084c15863a0c7c60a4d9d807a02226cdc16901b604f26ccc51b06ed359603b8d6502f5365e06f813c867f0324020833e9a1b0a4c0ae8d0c9b2b059412b81069b270abc1f38cb29ac3142c6b04d1d88f216ea25ec4911a3912ee25d84bd0ad5364603681529b1f114c2dd4d8d85760ae42b546138c26041a680c1df1a01362e14d85ba9b130a641018d209b0f08fc1254d858466171414f4d21819a34826c1c32d0621360602f8d7f9a3601e22a4c5490b7535f628684f69af7120c2504d79840a08ba6bbc2050a7608ca2a2c54d0a8a16ea6bac05502de02d26b9c54d0b7534be1018d2e9ae305cc6a54d6f891213da6b6c2a5060934be0b98d2e9ad7035408a4d6982de01546a54d6782f601e46b2c5ef0c45358e0158d0c9ac3120c27b4d5f8c1217c26aec50909ed356e19e83929a5334a407246db9a16182430886db00bd17d6060803303a617d26acc02b00b9355e0848613035935562a385410b75354e05580a9051535462f08d469a9f031c0a5836f011134f601c80e49a57009c1784d2999f218122eac5f90ba9347e1d880e69a0f084429545238d36148a682c2af062d34061b8808a844307ac11081c699ff13f433e4ce984220a2a371c50d0b751b8606981590be217cc3088627020e05e4129829105091b7e063836d01151b7615782f28beb01dc2fa81c68db7039c1fc8108856b0ad4159856a8b9b058c2e646d980ca341236ac04f19d11b4e05c8d068973016425c46cb86f633fa361c0d11a3d1af60ad8d3c8bff014c2ff46b580b234ba359c15b1a5106a60ad81a88d63019469546ab83e6)) (q (ReplayFast.packedGroup 6 0x157438e86d913fe029c18c839514220c6405383951cf632aa508ca1100b2014c513ca75063629ba508c4711aa927fe0538319072a11c40298d5514f51d860098dcf0e6f14542dd46d98472062c2ae87370e390c060f6817f03ae1b6403d83010be218bc0d547378a1a32aa38ec3190162029c02c805314f229cc3a58a11063629f453687630ec216d42e385c31a421cdc1ca877114a60db410e81e70e391d8e00f801306d20f0c177476180a601645398a79063629b453e8319014e1d466aa85bb06d60e522aec2390316014c2ae8473024e297a39fc0b1014e08da376c73f0ea20b1c3b046e9888238722aec23903161ba42ae4363814e15041b183948dd30c7402c84730dd1157611c84730ab91ba60938c428abb0c6423b8479084a157234dcc5b1b12305a2aec0a70aba31c461c859b1aaa16ec300c3950a2e13a22aec01f00260bcc6a482ee847308e43c142ab8d8e1a0c1dc418b80a601640c58b2500aa096411c818b1642014c02c89fb00ae2bf418c80a70732152c1df8b068317062c18f82ab16622ccc2398e6c8557062c18e8319055619da1dfc1bf0e1d0aae18c818b063a0c7c155805700aa01245978aff15da2c7423c8af50aba0dac1df8e7715e1157600f8013084a0bba1dfc0d302b602f41aa835f06da2cac54282ad86f20682155c05300aa0966239812c8317014c50083bf04b20c640c5425980aa014c20d812c83170f3c029800b13e506260c581890ab9095625581fb0bfa1994184800f055a0aac320825904aa16442ae86c4877f014c4ff8055025a11cc0298e2f13fd08e6057805308d208e41df89ff13e6118c029846906320f3c500800b80aa014c4f8815b014e0e6402b89f500b227ec024854b1c6227dc5018b0301820e0425585210612002c00786428a43199c3328cb70bfa001c08443bf8a4211a411c805900a60efc52d812714e11486234874d015e016402a83f508120ff43b9846507d50efe3a6876304720c640538053077e0e645308d550a4210f466245218a420efe09383bf0472014c51945218e9a08e43748319014e015c02a8053009228e4503839902b614b42cb8a610dda38c42a58e7514c6291c1c084ab0182180434d8520877f08e43a683bf0ec61ba60298a1f024e289a1dfc23906321d34053805700a60e643c886e9147e14f429f8a4314aa06ec38a840914f60efc7414a3f86321e4405383930732014c5de854d14c21d3409385bb08aa28fc37d4bbd80ae1d3402986d5024e28fc38a8b139cd2290a51fc053081229ea374c319014e08e41cc8e310a9628fc09386d580ae01540298a39140e298c523817f02b60e0425581bb01821ba436a4a5188a2355251fc0a7063208e41cc854b0e9a2c4c51f840908061d9251fc05700a628fc52881bb1d0519c633886ce96270c64053839308a20e642a387910b752c3627484e7090212923c7c0b1014e150c2748519046508e65868b13024e08e2264c0670da508e611c831909920c7c3c785970d9e1a94236843d1637355405383988f1f0c64053839909920c7c11c874d00ae1c543c781bd0382152c5ee478f977a06fc2a58bc289932c4c3a684c90ec7102420180fb0ec9132611c83190e9a029c02c805717f20e642a58b1b183508e65898b0d0e9a08e409387630992102420183fd0ee61d942c38c0a8ec70c7c7368c80899301647368c78847308e4057805908ca31f211ccb13161a0c7418f8239024e31ba11cc31f0e9a0c645868b13024e029c1c983690f220e6402b8c01047212ac2648c8284731e3c11c876301ea1be2589cb131cda2cca67bc04902b633da590c059164d132629e85ba898b13242af84c496270c643a680a716260e641c98b2107ea102420183fd0eca1dcc740c4511b7930fe1b28a829643015c02c8afd0a962c1c58dc1bf0e2a165c36786a508da10f46aa4b1386320c7433bc0a707260e647188e81164219dc5878b1a8cef015c57d84ab03f60e04053839306aa0e6429682a90ced2c3e1b08d54961b0c640538059187e2c3c1cc8393063a2c345898e8186d2355261fc05500a604cc74083190e9a016421883c1187e3a1661d831d188930fe05383190732015c2a58c3f1cfe0c747444c3f80a6016418c8e31187a029c1c980af1592119c61c4ac986aa016402b805500920c740188be516ba2e8c0fd80bd02b601742f085e31b4617bc61f836500f22b22740c3f5082a3a0418e8319014e0e641c98e851d0e152c7334e8997c606fc6024e679782399a743c05717da30ec0df83690a8a3032742c74d1d071c5411c870a8cd319a400583089d0301647368c429cff016402b8be51cbe152c6224e7d9aaa31120d0c065005601e42f885ed1a1618442fc805d0342041a730c4cd0b0e398273dc01f0026144c28882f09a47114c6914e7985520d32702c1611c0939de057801d193a04f26afc0791abe039a73ac1fb03da298c29d8a469ce7119c5144e718062017c167865b0bc538d62828e349cdf08a41504e2f815e119a3b7c77109a61dba135c58504d638ea610c39b0765098e2c2826904c50c1e15283068e931cdc10f87708e8f1d241fb84030e8d1d263a483f90ed9137605384dc9817016402a83a107dd137626e8e2e96c332046908c209423016402a805314f228441ea8a728e9b09cc0298e6d14be1d34736805500b20fac02b8c4d1886) (q (ReplayFast.packedGroup 6 0x1c2e385854d063a0a6c0c58319014e015c02a8b5b17c60e54386854b18091c2e0018319014e1b8e20d83928dab0dfc053805700aa01245748afb0cee0e542a3816708ee152c3b08b0515020194000467188ee35522a6c31d0536000c02c8e85024e2c7a155c2ab05dd0a6e0018319003e004c14d82ef014e0aae212839285370a6c001812700061534155463f8f1e17722a6c44d063218fa155c2ab06320b040c580550a9a0f5c33b8aee8a9b062c1558319058219dc2a645dd9b16152439f454d8a9a0d541bf80a700ae01545808aef06be0db41cc8b2d150e01ac154802b016e17747038b350a7e2c240df81ed19ee2bda2eec6630cea0d3a2a6c05306fe01544f8854d06be0db40b389fd13b22804053839900a6015c4fa80491c62152c50189f71c0e1994728454d80ca01ac4ec836713f90a6602b805915fa07b40fc81fb160e2c5459482990a761cfa26ec12700050aae0018319055611dc31f42ab8f06000c18c818b0536016402a80a70726049c575816706be2c8c1bd82ab147e0da426e841505820fd429087790b2e19c4191452188b21dd226ec5990b750aae02c80a70726049c1b68a8300ca0da451f85bb00b20154575805715fa014c4fd80a7073201242cc854d08622c1c1e7800085370c6400180a700b20a6c51f82ab1a3a39f41cc42ab863228fc14d80030556347402980a707322984718854b145e1b5450f42ab83160dfc18c801f00261774177836d06be0a6c00180a700ae015402482ab18962d8c5f68acb00d6059c1eb80b70c7e0e6426e80011819137602b8bed00aa2d8c00f801305de0d7c62580490a7e315c0fd85211c0d0aae18c801f00261774179829b0582000c1fa863f014e0e6426e854b1cce1c2c38a870f0b2e1114155463f947e34722eec00307820c0602a805302550a6e18c8003003e004c1de836905dd08e62b4856307e5000e18c80a7003e004c001823905360c041b482ef08960e4a180c05900a60c0452d832118650c0618f831b14b10a6e11c8003063201640298b1114ba31043b1831d186d08e6001823908961d9c0c584570e96000c21e8239089a112c18c801f00260bbc14d827304ce0c0402b805307360ed434386cf077e1d6c38a82c514d62fc40de8bce877f15dc2c843018ebe1dac3b987250ea60e742ca82c50bba0eca14dc2730eca1d7c20387728473000c2dc8319014e0e4c2db8e7706c20dbc22a845106d20d540c584570e9601540298273053608e437983d7141e0c745b6429b86321d1c3b2875e8473016402b805500a601245388b7517f22ecc56b8c751716059c05e837b01a60682001c23903160c64053805500920a6c001831d063e0efc31f8b5716da2df405f81bf1aaa2d141ca8b3f005e0d541b6815f06022a3231fc18b00060f5c22b8a52877f115c3a5805700aa2d341eb87748007062c22b874b00b2015c02a800317f20efc5a54003831608e414d8319014e016402a804900062dd45aa8321017e06fc0f68b6916f235541ca8b43167a0d7c017815f16e6017470185e08007062c11c84570e9601640018c1b077f0f4c3ba400383da0a6c0df80bf0316059c11c8751077e115c3a580031a5a094c371805918be11ec05880af0b8e0a321dfc31916360efa000c0bf037e07b42fc86430bc2000402e43bf88ae1d2c1df805700aa18fc6118c010e1a2df231fc4570e960efc18c80a707260e64296805900ae01540248c1b16ea2fe42ae80bf02ce06fc0f6835f06da31d456b806b06f618fc0eb8bd2877f016418f83bf0eda1dbc2358bb4877f0c7c02c805700aa0f4c1fe8b55077e2d2a3b7c05900ae1db43b7846b172d1d4614d80590472062c22b874b00ae01543a88c4116be2fa4604870d87ae06fc386475180b2062c22b874b00ae015418f8b5d17ca397c371c3d30e190a6e02a80530266062c22b874b00ae014c3718a730ea20f4414d876d0ede11ac50d475180b20154029875094e70c640298b1b14f51b8e0c5845700b2015402986e314e2283c1eb8a538e961dd2371c18b0472115c37185c308f51b8e22b874b0632029c02c805500a60e545398a4d14160f4c52986e294e7115c3a583d10ee9294e2e387498e921c323b7c319014e0e643b6852d08121dcc136876e93ff0154029812c8ea3282c51183d308d61db214dc05307a21db42358a2a847301540298133031608e414d86d98162029c2a282368abb31ac1908c7a88eb0c7418f8c6e8473115c18c85bb08f61e420c5c319031608e42ae86d90ea20c7418f847513fe11c463644758db21d4411c855d08ea0c7c18e8319014e16ec51f8c6f1aaa28ce28683948ea3157402c8751146631ea3a8c6d9064208e40c5855d0ea211c423a831900b228cc63585bb147f029c1b58e7b072928ce36c8239031615743a884711aaa28ca2e5c58b0b9528ce36c8239031615743a8847108ea0c64389c0a70dc60e52383c713043a1c1a3b2c40107f21d92358c1d70d62346c02e475188ea0c64053805918f20c846348c7d0ec61d4223ac0b100b2171c5198a3f08ea30746908c7c947f171c058831f08ea2d82519c5c30632029c02b8055009202fc519831d063e28fc0df847518da2dec1ca8bd5176e0d541b6802f02b60c045714a3f88ea2ffa519c05900ae284423a8bfa942306fc38b49ff803e004c1e1871d889a0bba36cc2390316) (ReplayFast.packedGroup 6 0x15c024801f00260bbc1aa835f0ba6359c4e289c3156e2ae4556837905520f5c00e87730c1e185c2cb86750b9e19ac363834d030a060c36584330aea1b022a1c02d019e029c02b839306aa150c58d86011575174e032806b156d1666053839306aa0e6402b804917ea2acc718854b00ca18fc5fb8bdb0bda0e040f885f88a87029c1cc839300ae0db46aa8bf485fb0bf407343bd82b602f40678d47037e07b42f08d0b19f218ac359830305fe369217ec3ad08610276032817f013a33f417d8de8813b05fc0de8065016e33f42f08cf90c56013c08482fd013a06aa191c3ab0ad50c0600080e313fd06961aa82ee820f00cc03280cf02b618fc05c85f10bda18442e985f9034a041a0c5ca3f014e0db41c983950b86062c2dd42c3803e004c1b982c283bf28fc05880a70a9634841ca839906d2369a098c055026100760b383d70211000e001800100b200745d18323173a0c041de81df0a8616645da464987b60e4a2ccc0a70026022418c85dd089e0e4a2a1c3bd03be01645da836f0bb90ef602c80b1014e004c043808b08aa2ed42ee854304650c0602c802d155202dc1de85f100ee073c05880a706010ef602c8055167a033c02b8b970c2236545d58d8917690c8e000801d0006016402a8b3d019e015c3248b96860309bc11742c3877a0bba12cc00101c60c0200ec01d02b6015402c815f16ee056459c800100a6038c12c805500b20c6405383930f220e645bc819f8a8e39da00ec003000202f40168319015e029c02c801d06460e4c1cc83550b3219c4369845108aa0da409e86e70de21b6c161819f0be218fc56d854b158606fc377419f817a00b402c80550092342c02e8d47033e2de42a58b54833f184406786bd033e174a36dc0b1015e016402a8ad116d22e1c31f80cf0dc217c462c86111b291b4e1aa80591aaa15140168adb183e18fc68d8d468ce3029c18c83990f220e4c1b2836f00b216ec6aa85450a7a31fc0fd80bd00b2012463b8c1f1b4635422ccc0a706320e641c9800300b2000402b8be50b322ad41b78d5517f9166602a805900ae2d2c06780a707260d543c880bd005a18fc6af85f10be60eb430886db0c4e1acc5fc817b079e10c43a6859908b216ec22a86f48c03339c31f4323800219c4191805301c60c6402a812d07b711dc30043238006000401686230bde038c02c805700aa014c0248c150dce04b41fa8425083610b437886f30df615c41cd85770b221b34362866f0d120c8c1ed82c50586033c31f85cf156a27240c4467188d2000c26ec0bd02f5000e02c805300020c6402a8a0b019e000c26e8a711446056c08486110c4a19c423b86ed01721b4a376c46900a6016402a8a0b0dab056c0bd46d38c02279a338c05300b2015450580010006288c0ad80cf0212183c18c80a707260d5467685ef00a6016402a8a0b1446033c33489e706da34f45334669806618fe05c807889bb014c02a83f501c604b214dc6090c39062e00f801308961c72001c18b0002014c02a800301c60a6c26e812c8c0700cc2fbc0b91abd137618c8479014e0e5422687128537000400180e30ce227fa001c3cf00a6016402a8a0b14b60c64053800314e20e4c1cc818b0b362944218418b80a6016453a400b8aca0f2a001c3d307fa10043a6878080030164029818b0006000426e829b0016049c4fd400b8632002c02986d280170154029812713e227cc1eb800a8537137405383190732000414d818b00b2015c02a80530092004c4fc8a5b1472281c52c837f14c2059c1eb82a51c62152c61e8a4709560c24335860313c6353c6aa44dd8002000c26e85f700a628ac2cd847908ee0c6431f460380ca07b405d86028bef13740008053143d137633480010536000c0c5831900b2014c0af84dd14b629641bf8a61054a11dc36a85f70c02278a2fbc5f7014e014c0248065017200dc3018e75072a0d5403c46d580a6016452d8055140e0f5c1bf80b10cd60c2425484ab0cee298a300c4790b7616d405383710ec20e5226ec003000211dc36a831900a61374500842d0c011bae18c80a7072a144418c86ec8dab347400146d3824e280233bc5390a550a6618c805500a60a6450946698002000c18c805700a628e4521829988ee11e42cd863e8003000c02c805700020a645f2812715f918fe30085ba8533000c31f82990a6711e423b85ba8533000400182990a6601640938af28a67000402c8ba28533029c18c8399072614cc01880010536000c0c5805905323a1473f8e311592311a14cc15f017a029c1cc839300b201240938b27053238c42a58b29160e0e0c0df805d0bc2380c2fc8b2300ca30fa31fc00100060c6431f84dd00b22c9c2cd86008c7f0a6c18c80a700b23a142a08a328c03029c2a086008a9b075c03d453380020a6c00180591866049c58c425583da1b4a000c54d063a062c1bf829b00060c64053805900ae014c02486d502ce0f5c31f8e8517c609541cc8e310a9630f460284ab017e06fc334800084ab015c5f189d713aa0f5c0b3837f07ea01241c48ba1083610b405e87710dd61c343b982550b2e37f4299463f83160c64001829b063a153436a8057024e2bec58f86770b36113420d863f0e1a2c1233bc677163d193e22d864f0c2d1b5602a8b5b024e2ba22a6c3190316000c14d831d0a9a1b54093870a8dab015457483d70da9)))) (q (q (ReplayFast.packedGroup 6 0x15418c80a707320e4c1b781839aaa284a083c0130006000418c8107063a00b423b847308f211a402a80a70b760f6c51f8b3b16de2dc454480bd02be150469a8d66820f004c14c8258814311441e5409388820e741d9404f8066359a009c3010002000c0278093020e0c640d0801f00260bcc21284150142077c06780af00a6062c4f489dd00d60de40c189e103da067c1eb846313d5077e02b80530316277a050c0130632007c178835505e60eb4067805700a600cc05085f71435028603a80130632007c1788355015e029c029804901420e6415581df143a380415681671ce5077e18c805303be28aa155c1ed03f6287429f8a2c83430bec18c81a106aa0da417282ab0066033c02b805305fe180450d42ff806601d418c80530092028450e8a251c0207b41568167145211cc3a68431079e0bf43318e07145a38c451542ad809200cc03280cf055a0bf62f78078814300cc03280cf02b602e4050863e85f7033c18c80af00ae014c0c589e913ba277c0358379030627840f6819f079e0f5c4f5818988e6118a0c1c31903420da4155410781260c0418c8182814317c42f78611055a042405082fb020d060e1af81a08127013c1808001019e000c18c80a700ae014c0248183077a06241d7815b08660e4c1aa8365012628ec52589e503da030433485ef0559024e18c80a707260d941aa815b019e014c02482a500720bfc22b874d05fa02840498381055a17bc31f89ed1c6227ba17ec0a707260d9402982fd06c627b217ec0a707260d540ad805700a6012405c810705fa290c51b81f11c62291217fc039054a015c02980490a860f5c17f89eb020e29022a1c15b019e015c02981090c1e17bc31f89df13c227ac0f6837f033d10ce1de83af019e11a4239842508660a9401c85430dd614ca2a1c15b00a60d541b2854301260dfc6b389ea8a87015c02980490a8628dc08389e08a87056c067805700a603046b389df0a8627aa219c15b00ae014c51d8a4b14da07b406083d706fe190a1d7c31900a628ac1b1c363014e14cc1c98b0f073106260018301009e0ef40c18001019e015c02980490312289451e8a69149e056c1528039018207b415685cf02fe28c20cfc15b0182190a0c4c00305520de412c8301009e0ef40c180010632029c0cf843307261e441cc835506ee151c2db845508a200e473b86f10dea0ebc16485a70dee16640c484210e9a0f5c379418982b61bc42b8804f06020fd400080cf0632015c029804908621bec1e78e610b2e042437c86c50c1e15d42f785cf0c7e06244ef459980a6015c0248a1b143a28ac50a8e0103da166c0b082fc886711dc23c84250b761434219454780ae014c0248a3b1442041c4f244338632029c02983950dd63554537419f86f2033c18c843307b6067a2a1c16707ae03040f68642833f0c64053805307261e441cc836f0a8e056c2cc85430182067c52a45999aaa015c0298a5503da290a2a3c053033e28aa2a1c319014e0e4c1cc879106f202bc0298643079e0f5c231819f14f910ce18c83db014e0e4c1cc836f015e015c0298d5514aa28ac50c8a4308ca03040f685cd14f90ef61de806b0632029c029843306de0d941b885bb07b60e642a38a7688670c640538648877b01ac0328319014e014c4f48e5d13da35541b18d1d07310ab630782ad0bf50bf606786430bf20f3c30282fc855b0bfc0844183809e0c0412c80030632029c02c805700a602740c1853f098a29fc15584770726115437c84ab14850aae2a281838632029c1ca83990306061623b84791959060e05880a70465027605880a70309013e18082590006000418c80a700260c740c1804f03162ec404e8b9b1a02152c2ee84770731027602b818b172a033c0538d470bc233e400e8baf08e60e4c1cc836f1aa9013e0c18003063a000401683010632015c0278b99172a2a940d080b7171a0d540ef8b9103821ac2027c18300060c741808259063202c4053804f013a2ec40c2c59b0a9634843c7839908ee362a04ec319147e06841b48d8b0db1013e0c18301000600040c2804f016e02fc553404f863206841af8355009e02720d0c0a7003e004c155409d805a033c0248aa7013a2e3a027c02d019e351c2f081a1155601ac154804f154506866a385e30bde00b403c41858306000c18e8a111735060e001831d000200b418080cf0632029c02480bd02b6060c23b839307320d541b4836f06c216641de81a115820ab4609418380060c74000830104b20c64053804903060ef40c28791073210cc6b98319014e062c1cc8d55183106860ad80bd019e152c29f8ad318e60e040d044338632029c1c98355073201241de80bd005a10cc3078cb70bde179c31f8cfd0a8a2aba219c319014e0e4c1aa839900920ef406780af003a1acc1e782fb05fe041c2338ae50a962b120c2c15b017a00b4067801f002611a423984250866061417783550712359c2a1801d1b2a2b945678d891589150e05e80b1014e184465b86250bce05f467e8291046e2aba0c2c15b019e0612219c46902b602f40c581858c1a00746ca869b18e1060e0ad80bd00060c74000802d0602033c18c80570a8611cc212841b085a060c0c2801d03162fca0c2c469017a18320c1c30108e611a40ad8001019e000c02b818317e6183400e4183860211cc234815b07ea000406780030632) (q (ReplayFast.packedGroup 6 0x16ec22783f5087a149451681c900e2120c03f8081029212943a782c11b060b0c15980b502ea115c48441758862043c0ba88eb050d2426484859712aa26b44c9897913be26da484c6c70d9e1a0c3528909012611b44c4490988da2692477c0f304a123ae6e184308deb1bd447789090806245a37ac6f5080e10144754a4b92aa264c20189b6948b101c202894a948718e43418a43012622bc64588da948722dc64588de946728cc48c40d9945a0724241850f09460364267852a947f2f645e08a4681b3143c51681c90906128c52184a5147e0364268852a81b3139c66084b308a60e9406c856a9487021469081e6947f03cc51f4a41915e236c645890a947f28b451f8a408227044c6e0427b84fa09ea520c1c90a1e079c11b80a90512053251fc50f0906128c51681c90a561344042807f072928f62278dca9477114c0aa4a3788aa3662519c90f11e223fc488890b08b2277a516c4830a1e128c28781e10a7628b2518c5930aee15d44d04a2d83ca078403f8a2b840a08da514c08503c928961a982b109491dc63b58770944707fc1194a218b0e130a50fcde5025928766f2814e8317075c0c54a1b8ac20f1250cc2af062528562c484c294270b1c71a4a1188a60f1a507c4051319283648d82811115282e1ff897c84ab122c12a42d585aa0f2a208c4111b79281e2828a06941319642f6492785960b2449347638ec62622503c56f1bfd068607e808303412816222843f1305280e22a89fc94030b244af49ff8b06107466345a3883a168a4fec51305ed195632a853493f7195414a49f99c7a14d24fbc119029d27d6080815493e7009c1d549f19b1a0c5a4f7c20f032119562ed865493db087c42d49eb9bfa14d24f4c0f3049d279e1c385c893cb086c29849e399da198a4f0c0fd049d277e162840319ae024a4eec26d0b45276e10e821b103926662da82a0930f0b14661497b826e053a4a4c5111b8d1bde18586f68e1715dc38544cd8a22133249ec019004e0bba456c5790aea22b249bc989081224e237ac6f5120524ce10c82948deb102447446d392661b4c37a8936926724cc49e8948926725ec4c38401126524f61fd8407127925fe65984c48d4310fc350494992920fe44cc493792fe0ff449b49d98af215d445f46a18872116435049d78202114c1e58569049d27560378d9093930554061812c916315dc2bc88b0938b039c677817a938711643508c86935f114c07a842707991c3628b870c933b04dc21d4997885e32ba4a0c043010d24be2828002904b0e7c21b47ed88b222d23e9c589091a15aa3e8c7d1087e111c4b247d192d6110c4d247918fa210fc3e9478f8ada34523c0c5870ad51de621383c68eeb1ffc22387f08ee7086464f47719306110c4af476f8a0a19f2357ce2b0d5d1db624384a48ed7110422489648ecb0b2c6e44763888211144d245a58b7a137c2d247618b0615aa3afc4df085e169235fc4490d7d12b618184010b221b3435684ac8eb711fc2ba8c988b3b10842ce47578b0e0c2c1f447558aea164a15fc2bd057d1d4e1fd8405132d1d46066822e8e9f129425184db05dd1d3610981e0899b120426684a28e9726bc1fb899c8def161c2604499996a12620d9c06500ce2a8454d86f700ce01943c981b309562a423a3c58709951cfe22882e71b611c96000874e8d431a4c350471d8196018238ac13702a11c4e2bc85928e1f161c1f4470d85ba38da385c3fb1a291bde26784810ded1bee2c1841d07d11be606682368def160426046f587fe102449746ef935a26fc4aa89a30606116463c46ed9b921b1a375c69119d50d8e1b181328dcf0b2466146e185ba1292329c6530b290ba617484a48db71b1c2c846d986820cbc26246d3880610141fb89408beb02e46b2404f8172013a2e5c4150b9515760f585f4855701b4155454d806a153223ac4750ab91b2e06687568d7b00cc03b46b189fe36a234dc16d08c919c60b6813c8c931714737463f889a388a315c5111b5518060638d008bef142c6db45dd82da038220cc5bf0831174e0798e488b9f00f4727413f82da04fa2e6c0431a9d16661038c9a8a8f10fc22387548a87082c05a45418b4e1df229ec1990a0a376a219c201036d0f6e241850b09450ef6067802d0d6633c402f43af805a34321b1cd6b02690c060b9846485ff110422487ec85f7112c1e342f3819208da156c2cb059220920c5c02b03150aae02980c31a950a6601e83451c9d09660618d9c84ab123401441df855e32ca0cfc4b50621062e05b8df300b903860708288830716f4139859e820f1434247835109e1027622785c30e6d01260b7828c8027140c24b40038aea11fc726859280030c0402a80530026000c0838001140a0c640538393063a012402a83691675012618c8055014e0e646aa8b408003041c0098259000600040718319030600b418e819f031606840248055014e016402b8791073216ec6aa853d169e2dfc26284ab0df101261aa831900aa015c02485b90b6e39dc1b4836116922dc45448b3716d60274032837904aa2d4a0c5c19f06de0c6418e8055014e0e640c58d5516e1067e18c80a70725060e0838319014e0e4c000801300aa014c0cf89db0066041c0018319014e0d5431f85ed0cb20e640c1836906c2282450682a506f20d3a0c1c05300aa060a0d0c45502a9067e009810700a6) (ReplayFast.packedGroup 6 0x40e081824e969303045a44b558b6e05525a9c2a7069d2d3e0228a4a969b14346cf4b45872a2d141cc851b1b4d2d2e1af8394945714ec5154b4983e217f20cfc2af033d2d161ca844d07312d0e0af8e029683143c0e64b3f866232ca34cc0bd00bd19060fb81c6817f14fc1cc402f817e00ba22ec3d11582117434c86668c5f05bc08a416582ca013412b8b3f0bfa1904317800d03592cfe00380091aad2cf60298d3a96770adc651419f865a067a48ec5131c892396282850310f122fe48e88e5050622fa59cc8bd12360a0c4714b3790d621441418858966b165445e4b3380360c42597c0b71c292b162928ac4965b003c1824b2b97962fb40de8a60965322bc46d82831215243e46e88b50506243a3e0c8f104fa1f02593c5a9119d1aee2c286ba964b010403049d5885a1084230478187421e0231ec0f313a9076e31e81da964701cc0388d5c85cb145c17249378b2a332c64542e588a20b9449b4b2180da01c46a04b1f882a03ec7404b1d8a363272260c5630ace13023c5c4fd16221e2a58dc5011bfd2c6611f826904952c562b1824a9627145417b400b88a20b94005854c962301c40398d60961f0794062c0c501112c26067816702111a36318868c960f34dc55d41ed818e0e520d5c1ed03552c162f786688e8f031c1b68da08a9f28843a3830b09d110ce10784330a9d035e06b86708e9b09f41418c8b052a070c3a64b0385062c062d4827d193d063e0d8818f04952bfe1ef8d4c95fb372436d4019803234aa57dc24104952bde28c84a29547114417283c493f327e424e4a3583462a8a0e0c1c1162628d20e0c1c1037e06f45e241c1977e07045ef458b8742162c6674a63884a0f324e2c0cf02b62712061c03d018518b602383c48c531224531419b8c5a18a40cd44a78a2e129a57ac5251b3d2bce2be81a315192bc622883cc95b732cc00d8060805f00bc56d4aef805e017a576c02105e12bae015807695d309bc0994ae581a604220c9c193039903a630480e895c7163c2744adb8382017256bc3d50815077e19481de952700ac02f479f81520e5200bc0170f3d1ff611e82788f7301a40338a928f3f009417844cf8a1e28f2240c7b90f3e068c3fe42078902133c251418d831a081c0d84317856e0c5a568c33300c12aae2858aaa841f083c0db4111822204ca567c0fb04a1168e2c185a295971bbc01480eb04992b2607d842707911a5e2b4856307d9116e22d813b0c361a5a562c489098509961328d86807710d45c04011854e00ec0084ac3805a034405e813b0a92017a560c37f1cb12aee1bc82a906092ad61948d92956703440ac813a955f0c841ab8d80832b07340ca84f089bb11ac0af84dc81b7036c3384607805a181a556c343019611cc1c94aab890613ca554c4470cf92a9e61884ab184d2a961a484f08ef3114c07a8778954708f412d4aa187360f6254dc3d717d52a461cd8e0d0b212a3611e828304b5298e2848a62946f021451b4a898a360ba22a6c5171b750aae0b982aa817702ec2a646cb86621b2a35ec0b90d791ac622386b0950f146453b4a858b0a324a541c15b14892a060338e048edf15bc3b74a7f8ade382253ec13719a929e622185d68917122c6594a73843e27ae4f58592930f11244c342ef808e0bba17dc42505f529462798599099524de036807306ed1d3e23a8a7a8187030c04545498c36178a00fc01f0e9e24dc28881e708aa152249bc01f0a221d3c0f38549003e1d3c539851103ce114c49b853b14a129de24384a2946328c44904a7597c206f452b45498a22120c2a44a738a2228b2538c23f1bcd29b6030812c94d70c0c4d149c3887e270a534c5a70b52237a29bc2eb0a6d299e16c83a30795298e29284f2926f24dc531474f8e9e007c5334a4b80e6292a533c0f302a911be222846e94c7128c253856713c20bba52ec4c5144235324bfca2112fd296e0ff820509e529660ff81cc8e9f114c3a74a5581520e4a2e8c0b30ba1294e13e885894a3394c2fb4a4f81560e4a525c2b10051289613788ee8e9f11542888483144a17dc28884830a4e0064013874e948b033c0844a438452079a00fc01f1486052c6e24a438a2217142dd4a3f857a0d4a315c4830c5524ce140893294670e246e743af837e0eba0d4cbb914f6308c5be81a9180128c64738283118128be2b68e26945b120c2524a0588aa355200fc01f0ace27a200fc511003e12924efc507106924de24284a2919709fc14088ca848f1624123856a8c87033c0ad8642922f0abc37749099026205c141882285870b0c5178bc117751d8e5028762803f007c36f452789ee149c0e648eb8946159c2428487049e1dee07780288ddf09041218028848f091412346df808a1b7a161c2c3147d18ae51684f2848f091c01445498a92128a29bc2d901ea1486078824f048200a222bc6c70ce60d7200fc085003e39542fb42c3838206ec51c40d98202094200fc50f01b2120c00f82b389b6128a0bac7830a421dea00fc0d90c56143c06c8483003e114c2dd85370945007e2878483003e128a0a4c44f1b71007e06c8525145a0724241850f0a6e14ec2dd8149003e079a03fca4b148a24da00fc44f087a01c40e1807f0102173c0a584a50e9e0b046c1801f016a093c11f812d02e2043c3698a3314861b1c51886ef136d052628780d90a76079c28780d90a6e))) (q (ReplayFast.packedGroup 6 0x3f43bd41af835e28520bac26f1b6902be28b8d448003000438b405798822fa42558c5080ab140c0e0400180021c92029c5631a250006000826f00a60a141df80af00ae119c0ba8beb037a2f22029c00100aa014c20f826f0255107e20f812700a60d04530441f800201540298ae8877f0004137841e8567143c2794285898209bc00042638b8638a2053c50f0b750006053826700021c920e0c5a714f10006000876700aa014c21382628163109c02cccd10ad236ba000c7270dfa0efc26f800100b20154079824f0ad2158c05883f507f60fbc3a440b18af2164436380b10eca1b4432b86c70c721cec142821f04321cbc3ac81c10e410a1636886570d8e18e439d87070e0a1c2438181c18a361d32058c6d10cae1b1c31c873b03821c1c382871101621c0a0e0c6d10cae1b1c31c873b043e086439787890e4202c628c874c80031c9c26f8579077e084c37e873b016202bc1c58783080a03cc12782850ace0acc00084d503821c443c385df0e5507062bc873b080a164436886570d8e18e422284c703820864329871f0e5a14543a646538af2177c39841c18af21cec2c886d10cae1b1c31c87050e1216a413e8513177e1d3438140018af21cec2c886c70c72000402b805303821c1413e828317be194c53286c3162d1bc6042851b03cd0efe1df87270dfa1e642bc873b01e60154029812d07ea164436886570de20a5414187308de31cec13e873089bf0efc3cc44c78a062bf21dfc273014d098e07d812c826309f45ef40a7814e04c4378805500a60efa098c725084e03ec09840a7814e1e6413187830e4a130602a8053085604ca131c2630e4a130420fc05500a6107c09944c180aa014c37983bf81e604aa131c405088a015402983bf07361b1c34183b501c604aa053c2630e4a02c426084df014e08dc39d80af00ae015414687950e4e1c5c10f8b5089831c942d180af00a610bc1b1420b8ace158c2b484c713de1302098c0530261064e27884f70416064a54ec0fb1b890c9623f832494e316145e24a3588a60f322efc283146a177c3aa48b5807e0182446c4310da6313a423c06500d62a72410c219043e2232406c56f0ae2262a3f7c57711691fae64683ca8fd30ec4346470b87a22d72337c44f029d0af615e8a70895f1fa43f787eb05fe1c2a24dc26f05390876423880d043a2082192c69d0cde1ab424d8325037a12ba1b9c3731b4107ce2d488e6838f061c0f981c68a932acc2a4805c982f143c24881cb09e5150e0388542982705ac6cb4a2b8a9603346bb8b4514553036054839889df13bc3e34c0b88b2250a4b7c2ad1875174605980a902de36142e8405d805a02f402e48898ac6159c261487790ee25bc283888890ef1414281887696c313fc36b458b8396065a16dc42705b50f161d08b61082a162c07682af07892f3e20286e895db140c5e74015802a2bb25ffc4d11c492ff63fa84070fcd2fee27f84fd12e12fe62948d9e97eb2fd43124bf7997e28fc1f74bf58c220582277c4ef0fb52fce05b8d5897e32704425821f124101ee05c807a97bf0a0c3fe44ef85061ef212fc4ef0ad507d60fc81f517ad050612f828681bb037431740df81be050245ac579116903e62bf88c081db03b407c802895cb056457247658a061d92561c1591585042e0ad810a97bb0de473c43c9884e0f2205fc0cd017d2f6e2e38dd8856714441594451819a35e216ac45105a92a4e05b8a928b1710542c54ac187a22b02521c51514852bd62858d7a8fa7142457a47b980ca1ee2385c5710e15149e2848526895b15dc256435b888e0d6a122c2450fa5193e3278a4495cb02e40bd416182c22b92575c1d315d52dfe0b58df08abf157c2b38b7e973317045cc4bd5855e33d257ec4470596101457e4bd381f62d825e7c56d0bae1e3c35385531c8d0b7e21382de8ddb1bb42cb4bcb8a2a363a5e2c42919b92f0e2bf830308fe068c2574bc18dae18dc3fe457d8afa28d25dfc5050f1d2ef63c785910aae39321e4c0f905c20f22297c4ff0a5d2ede2e38ddd1b692ed616883c4932f1094668476588921d9226bc1a317f9066e26b8996806b06ec0bf81d7006a066a5d9c58707dd2ebe2b7857112692eae241801f05ba25225d0c4f709e22e76105852a922f16f448b4b9b840608cc0548dde84eb2f5c13a8be0973309c45cbc24b0ac616825cac47f05cd28b62858a2c8d8316a411e86c096a709b448bc4211c1520c64aa894b07fe250a3dfc1bd17e912de11f856a841f12dc10747a985ba129a3d3c7bf0f5209f43d347bf850209fc3df482980b2245a413c37d16a50ab61568831104e0ab41628828855b0ab44134b9189b60f6a346c37f08d60f44182868d08152e3e14188f08c0f03443034b8d86f637e25c5c5d70aae125a115c22b16bd2e1e021808896ff36341894af18b722bc45becdcd049d2dee2e18dd496f313dc72a81e496ef009c0e6820b020d04ee01b80b91bee04ea48ec51512392dd628985c319292dce2848af50c5232fc72d4a918afe0fec5484b718dde093a173c2cb0025028617380a096df155c64c49fb84ce361a298c9fb0a612db60b6828896d7145428d839496d303341cc4b6387422a8a5b0c4151b792bc616c82eb07861482077c24301de093a16dc2db15e12d7e28c84a496b7300412b8b7c87670fec1cd82cb08920eca5abc2810edd) (q (ReplayFast.packedGroup 6 0x277e1508b9b053d217607a885c920723dc165890285bf334c16f45c3870a170a16ac2d5014236ba49ac5930d8e1b2435489349393117468b499d8d521a0c24b8559076d1ba607988c682a71ba404980e302a5265e13e87c6930b01c403681e49303173c51c48c78a36093c4c085671a4d0ee607180f701d6231c1dc49819c42093c3ac85671511231637488c501251e5660a814f01861e521dfc2c7077d256632b89578e9a235a3c7ca0d0f1d16be22780f3182a255c0a740f181f603c217fc5af05fd170e22580fb143a170a212c42500b1255e0618a1e929b0a0c6874949826e04c4471494581f6378a3f3c95907fe255a24ac7e7092924fe7108e6504960b4c17186ee9277385c5af48c7858208aa462c2c101c62df2078c8c71c4203c41278a6705d61bba2e1c44f084a28d44e485c290bb113c0aa80811bc6265c2128e4b1469129e28b8b0d094d0b7e22780f5084a0b7c0a78a351bca0bac4e48a6c8f53136c3d448538dde092a423c2d90ddd1cae26d801e837f06fc601471d84fa0a04429454d90ba09fc46242e59c421464251856702072784395400b8a9a0b9438e800a81e303c41158b5f0ace040a2d5c0b70b5502862b480a08243163c0904013880a004a2efc5750bbd03e62bb80f88a6f02dc575445d8aa21172246c53713ad06be24681ae901b019c42342618ada203206ec26101b90b561d182d4926b15bc5c545ab806e2aba22dc16308b511762d58b6e83f30dfc22e416583f20592008c06b002118ae287862a836706cc3dc48c79c421d22115ce2104551f0e3e1827f0f5d215642a885f04fe231a42ac28104fa215229bce1f0a6d24c613e88d68f8b161c2b387c50ddd24ae15a804705e91f562b582b507760bba360c6c112860fec49c47c5861a132a360c401080e2602317c7fb087e1ffa050c24101da028437745b18fde345a0a9c2c102a516b63e2827d0fa9104622984108417082c4f444af826624ac31742ff8b5a16c417f86c1095d22ce2bb8579116524ae09a80d502651b6607d824e8987131436c84c303be286a494c427078e109c5da80ec8ea703ac12745e58ea61792492c5670482090c39289488823040420848ed982605ac6eb824c91d70b8416886ee919b23fc14188d69197174414f817307e5230e45d8405115d227e125825101fa1bba142c285049d22564658a5310d521be0b9816f07d520c617f87f48fe70b2c47f47eb88962f4a3f3c401080e25f23f1c127053d1f8628c81e68e3b121438e47df819a08ca3eec9df101d0e3e1c78d748f8310141fd89608f3316a446d478982d633a23b3c45913651c7624380ec8dfb10545b146f38a062aa20e6c02703991b4e0978133007e1c72360c4430fe518b638482468bcb282c4c245c3964a04b2245c4c50916130a24ac93f07f624d223dc62d078d111616089d6877b04844aa4375892a1b02090c7e706ea2a740908375077a22842bc8b27119e253c49c807f129611142c886c708f621c42e28013163a24b223dc27f0edd0ef61ba8121089e17146ea43758f0e048445083bd119e23c41ba847b19a620c223dc27d08a61654363863914fa1ff21dec8a10f0e04842bc8b27119e253c49c88f104fa0ef403f894b0b2a1114363878f0c721dbc28187fd10e224b409b83cd810a11540a843bd889e2dea1bac5c308f504864aa87e702422a744508121077a233c08087870bca0fd451a83cd14760dd43cc86af8b9232722f2c57908a61644363863912f61ff2260c18d14b90ef609088cf04fa2a7447842138b8e0a82090c7e7144a04820e0ce110ece2f6a0a9c45502a5048609087e5077a1f045d78b2709821b1c0e0867d042613f43f143bd8dfa1f72109c787175e24d44a688ed119a227c379823d0425048609083f5025303cc3cc807e82431e1c14384e90bca0f3c6328c2f024204a40938bad16ce299458b80bd077913062c985791141070636486c7175e2c9c260867d0d5e24c40e089228bcb13a43f38787050e179463286d301e61e622f2c0f30bc91e1e3c3878911291e662278c15029e173c3cac14302591796143843108d2113c60a814f0b9e050c450878914ca2c5c5b38bad017a00b40ad85e48f131e1c5c788c28f0f233c14188a08aab15546cf44b99b1a12e2000c01700011e0e07d8e488e0f03ec67044c189821c1c49443cd88a60f1c1e683a305e201140aa45dd82de0fca23dc453132e03d4212847b0bba053a000c0010fd5150e0008542878b00041e240ed800203b23bdc00116fd1d9e0008bb68eb300045b8422b800208aa12ac00104a91d260008af08e77000467d473180022d3a397c0011a61091e00082468e5b0004565472b800223aa393c00114951bbe00086ee8a6f000429b452180021482392c0011c811c860008d328e3f00046f842258002089238bc0011ae11c460008d2e816b000405a4029800200a2384c00119191c1e28184fd12551abe2208449124915566a684ca898f03cc6f1401388920b2c26385530aaa1abc00946db8eca1b6a382c3490fa5054e0428a3702a60d244ce47038912294237ec4410fbd1bce593894511da21bc44f844105062c6a361c51b1451194e2bc8d16842709f436386d10c72195c13b82950386084c72187e08a63008c4f944df886a24ea260c4ff0a06253225ec0010979107e10f8530877f0b2c47442858002) (ReplayFast.packedGroup 6 0x2cdc14182558a0e23fa106c8130fba194a093c0ad01f61d245e941238a120832056c807024e371407180ad024620c414e85a904fe0a842d841278246049c056c123015a15a454e80fb0f4e0bec12a83bd0fde0a843ba85931a2e1b1c2ab85a90d52238c72388d684ab15a42e04123815a090c12085670246014c1378725124a12940cac5b513bd048e05685b30486090451687250f4e1fbc41886c10b221b1c36886830cae048c27784a70fb903de53a8bc6815b1d4c05640af82ce193a056c8070db2093c0568d1301ee0954057812790620a843d38126815f28b428583db17fe031449e87d5015e1c9c2598bf903290a7646d88931522237213fc7c30c962a443fc41b58a4a18a43e9818d197e13120d4c7b504fe1f1a093c7ef02470c3468b411986760f6a056cd13015a093c2c686d9023203dc25e829c8233093c2c684e1046224ac07b84bd0ad614c40da89f10496064414387a714d20464093812305fe06a41a3849b0a4e1252056c24f0b1a03ec056429d8ad60eac29882bf05390c8e0e58b78843b192410e40ad8a16120c19140a5814a02b411b8b208dc3145c37084a28e3b10546df455589121552253c71d1266129a38ec7af0f5a1ec44c387aa8c93208448f88210c911c3607580f700511b8637084e6894f1f243e687cf130e1f2a174c70d05d20b5c25346f7848227a2377c83713ad1a9e40f8819103a004c40d464d8af208f470c464b8f6e09fc3d24649843621a22eec199053d173657d81b48b8f1d2c4c545c5838624da2e0c8eb159116ce58882eb145915d628581b5018a29da26bc30309ad12be0aa84af029d020e127845504a2020c0aa454d94d62552191c32309490ba628b856705d21bba16cc1cb03c103b616c80ec86470ad419142a191ca0a8229dc553053d13d627a87f4886f10dc412839d12f9149e2b686530bae345c35385530aea22b424b82cb115112be02284ae8a27149424486f6854325c4283888a832f0a843d940af8906065c057449b938228c40f989bd0936223a27cc27d0cfa16cc328864d0e9913d622087fa8937281c490448f8936123a175c2eb108d13ce2a88bbc89832ce41648b28895f055404580a90511126e13f828111910e9e1d38760891f215c13e8868844f123c5bb822689331c742a644758b4e22da0f0cb0f03c10fa632988bc871f28c42038b28861b16a43e3430188520f1c2db85a085430a043ec40c98e8e1e7c39780c884a31bbc5bb8250853f15bc24c429d8a12149c2784235816602a411a42518ace089c377422d8c96269a114c5630ad205cc2ee422786a235f2111c5a911c506460c8850109fe13f443941918322221c283896c8323140c282887480a709bc02941118a221292064c50f03cd014e0648223032209bc029841b0221088e0c8826f0426088c70782270322171c1378053053e106c1c78132844706442e3826f054206442e38251192e09bc12580530832088c1168229053a3994710841b093621bc138429d84de13a417684af12dd094613789e1032108b60ba81908453112c23a419184ca09bc14e81910b8a0a820c8c29d045206441288dd3045a144c137824b0ad2158c2b3819283230a74137825100a60c342c3824b0ad2159c0c8854b017e25fa14ecb6904de1f7a128c26f053a1714150826f053a1714114805304a2092c2b4856307d2232c232429d84de014c128824b0ad2158c1f48b6906020a721f4c3e907e512be1258b2b04823462116c22d07210fa608d83e8893727cc414422d893608b41c9449b8b8a09bc1504475819a15141ca4201849e159c57b419184020642187c2af061d0d8e23a874e851f12243c04053944a014a138c265051d014e54e8052841f14943e984c10c5108362928702835331945ad81a881bb15a41d180ed049d03160c6820f155502be51687271ac1014e2578052810f18a455584e480a702bc2e28509052209bc06280dd01ee0994689805307b617341b182a1053e15a42b185670482383c4768431045a34640c9872d1c72021c59582b1055a2852062c26f015e344c6e28243048203dc2e285090c920a8429d8a5909e502be132829104de344c6e2824101ee083405783db09363464595888d1c7205d417680c5055a23b450a420d9b8a03dc68982410486158c13785c11c762e643f1820d09c628b43938d070bed08366e28b990b821f8c138820304de344c2b18e3b0482159c1068d4d096a13c45a084f8841b37145cc85c10fc609c4689824104ca083413785631c76159c51584ca89e713cc27a8073097909c613885c1054117362e28a430b9a1cda50acbb117122b4c6b18a6e81bb171413780dd053d0d861b0839283ab2eec55881d517ad27be6038c05063a291a45ac8b504a11f7e3ef829c8ba309bc2e849e18b8e277a3efcc0d19520e62257c26f0191126e1378213093610c425740af84de27bc2c780af15c50d8e257836305391746109817504061f7a064cd8704a200fc03080ab01520324147849a815f092c12082511b0e03dc05789e10722129c16b8e0f0e5902be21884730b8e084c23b80af019a37821b1c1330ba20d8a126c9471816252a06ec24d01ba04aa505c0bd02f927ce023825088eb11d45134233968a08ca4f7c9ef100e09bc2e3842d172d27be4f7880680a709bc0298e3a93df17041378b690541278613784af02e9))))) (q (q (q (ReplayFast.packedGroup 6 0x83c09141af89122c8c29287d30c5214241a881af041e166410984d505d5084e39f8246841f122460b820e835f1f4c1a884890a4a2c8c14781af041f03bc31641078912041c314852508a6083c0c68212820f124c0d0810685d715841d08554820f1f4c2928629031a1354284845302023754669855516aa158408383ca85d3297c21a8a16836b13545b98589036908b6116899e85c715c435f40f581ea3052170c0f514c50b7625a8314846702a4059854b1a420d0411942d999f218c41eb837f165a007211bc0b3046d0b4e169821f0436217a169c87b0432241a11bc0a9046d0afe2df8c96857b0afc1a942b597ca0dfc5f542ad8a321db2122c2450b950a861608af4853f157c50c84a0853b135409141e39332078a14bc56f0de50a3e2c486290b322b1213fc42f00a509161d082450789064e0c98a0084f315344df42778f821f9a091c7d31a9a048a128c50f135e1de4170856506461c22077c08101dd088615e87d283930b2416388f2834302840d081c908aa151437841a18142115431e81a08393028426381c90142088466985c284430724050863f0343068412889e88393061c28680a10b1e1aba0cac6c30de2072437c4187944a0282083c019002e1cc2075c5050bb9028613b8221014209e43de85790b261b4432b88050f4613bc68740a1815a09dc286849316ea061c6b785250fa618a4083834903860e1c09087db01d610242cb86c70f7a1a0c349893711be071c64388db0ff2028414740eb8b1e22ec470893701d62c7c03f418784ee08844ec8593032a073c29682790f7a276440186d10cae1b1432286c70c72061c13b84ee84f309dc3ed4187852a0a5c06081870f8d065605683870329061e6458a8d0afa061a0cac277015a0a74314838904f21e9c0e181950c5e164c3638639053e322c42c850516ae09fc53f429f88ea1dbc428427984ee1e9c13b8791122221ac0ca85a704f10a764ec85930d8e1aa434186cd0d5a0ab414e829f100618bc34180ad054221c443f880f038e2f0c15a87f485431aa45ab853d01890a7613b80ad053a0a84431885b10ce20240e38bc310be0ad658f887c855b0e2405642a1904614f43eb429f90a227642c986c70d52204c29e87ba853b226c426853d10210a1623f84ac84ef065454e82770b261b1c3ff86830fea1fec5e780e31b8909fe0cc80c484f3141468b42779c7202b2110c9970fb5071e16481c6830f061c110427185960eda056c9fb0159091e244824684cf140c1658254815b099c2c787bd0af2164c36386d10c72195c38080ad0f8e143c3a6426782ea1f6a12ac56d126a154c2a88e1a834f069c110424b8812140c57682c709e508fe26a851284272884261413b82b204ea0f0c50309fa25da0baca25153a084c0ba877504ca371407187f50fe2140c0f082cb1186267436387128427011440041f98af222ba0bac46900a609bc0ba82130856080c138815702de05cc0998333068a191c6228c3b189e07e4629421384de084a11ec45d0a76345a0f0c0130db615e445d419385960b1c49c41298616105c5d941278596127207fc199055903c629783590a3a2a92075c0eb07fe10244a140eb81d6252a077c45301db03fc0aa40eb8802266a064c4471ba103162d4881681272f1c5f081bb1805011609380c90016174c0938e21001608f45af80ef091a1bdc392804507ea163c09440458016049c31581c3091a14642cb86c70c721a0c0628a408017049c7108045099a002c2b485630ace08fc4928b5f05d6329c075858f00a6024c1fa80ed0d82101c1f788a1119e041432640eb808a1334005823f13b216443638683024e38842b38b5f05d62494029851901da031646282548017049c022824f01d613345c8800b13f6031407684071142254441588cf0bbe23c2076c8db1216263c41d85df115d03ae0298a43071a1ea45c340c5824e092c1278a2d0b2e1b1c31c8683001603ac16b826707b6120c1278e21018a162c38640eb808e146441881e113f60ee40e18a40801728b402385191c42002c16c80ec808b049c710804516be159c24284870e1a093a022c127008a0326029826f127d011609389fb07b6120c0c984d1018a38842c7804501d6011c2b182e91052032426540eb81d6011c57b8e210b161c3439382b5096617da022c12701e22bdc0c984d117fa0112049c38f0f0d011609385970d8e18e472488c701e21464049804503ca070c3e387db19161ef2049c5970d8e1a0c31c82c103c2070c520809304ab1b4432b86c70c7222dc46f874d1221064e0938af70a3238842c786e109ce0b8c169875903c2072c3864127824e03cc707824f047a15a42b18a2d0a16020c7298192847b159c24284870509049e4fd8126841b14e465285f6824f383c2c780ad0a2e049c02982dd04de398a0e3c4070125049e3de87a30af2164c368865709de049a0d4c5230c29049e3da89330fb502b60568127038e06a415087a31002083454e8830841b08342d48d170aa615e414f819910a1083644988590af206644e441c7838e10f45e98830838f1e9c3e385a90542345c0cac5790f79049e05683cf024e071c0298d1304de090412189250e4a065473141c790621e9c3e385a9041a1ef42d48579047a164c68b86c70d8a1b4431c86450cae09fc326827704f2096c0b0860f1a12071c499825484ff) (ReplayFast.packedGroup 6 0xf5c15480ad0fed034e0308b9308e62fac0928a39017a2f9418e803100be0e3c2f0403788560182017c02f17c600dc5588b93028a2e040ac8061089e11a41c680d3147200c405e817b0c4a342c02f8bed06320c846aa8be9072a0dc429940d3806e2ac40a28b81008601841c6812517d2037c1998117168e034c045809d0729034e069846906ca0dc45f38cab17d610d41e9837b08b5037e0928be9005e2f8c01b8ab1028a2e040308be50636037c1b2838506e22f9c655811717d60fac1e884de81bf00dc558804300c20e34045809d071a037c1ca402f806e2ac45c98145170205640218061071a0db40e0802f00f3191c51c402f97ca11a405e817b0c4a342c5dd8aef005e0c7c5ec8be90c0214ca01bc14b17022e4c0848a39006e2f8c0238061089e0e3403c8be907820ce423c853306d60bb4714839480f301bc05b8469071a01e40e08be5063e2a4c2f185e70bde189c0bd84dd02ba2fac5f0877b0e222f5c29b8bd883830ca45ea801f072901e601580b706aa0dac03c8cab0be62fac31384dc829701d4030844f0e29051e6528be6801f056c36a83d5001e1882084c03717c60e34092833d022e11d204fcbef03e22f6201bc03701722e4a01bc061013e2fa40848b47024a00dc160846914722e4c0ad86d50bea18943118d0b0bde2a4c03c8e3f17da0d5436583dd17b104260a3809f813e2d1c084841702672e04030846906422a4c2f3862702172b945c94109813e2d1c06a81690511027e1fa809f079e0f545f28061006e11a40858079021217ca085c10506ae2f9c59d8132813f01841fa81c1006e042c33385f3013e01e45f2835506ae32fc5f3410b80c211a4084c6270daa2e4a04fc2a5063600dc23483051576027c1c08be717de2e4c2fa81cf08a22f640e984ed17ad02ee54980b71afd01860798109071a01841b28b8680c3018405d8a3901bf0d145f640bb9562037c5f1806106322fb41988be5054a02ec05b805b071a2eec161854b072e0d5459781991ce102ee0308bed06322ac454985e90bb2178c2f7838d1776042c1cb83550175042e296854b0a722f645f781f11a0502ee59780bb039e07545118bd882130424085814782362fa2085c10b17d904fe0f480b482172f9c030833117ca0de406f8be30212045c51c803106322e4c34c85e10c622b0472c82fb17d504265f380df17c6018418c8b4717da0d04198834517d22f9451c83d500622aec33585eb0d322e4a06fc06106762fb2007c63119f20c14007810880ff016c0994061972601fc092810b00c2051c09f80df1c7e0fbc5f684d308420c5209fc06117c60e341aa8b8705fa2ac206fc07f02362d1c0858421128601845f183cf01be0a941ff40df81f601fc1e78125147201845f18031017a017c2f1865b0bc2051c1fa876301c60b341cd83b50d021a240a58be51a9a2f9c17b8b8101be09345f283cf07ea2fac55086a3027e15cc25d84b109150bde32c8cf90cc22e342bf8aa0829701fc0928a3900c22f8c01880bd00be178408582d913aa2faa0a3c10b00fe0e340928a39017a051c184814b0732247417b4309828e01845f1807f024a28e4018810b071a2ac470982fd00f217c46858a9317da38fc1f784d30726374c22a8376828f051c5f68d5507dd0bf61c6835506ae2954527873b17cd042e03f806117c603ec21883cf024a046c5c98a39168e02f4018830900be0bf42f08cf90216094c07980a10fc90c261f7807f01f62e4c08d8b47024a28e405e8431079e01841c68e3f17da0f7c29c854b07260cd45f58bef17b20e0c0f88a811702281406f42fd806202f41e7838d00be17842f18cf90cb61acc00782fd059d0c062748bec80ff03ec180807f17d10c06180849506110c065f58301092b382c2de83ef871a0e62180c58f17d201845f18b9308d60fbc1808cc9062a2f921f7c06117c611ac1808be5194228e4190824c869f0d3417ec355072501861c68047092a2f9403082fd17d20d3c5f583d107dd0d3e17e80610613119c0b886d285fb03ec24d8369071a018421889fd073101861c68061024a0e4c03083cf092a2f9421082a994720db4558835f17ce2fb41bc82a906aa0bf418484a9094e2fcc2f08659069d129e27384a18a960b0a17eca39016e00ac1aa82fd0cc501861e7849517ca2fa40308a3909360db41af8ab107c62f9a24dc38d07250186023838d00c10fbe4a1831f07dd125607d8487892a011c2434495808e2c4436e4487855e214a23acb25026511761e78cb2882f045c51c43ff97ca0a9c6a68be687df018451c43e3863e2c1c54943dd83ae2eea1e5cac317010cd619a83e307ba12e21e2c60d15050ee60ad83b7823e2d1a1c6c0cd01962f6451c838d005e2eea0cfc321063e2f8c5f6819f17c90e362f185ef018e2ac4066838c8757375c5c0438f85b2046c5a3438d97b234fc5dd43878ade13f436b435184e6300a1a3c5bd1c650c8e32a8d0e861b273c580430187a20c6c56086670d1e103217fc2a706ae2e34504807885f70f3c23042eb886a116a147c053050d06ae07d81ab0601091e2df8c90844314044f2421384e61062107c2730e0d060e2698182835715a466c417f80a201ac1bc85fc806b05fc01a81bb035506be14087728247114c5088a35074a12ba083c107044206bc0da81230912162425b41238b12122459185250742)) (q (ReplayFast.packedGroup 6 0x4d2092c2b7167e2fb208dcb0700bd037e06f831900ea07545dd81d717b207fc0e780530ea1037e5dd81d717b2002c57c803301be2fb419d854b067e0e4451c83550175037e5dd81d717b201d40ea838d01be07fc0e78053045d037e19e838b01bd04661b4839308960bb206fc1cf00ea0e3406f8a2303a9045e1958d4c8217002c57c83cf07ca2c245a340df94722eec5ec82c3031501ce1c683671b4201cc158889e80830ce415883cf00162be408480df15fe0f945f58b4702ce29143078cb70bde179c5498a3900822e4c20a81a50cd104261af802f1725037e18c8dd31a9a002c1c6835f16960e4c266840f05d9035e0058af900660e345a380cf02b6034c1e780d70c12039c1d680df06aa19a402785ed08d20fdc32c8be9068610c43508bdd17ca328465983150b7a006c2ff8e3281bf2d1c06b860901a6056c0058af9019e037c5f183571a3e013c5f484690686126a06fc3cf168e002c0ef812f17ca2ab454d40d780162be405c838d0be2189433486d506aa0d5c2348d5b17c5034e0058af9019e00cc6948a8280630d540058af906920d7c1b2807f17c62ac42f885f30bde019405c86110c4e034c5c08031023e2cec5a383cf1505034e0058af907ea0344572813b138605841db403180162be4018816d03120f3c1f080b795062d1a018cbe500a2002c57c838d17d60ad40af800f0bf629140f48b4702d21cea017cbe5071a00bc05b8a3906862ab41ca839317d600c4558803d0116027412c40b7817a02dc2f38627071a034c1c980d586822fb2069c46908e605ec0af8bea816f02f40058af9005a016c1c6805d00be0c641ca84a117d900be5f2800b15f200bc51c802d017a02dc3128d0b00be329471f40b797ca00bc51c80bd00162be40168b8102b20fd41a4838d02f611a41c983190672017c5618be30bc2342c4e1863119f201ec0b08d6d168e05c415a402f9702002c1c68343155a0e4c5f58477005e2ac401e814f011101860058af901a22fa468f806080ff002c57c835506ca19a4558407b871a1cec0058af90c3a04e403d8bd90e42080c13a407b82b20e3439d807b17de030401f817b17c2082403f8be9016e2f9415b832f1bde122418840b782b2019c0288381169101fe2348ca517c6002c57c80d1008e347c235860517d618c42318cbb079e2f941c08e5880f708141088bd9007e2f82030cca517c5011e00583f5025d00fe0608d38806311a40188b92806f07445dd403180ca0dfc028800b15f20e340af80b90baa05ec0f486250e7618440b48b4707ae2912017c00b15f200cc032837f00a211a40b18b9301722b942fa85d50c46073c0f4861b027207141a981cd17ad00ae56089e31a3d003e1e883d7076e2fa2005c00b007e2d1c0078be300562fa408b8a390642010c5c9400b806e2f9401f8b47001e2f8c0158be900c211a42f3868f008e00c465983cf022e28e4190840d005e018401b8be519661064056838900160c02018c0470bc6196c01b8be5007e2d1c0078be300562fa4017838d05460aec15b82b917ce045c51c8bed00622e1c2d58ab08063003c5f1803f168e01840158117147200c45f4832106aa0e24167849307e20c042b18246808f0e340178061070a2e1c55885e70c4e00fc5a3846917262b946cd8b80807f04140238a39007e00dc5f2838d15a1011e015807e808700c434c4037801e00bc030838d006e011c5588043128201ec5a380d5071208ac15f8385060101ee01b806100562fa40078be306360f5403d8385128501ee0158105006e0e3401780471562250428d82f900c232ac1f54047806e00ac5f4800f17c60c6c17c802f00c211a41c28047168e0f544a183eb08be375c5c9807b170100de1c6802f170e2ac417c802b17d201842348047168e0f5401b82b5172601ec06b8b8080f72fd4572404780562fa40078be3063600bc08b8a39152617843188ac117d6036c0994037805e00ac5f4800f17c60c6c030846907aa35b4333868f015a1032007c03717ca011c0078146808f02dc01bc061006e11341e185b9008e0abc17a82ef065a38b2007c02f071a00dc1b98ab100c200ac5f4846906f201ec0078a3880f700bc1c6803706e62ac40158be900c20f8c1e8847117d500de0158be9005e0184234803717ca1d1c558807b17ce034c06f8a3915260f8c2f383d107aa189c5f58b4702e22e4c57283aa81bf034c01b8be500f62f9c1bc802f0e8e2ac40158be900c211a4007c117168e2e4c05c800e81a700dc05bcbe500562fa418f807880f700dc5f2802b17d2191c51c831f0c8e28e4158835f005e1d1c558803717ca011c54985e70c4e1a3c03d83ad05de046417a407b80562fa4017806108d22b5c2058b4707a203545f5867102162e0201bc02b00c2077c1948419090e0eec01b838915460c0201bc329008e01841c68bd504c60e52015c0d3006e00ac5f183c1090d00ae0848061024a28e406f8ab1005602dc234847708e62e4c5f5815f02362f9c17f8b8100f6282c148802f1bae05ac5f0829317b2151411a407b816e00ac17f8b8100de0d5c0af804b071a189431186211a1617bc7018bf300f607a410a8bed016a08cc5ec411b80c2034c01b841b1a9904261c6806101a60cbc5b5853281bf0e34030802f128206145c340d3806e2f94030802f024a11cc5f580d317c6046c20d842d168e) (q (ReplayFast.packedGroup 6 0x2f8c153800500162be4008831906660d0c5f287e917d1004600e8b4700162be400880d1004a2e02008c01d168e00cc5ec8bbb013602440068be3000a057c0178be700562f5c0fb818117de004405f862708d205ea015c01d168e00cc5ec81e9001a2f8c002800b15f201c401b8bef03fa2f840b786b517ca00ac08f8be8806f00bc5f3800506f61cbc05f816908d20bac5c04033871a07bc0f581f117c22f5c5f780711ad100760068be300162be40028a83006628e40698ab10b9e002c57c80cf005e2f9c1bd8319066600745f24033996e179c3088625012207a40058af9001a2f8c01c800502be0e3402f805d06322fb4016839908d205f414882171a422f62016c54b0a72027a006c00b001a191c095400d8c8e00340a18b80804b05a4037838d027d003651c80bd00162be4025802f17ce00141bd815f00d610d42a48ab30c3e1864051862103d205e4148821717b234845954005805e2f9c0058af917d600cc002837906fa2f945f7800d004a28e401686990bc233e401b8be30652364c1578b4708ba2a0a01bcbeb006600bc5f3800506f22f941be8bef001a2fa40058af9004a28e401686990bc6196c2f08635071a0ec415382cd06ae0d2c5588ac300da2e040b685430e5e2f5c01b8bd8804b2fac019802f17ce00141bc8be5066600f40b883e7196600944fd8114807b002c097400d80160c645f682dd07ce04ba002c00517de00cc5f4800d033e28e401e864717c500f60028bef00662fa4006819f14720c645f5831b17ca2fb403082dd15620f3c1f380d3168d00360028bef008e2f840ae803317d22fac0178be700d6002c57c838d007a28e401680bd0d3200342f185e703de07d42f7862717b2150c01f816d15622e040ee86070dbe2f8a01ec00517de011c5f0803317d6002c1c6807700f200f40fa80730a8501e60198beb00a22f940268b4707ce2fa40058af9156a0ccc6598be31cae0ec43a1407797d600cc00580b901822ac45ec806d0e5e01ce0b8812e807b00145f7804717c205740178be700d617ec2f785f90c4200f401fc15d00162be435e803f02f2073c5ec829108a100360258076800b0034558800b15f202e40028be3008e2f840fe815d00662fac0178be700d604bc55a8be500a217ec2f780df0d7900360028be317d60e3403983190dbe0db40064073808e2f840fe815d005e2f9c035800b15f201cc51c804b005a02f403bcce50d3101ce0028be317d60e3436f836d067a00365b58cab072500160238be103fa05740198be9005e2f9c035800b15f20b041d8804314720034002805117ca01cc558806100ee0d5412c8a3506661d0a03bc02f17ce0a9c0058af900720b3432f860b01cd01ce1ab8602801b00bc5f3806b00662fa40238be102ba07f40218a3900162be40068061156202e41ab8b050bf5018618c85ce801b00bc5f3806b00662fa40238be102ba07f40218a39001a02e401ecab105322fb2006c02f17ce01ac0ae81fd008628e4153800b15f20ec401c85fd0bf6368c304865d1a121884166835506ae2ac401e80c3039e00fc68f8bd9001a37ec3208bd68087012c19080bd19ca010a023c033001604d40058af900662fa40238be307622fac0178be7071a01845f782ab0e2e2ac403783570c0603445c0406180162be40238be300722fac0b9838d0e3e2f5c0178be703ee0184388806f00da2e040a68ab10dca0d5c2644061805e2f9c5eb8be300162be41c68bd917da0d145dd818103a2157431d8ab10cf2209c1aa839300c20e52023c07917d605cc1c6871f17ae00cc5f4802f17ce01ac0058af9017a011c18f819f17ca2fbc0ef8ab503ee0f3c3218b46808f02f40058af9005a2fac0b9838d0e3e1a642f185ef008e2ac40ea8076808f178c67685e10c6a002c57c802d02e60e3438f8bd700da1b7c38b81cf17de190400680e4806700cc5f580d5005e2f9c6798be506f20144035800b15f20e34239839307320d540238e3f07722fb42a5853917b22fbc06081f10bf617bc33485cf1561011e5f580d508e60e341c9839906d235545f6403380662faa020c0b9017a260455840338c6633cc5f2802f17ce002c57c83cf07c22aec0398b468063134c1a3402f806600bc197807f15fe2faa017c04715622e4c0058af900822f8c01c8033005e0d540188a391c7e02ea03fcb9302be011c558800b15f202e4019838d065e04941e783e502162d1c30783c50bde11a403f839280f7012c5a3811f1471011e1b2804680e732e4541406184b202740614047972600cc1c6802f065e1b8c6a6401d803a0f5c30b866b1ad9010601980731562010408b81088067011c15b803315620d941a94047808e2fac5f48be500162be40308b8101a200cc558802b00e62f8a023c08b17c62e4c0058af917d201845c080d11a3e182403d8171008d022e0198073156101861c68033156201845f5836517d2002c57c8e55197e0d4c5f18be505462e4c1d8831b0d1901861b2816d06a6006c045850f19561192019cbe900162be403a8033172602e40a28beb00c22e046528be30762036c5a389c508d21a6a06dc0db182a1a6a030cb93028a2fac5f4804702e201ec304806080f7189403d414580162be40198be90172057c2358d6702f60d54652862517c619945608cbf17c904ee1978333026504e60058af902d20f2c5c941338016) (ReplayFast.packedGroup 6 0x94204fc27d19162a344a686aa811715dc1d983fb1b65022601080830ec606842b687ef0b261b1c341808904ee022c2d48a2f1156257c4b18c2107360dd2045c1a111ad022628182551a2e0b2c3cc4083834209f404f8930804300840418089011622ec00988ae8117022c13e809f91b6004c470408b8af21d8c281808b0f32345a045c76304cd022620880a0810702846698021030e02e448c4021830e068447f80a10822020c0d0802d0ec602244ec88ab12be25cc20287550d8e1b1436786d10c8a1a9432b88d70c7216a413e8283151a2bcc645808b0042069c14a4089847e06840f080890ec606845348653115502260d08930810706844b5402d805a01fe4fd81a0805b00b404d807f005a14140e780830582022436386a9092e38d42ab8835052e05d444a40898b2e164c1fa8cdb0ba61fba041c9d7005901fe041802d0a0a25ac4d98107136a21040cc821b00fe252c208899b0aee27aa041c02d088a24ba023c101084e048a016c039039e225401c8083039e27ec05081a1008e022401685250c5206344f48563053a2222041c9fb0ec614140e78493014202ec284809f017a011c29286291ade27a40c687c501fa020c12a80ff047902f60c3858f05021bd43b18505039e124c0d083bd03921bb442a40bb830e00b40d08089050224640c388ff0173004c48540898ec6141411e81991a4a21040448834813f08fc023c1870ec614140d08047047a061c0d0804713b21d8c2828199018a345a023c50509260a04023875b03321a9a023c913120a004c47c402d830e1d8c28281cf109206640d0823d0502323c48a801311f500564fd80a0801703ec20a80b9074236fc06080c9017236fc1d0878319a602fc20780c1019e00541e3800b023a00b415782f1017a08945b4402d80321c3c14383bd0232293c06681b909ca027c0168046801736fc72980b90742030406780b91b7e005c669813d0f060f3c05d84ef170630ac5cf8c2d18522c2c235837b0015033e08780c987d60c3c1f640c1881e32f405c8392817f03ec66987470e3902f620a83a108f616e40f3409f813e28c205cc3a1017a2b22013c0270a1e124405f407180e202e205fc1cb017102f65e982d107420f242dc83c3130a148205dcce3050e377c6d0871f03c502e61a984f6816f11fc07540b581f2268a057ca8f07aa2b62039c2e70ab201ca051cd5506c500f601e8684813f028459c408789d21394292808681371e0c05040919056254c10d89ec811b276c405408b8ade33fa044c56d019215444f5407f89fa0b1c4fc407b8e560b9203cca4d1822166c4f74077880e1bb2039c44904e101be377808c80db094c0d0406188a60b8202fc5d30b5d01761398b9680a3174c0d0404f850e0d42026c4ff0bb619fc34e8e47058e11f407840118d061a4c008404b8a16081a023cb311846300453d8c65075e2ee2020c27311dd00fe13981aa807b0b24192403b816202b201cc265030d00de4fd828680671214252402f808a2552016ca65063e318a015c1bf14ad0096288848309460834252402182ee11ba00ec58513b900461ce8152801f1734002400d84e60012005c0d105d500165c9800502be00bc5f3800b15f200345f1803900220084007831906860cbc51c8be5017a017c685817e801f0084008800d17c600140af802f17ce002c57c802b001e2ac405c83570cd200cc2f885ed08b218445a18a8300f5003e0108011001a00140af802f17ce002c57c801d17ca01040bf80250c22003a00ec01d075a0084008802f17ce00141bd815f00d60e3401b83e502162d1c65b804d005a028a012c01100162be40068be3007200140af802f17ce01040bf86651a160092015c01d075a0084008802f17ce00345f182a700162be401c800506f6057c01d8ab1007a2f94020817f005619946858675069a0b14012c05f1576009451c403d805e2f9c1bd800b15f20e3401b83cf07ca042c5a3860f015e19d4234834e80770a9c1ab866914120d3201bccb3003600ec01e836f006d00f601d8393072a0524044403b86e22dac6e740378a6616ec1cc85bd086100ae008802f17ce00141bd815f00d6014402085fa803b002c57c800d17c600e4002802f17ce00ac5c080d1086a0074073403386ae013a007ce3f023e003c05b402d817a2602015c02b0022002c57c800d17c600e40178be7000a0dec0af806b1472012c05e80e90bf900ae09b8021005e2f9c2e78ab1023e035a010c02f17ce00345f1800500162be45f480211702050c01e402181a210d468f801d85362aca008c005071a00441e7801d147200840128adb17c90096007800480430ccc1a18be507a22fa200ec011000a007409d8be507a203545f4401d80b600441e7800d005e0e3400e8e3f17da0c5401684b5169a344200ec00d00b600441e781e900162f8c002838d004a2f946598021016a0074095402580162be401c809100be17840f4802f17ce0dec18382d909522d1c0198bd9004a14fc295402597de147c5f6802d12a500760178be702d200ec09c40118122002c57c800d17c600e40178be7003a2d1c0088a39004a04cc0158be51c7e046a015c1e9071a0f946598315004235d45f68be1096a07f45f7402580162be40068be3007200bc5f3800506f60c6402f85e10bce18c43478d6d17ca0cbc5f4846b1bd900460178be7001a)))) (q (q (ReplayFast.packedGroup 6 0x3334210891104620a044e989d10cfa0e4437e876280b720fc4d4887f0436140429a86b90cda11a42968017063226541818c85064e0b0402d831516d201e2028c52d08d20c641c886e90ff501064d480410a3211a4296831909062bd41c8835f17410106296883f002e21fc280821b0a6a1ae43368041132a0a846424041999a10841188c22802f005c4d68407081210044c189a50fd6265200bc3f51732244400b89a7007e260c00ec273159d005e00b898308060fe44d282131329005e00e8017132a0ff44d282df0ff500761fa877f150a1614136801d134a168420183fd0b6e260c1228994807f000c00dc0410ff5000e01f801b135a01fc4b285030596022c03b8003132a251c11f89a8809b09cc007403f80360eb43b183890ee1006e1d6801b135a00fc27a80510ee100fe00d89ad007e01fc4b2403f9356006c4d684fd0596013412a401b94d2006c1d6850d0ff628f43b1803f009b09f446f403f935620fc10f84fd0ade374200dc9ab107e087c3b584fd0ade2c6445b8b0311bd0026137800e800f27ec00380090d8e1c4c3944009807e1ccc31c801b00ce04c4004403f8ed201ac033869319d61df200dc73d0036001c0c380450f19006e132873c803316fc216805c802f160c01f4007800e1bfa004c7830e51001e3cd80170032001c2e987330e461cf444a80670e520a0c3fe86390ca224cc38c400780c6006c406806500d601a455e8007159a354c3bd400780d6006c032806300122b84026880d02862a2c0428adf139627340038099012a025c04683cf0e7a1ccc3ae87d101060a0c13e810d16c206a2004c04d00c6006c4068143010a01ac0328789159a00242c1808107d60fcc20e83a914aa0a22040c3cf00d601944068143151601a455e8081173a27fc2758311074e108434b4081811e02640358065095212fc0b28ab68013018c032806b003620343c48acd02862a2c0428adf0eee0f5c1e98ad515ba00242178314801301940358009000e025404b84a9097e2adc12b861303590136031806b00ca006c50187970dd2021456f89cd011a104c39e87330efa1e343b1827d01020e1a00dc01b00ca018c0348085157e1ee44e3808d0f0a1cf4399877d009a09f421f80810dd2280c3c683870f2d006e042806300ca13b404485830b0a16043c983171912023400d408981120a2c0518deb01c2097a051c06300ce019454b873d0e660a0c394826915290226276808914060652044c08500c6019451f8cbf1ca60af40448143009a1ddc04680af0f0a151c041869f08d90226042806300ce019454f81b315320224046c7770f0a11643be408980ce0194209822902261bec54b84c10f0d02160318cb108ca02a40b68171101a0f340a8846117ee10741b0406380c615042de8bcb0ec60214399873d0eba1da4041827d0ae21b5c281807b0f19018e042879700ce01ac3c2877d0eba018c35884130cf61bac3b440838efa020631b869100ce01ac034843b0e661cf42ad827a80c7019c03580650f2e1df43bb835b0d2a10e2026c143197e160c11c82bc8033133c00c401b95722b9c2558ad88033005c51e80f3003600641b88c14804309041274019885a28f427d80590032008402680c3089e07b466480a3166628ca026c0f31829008601082ec80370e14079844f02aa018c6e7801b04e6227a010c5bf093e09cc58a859e803301940348b270e6a1c6c41587450e820a0410c81db05c5005e3cd801384fe2e62005c4930b1e02840d080210026114c00b85030102387c0148d2305820ef40058447081200642cb400b8926163c0c38081002602840d0800b1c3e00a469180170a060b04001850f116223842c986c70da218e432b804d12261d3445c404d8b1e061c04080130142114c02680a68103005c281802d030e0284009802101022194427886d0af20b1c2c980030d9a22042ed8107110614d410f808c8103005c01680a1002600840408cd30fdd02060508871088e140c22982c70b260066363867306ba01d44fa4017805a068443c80210926163c1de80a10026114c00b808101d9005e050858f0042004c0c381a10926002c70f80291a46020c2048019002e143c39384bd09e213dc28e81c301120a1447f80b911aa24dc45440b98026028422980a7030e163c026408991ea234c49b88a480530e941d1802701de00a2041c18700260684249858f001622c42c986cd0d5a25844538083178620ba041c1870142004c0d0858f08a6029c4b3804d820e1722009c1a1002625ac0d080131312008449387630926140c03b81208027020c0098021034224b404182c9080a165c363804d0da2195c3b186ed0c7213ec0d0802d10f2255c4554083809a00840d0802d0106248c451808911a2177c41640898812068445185950da2195c36286450d8e18e42bc895b0112257404f88d0811318a42e288d08107020c01084930241020e02687630106092a026c763004206840c3802d0b1e1bd404480b911e6217c44c88e90a060efc28785790006164448286c70d9a19cc02683590e0a241a05cc1a1030e004c47f40898042061c2c786f50ec6068447b89031312140c3764021811202e401081a1030e23fc0c3808b121502e60d080b9014100860c3802101120684050802d10c223d439c8251121a004c4804089814202240d080b98172011c05040b99c3e) (q (ReplayFast.packedGroup 6 0x5c00589fb00b6006c215805e804701144fd80110016016c00d838b0ba2008a00dc0450022005c00589fb00b6006c11f819102ea02b411180b10ec628341f4401b802e011400589fb00b600ec022800b002e27ec2c780430ec622cc02d80ad003618a429284d5031a22244f4401b802e05d4008804500160644111878e802f0044022800b13f6016c00a858f009a006c02e8043166a1b1c36686930bb6009c5a6851d0fa6005a013c7630692000c11684368037011400589fb00b60e140088045001627ec02d804d004e002c00d40278a1a00442c38045001627ec02d830b0e06147411f8015166a1b342ed80168023011400589fb00b6009c014804d1a8622f44d8898d0e261b1c005800300222002014c175004f00b4022800b13f6016c0da8027008200a400588b3039e12a42c986d10cae1b1432286c70c72002c4dd88e31236027c45e4041891206340d88529056500a6022800b13f62ce4244858f0a9e1474014402d93f60114005805b0b1e008c58e838513cd00a600a800b1376238c48d8bfb04fa107a00bc88b044226ea00ac00b008a210a005c9fb001600541d1856500fe0144050850f00e200a200ac00b0926005401687790141002e005807f13f6061c0208897002e2062020c00b13f60144287807f115615e42c986c70da218e44ac400b93f60284028800b030e01ac02a844904ce09f403180410b25015603589fb030e242c13e856d00ca1b2402a800280d727ec0508051001602740c3806b1216224446c8077102901ae4fd80a100a2002c02085930af2224a020c0f300822d5403a84490596140c22b4061862635343e9405d870a0182008c43f080a004200ac5d3002901464fd80a10016113c0d0806101e610ac3ca40178926094c2bc806d005a061c00580a100d6113c5bd85930d8e1b44354865700a2011c0c8849d00e601e41658499002e017414a407990aa0b4c14a890a80e7094c59482cb11990146249857900da094c0168187001602842c986c70d5218e436286450da2195c035850f00a2094c14389e9047601cc5e38bcd04ba0924082842b068a04b2039c2531652020c281812680d715e412981870142002c2278b7b0b261b4432b86c50c8a1b1c34186390d5201b40cc80b113d215a412180790a1e020459480830eca0ecc0398b9507ea243c07188bf00d61d5a041c8d70e9a23fa040c44f16f60294287825313d2159c11d85790b261b14322828704b609740ce81bb020a020460180f7046e296c59e4081889e2dec4f48287049210ac337812d1bd608dc1a28c0e80f3094c4f4823b050e08c459b825b033a06f40dd8093149209240618c1480ef13f42bc8a7280d72db4337405188460162011c0a100a10006011800080d330e461a84351709019e10f832280c327ec030406583f2164a030c0450059017610c821f10e900b62c7805300b602840058061005a13a40d0805d05da019461d80f3182a2ec42e78a6f17a227a4120814118ba242414987bf1a323062032c193005d018e2bc889c80c300bc02d8053000601744858407038e1a1c36785951139017602d800b014203d4030885d0dbd016e02d805300ba0144229810119a61fbc2c986c70c7222f44a4814e80bb014c48d405b80a6246c02988bd00b62ce42bc85930da2195c44589331085016e029805101e622f459c82871bc60bb44c6858f005e101c4b882c518ba021c2e288e280a3012c45e404d81f60b6a025c2530142246c12980a10096210c2ef88e2809715e412980a10b261b4432b804b0b5a2ce414a404b8af2094c05085930d8e18e442189b9043e26ec31481c31916238a004c1a30011010e2f285c6805f013401780430b7e09cc21685a10b022542021c9fb00a623c4028802f0b02060c0258043129e15bc41588a112a6087c27e8b03119d010e0288043040e00ba025c04b0ec501460268950809f15bc28281ae809b12a44fd882b1142068c4fd804d005d010e4158043005e16e4589895300a6013c10f88f0809f010c28c805313f61e1c4a7856f0a3613ec027892d119e2c042218002809f014c47840438a12010a025c01d005d010e0298231012227ec029802f0f0e013a017c02f12aa27ec090403d807200f2020c44f014d00fe4258199137900f654382010946121438640398a9600e426d801f0e8e1f8201cc111090a0ab4710870d127500b628489fb0292028200dca0f136200b44424007800e010a00bc91b0fe6242a006c5bd0ebd000e001801b1359000e02289a7000600e44884003808a269c2c7800d128e000c4c180b10135003601e89a7001a0c6402989110006260c00b8783116d005e01e89a7107e00344d680170b2e1b1c354831904a615e4036800b0142259436d8a131306217443f403d801a01144d6400d8632014c488803d0852260c01f89a70096003201ec00d0b0200f41398246807b20fc5cc8911001a33244d5821f002e0c641398b6918110036006803d0632138c0288041116d01464d3826b122200fc1078982807b00344d389a9107e005c2de8041116e2a145a98a710ec626544c1857b060600f43734041907e26a40d18253009900364d4883f063200344d585bd0a22136435d859d086622dc4ca829f09ad003641f89a90082269454288b7034615d400640418a5a20fc00b831908d20104028887f0a02086c29a86b700b6) (ReplayFast.packedGroup 5 0x118400d804d002e004400a822700c200dc630401b8a1a005435740118036004400580230202387c229802101ba24a4011800b003e009c4a283910052114c6aa402993f60be4105402780460096212800a803f002c011801d016201da00dc00b004604040e78e1f00360b54000c00b01b2040470f845300b236b40aa806f015201f400082888037002c0268046802f020400aca250045002e0118a250046174c01d804500520094005876304fa018c00f80f30cde04dc09886390ca20a5400d8449002a021400b400b80c6007c02d80f304fa002c0138571002a019c00b402784fa25ec0414025850e018c00f800b004a131c0368231061900960128026803f00ec4fd8023003e00e4130809d008a1d8c005805500e209f436b863701e6053c09b8131005100e628a803c803f007c5ba8763008a01cc0058011004e012c2b88219007218a400181c30b4e0764266803e8073012c0088763003e01cc03c8039001201c405b40399756008a012c4410005007e011804b008200440138449003e0024022807100d6013a00fc05d0a22007c39589250205002e012805f0016010401c8042807b017401e40398a06002401c83da80bf00942638022804b009400485050021009600580250085002e27f804109f6017c27e8009011201ec00540898a5a0222005c8c700161c3203dc483055a072c03d408b8ece268200ec01d19a6008a03dc1e506ce13da02dc05500f6140c02d800880f711540204055887a000c229803b008a01542d38027009600442b8806b035d015602a806b8ba6018a02ac0550006169c229843d00f6009c0358df480f710f400185a708a601ec13085b90ba613e4014405b8a0e13fc008807b0085015601d827d0089006e02a805b043e006a044c0110a02010a043c02d08b200ca028c43f08860142017c3fd005d021613e894c810716a45e0408193f6018a004c009137900fe004803e80ff002405a4079801226fa03bc00904f101d6004819680e700242474071801207ca036c009043901ae0048bf080cb002443b4063801228c202fc0090f150176004879c80b7002447e4055801225d2028c00912d1012e004884a808b0024490404380122702020c00912f100ee00488e6806700244d1402d801226da014c0091181009e004899280470024403401b801220ca00bc00910710056004899080230024447400b8a2e0b5c0194009808a0054005801113721d54362864511c600242e988bd034615f4007826f167100264fd80450022005400588bd137200240254011802e02b4022800b13f6016c00d80230ad2113c0088129028627dc477402393d2008a008c0450022))) (q (ReplayFast.packedGroup 4 0x441468d0502ae05ac0018069001631346298c49174a0cdc1be800705d1002e005801680432d9462a83d318a1006e0008b99001e12a40db8005002a0044553804919be006a00ec001095200742178001001e1694295401d803a003c25481b7000a00540088cdf154e0cc4617401d8022007400f899b0042008c1988c52804711ac1988c4e80430cc45d3401f885e000200ec001001e12a40db8005002239ac4cd842f000a015c2358ba309562ea200dc00500ae39ac1e9870a801f000c477800f0166006400a801108ca30b400e801b003e2e7a007c01d001d007e00080150022002c2108c2b08d6120200ec001015600440cd80310731002e00581a30115006e000801b199a02cc0088465002a0a1c6168001084200546158011173e11ac45d401b816600442328015002e30b400cc2870027004c00040158002004c00a40178fda22ea00ac9fb11de13ba008c0190001002e41e84591081002600480cb1169002613980018046002c2468023001602c400a8001001600740138003010e118400d801113f6005c143839118c2319c28a8d4d05ba367c2724001801600740138003010e006c02885a7002a0044004856f00ca27ec000807f00ea175c019868b073e0f64017802c8037008c012801f0036000a00fc9450015006e005801d010e) (q (ReplayFast.packedGroup 3 0x6dc0028003051e002c18a8007154d002e001828f001e12a40db8005002a002c5538dd3185e005c2fb84e2802f245c000400b800212a448b852a800f00542548677185d000e0008003199a0a1c00084a90006001c2d1800f036e001400a8331154d001e00089ff001e14aa001c0010952003c00f85a50a56007c00e800f095206dc00280150022006c18b800319be119c6188c2b185234140ab8b9f03f60df46128007185e0cdc52b4003800212a400e801f00360c5c5cc800f002a002c6f28049170630a461684350005002e00e801f003612a400a8021001630ac5ac83d31859002e000800f036e00140fd83171732) (ReplayFast.packedGroup 2 0x41398d870032000c0078015000e06dc002801311de1e8404982f301ed0016000800d0009001e000819b000b003c0c78007051e000c0078001000a00c402980110df20e640638015158e300c01a8bc6800f003c0db8005051e00540048053000630bc690802b1089000e00780150952))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21139 : (runProg 6 (evenMask 217) (s21139,get4 s21139 0) p21139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h52 h63 h64 h76 h80 h82 h84 h90 h93 h94 h103 h104 h109 h117 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s21139 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5046 u14 14) u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1161 71),(R Z6746 u52 52),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2250,(R Z7628 u52 52),Z2250,Z2250⟩,Z3388⟩,⟨⟨Z290,Z5293,Z290,Z290⟩,⟨(R u62 Z1515 62),Z6893,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2535 121),(R Z7849 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3707⟩,⟨⟨(R u90 Z485 90),Z5608,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1771,(R Z7105 u52 52),Z1771,Z1771⟩,(R u62 Z2787 62),(R (R (R Z4120 u14 14) u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z5760 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1996 7),(R Z7322 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3046 121),Z4666⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5125 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1205,(R Z6785 u80 80),Z1205,Z1205⟩,⟨(R u76 Z2278 76),Z7727,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3469⟩,⟨⟨(R u7 Z316 7),(R (R Z5453 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1658 u80 80) u94 94),Z6931,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R Z2607 u122 122),Z3759⟩,⟨⟨(R u76 Z582 76),(R (R Z5652 u63 63) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1833,Z7151,Z1833,Z1833⟩,(R Z2848 u53 53),Z4242⟩,⟨⟨Z922,(R (R Z5810 u63 63) u127 127),Z922,Z922⟩,⟨(R u121 Z2112 121),(R (R Z7445 u28 28) u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3120 u122 122),(R (R Z4916 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6815,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 Z2354 62),(R Z7750 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3546⟩,⟨⟨(R u7 Z342 7),(R (R Z5508 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1712,Z6984,Z1712,Z1712⟩,Z2660,Z3835⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5678,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u104 Z1861 104),(R (R Z7200 u52 52) u80 80),(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u104 Z2916 104),Z4471⟩,⟨⟨Z982,(R (R Z5872 u63 63) u127 127),Z982,Z982⟩,⟨Z2177,(R (R Z7512 u28 28) u82 82),Z2177,Z2177⟩,(R u126 Z3303 126),(R (R Z4967 u14 14) u93 93)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5238,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1379,(R (R Z6846 u28 28) u52 52),Z1379,Z1379⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z7779,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3642⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1753,Z7026,Z1753,Z1753⟩,(R Z2714 u84 84),Z3879⟩,⟨⟨(R u7 Z716 7),Z5718,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 Z1952 104),(R Z7254 u28 28),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u121 Z2956 121),Z4566⟩,⟨⟨(R (R Z1124 u82 82) u94 94),Z6720,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2222,(R Z7588 u28 28),Z2222,Z2222⟩,Z3351,(R Z4996 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5060 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1169 71),Z6756,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2259,(R Z7693 u28 28),Z2259,Z2259⟩,Z3415⟩,⟨⟨Z295,Z5301,Z295,Z295⟩,⟨(R (R Z1602 u93 93) u127 127),Z6909,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u121 (R u117 Z2544 117) 121),Z3716⟩,⟨⟨(R Z515 u12 12),Z5615,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1791,(R Z7126 u52 52),Z1791,Z1791⟩,(R u126 (R u117 Z2800 117) 126),(R Z4146 u84 84)⟩,⟨⟨(R u1 Z825 1),(R (R Z5773 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z2070 104),(R Z7375 u52 52),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u121 Z3059 121),Z4682⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5132 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1223,(R Z6790 u80 80),Z1223,Z1223⟩,⟨(R u76 Z2284 76),(R Z7735 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3489⟩,⟨⟨(R u71 Z320 71),Z5459,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u1 Z1672 1),(R Z6939 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2613,Z3776⟩,⟨⟨(R u76 Z592 76),Z5657,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u104 Z1845 104),Z7157,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u117 Z2864 117),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨Z938,(R (R (R Z5831 u63 63) u109 109) u127 127),Z938,Z938⟩,⟨(R u121 Z2125 121),(R (R Z7452 u28 28) u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4924 u14 14)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5191 u63 63) u84 84) u127 127),Z88,Z88⟩,⟨(R u90 Z1317 90),Z6830,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u62 Z2365 62),(R Z7756 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3589⟩,⟨⟨(R u71 Z366 71),(R Z5519 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1726,(R Z6994 u28 28),Z1726,Z1726⟩,Z2664,Z3860⟩,⟨⟨Z687,Z5691,Z687,Z687⟩,⟨Z1871,Z7219,Z1871,Z1871⟩,Z2922,Z4486⟩,⟨⟨(R u117 Z1053 117),Z6075,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2186 u122 122),(R (R Z7528 u28 28) u82 82),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R Z3315 u127 127),(R Z4979 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5245,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u90 Z1424 90),Z6857,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2454,Z7800,Z2454,Z2454⟩,Z3649⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u26 26),Z5588,(R (R (R Z466 u12 12) u14 14) u26 26),(R (R (R Z466 u12 12) u14 14) u26 26)⟩,⟨Z1757,Z7045,Z1757,Z1757⟩,(R Z2718 u84 84),(R Z3903 u84 84)⟩,⟨⟨(R u71 Z742 71),Z5736,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 Z1961 104),Z7265,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u121 Z2963 121),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨Z1129,Z6725,Z1129,Z1129⟩,⟨Z2236,(R Z7593 u28 28),Z2236,Z2236⟩,Z3357,(R Z5002 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5089 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1175 71),Z6761,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2270,Z7705,Z2270,Z2270⟩,Z3425⟩,⟨⟨(R u7 Z305 7),(R Z5421 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1606,Z6919,Z1606,Z1606⟩,(R u121 (R u117 Z2551 117) 121),Z3733⟩,⟨⟨(R u76 Z529 76),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1814 u103 103),(R Z7133 u28 28),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u126 Z2809 126),(R Z4166 u84 84)⟩,⟨⟨(R u65 Z853 65),Z5786,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 (R Z2077 u103 103) 104),(R Z7412 u80 80),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5142 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1230 u84 84),(R Z6800 u82 82),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2289,(R Z7740 u28 28),Z2289,Z2289⟩,Z3503⟩,⟨⟨(R u71 Z328 71),Z5474,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u65 Z1692 65),(R Z6961 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2642,Z3789⟩,⟨⟨(R u76 Z596 76),(R Z5664 u109 109),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u104 Z1850 104),(R Z7168 u52 52),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R (R Z2900 u52 52) u64 64),(R (R (R Z4418 u63 63) u93 93) u127 127)⟩,⟨⟨(R Z964 u84 84),(R (R Z5842 u63 63) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2151,(R (R Z7466 u52 52) u80 80),Z2151,Z2151⟩,(R u62 Z3193 62),(R Z4928 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5221 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z6835,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u126 Z2391 126),(R Z7765 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3615⟩,⟨⟨(R u1 Z392 1),(R Z5532 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1740,Z7009,Z1740,Z1740⟩,Z2695,Z3864⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5701 u63 63) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u117 Z1903 117),(R Z7238 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2938 57),Z4514⟩,⟨⟨Z1077,Z6517,Z1077,Z1077⟩,⟨Z2194,(R (R Z7544 u52 52) u82 82),Z2194,Z2194⟩,Z3320,(R (R Z4983 u14 14) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5257 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 Z1433 90),Z6865,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u104 Z2482 104),(R Z7815 u52 52),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3658⟩,⟨⟨(R u90 Z476 90),(R (R Z5597 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1761,Z7065,Z1761,Z1761⟩,(R (R u117 Z2766 117) u125 125),(R Z4082 u14 14)⟩,⟨⟨(R u71 Z749 71),(R (R Z5742 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1966 104),(R Z7270 u52 52),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u62 (R u57 Z2971 57) 62),Z4610⟩,⟨⟨(R u7 Z1139 7),Z6731,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2240,Z7608,Z2240,Z2240⟩,Z3375,(R (R (R Z5011 u14 14) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5116 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1193,(R Z6777 u52 52),Z1193,Z1193⟩,⟨Z2274,(R Z7710 u52 52),Z2274,Z2274⟩,Z3441⟩,⟨⟨(R u7 Z310 7),Z5433,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1637,Z6924,Z1637,Z1637⟩,(R Z2582 u52 52),Z3754⟩,⟨⟨(R u76 Z575 76),(R (R Z5637 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1818,Z7145,Z1818,Z1818⟩,(R u126 Z2816 126),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨Z877,Z5800,Z877,Z877⟩,⟨(R u104 (R Z2081 u103 103) 104),(R (R Z7421 u52 52) u80 80),(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,Z3116,(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5155 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1234 u84 84),(R Z6808 u28 28),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2318,(R Z7745 u28 28),Z2318,Z2318⟩,Z3524⟩,⟨⟨(R u7 Z336 7),Z5489,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1700 65),Z6968,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2647,Z3828⟩,⟨⟨(R Z620 u14 14),(R (R Z5671 u63 63) u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u104 Z1855 104),Z7181,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u104 Z2910 104),Z4436⟩,⟨⟨Z969,(R (R Z5856 u63 63) u127 127),Z969,Z969⟩,⟨Z2162,(R (R Z7484 u52 52) u80 80),Z2162,Z2162⟩,(R u126 Z3207 126),(R Z4959 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1361,(R Z6840 u28 28),Z1361,Z1361⟩,⟨Z2402,Z7769,Z2402,Z2402⟩,Z3620⟩,⟨⟨(R u65 Z421 65),(R Z5548 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1746,Z7019,Z1746,Z1746⟩,Z2703,Z3874⟩,⟨⟨(R u7 Z707 7),Z5710,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1945 u40 40),(R Z7248 u28 28),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u57 Z2945 57),Z4542⟩,⟨⟨Z1098,Z6713,Z1098,Z1098⟩,⟨Z2210,(R Z7578 u28 28),Z2210,Z2210⟩,Z3326,(R Z4989 u14 14)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z5267 u63 63) u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1470,Z6878,Z1470,Z1470⟩,⟨(R u104 Z2497 104),Z7827,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3670⟩,⟨⟨(R u76 Z481 76),Z5603,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1765,(R Z7097 u28 28),Z1765,Z1765⟩,(R (R u117 Z2771 117) u125 125),(R Z4102 u14 14)⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R Z5752 u63 63) u127 127),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u7 Z1990 7),(R Z7276 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3022 57),(R Z4642 u109 109)⟩,⟨⟨(R u7 Z1146 7),(R Z6738 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2244,Z7614,Z2244,Z2244⟩,Z3382,(R (R (R Z5028 u14 14) u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5050 u14 14) u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1163 71),Z6747,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2253,(R Z7688 u28 28),Z2253,Z2253⟩,Z3390⟩,⟨⟨Z291,Z5295,Z291,Z291⟩,⟨Z1554,Z6894,Z1554,Z1554⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7851 u52 52),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3708⟩,⟨⟨(R u90 Z486 90),Z5610,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1773,Z7106,Z1773,Z1773⟩,(R u62 Z2789 62),(R Z4122 u84 84)⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u7 Z1997 7),(R Z7353 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3047 121),(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1210,(R Z6786 u80 80),Z1210,Z1210⟩,⟨Z2279,(R Z7728 u52 52),Z2279,Z2279⟩,Z3470⟩,⟨⟨(R u7 Z317 7),Z5454,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1659,(R (R Z6932 u80 80) u82 82),Z1659,Z1659⟩,(R (R Z2608 u82 82) u122 122),Z3760⟩,⟨⟨(R u76 Z586 76),Z5653,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1839 u40 40) u52 52),Z7152,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R (R Z2849 u53 53) u63 63),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z926,(R (R Z5816 u63 63) u127 127),Z926,Z926⟩,⟨(R u121 Z2117 121),(R (R Z7446 u28 28) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3121 u122 122),(R (R (R (R Z4920 u14 14) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6816 u52 52),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2356 62),(R Z7751 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3550⟩,⟨⟨(R u71 Z361 71),(R Z5509 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1714,Z6985,Z1714,Z1714⟩,Z2661,Z3854⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5679 u63 63) u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u104 Z1862 104),(R Z7208 u82 82),(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2917,Z4473⟩,⟨⟨Z1023,Z6049,Z1023,Z1023⟩,⟨Z2180,(R Z7518 u82 82),Z2180,Z2180⟩,(R u126 Z3304 126),(R (R Z4969 u14 14) u93 93)⟩⟩,⟨⟨⟨Z194,(R Z5239 u109 109),Z194,Z194⟩,⟨Z1391,(R Z6847 u28 28),Z1391,Z1391⟩,⟨(R (R Z2449 u103 103) u109 109),(R Z7780 u52 52),(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,Z3644⟩,⟨⟨Z440,(R (R (R Z5576 u63 63) u93 93) u127 127),Z440,Z440⟩,⟨Z1754,Z7031,Z1754,Z1754⟩,(R Z2715 u84 84),Z3881⟩,⟨⟨(R u7 Z720 7),(R (R Z5724 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z1953 104),(R (R Z7255 u28 28) u52 52),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u121 Z2957 121),Z4570⟩,⟨⟨(R Z1126 u94 94),(R Z6721 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2223,(R Z7589 u28 28),Z2223,Z2223⟩,Z3352,(R Z4999 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5066 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1171 71),Z6757,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2264 u12 12),(R Z7694 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3417⟩,⟨⟨Z296,(R (R Z5302 u63 63) u127 127),Z296,Z296⟩,⟨(R (R Z1603 u93 93) u127 127),Z6911,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u121 Z2547 121),Z3719⟩,⟨⟨(R Z518 u12 12),(R (R Z5616 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1799,(R Z7128 u28 28),Z1799,Z1799⟩,(R u126 (R u117 Z2803 117) 126),(R Z4150 u84 84)⟩,⟨⟨(R u1 Z827 1),Z5777,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z2073 104),Z7379,(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u121 Z3060 121),Z4688⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1224,(R (R Z6791 u52 52) u80 80),Z1224,Z1224⟩,⟨(R u76 Z2286 76),(R Z7737 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3498⟩,⟨⟨(R u71 Z321 71),(R (R Z5463 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1674 1),(R Z6940 u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2632,Z3778⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5660,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1846,Z7160,Z1846,Z1846⟩,(R (R Z2876 u103 103) u127 127),(R Z4398 u93 93)⟩,⟨⟨Z940,(R (R (R Z5836 u63 63) u109 109) u127 127),Z940,Z940⟩,⟨(R Z2131 u109 109),(R Z7454 u80 80),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u62 Z3181 62),(R Z4925 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z6831,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u126 Z2386 126),(R (R Z7757 u28 28) u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3591⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1729,(R (R Z6999 u28 28) u52 52),Z1729,Z1729⟩,Z2665,Z3861⟩,⟨⟨Z696,(R (R Z5692 u63 63) u127 127),Z696,Z696⟩,⟨Z1873,Z7220,Z1873,Z1873⟩,(R u104 Z2923 104),Z4490⟩,⟨⟨(R u117 Z1056 117),Z6077,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2187 u122 122),(R (R (R Z7529 u28 28) u52 52) u82 82),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3317,(R Z4980 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5246 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1427,Z6859,Z1427,Z1427⟩,⟨Z2461,(R Z7801 u52 52),Z2461,Z2461⟩,Z3651⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5591,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1758,Z7046,Z1758,Z1758⟩,(R u117 Z2758 117),Z3939⟩,⟨⟨(R u71 Z745 71),(R (R Z5737 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z1962 104),Z7266,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4590 u109 109)⟩,⟨⟨(R u7 Z1132 7),Z6728,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2237,(R Z7594 u28 28),Z2237,Z2237⟩,Z3359,(R Z5003 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1182,(R Z6762 u52 52),Z1182,Z1182⟩,⟨Z2271,Z7706,Z2271,Z2271⟩,Z3427⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1614,Z6920,Z1614,Z1614⟩,Z2560,Z3735⟩,⟨⟨Z538,Z5633,Z538,Z538⟩,⟨Z1815,(R (R Z7135 u28 28) u52 52),Z1815,Z1815⟩,(R u126 Z2812 126),(R Z4178 u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R Z5788 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R Z2078 u103 103) 104),(R (R Z7413 u28 28) u80 80),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5146 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1231 u84 84),(R Z6802 u82 82),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2306,(R Z7741 u28 28),Z2306,Z2306⟩,Z3505⟩,⟨⟨(R u71 Z330 71),Z5475,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1694 65),Z6963,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2644,Z3823⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5665,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u104 Z1851 104),(R Z7170 u52 52),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z4419 u63 63) u93 93) u127 127)⟩,⟨⟨(R Z966 u84 84),(R (R Z5846 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2157,(R Z7470 u80 80),Z2157,Z2157⟩,(R (R u62 Z3194 62) u64 64),(R Z4935 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5224 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1341,Z6836,Z1341,Z1341⟩,⟨(R u126 Z2393 126),(R (R Z7766 u28 28) u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3616⟩,⟨⟨(R u1 Z398 1),(R Z5533 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1741,(R Z7014 u52 52),Z1741,Z1741⟩,Z2697,Z3866⟩,⟨⟨(R Z703 u94 94),(R (R Z5706 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1919 u103 103) u109 109),Z7240,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,(R u57 Z2939 57),Z4518⟩,⟨⟨Z1079,Z6519,Z1079,Z1079⟩,⟨Z2196,(R Z7548 u82 82),Z2196,Z2196⟩,Z3321,(R Z4984 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5262,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z6866,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u104 Z2485 104),(R Z7817 u52 52),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3661⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z5598,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1762,(R Z7075 u80 80),Z1762,Z1762⟩,(R (R u117 Z2767 117) u125 125),(R Z4086 u14 14)⟩,⟨⟨(R u71 Z751 71),(R (R Z5746 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1968,Z7272,Z1968,Z1968⟩,Z3018,Z4614⟩,⟨⟨(R u7 Z1141 7),(R Z6733 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2241,Z7609,Z2241,Z2241⟩,Z3376,(R (R Z5013 u14 14) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5117 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1195,(R Z6780 u80 80),Z1195,Z1195⟩,⟨(R u76 Z2275 76),Z7714,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3443⟩,⟨⟨(R u7 Z312 7),Z5438,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1650,Z6925,Z1650,Z1650⟩,(R Z2584 u52 52),Z3756⟩,⟨⟨(R u76 Z576 76),(R (R Z5642 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1820,Z7146,Z1820,Z1820⟩,(R u126 Z2818 126),Z4207⟩,⟨⟨(R Z885 u26 26),(R (R Z5801 u63 63) u127 127),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u57 Z2086 57),(R Z7436 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3117,(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1235,Z6810,Z1235,Z1235⟩,⟨Z2320,(R (R Z7746 u28 28) u52 52),Z2320,Z2320⟩,Z3525⟩,⟨⟨(R u7 Z337 7),(R (R Z5493 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1701 65),(R Z6969 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2651,Z3829⟩,⟨⟨(R Z621 u14 14),(R Z5672 u109 109),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u104 Z1856 104),(R Z7194 u80 80),(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2911,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z971,(R (R Z5861 u63 63) u127 127),Z971,Z971⟩,⟨Z2171,(R (R Z7491 u28 28) u82 82),Z2171,Z2171⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z4961 u14 14)⟩⟩,⟨⟨⟨Z141,Z5235,Z141,Z141⟩,⟨(R Z1363 u28 28),(R Z6841 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2423,Z7773,Z2423,Z2423⟩,Z3633⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1749,(R Z7020 u52 52),Z1749,Z1749⟩,Z2704,Z3875⟩,⟨⟨(R u7 Z710 7),Z5712,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1948 u40 40),(R Z7249 u28 28),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u57 Z2947 57),Z4546⟩,⟨⟨Z1100,Z6714,Z1100,Z1100⟩,⟨Z2213,Z7580,Z2213,Z2213⟩,Z3335,(R (R (R Z4990 u14 14) u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,Z5274,Z270,Z270⟩,⟨Z1472,(R Z6879 u52 52),Z1472,Z1472⟩,⟨(R Z2503 u80 80),(R Z7828 u52 52),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3671⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z5605,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1767,Z7099,Z1767,Z1767⟩,Z2772,(R Z4114 u14 14)⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z5754,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u7 Z1992 7),Z7287,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3032 57),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨(R u7 Z1148 7),Z6741,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2245,Z7615,Z2245,Z2245⟩,Z3384,(R (R (R (R Z5035 u14 14) u63 63) u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5055 u14 14) u63 63) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z1165 71),(R Z6749 u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2254,(R Z7689 u28 28),Z2254,Z2254⟩,Z3412⟩,⟨⟨Z293,(R (R Z5297 u63 63) u127 127),Z293,Z293⟩,⟨(R Z1600 u93 93),Z6898,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u121 Z2541 121),Z3712⟩,⟨⟨Z493,Z5612,Z493,Z493⟩,⟨Z1787,Z7120,Z1787,Z1787⟩,(R u62 Z2790 62),(R (R Z4134 u84 84) u93 93)⟩,⟨⟨(R u1 Z821 1),Z5768,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u104 Z2067 104),(R Z7354 u28 28),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u121 Z3048 121),(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5127 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1212,(R Z6787 u80 80),Z1212,Z1212⟩,⟨(R u76 Z2281 76),(R Z7733 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3471⟩,⟨⟨(R u71 Z318 71),Z5455,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u1 Z1663 1),(R Z6933 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2611 u82 82) u122 122),Z3762⟩,⟨⟨(R u76 Z587 76),(R Z5655 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1842 u52 52),Z7155,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u117 Z2852 117),Z4334⟩,⟨⟨Z928,(R (R (R Z5822 u63 63) u109 109) u127 127),Z928,Z928⟩,⟨(R u121 Z2119 121),(R (R Z7450 u28 28) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3123 u122 122),(R Z4922 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1276 121),Z6817,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2360 62),(R (R Z7752 u28 28) u52 52),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3572⟩,⟨⟨(R u71 Z363 71),(R Z5510 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1723,Z6989,Z1723,Z1723⟩,Z2662,Z3858⟩,⟨⟨Z683,(R Z5681 u109 109),Z683,Z683⟩,⟨(R u104 Z1863 104),(R Z7211 u82 82),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u104 Z2920 104),Z4475⟩,⟨⟨Z1025,Z6051,Z1025,Z1025⟩,⟨(R Z2183 u122 122),(R (R Z7520 u52 52) u82 82),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u126 Z3305 126),(R (R Z4973 u14 14) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5240,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u90 Z1421 90),(R Z6854 u52 52),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),(R Z7792 u52 52),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,Z3645⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨Z1755,(R Z7034 u52 52),Z1755,Z1755⟩,(R Z2716 u84 84),(R Z3898 u14 14)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 Z1954 104),(R Z7256 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z2961 121),Z4582⟩,⟨⟨(R (R Z1127 u82 82) u94 94),Z6723,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2224,(R Z7590 u28 28),Z2224,Z2224⟩,Z3353,(R Z5000 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5071 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1172 71),Z6758,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2267 u12 12),(R (R Z7695 u28 28) u52 52),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3422⟩,⟨⟨Z297,Z5310,Z297,Z297⟩,⟨(R Z1604 u127 127),Z6913,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 Z2548 121),Z3725⟩,⟨⟨Z519,Z5618,Z519,Z519⟩,⟨Z1805,(R Z7129 u28 28),Z1805,Z1805⟩,(R u126 (R u117 Z2806 117) 126),(R Z4154 u84 84)⟩,⟨⟨(R u65 Z849 65),(R (R Z5778 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z2075 104),(R (R Z7398 u80 80) u82 82),(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R Z3069 u127 127),(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5138 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1228,(R Z6792 u80 80),Z1228,Z1228⟩,⟨(R u76 Z2287 76),(R Z7738 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3500⟩,⟨⟨(R u71 Z325 71),Z5468,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u1 Z1675 1),(R Z6946 u82 82),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R Z2634 u52 52),Z3780⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5662 u63 63) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1847,(R Z7161 u52 52),Z1847,Z1847⟩,Z2878,(R Z4402 u93 93)⟩,⟨⟨Z943,(R (R (R Z5837 u63 63) u109 109) u127 127),Z943,Z943⟩,⟨Z2136,(R (R Z7459 u52 52) u80 80),Z2136,Z2136⟩,(R u62 Z3182 62),(R Z4926 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5209,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6832,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u126 Z2388 126),(R Z7763 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3596⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5526 u93 93),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1734,Z7003,Z1734,Z1734⟩,Z2693,Z3862⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5695,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1893,Z7223,Z1893,Z1893⟩,(R u104 Z2924 104),Z4494⟩,⟨⟨(R Z1070 u93 93),Z6079,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2188 u122 122),(R (R Z7537 u52 52) u82 82),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3318,(R Z4981 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5251,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u76 Z1430 76),Z6860,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2475 u40 40) u64 64),Z7812,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3654⟩,⟨⟨(R u76 Z470 76),Z5592,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1759,Z7050,Z1759,Z1759⟩,(R u117 Z2761 117),Z3967⟩,⟨⟨(R u71 Z746 71),Z5740,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1963 104),Z7268,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u62 (R u57 Z2966 57) 62),Z4594⟩,⟨⟨(R u7 Z1135 7),(R Z6729 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2238,(R (R Z7595 u28 28) u52 52),Z2238,Z2238⟩,Z3372,(R (R Z5004 u14 14) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5105 u84 84) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1183,(R Z6764 u80 80),Z1183,Z1183⟩,⟨(R u76 Z2272 76),Z7708,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3428⟩,⟨⟨(R u7 Z308 7),Z5431,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6922 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2566,Z3738⟩,⟨⟨Z545,Z5635,Z545,Z545⟩,⟨(R Z1816 u103 103),Z7138,(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u126 Z2813 126),(R Z4182 u84 84)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R Z2079 u103 103) 104),(R Z7415 u80 80),(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4726 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1232,(R (R Z6804 u52 52) u82 82),Z1232,Z1232⟩,⟨Z2310,(R Z7742 u28 28),Z2310,Z2310⟩,Z3517⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z5480 u63 63) u127 127),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u65 Z1695 65),Z6964,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2645,Z3824⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5666,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1852,(R Z7172 u52 52),Z1852,Z1852⟩,(R (R (R Z2904 u40 40) u52 52) u64 64),Z4423⟩,⟨⟨(R Z967 u84 84),(R (R Z5851 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2159,(R (R Z7472 u52 52) u80 80),Z2159,Z2159⟩,(R u126 Z3201 126),(R (R (R Z4936 u14 14) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5225 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1355,(R Z6837 u52 52),Z1355,Z1355⟩,⟨(R u126 Z2394 126),(R Z7767 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3617⟩,⟨⟨(R u65 Z415 65),(R Z5537 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1743,Z7016,Z1743,Z1743⟩,Z2698,Z3868⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5707 u63 63) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1924,Z7241,Z1924,Z1924⟩,(R u57 Z2940 57),(R Z4523 u109 109)⟩,⟨⟨Z1082,(R Z6537 u28 28),Z1082,Z1082⟩,⟨Z2198,(R Z7561 u82 82),Z2198,Z2198⟩,Z3322,(R Z4985 u14 14)⟩⟩,⟨⟨⟨Z247,Z5265,Z247,Z247⟩,⟨Z1461,(R Z6867 u52 52),Z1461,Z1461⟩,⟨(R u104 Z2488 104),Z7819,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3663⟩,⟨⟨(R u76 Z479 76),Z5599,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1763,(R Z7079 u80 80),Z1763,Z1763⟩,(R (R u117 Z2769 117) u125 125),(R (R Z4090 u14 14) u109 109)⟩,⟨⟨(R Z754 u80 80),Z5750,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1969,Z7274,Z1969,Z1969⟩,(R u57 Z3020 57),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R u7 Z1143 7),Z6735,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,(R Z7610 u52 52),Z2242,Z2242⟩,Z3378,(R (R (R Z5020 u14 14) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5120 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1197,(R Z6782 u80 80),Z1197,Z1197⟩,⟨Z2276,Z7715,Z2276,Z2276⟩,Z3445⟩,⟨⟨(R u7 Z314 7),(R (R Z5442 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6926,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R Z2586 u52 52),Z3757⟩,⟨⟨(R u76 Z580 76),(R (R Z5646 u63 63) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1822,Z7149,Z1822,Z1822⟩,Z2825,Z4218⟩,⟨⟨Z917,Z5805,Z917,Z917⟩,⟨(R u57 Z2089 57),(R Z7437 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3118 u122 122),(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1248 57),Z6812,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2348,(R Z7747 u28 28),Z2348,Z2348⟩,Z3531⟩,⟨⟨(R u7 Z339 7),(R (R Z5498 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1703 65),Z6976,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2656,Z3830⟩,⟨⟨(R Z646 u93 93),Z5673,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u104 Z1857 104),(R Z7195 u80 80),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u104 Z2912 104),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z973,(R (R Z5862 u63 63) u127 127),Z973,Z973⟩,⟨Z2173,(R Z7497 u82 82),Z2173,Z2173⟩,(R u126 Z3301 126),(R (R (R Z4965 u14 14) u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5236,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1364 u28 28),(R Z6844 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2426 u63 63),(R Z7774 u52 52),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3635⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1750,Z7023,Z1750,Z1750⟩,Z2706,Z3876⟩,⟨⟨(R u7 Z713 7),Z5714,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1950 u40 40),(R Z7250 u28 28),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u57 Z2948 57),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨Z1105,(R Z6716 u80 80),Z1105,Z1105⟩,⟨Z2217,Z7584,Z2217,Z2217⟩,Z3337,(R Z4992 u14 14)⟩⟩,⟨⟨⟨Z284,(R (R Z5284 u63 63) u127 127),Z284,Z284⟩,⟨(R u62 Z1504 62),(R Z6881 u52 52),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2507,(R Z7830 u52 52),Z2507,Z2507⟩,Z3672⟩,⟨⟨(R u90 Z483 90),Z5606,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1768,Z7100,Z1768,Z1768⟩,(R u62 Z2783 62),(R (R (R Z4118 u14 14) u63 63) u127 127)⟩,⟨⟨(R Z783 u12 12),Z5755,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u7 Z1993 7),(R Z7288 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3033 57),(R (R (R Z4647 u63 63) u109 109) u127 127)⟩,⟨⟨(R u7 Z1149 7),Z6742,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2247,(R Z7616 u52 52),Z2247,Z2247⟩,Z3385,(R Z5037 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5056 u14 14) u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1167 71),(R Z6754 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2256,(R Z7690 u28 28),Z2256,Z2256⟩,Z3413⟩,⟨⟨Z294,Z5300,Z294,Z294⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6899 u52 52),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u121 Z2542 121),Z3713⟩,⟨⟨(R Z514 u12 12),Z5614,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1788,Z7121,Z1788,Z1788⟩,(R u62 Z2792 62),(R Z4138 u84 84)⟩,⟨⟨(R u1 Z823 1),Z5772,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z2068 104),Z7370,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u121 Z3058 121),Z4674⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5128 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1217,(R Z6789 u80 80),Z1217,Z1217⟩,⟨(R u76 Z2283 76),(R Z7734 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3472⟩,⟨⟨(R u71 Z319 71),Z5457,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u1 Z1666 1),(R Z6935 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2612 u82 82) u122 122),Z3763⟩,⟨⟨(R u76 Z588 76),Z5656,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z7156 u52 52),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,(R u117 Z2855 117),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z932,(R (R (R Z5827 u63 63) u109 109) u127 127),Z932,Z932⟩,⟨(R u121 Z2123 121),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4923 u14 14) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5190 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1277 121),(R Z6829 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2362 62),(R Z7753 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3579⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5511 u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1724,(R Z6992 u28 28),Z1724,Z1724⟩,Z2663,Z3859⟩,⟨⟨Z685,(R (R (R Z5686 u63 63) u109 109) u127 127),Z685,Z685⟩,⟨Z1868,(R Z7217 u28 28),Z1868,Z1868⟩,(R u104 Z2921 104),Z4478⟩,⟨⟨(R Z1046 u53 53),Z6055,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2185 u122 122),(R (R Z7522 u28 28) u82 82),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u126 Z3306 126),(R (R (R (R Z4978 u14 14) u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5242,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z6856,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z7794 u52 52),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3647⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R (R Z5586 u63 63) u93 93) u127 127),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1756,Z7035,Z1756,Z1756⟩,(R Z2717 u84 84),(R Z3899 u14 14)⟩,⟨⟨(R u7 Z723 7),Z5733,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1957,(R Z7263 u52 52),Z1957,Z1957⟩,(R u121 Z2962 121),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R (R Z1128 u82 82) u94 94),Z6724,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2233,(R Z7591 u28 28),Z2233,Z2233⟩,Z3355,(R (R (R Z5001 u14 14) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1174 71),Z6760,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2269,(R Z7703 u52 52),Z2269,Z2269⟩,Z3424⟩,⟨⟨(R u7 Z302 7),(R (R Z5312 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6914,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u121 (R u117 Z2550 117) 121),Z3729⟩,⟨⟨(R u76 Z526 76),(R (R Z5624 u63 63) u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1813 u103 103),(R Z7130 u28 28),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u126 (R u117 Z2807 117) 126),(R Z4162 u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R Z5782 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z2076 104),(R (R Z7400 u80 80) u82 82),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3071,Z4702⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5141 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1229 u84 84),(R (R Z6796 u28 28) u82 82),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2288 76),(R (R Z7739 u28 28) u52 52),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3501⟩,⟨⟨(R u71 Z327 71),(R (R Z5472 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1689 65),(R Z6948 u82 82),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2637 u52 52),Z3782⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5663,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u104 Z1849 104),Z7167,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R (R (R Z2899 u40 40) u52 52) u64 64),(R Z4410 u93 93)⟩,⟨⟨Z958,Z5841,Z958,Z958⟩,⟨Z2145,(R Z7465 u80 80),Z2145,Z2145⟩,(R u62 Z3191 62),(R Z4927 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5215,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z6833,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u126 Z2390 126),(R (R Z7764 u28 28) u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3613⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1735,Z7006,Z1735,Z1735⟩,Z2694,Z3863⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5697 u63 63) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1894 u53 53),(R Z7225 u52 52),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2926,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z1076,Z6497,Z1076,Z1076⟩,⟨Z2189,(R Z7542 u82 82),Z2189,Z2189⟩,Z3319,(R Z4982 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5252,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z6861 u52 52),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7813 u52 52),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3656⟩,⟨⟨(R u90 Z472 90),Z5596,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1760,(R Z7051 u52 52),Z1760,Z1760⟩,(R u117 Z2764 117),(R (R Z4050 u14 14) u84 84)⟩,⟨⟨(R u71 Z748 71),Z5741,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 Z1965 104),Z7269,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u62 (R u57 Z2970 57) 62),Z4602⟩,⟨⟨(R u7 Z1137 7),Z6730,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2239,(R Z7596 u28 28),Z2239,Z2239⟩,Z3373,(R Z5010 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1187,(R Z6769 u28 28),Z1187,Z1187⟩,⟨Z2273,Z7709,Z2273,Z2273⟩,Z3430⟩,⟨⟨(R u7 Z309 7),Z5432,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6923,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R Z2581 u52 52),Z3752⟩,⟨⟨(R u76 Z574 76),Z5636,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1817 u103 103),(R Z7143 u52 52),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u126 Z2815 126),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z859 u82 82),Z5796,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z7416 u80 80),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4727 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5151 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1233 u84 84),Z6807,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2316,(R Z7744 u28 28),Z2316,Z2316⟩,Z3519⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1698 65),Z6965,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2646,Z3827⟩,⟨⟨Z599,Z5670,Z599,Z599⟩,⟨Z1854,Z7180,Z1854,Z1854⟩,Z2909,Z4434⟩,⟨⟨(R Z968 u84 84),(R (R Z5852 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2161,(R Z7483 u80 80),Z2161,Z2161⟩,(R u126 Z3202 126),(R (R Z4952 u14 14) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5233 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1358,(R Z6839 u28 28),Z1358,Z1358⟩,⟨Z2401,(R (R Z7768 u28 28) u52 52),Z2401,Z2401⟩,Z3619⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1744,Z7018,Z1744,Z1744⟩,Z2700,Z3873⟩,⟨⟨Z705,Z5708,Z705,Z705⟩,⟨Z1931,Z7244,Z1931,Z1931⟩,(R u57 Z2942 57),Z4530⟩,⟨⟨Z1088,(R Z6539 u28 28),Z1088,Z1088⟩,⟨Z2207,(R Z7568 u28 28),Z2207,Z2207⟩,Z3323,(R Z4986 u14 14)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z5266,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1469,(R Z6872 u52 52),Z1469,Z1469⟩,⟨(R u104 Z2491 104),(R Z7821 u52 52),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3668⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z5601,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1764,(R (R Z7080 u52 52) u80 80),Z1764,Z1764⟩,(R (R u117 Z2770 117) u125 125),(R Z4098 u14 14)⟩,⟨⟨Z778,(R (R Z5751 u63 63) u127 127),Z778,Z778⟩,⟨Z1975,Z7275,Z1975,Z1975⟩,(R u57 Z3021 57),(R (R Z4619 u63 63) u127 127)⟩,⟨⟨(R u7 Z1145 7),Z6737,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2243,Z7611,Z2243,Z2243⟩,Z3380,(R Z5027 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5121 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1200,(R (R Z6783 u28 28) u80 80),Z1200,Z1200⟩,⟨(R u76 Z2277 76),(R Z7716 u52 52),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3446⟩,⟨⟨(R u7 Z315 7),Z5448,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6929,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,Z2598,Z3758⟩,⟨⟨(R u76 Z581 76),Z5650,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1827,(R Z7150 u52 52),Z1827,Z1827⟩,Z2832,Z4234⟩,⟨⟨Z919,(R (R Z5806 u63 63) u127 127),Z919,Z919⟩,⟨(R u57 Z2095 57),(R (R Z7444 u28 28) u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3119 u122 122),(R (R Z4914 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6814,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u62 Z2351 62),(R Z7748 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3545⟩,⟨⟨(R u7 Z340 7),(R (R Z5502 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1704 65),Z6979,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2658,Z3833⟩,⟨⟨(R Z647 u109 109),Z5674,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1860,(R Z7198 u80 80),Z1860,Z1860⟩,(R u104 Z2914 104),Z4470⟩,⟨⟨Z976,(R (R Z5868 u63 63) u127 127),Z976,Z976⟩,⟨Z2175,(R (R Z7499 u52 52) u82 82),Z2175,Z2175⟩,(R u126 Z3302 126),(R (R Z4966 u14 14) u93 93)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5237,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1368,(R Z6845 u28 28),Z1368,Z1368⟩,⟨Z2434,Z7778,Z2434,Z2434⟩,Z3637⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1752,Z7024,Z1752,Z1752⟩,Z2709,Z3877⟩,⟨⟨(R u7 Z714 7),(R (R Z5716 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u104 Z1951 104),(R Z7253 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z2955 121),Z4554⟩,⟨⟨Z1118,Z6718,Z1118,Z1118⟩,⟨Z2220,(R Z7586 u52 52),Z2220,Z2220⟩,Z3339,(R (R Z4994 u14 14) u109 109)⟩⟩,⟨⟨⟨Z287,(R (R (R Z5291 u63 63) u109 109) u127 127),Z287,Z287⟩,⟨(R u62 Z1509 62),(R Z6883 u52 52),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2509 57),(R Z7832 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3675⟩,⟨⟨Z484,(R (R Z5607 u63 63) u127 127),Z484,Z484⟩,⟨Z1770,Z7104,Z1770,Z1770⟩,(R u62 Z2786 62),(R (R (R Z4119 u14 14) u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),Z5759,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1995 7),(R Z7292 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3034 57),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨(R u71 Z1158 71),Z6745,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2248,Z7627,Z2248,Z2248⟩,Z3386,(R (R (R Z5041 u14 14) u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21139 ok21139)
