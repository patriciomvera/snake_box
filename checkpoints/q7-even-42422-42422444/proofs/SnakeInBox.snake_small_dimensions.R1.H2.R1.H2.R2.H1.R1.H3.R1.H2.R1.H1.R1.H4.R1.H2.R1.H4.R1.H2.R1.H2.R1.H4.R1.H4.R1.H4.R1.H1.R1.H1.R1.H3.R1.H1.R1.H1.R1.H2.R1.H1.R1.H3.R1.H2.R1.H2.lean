import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s28881 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026937272601968724) (lf 90117) (lf 90117)) (node (lf 3422904355) (lf 1026930674257133640) (lf 3422904355) (lf 3422904355)) (node (lf 58829040083011) (lf 1130525565012131902) (lf 58829040083011) (lf 58829040083011)) (lf 140753663525040)) (node (node (lf 221195) (lf 1026906483659030556) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 1130491476527284232) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151123) (lf 720650712538939400) (lf 5839151123) (lf 5839151123)) (lf 3195139)) (node (node (lf 1543675923) (lf 131948912230452) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680279) (lf 1130514567077117972) (lf 34638307680279) (lf 34638307680279)) (node (lf 6376087639) (lf 76972793921548) (lf 6376087639) (lf 6376087639)) (lf 3350935)) (node (node (lf 85232590957989897410068490) (lf 126450682822714) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111478853827) (lf 1103475378200330276) (lf 117111478853827) (lf 117111478853827)) (lf 1071983720075411622) (lf 109960491499574))) (node (node (node (lf 1138823) (lf 1035947770391609434) (lf 1138823) (lf 1138823)) (node (lf 10773132750418740527108) (lf 1080976068808933452) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535388921869) (lf 1103512763877933126) (lf 44535388921869) (lf 44535388921869)) (lf 2056419)) (node (node (lf 112711552835717) (lf 94566053494828) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 134699301863432) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 8781505937789120135176) (lf 119311307415701) (lf 119311307415701)) (lf 3260685)) (node (node (lf 46732801122323) (lf 126450682773558) (lf 46732801122323) (lf 46732801122323)) (node (lf 32438948806682) (lf 1130507970141470742) (lf 32438948806682) (lf 32438948806682)) (node (lf 6376071201) (lf 891795194960723990) (lf 6376071201) (lf 6376071201)) (lf 3309929)) (node (node (lf 17594132365324) (lf 8053768250) (lf 17594132365324) (lf 17594132365324)) (node (lf 1630279) (lf 1130496976098770982) (lf 1630279) (lf 1630279)) (lf 13282196226605860028488) (lf 4295442443))) (node (node (node (lf 1409392645) (lf 7822194192156302082076) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1080983764853276758) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 1130534362850115672) (lf 5436465223) (lf 5436465223)) (lf 7986667575)) (node (node (lf 1302673) (lf 8486484153190006341676) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 1103472078054785036) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 5534689831825006821388) (lf 1777753) (lf 1777753)) (lf 3293463)) (node (node (lf 47832447049751) (lf 954875276826345526) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564846) (lf 1103486372645683226) (lf 1564846) (lf 1564846)) (node (lf 15504007363) (lf 7010555471708161441828) (lf 15504007363) (lf 15504007363)) (lf 1035913685531148316)) (node (node (lf 2080595991) (lf 112158239719488) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177416278150) (lf 1103478677137915946) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 62129856929895) (lf 109960223064128))) (node (node (node (lf 319495) (lf 85769960472604) (lf 319495) (lf 319495)) (node (lf 32438747504683) (lf 8855473108646722584676) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465229) (lf 630578721601978376) (lf 5436465229) (lf 5436465229)) (lf 2007229)) (node (node (lf 3288473613) (lf 116553870213172) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 1130534357749841932) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 6272586616372495335436) (lf 50033349713947) (lf 50033349713947)) (lf 3227943)) (node (node (lf 1319061) (lf 1035947767908483126) (lf 1319061) (lf 1319061)) (node (lf 6644392003) (lf 1103478676466827296) (lf 6644392003) (lf 6644392003)) (node (lf 61029942616135) (lf 8191327250706466537534) (lf 61029942616135) (lf 61029942616135)) (lf 109960223064116)) (node (node (lf 8191210140627843104918) (lf 125352379449408) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 1103492971191943216) (lf 57729259970569) (lf 57729259970569)) (lf 131957436235950) (lf 1035937874518523976)))) (node (node (node (node (lf 155659) (lf 116557561659476) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 1080973869785677896) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 134703328395332) (lf 58829979607107) (lf 58829979607107)) (lf 811091)) (node (node (lf 1269899) (lf 1026906485001322524) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 1130494775062216712) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 7010501413119470108680) (lf 14295916691) (lf 14295916691)) (lf 3293443)) (node (node (lf 3422773267) (lf 1080989262411497524) (lf 3422773267) (lf 3422773267)) (node (lf 65425170161687) (lf 134700107366420) (lf 65425170161687) (lf 65425170161687)) (node (lf 778319) (lf 8781343814799604269076) (lf 778319) (lf 778319)) (lf 3260743)) (node (node (lf 711654513434574986) (lf 954873077803057210) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907840344261) (lf 1103486373316771876) (lf 125907840344261) (lf 125907840344261)) (lf 62129454243941) (lf 116557561364534))) (node (node (node (lf 1204363) (lf 125353654567012) (lf 1204363) (lf 1204363)) (node (lf 125905692565667) (lf 116555346788436) (lf 125905692565667) (lf 125905692565667)) (node (lf 43985633099788) (lf 1130525565817438282) (lf 43985633099788) (lf 43985633099788)) (lf 9224480056518695862450)) (node (node (lf 7527046280383705464964) (lf 94566053527596) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 1130525561388253192) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 7453376393276635529224) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211535)) (node (node (lf 10182836931262867980292) (lf 109955995140150) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738356244511) (lf 137998776270870) (lf 35738356244511) (lf 35738356244511)) (node (lf 6308954144) (lf 7453205266386399789082) (lf 6308954144) (lf 6308954144)) (lf 3342703)) (node (node (lf 88521223348365) (lf 119854821228602) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687899719) (lf 1130507971215212582) (lf 56630687899719) (lf 56630687899719)) (lf 58830516477995) (lf 116557561364538))) (node (node (node (lf 4630814725) (lf 85769960456220) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 125352379449430) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 1130534363252768862) (lf 6375989323) (lf 6375989323)) (lf 8121024600)) (node (node (lf 1433739) (lf 94566053920812) (lf 1433739) (lf 1433739)) (node (lf 35737416622125) (lf 1130496974353940492) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973401673) (lf 6124985642184786214924) (lf 5973401673) (lf 5973401673)) (lf 3244315)) (node (node (lf 84023517546408279781031942) (lf 112158239719478) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819218590) (lf 1130514567479771162) (lf 12819218590) (lf 12819218590)) (node (lf 57731139018789) (lf 7453376409769309945894) (lf 57731139018789) (lf 57731139018789)) (lf 900814492802809900)) (node (node (lf 6375596055) (lf 116555346772032) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 1130514568553513002) (lf 57729259987013) (lf 57729259987013)) (lf 7584211047) (lf 125351036977163))) (node (node (node (lf 1368199) (lf 981870486714007580) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 1080990361923174502) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843418185) (lf 5682272789415183171592) (lf 62127843418185) (lf 62127843418185)) (lf 9445858999802391134396)) (node (node (lf 5435957257) (lf 7114063924) (lf 5435957257) (lf 5435957257)) (node (lf 1080961229026328720) (lf 1130491477332590612) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610245001371) (lf 7010501415318493364236) (lf 122610245001371) (lf 122610245001371)) (lf 3162411)) (node (node (lf 14563942537) (lf 1080989262411497526) (lf 14563942537) (lf 14563942537)) (node (lf 15235326147) (lf 1130511269347491872) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780391) (lf 108858631127110) (lf 65428391780391) (lf 65428391780391)) (lf 9328836660)) (node (node (lf 35736342732817) (lf 131948912394304) (lf 35736342732817) (lf 35736342732817)) (node (lf 57730333745161) (lf 1103500667773452336) (lf 57730333745161) (lf 57730333745161)) (lf 1974385) (lf 1080973871060746312)))) (node (node (node (node (lf 548883) (lf 9329000534) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 1026932871938097228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416455883) (lf 134703328591940) (lf 120410416455883) (lf 120410416455883)) (lf 2023669)) (node (node (lf 42334217805837) (lf 1080949680529866780) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 1130500272620437512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 46734814781461) (lf 747672310303211528) (lf 46734814781461) (lf 46734814781461)) (lf 3211529)) (node (node (lf 10403111059) (lf 131949449314356) (lf 10403111059) (lf 10403111059)) (node (lf 531454995955236886) (lf 1130488178931875862) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 6376087631) (lf 8781370836397368541204) (lf 6376087631) (lf 6376087631)) (lf 3195211)) (node (node (lf 981871590588432522) (lf 981896874993221690) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311429) (lf 1130514568150859812) (lf 125907840311429) (lf 125907840311429)) (lf 62129454243913) (lf 125353654517814))) (node (node (node (lf 1597587) (lf 1080990363735162982) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 8486529211176512684116) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472097464516) (lf 134704670638160) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 991351)) (node (node (lf 647185) (lf 94565114052652) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 1130534357481406472) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 891787499989942280) (lf 52232775720983) (lf 52232775720983)) (lf 3326223)) (node (node (lf 117108525670547) (lf 125351036977206) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592311) (lf 137998776467478) (lf 4362592311) (lf 4362592311)) (node (lf 6913040483) (lf 999883785980477466) (lf 6913040483) (lf 6913040483)) (lf 85771235328007)) (node (node (lf 8117414157133615939724) (lf 1080990361923141690) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821735768226848774) (lf 137999850012710) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 58830449360938) (lf 125353654517818))) (node (node (node (lf 11074117765) (lf 918820090991263772) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 8053932118) (lf 11879637129) (lf 11879637129)) (node (lf 7449862223) (lf 5682227753418909384712) (lf 7449862223) (lf 7449862223)) (lf 2056413)) (node (node (lf 1695879) (lf 5771804724) (lf 1695879) (lf 1695879)) (node (lf 62126769446929) (lf 1130512367516958732) (lf 62126769446929) (lf 62126769446929)) (node (lf 8120901717) (lf 7231790286609372577804) (lf 8120901717) (lf 8120901717)) (lf 3211553)) (node (node (lf 10134659209) (lf 116555346772022) (lf 10134659209) (lf 10134659209)) (node (lf 4362584096) (lf 1130525562596212762) (lf 4362584096) (lf 4362584096)) (node (lf 57181383196708) (lf 91266445082662) (lf 57181383196708) (lf 57181383196708)) (lf 1035922481624170540)) (node (node (lf 12819112095) (lf 8053768256) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453641) (lf 1130525563669954602) (lf 44535120453641) (lf 44535120453641)) (lf 7449960527) (lf 8053587975))) (node (node (node (lf 9740205138888510980100) (lf 85769021030428) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 1103458883646619656) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436416017) (lf 675614716265152520) (lf 5436416017) (lf 5436416017)) (lf 7449862207)) (node (node (lf 9731940489) (lf 109959216431156) (lf 9731940489) (lf 9731940489)) (node (lf 3557187603) (lf 1130496974890811412) (lf 3557187603) (lf 3557187603)) (node (lf 9224362949183415074970) (lf 7453250294686092181516) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309867)) (node (node (lf 1269787) (lf 131948912394294) (lf 1269787) (lf 1269787)) (node (lf 46734412128323) (lf 137999447359520) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407143526567) (lf 999917870841004112) (lf 131407143526567) (lf 131407143526567)) (lf 9329000500)) (node (node (lf 10805829789) (lf 918844283200045128) (lf 10805829789) (lf 10805829789)) (node (lf 118760746303684) (lf 1103512762401538096) (lf 118760746303684) (lf 118760746303684)) (lf 62129454063665) (lf 112159514869836)))) (node (node (node (node (lf 1138821) (lf 9060679766) (lf 1138821) (lf 1138821)) (node (lf 55528894275619) (lf 8855464088253328293964) (lf 55528894275619) (lf 55528894275619)) (node (lf 981896882577490058) (lf 138001997496390) (lf 981896882577490058) (lf 981896882577490058)) (lf 2007219)) (node (node (lf 81000834017453136398098442) (lf 954857684640120876) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709976289488437388) (lf 1103490769484300296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 46734747664404) (lf 7305676339897124077576) (lf 46734747664404) (lf 46734747664404)) (lf 3326217)) (node (node (lf 14161240211) (lf 116553870164022) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 1130496975025029142) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610177917086) (lf 891794095449096212) (lf 122610177917086) (lf 122610177917086)) (lf 3318163)) (node (node (lf 15944730714125) (lf 116554004594746) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 1103503965503078436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66527500738633) (lf 9329000502))) (node (node (node (lf 872488965) (lf 8053932039) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 1035944470581657684) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854107422429315212) (lf 134706147213392) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974951)) (node (node (lf 647215) (lf 918828890037256236) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 1103466580496564236) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 999873890375827464) (lf 52232641372183) (lf 52232641372183)) (lf 3162391)) (node (node (lf 117108525670533) (lf 8053588022) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228341807) (lf 1130493676758532122) (lf 4228341807) (lf 4228341807)) (node (lf 7181492323) (lf 999887084515360800) (lf 7181492323) (lf 7181492323)) (lf 918820095219302428)) (node (node (lf 2214846491) (lf 131949449314362) (lf 2214846491) (lf 2214846491)) (node (lf 127007486173379) (lf 1130525563401519142) (lf 127007486173379) (lf 127007486173379)) (lf 15906676941) (lf 131950724382778))) (node (node (node (lf 13221798021) (lf 1026906483658768412) (lf 13221798021) (lf 13221798021)) (node (lf 1351817) (lf 8855473103149164445786) (lf 1351817) (lf 1351817)) (node (lf 14966972615) (lf 6272523563778688778248) (lf 14966972615) (lf 14966972615)) (lf 2105565)) (node (node (lf 7600842271574581133446) (lf 8053506100) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124835161333678096) (lf 1130525561656688652) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14564360392) (lf 7969660049559096819724) (lf 14564360392) (lf 14564360392)) (lf 3195173)) (node (node (lf 14563942551) (lf 125351037157430) (lf 14563942551) (lf 14563942551)) (node (lf 5033730115) (lf 1130493677161185312) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 792726999885283370) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3624304647)) (node (node (lf 14966579355) (lf 1080983764853276736) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874309) (lf 1130507971886301232) (lf 57729796874309) (lf 57729796874309)) (lf 110620845065368920025317422) (lf 954873081225707592))) (node (node (node (lf 13490069641) (lf 954848888681562140) (lf 13490069641) (lf 13490069641)) (node (lf 1417261) (lf 1103464381204840456) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 7010456377123196321800) (lf 6107603027) (lf 6107603027)) (lf 7382745150)) (node (node (lf 11879456905) (lf 1035944469373550644) (lf 11879456905) (lf 11879456905)) (node (lf 3557179412) (lf 1130507970007253012) (lf 3557179412) (lf 3557179412)) (node (lf 14832804045) (lf 792710507210866700) (lf 14832804045) (lf 14832804045)) (lf 3309873)) (node (node (lf 50031738707987) (lf 116553870213178) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042054213) (lf 134700912672800) (lf 55531042054213) (lf 55531042054213)) (lf 131407143297191) (lf 9329115188)) (node (node (lf 2617548835) (lf 981894675970048072) (lf 2617548835) (lf 2617548835)) (node (lf 118760746287240) (lf 1130514569895690302) (lf 118760746287240) (lf 118760746287240)) (lf 1153054011731837104) (lf 1080976070084001868))))) (node (node (node (node (node (lf 155653) (lf 1035944471856726100) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 1035937872572366920) (lf 6644129827) (lf 6644129827)) (node (lf 58829979623499) (lf 138001460822078) (lf 58829979623499) (lf 58829979623499)) (lf 974947)) (node (node (lf 352267) (lf 85769960734748) (lf 352267) (lf 352267)) (node (lf 26391299309580) (lf 1103472077786349576) (lf 26391299309580) (lf 26391299309580)) (node (lf 6107586627) (lf 720650714149552136) (lf 6107586627) (lf 6107586627)) (lf 3227907)) (node (node (lf 1812111379) (lf 8053768244) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 134700107169812) (lf 30239992635415) (lf 30239992635415)) (node (lf 778331) (lf 6272586620770541846548) (lf 778331) (lf 778331)) (lf 3162439)) (node (node (lf 120407194837147) (lf 7114063930) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907840311491) (lf 1130496975964553252) (lf 125907840311491) (lf 125907840311491)) (lf 1108012517094375590) (lf 112159514787894))) (node (node (node (lf 1204359) (lf 119856096428122) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 981901273039814740) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336231399437) (lf 1130534361642156102) (lf 42336231399437) (lf 42336231399437)) (lf 1859795)) (node (node (lf 112711552966797) (lf 94562295431212) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 137997836746760) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 7305793433487435923464) (lf 121510330671253) (lf 121510330671253)) (lf 3293453)) (node (node (lf 29139004465157) (lf 7114014774) (lf 29139004465157) (lf 29139004465157)) (node (lf 12684992669) (lf 1130511268676403222) (lf 12684992669) (lf 12684992669)) (node (lf 6376005665) (lf 82470352060438) (lf 6376005665) (lf 6376005665)) (lf 3342697)) (node (node (lf 88521223397525) (lf 1035947767908483130) (lf 88521223397525) (lf 88521223397525)) (node (lf 47833655337027) (lf 1103478676869480486) (lf 47833655337027) (lf 47833655337027)) (lf 61030076801099) (lf 109960223064122))) (node (node (node (lf 2483134469) (lf 774704903586414620) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 119854821228630) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 134705073422430) (lf 6376005711) (lf 6376005711)) (lf 66528440295513)) (node (node (lf 1433745) (lf 981879284820557868) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 1130493675819008012) (lf 16040583343) (lf 16040583343)) (node (lf 5973401685) (lf 5682263784414951669772) (lf 5973401685) (lf 5973401685)) (lf 3326231)) (node (node (lf 10256632915856606773254) (lf 981896874993221686) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564830) (lf 1130507970409906202) (lf 1564830) (lf 1564830)) (node (lf 15504007331) (lf 792723701350400036) (lf 15504007331) (lf 15504007331)) (lf 85771235967004)) (node (node (lf 4228112411) (lf 116554004594752) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177349128326) (lf 1130500274902138922) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7584211051) (lf 109960491499584))) (node (node (node (lf 581639) (lf 85766202408988) (lf 581639) (lf 581639)) (node (lf 58826892337187) (lf 1035953266674679908) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436465225) (lf 7305577260705321746440) (lf 5436465225) (lf 5436465225)) (lf 1941725)) (node (node (lf 5435957261) (lf 5771886644) (lf 5435957261) (lf 5435957261)) (node (lf 16174686381) (lf 1103464382010146836) (lf 16174686381) (lf 16174686381)) (node (lf 51683154083914) (lf 7453178237092054122508) (lf 51683154083914) (lf 51683154083914)) (lf 3260711)) (node (node (lf 1220745) (lf 119854821228598) (lf 1220745) (lf 1220745)) (node (lf 13356277955) (lf 1130500274231050272) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 107759119499332) (lf 61029942616103) (lf 61029942616103)) (lf 109960491499572)) (node (node (lf 1318945) (lf 126450951569472) (lf 1318945) (lf 1318945)) (node (lf 57730333810761) (lf 1130514568956166192) (lf 57730333810761) (lf 57730333810761)) (lf 1080995317645164718) (lf 1035937874786959432)))) (node (node (node (node (lf 286731) (lf 119856096297046) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 954875276960628812) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 138001863278660) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 811059)) (node (node (lf 1400971) (lf 1035913683316555804) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 1103475376321282056) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 6272640657369000624136) (lf 14698569923) (lf 14698569923)) (lf 3318163)) (node (node (lf 5570256915) (lf 125352379449396) (lf 5570256915) (lf 5570256915)) (node (lf 65424633159703) (lf 137998642249748) (lf 65424633159703) (lf 65424633159703)) (node (lf 778271) (lf 6272613642368306118676) (lf 778271) (lf 778271)) (lf 3293511)) (node (node (lf 8043492070650799079562) (lf 109956934729786) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377215173) (lf 1130507971080994852) (lf 125908377215173) (lf 125908377215173)) (lf 66527500755045) (lf 119856096297014))) (node (node (node (lf 1335435) (lf 1080989264223535204) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 1080980466318360660) (lf 11611185285) (lf 11611185285)) (node (lf 42336164282380) (lf 134703731245130) (lf 42336164282380) (lf 42336164282380)) (lf 2007269)) (node (node (lf 7527046286980976582794) (lf 954857684640202796) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 134699302060040) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 891787498379329544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244303)) (node (node (lf 10182981046450943836164) (lf 112155286831158) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362592315) (lf 1103500666028621846) (lf 4362592315) (lf 4362592315)) (node (lf 6308888608) (lf 7010555466210603302938) (lf 6308888608) (lf 6308888608)) (lf 3252619)) (node (node (lf 6936696433977169445004) (lf 125351439925306) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98530627489893313900199942) (lf 1130512369261789222) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 60480320979018) (lf 9328836666))) (node (node (node (lf 9463472261) (lf 85765799723036) (lf 9463472261) (lf 9463472261)) (node (lf 1368229) (lf 1080990361923141718) (lf 1368229) (lf 1368229)) (node (lf 7449731147) (lf 134706147213416) (lf 7449731147) (lf 7449731147)) (lf 2056411)) (node (node (lf 1695883) (lf 1080958476622889004) (lf 1695883) (lf 1695883)) (node (lf 62126769446959) (lf 1103478675124649996) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120901719) (lf 6272559594774731063308) (lf 8120901719) (lf 8120901719)) (lf 3277083)) (node (node (lf 10671546515) (lf 116554004594742) (lf 10671546515) (lf 10671546515)) (node (lf 35738356162593) (lf 137999044706330) (lf 35738356162593) (lf 35738356162593)) (node (lf 57181383442500) (lf 909818389563260966) (lf 57181383442500) (lf 57181383442500)) (lf 954857688331354156)) (node (node (lf 6375858207) (lf 116556286296128) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 134701583564842) (lf 40136939708425) (lf 40136939708425)) (lf 7584211023) (lf 125353654517824))) (node (node (node (lf 1630343) (lf 85769960505372) (lf 1630343) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 126451891126374) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7583965261) (lf 7010438362724686807048) (lf 7583965261) (lf 7583965261)) (lf 7986864223)) (node (node (lf 3288604689) (lf 8053588020) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 1103472078591655956) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029675210) (lf 738667310071709708) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195179)) (node (node (lf 1777825) (lf 125352379449398) (lf 1777825) (lf 1777825)) (node (lf 13624729795) (lf 1130512368859136032) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 972886378143219782) (lf 61029808136231) (lf 61029808136231)) (lf 119856096297012)) (node (node (lf 4362346525) (lf 8053932096) (lf 4362346525) (lf 4362346525)) (node (lf 119310502125765) (lf 1130525564072607792) (lf 119310502125765) (lf 119310502125765)) (lf 62129856913489) (lf 109960223457352)))) (node (node (node (node (lf 548899) (lf 131948912230411) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 1080976068271849548) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 1130534361507938372) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056437)) (node (node (lf 80999653353768227677749252) (lf 94561624293420) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 1103486371437723656) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972254741) (lf 8781397851398063046664) (lf 48933972254741) (lf 48933972254741)) (lf 3227913)) (node (node (lf 12013723795) (lf 4295442486) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115755) (lf 1130491477466808342) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967062734) (lf 6494019607249497178132) (lf 14967062734) (lf 14967062734)) (lf 3178833)) (node (node (lf 1286173) (lf 1035940071326974010) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 134701180911652) (lf 125908377182341) (lf 125908377182341)) (lf 66527500755017) (lf 126450682740743))) (node (node (node (lf 1597603) (lf 126451891093515) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 8855464092651374805076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990904631520952460) (lf 138003608223824) (lf 990904631520952460) (lf 990904631520952460)) (lf 8121147495)) (node (node (lf 385035) (lf 94566053576748) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 1103463281961631756) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 8781541966586139164680) (lf 48934106488855) (lf 48934106488855)) (lf 3178773)) (node (node (lf 10537312389) (lf 126450682822710) (lf 10537312389) (lf 10537312389)) (node (lf 4362592303) (lf 1130534358420930582) (lf 4362592303) (lf 4362592303)) (node (lf 7181475939) (lf 8191327230915257237530) (lf 7181475939) (lf 7181475939)) (lf 774704907143184412)) (node (node (lf 8117414155484147122316) (lf 126451891093562) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768159698950) (lf 1103500667102363686) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175177957) (lf 126453166161978))) (node (node (node (lf 13221601413) (lf 954848888547098652) (lf 13221601413) (lf 13221601413)) (node (lf 1368201) (lf 131949449314390) (lf 1368201) (lf 1368201)) (node (lf 13893198023) (lf 5903588682303826657288) (lf 13893198023) (lf 13893198023)) (lf 2056381)) (node (node (lf 1433759) (lf 125351036895284) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 1130514566540247052) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426865737) (lf 7305577262904345001996) (lf 66526426865737) (lf 66526426865737)) (lf 3244321)) (node (node (lf 1237141) (lf 1080980466318344246) (lf 1237141) (lf 1237141)) (node (lf 4362469408) (lf 137999044902938) (lf 4362469408) (lf 4362469408)) (node (lf 125909316706469) (lf 8191327237512327004198) (lf 125909316706469) (lf 125909316706469)) (lf 94567328989228)) (node (node (lf 14966595743) (lf 1026940568519524416) (lf 14966595743) (lf 14966595743)) (node (lf 57730333745223) (lf 134701583761450) (lf 57730333745223) (lf 57730333745223)) (lf 7449960495) (lf 9060679744))) (node (node (node (lf 9740205138888510980100) (lf 85769960554524) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95669055742090) (lf 1130480481410842632) (lf 95669055742090) (lf 95669055742090)) (node (lf 101553901283135817486237712) (lf 675614717875765256) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7919747166)) (node (node (lf 10805715085) (lf 112158239719476) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 1103478675661520916) (lf 3959873587) (lf 3959873587)) (node (lf 14832853205) (lf 765688909446594572) (lf 14832853205) (lf 14832853205)) (lf 3178801)) (node (node (lf 50029725442067) (lf 8053932086) (lf 50029725442067) (lf 50029725442067)) (node (lf 55530505150531) (lf 1103500666699710496) (lf 55530505150531) (lf 55530505150531)) (node (lf 127008828350631) (lf 118754235842640) (lf 127008828350631) (lf 127008828350631)) (lf 131950724382772)) (node (node (lf 10805813393) (lf 954873077937373256) (lf 10805813393) (lf 10805813393)) (node (lf 110514207752328) (lf 1130534360165761072) (lf 110514207752328) (lf 110514207752328)) (lf 62129789599792) (lf 981896878281670732)))) (node (node (node (node (lf 1204357) (lf 8053768203) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 1026932873280389196) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982089117834) (lf 1130525565549002822) (lf 981897982089117834) (lf 981897982089117834)) (lf 2056439)) (node (node (lf 95117487743109) (lf 94563771793452) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 1130512367248523272) (lf 1433647) (lf 1433647)) (node (lf 48384216432660) (lf 7453250292487068925960) (lf 48384216432660) (lf 48384216432660)) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 5771837494) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34088820293674) (lf 1103478675795738646) (lf 34088820293674) (lf 34088820293674)) (node (lf 14966964382) (lf 891794097059708948) (lf 14966964382) (lf 14966964382)) (lf 3178857)) (node (node (lf 18143888187405) (lf 116556286296122) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670170696942895236) (lf 1130525563267301412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66528037642313) (lf 131950724382774))) (node (node (node (lf 1409359877) (lf 9329115242) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 1080980466855444564) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1062970472097415308) (lf 138004682096720) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 974935)) (node (node (lf 81605370723245044590002182) (lf 954857684774584364) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 1130488178260787212) (lf 12819226795) (lf 12819226795)) (node (lf 4353854988144777773126) (lf 74773770665992) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3211543)) (node (node (lf 954848892909928580) (lf 954873077803057206) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228341791) (lf 1130494776270176282) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 87967910199328) (lf 15504023779) (lf 15504023779)) (lf 954848892238331932)) (node (node (lf 2214846487) (lf 109956934729792) (lf 2214846487) (lf 2214846487)) (node (lf 927851487757353094) (lf 134701315325990) (lf 927851487757353094) (lf 927851487757353094)) (lf 15906676909) (lf 8053538823))) (node (node (node (lf 1105927) (lf 1035913683047727132) (lf 1105927) (lf 1105927)) (node (lf 1450121) (lf 1080983764853407834) (lf 1450121) (lf 1450121)) (node (lf 16040714439) (lf 6493884492663606050824) (lf 16040714439) (lf 16040714439)) (lf 2105533)) (node (node (lf 1187857) (lf 116553870164020) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 134699570495500) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 8191020978444014092300) (lf 1794139) (lf 1794139)) (lf 3309861)) (node (node (lf 1237129) (lf 126450683002934) (lf 1237129) (lf 1237129)) (node (lf 5033746499) (lf 1103473178908606496) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 8191327239711350259754) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3624304651)) (node (node (lf 12819095703) (lf 119854821228608) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 1103489672657010736) (lf 44535120437257) (lf 44535120437257)) (lf 132507192058063) (lf 954873081494143048))) (node (node (node (lf 1646729) (lf 8412670146501176623132) (lf 1646729) (lf 1646729)) (node (lf 26941055131685) (lf 1130485978969063432) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933443) (lf 7453178234893030866952) (lf 5704933443) (lf 5704933443)) (lf 2105584)) (node (node (lf 11879587985) (lf 1080980466318344244) (lf 11879587985) (lf 11879587985)) (node (lf 29140413874196) (lf 1103489670777962516) (lf 29140413874196) (lf 29140413874196)) (node (lf 14832803997) (lf 855760900383555596) (lf 14832803997) (lf 14832803997)) (lf 3326257)) (node (node (lf 85231410240267290920763402) (lf 5771886650) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 137999447556128) (lf 55531042086981) (lf 55531042086981)) (lf 135805189808295) (lf 9328607286)) (node (node (lf 2885984291) (lf 109959216545864) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 138001460625470) (lf 1663051) (lf 1663051)) (lf 132507124990128) (lf 112158239719431))))) (node (node (node (node (node (lf 286725) (lf 116557561544788) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 8855473093253559795784) (lf 11208532131) (lf 11208532131)) (node (lf 58829174300739) (lf 1130534361105285182) (lf 58829174300739) (lf 58829174300739)) (lf 974931)) (node (node (lf 614411) (lf 981870487788011548) (lf 614411) (lf 614411)) (node (lf 24741830492172) (lf 1130493675550572552) (lf 24741830492172) (lf 24741830492172)) (node (lf 14698586323) (lf 6272631650169745866760) (lf 14698586323) (lf 14698586323)) (lf 3252619)) (node (node (lf 5570207763) (lf 119854821228596) (lf 5570207763) (lf 5570207763)) (node (lf 34638307581975) (lf 137998642053140) (lf 34638307581975) (lf 34638307581975)) (node (lf 778327) (lf 7453178241490100633620) (lf 778327) (lf 778327)) (lf 3211591)) (node (node (lf 120407060603027) (lf 131948912050234) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182403) (lf 1103478676735262756) (lf 125908377182403) (lf 125908377182403)) (lf 1108016365720617126) (lf 116553870131207))) (node (node (node (lf 1335431) (lf 1080983766665396314) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 1026937269984608340) (lf 11611185315) (lf 11611185315)) (node (lf 44535388872717) (lf 134703731048522) (lf 44535388872717) (lf 44535388872717)) (lf 1859763)) (node (node (lf 6346382602072256233604) (lf 981879282807029804) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1103500665089097736) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 882780299124572168) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326221)) (node (node (lf 46732801187861) (lf 131948912001078) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 1130512368188047382) (lf 1564735) (lf 1564735)) (node (lf 5973352481) (lf 8191327228716233981974) (lf 5973352481) (lf 5973352481)) (lf 3285391)) (node (node (lf 88521223397517) (lf 119853881704506) (lf 88521223397517) (lf 88521223397517)) (node (lf 56629748359235) (lf 1130500274633703462) (lf 56629748359235) (lf 56629748359235)) (lf 61030076801067) (lf 109960491499578))) (node (node (node (lf 2483200005) (lf 774704905868115996) (lf 2483200005) (lf 2483200005)) (node (lf 15503581351) (lf 125351439925334) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 138003608305758) (lf 7449747535) (lf 7449747535)) (lf 8121139304)) (node (node (lf 1695889) (lf 1026915281094344748) (lf 1695889) (lf 1695889)) (node (lf 8781505959783715651750) (lf 1130494775330652172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106603593) (lf 5903624713299868942348) (lf 48934106603593) (lf 48934106603593)) (lf 3162395)) (node (node (lf 10256777031044682629126) (lf 1026932871938015286) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819218590) (lf 1130511268944838682) (lf 12819218590) (lf 12819218590)) (node (lf 1876069) (lf 90166933454884) (lf 1876069) (lf 1876069)) (lf 1080949681804935196)) (node (node (lf 6375596059) (lf 1026937269984591936) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 1130507971483648042) (lf 1646665) (lf 1646665)) (lf 62129856929871) (lf 112159514787904))) (node (node (node (lf 1122439) (lf 900805692213379100) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 125352379498596) (lf 58827831877675) (lf 58827831877675)) (node (lf 7583965263) (lf 666607517010395144) (lf 7583965263) (lf 7583965263)) (lf 1941693)) (node (node (lf 2214731785) (lf 125351036977204) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833297) (lf 1130485979774369812) (lf 132503030833297) (lf 132503030833297)) (node (lf 51683154083866) (lf 6272613637970259607564) (lf 51683154083866) (lf 51683154083866)) (lf 3309863)) (node (node (lf 1777813) (lf 1035953265466703926) (lf 1777813) (lf 1777813)) (node (lf 13624713411) (lf 1103486373048336416) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 8781560015069509140550) (lf 57731273252903) (lf 57731273252903)) (lf 112159514787892)) (node (node (lf 35736342749213) (lf 1080990361923141696) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933703852041) (lf 134701986218032) (lf 48933703852041) (lf 48933703852041)) (lf 131957436039342) (lf 109960223342664)))) (node (node (node (node (lf 548875) (lf 125353654517846) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 8855392030659290234956) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 1103500669115629636) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 679987)) (node (node (lf 1663115) (lf 1035913684256079900) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 1130496974085505032) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 7010510420318724866056) (lf 14698569875) (lf 14698569875)) (lf 3350935)) (node (node (lf 10134659219) (lf 1080990361923141684) (lf 10134659219) (lf 10134659219)) (node (lf 531458844581576742) (lf 1103512760522489876) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 52232909938767) (lf 7453205263087864905748) (lf 52232909938767) (lf 52232909938767)) (lf 3342663)) (node (node (lf 981871590655615114) (lf 981894675969933370) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 117111478853765) (lf 1130511269615927332) (lf 117111478853765) (lf 117111478853765)) (lf 57731273498697) (lf 125351036895239))) (node (node (node (lf 1597579) (lf 125353654681700) (lf 1597579) (lf 1597579)) (node (lf 15369347237) (lf 116556286312532) (lf 15369347237) (lf 15369347237)) (node (lf 43985633050636) (lf 138002266128458) (lf 43985633050636) (lf 43985633050636)) (lf 2007253)) (node (node (lf 7527046286980775231620) (lf 981879282807078956) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 137997836943368) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 7969885227341442498568) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3260687)) (node (node (lf 10537312403) (lf 116553870213174) (lf 10537312403) (lf 10537312403)) (node (lf 35738356211759) (lf 1103503964563554326) (lf 35738356211759) (lf 35738356211759)) (node (lf 5906235424) (lf 891797393983979546) (lf 5906235424) (lf 5906235424)) (lf 3187075)) (node (node (lf 8117288054694580748428) (lf 125352379449402) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217785703672605851654) (lf 1130514568285077542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 60480320978986) (lf 119855827861562))) (node (node (node (lf 13221568645) (lf 85766202376220) (lf 13221568645) (lf 13221568645)) (node (lf 11208532105) (lf 126451891093590) (lf 11208532105) (lf 11208532105)) (node (lf 6375989319) (lf 138004682096744) (lf 6375989319) (lf 6375989319)) (lf 2105595)) (node (node (lf 1302663) (lf 112155286749236) (lf 1302663) (lf 1302663)) (node (lf 35737416605713) (lf 1130500272888872972) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526426882121) (lf 6493920523659648335884) (lf 66526426882121) (lf 66526426882121)) (lf 3293467)) (node (node (lf 86871553228934) (lf 1026937269984591926) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738289045536) (lf 1130522264061280282) (lf 35738289045536) (lf 35738289045536)) (node (lf 57181383442468) (lf 8781559997477323096102) (lf 57181383442468) (lf 57181383442468)) (lf 94567328825388)) (node (node (lf 10805829787) (lf 125351037157440) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852103) (lf 138000118448170) (lf 48933703852103) (lf 48933703852103)) (lf 7449960551) (lf 126453166161984))) (node (node (node (lf 1122313) (lf 981870486714056732) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 1080990362460094566) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436448785) (lf 7305586267904576503816) (lf 5436448785) (lf 5436448785)) (lf 7986864191)) (node (node (lf 5436088337) (lf 954873077803057204) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 1103473178103300116) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675162) (lf 738667311682322444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244331)) (node (node (lf 1777801) (lf 126450951569462) (lf 1777801) (lf 1777801)) (node (lf 15235375299) (lf 1130514567882424352) (lf 15235375299) (lf 15235375299)) (node (lf 4353927054535982596134) (lf 999907975907491910) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 125353654517812)) (node (node (lf 4362346513) (lf 131949449314368) (lf 4362346513) (lf 4362346513)) (node (lf 110514274869385) (lf 134701986414640) (lf 110514274869385) (lf 110514274869385)) (lf 62129856913457) (lf 109960491892808)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131950724382806) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338083) (lf 112158239801420) (lf 29140078338083) (lf 29140078338083)) (node (lf 927853687049044106) (lf 1130514570432561222) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007267)) (node (node (lf 81000833945388945089052676) (lf 954857684640104492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 1130507969201946632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48384216547396) (lf 6494019600652427411464) (lf 48384216547396) (lf 48384216547396)) (lf 3260681)) (node (node (lf 14161207443) (lf 109955995090998) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115739) (lf 1130493676490096662) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610177917086) (lf 7453277320681902964756) (lf 122610177917086) (lf 122610177917086)) (lf 3244369)) (node (node (lf 18143888236565) (lf 112157300195386) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172896167502018) (lf 137999715794980) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 66528037642341) (lf 126452897726518))) (node (node (node (lf 7158066364012550996100) (lf 126453166309478) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1026937271326900308) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 16442523728) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121147479)) (node (node (lf 385055) (lf 900814491527741484) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 1130484879725854732) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470487) (lf 909801896888844296) (lf 52232641470487) (lf 52232641470487)) (lf 3195157)) (node (node (lf 14295474325) (lf 7114063926) (lf 14295474325) (lf 14295474325)) (node (lf 4362592287) (lf 1103469879971020826) (lf 4362592287) (lf 4362592287)) (node (lf 6778806339) (lf 891800692518862880) (lf 6778806339) (lf 6778806339)) (lf 85771235524636)) (node (node (lf 8117414157133615890572) (lf 131948912394298) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127007083520195) (lf 1130522264866586662) (lf 127007083520195) (lf 127007083520195)) (lf 16175177933) (lf 7114014727))) (node (node (node (lf 11074183301) (lf 85767678771228) (lf 11074183301) (lf 11074183301)) (node (lf 1450149) (lf 1026940569861783642) (lf 1450149) (lf 1450149)) (node (lf 14966972619) (lf 6051162634893771505672) (lf 14966972619) (lf 14966972619)) (lf 2105589)) (node (node (lf 1695903) (lf 126450682740788) (lf 1695903) (lf 1695903)) (node (lf 11216124826914795126800) (lf 134699570298892) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8120901705) (lf 7453151215494289850380) (lf 8120901705) (lf 8120901705)) (lf 3277089)) (node (node (lf 10805764233) (lf 116556286296118) (lf 10805764233) (lf 10805764233)) (node (lf 1597507) (lf 1130534358689366042) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260036) (lf 7010555475006696325162) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1080958477897957420)) (node (node (lf 10671579287) (lf 1035947767908483136) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 138000118644778) (lf 48933166964745) (lf 48933166964745)) (lf 7449927759) (lf 9329115200))) (node (node (node (lf 1188989884648439812) (lf 900805695434719260) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 94569476931722) (lf 1103463281693196296) (lf 94569476931722) (lf 94569476931722)) (node (lf 1728595) (lf 5903651732698609958920) (lf 1728595) (lf 1728595)) (lf 7919747134)) (node (node (lf 11879456909) (lf 116554004594740) (lf 11879456909) (lf 11879456909)) (node (lf 3959840787) (lf 1130500273425743892) (lf 3959840787) (lf 3959840787)) (node (lf 14832853197) (lf 7010555458514021908492) (lf 14832853197) (lf 14832853197)) (lf 3211569)) (node (node (lf 50031738724379) (lf 131949449314358) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 1103503965234642976) (lf 46734412161093) (lf 46734412161093)) (lf 135805726941383) (lf 8053489671)) (node (node (lf 88521290514576) (lf 8855392028460266979400) (lf 88521290514576) (lf 88521290514576)) (node (lf 972888033719779464) (lf 1130511271360757822) (lf 972888033719779464) (lf 972888033719779464)) (lf 141303419363505) (lf 1035940073810214988)))) (node (node (node (node (lf 1335429) (lf 9329115222) (lf 1335429) (lf 1335429)) (node (lf 55528357404677) (lf 8855473095452583051340) (lf 55528357404677) (lf 55528357404677)) (node (lf 1679437) (lf 134703462809670) (lf 1679437) (lf 1679437)) (lf 2023651)) (node (node (lf 112711552868493) (lf 1026915279751790636) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 1103492968507588616) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 7453340364479616499720) (lf 119311307530437) (lf 119311307530437)) (lf 3195149)) (node (node (lf 1220629) (lf 119852807700534) (lf 1220629) (lf 1220629)) (node (lf 34088820293658) (lf 1130500273559961622) (lf 34088820293658) (lf 34088820293658)) (node (lf 122610177917086) (lf 999880487445594132) (lf 122610177917086) (lf 122610177917086)) (lf 3211625)) (node (node (lf 17594132414476) (lf 119852807929914) (lf 17594132414476) (lf 17594132414476)) (node (lf 8412670172895966150788) (lf 134701181108260) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13282160193960349040712) (lf 9060679734))) (node (node (node (lf 2483101701) (lf 131950724448368) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 1026940568519524438) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 1103503968992739416) (lf 1695823) (lf 1695823)) (lf 974903)) (node (node (lf 1187979) (lf 954857687056285740) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 1103469879031496716) (lf 16040452267) (lf 16040452267)) (node (lf 4353854988144777773078) (lf 972852293282758664) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3227927)) (node (node (lf 1237015) (lf 109956934729782) (lf 1237015) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 1130496975293464602) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789635) (lf 7010528450110397169700) (lf 15369789635) (lf 15369789635)) (lf 85771235803164)) (node (node (lf 4228128799) (lf 109959216431168) (lf 4228128799) (lf 4228128799)) (node (lf 8486430125394151096454) (lf 137999850209318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906480301) (lf 8053538827))) (node (node (node (lf 73735) (lf 85769020948508) (lf 73735) (lf 73735)) (node (lf 96768164659336) (lf 119854821359706) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040845519) (lf 7010393326728413020168) (lf 16040845519) (lf 16040845519)) (lf 2007277)) (node (node (lf 1140957193) (lf 7114014772) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 137998105378828) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909905995) (lf 666609717644263436) (lf 52232909905995) (lf 52232909905995)) (lf 3162407)) (node (node (lf 14563860617) (lf 131948912230454) (lf 14563860617) (lf 14563860617)) (node (lf 5570617411) (lf 1130494776672829472) (lf 5570617411) (lf 5570617411)) (node (lf 1099008066820014244) (lf 96764003221552) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 9328607284)) (node (node (lf 14966579351) (lf 1035953265466703936) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745221) (lf 1103490772168654896) (lf 57730333745221) (lf 57730333745221)) (lf 132507192058031) (lf 109960223178824))) (node (node (node (lf 1138699) (lf 954848890963263516) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 1130488177992351752) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 6272613635771236352008) (lf 6107619411) (lf 6107619411)) (lf 3162371)) (node (node (lf 792721505079361672) (lf 116556286296116) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3557064724) (lf 1103490770289606676) (lf 3557064724) (lf 3557064724)) (node (lf 14832738461) (lf 909804095912099852) (lf 14832738461) (lf 14832738461)) (lf 3244351)) (node (node (lf 85232590831888008332066826) (lf 119852807749690) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505150469) (lf 1130534359092019232) (lf 55530505150469) (lf 55530505150469)) (lf 1108016365720846534) (lf 4295409675)) (node (node (lf 2886000675) (lf 8486529204579442917448) (lf 2886000675) (lf 2886000675)) (node (lf 58829174317131) (lf 1103500668712976446) (lf 58829174317131) (lf 58829174317131)) (lf 1153054011731837104) (lf 112159515148364))))) (node (node (node (node (node (lf 548869) (lf 1080980468130512980) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 1035937873511891016) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 1130512371275055172) (lf 58829979639883) (lf 58829979639883)) (lf 974899)) (node (node (lf 1155211) (lf 981870488727535644) (lf 1155211) (lf 1155211)) (node (lf 26391299260428) (lf 1103473177297993736) (lf 26391299260428) (lf 26391299260428)) (node (lf 14295916739) (lf 6493992579054663139336) (lf 14295916739) (lf 14295916739)) (lf 3260675)) (node (node (lf 1812127763) (lf 1035953265466703924) (lf 1812127763) (lf 1812127763)) (node (lf 65425170161703) (lf 1103500665894404116) (lf 65425170161703) (lf 65425170161703)) (node (lf 6376054815) (lf 693635711844433940) (lf 6376054815) (lf 6376054815)) (lf 3227975)) (node (node (lf 120407194820755) (lf 8053588026) (lf 120407194820755) (lf 120407194820755)) (node (lf 117111747322053) (lf 1130500274499485732) (lf 117111747322053) (lf 117111747322053)) (lf 9076870067985174806694) (lf 116553870131211))) (node (node (node (lf 1597575) (lf 119856096542810) (lf 1597575) (lf 1597575)) (node (lf 15369281699) (lf 1035944469373567060) (lf 15369281699) (lf 15369281699)) (node (lf 43985633099844) (lf 138002265931850) (lf 43985633099844) (lf 43985633099844)) (lf 1728691)) (node (node (lf 7526974222789667537028) (lf 94565114003500) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 1103503963624030216) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 882780300735184904) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162383)) (node (node (lf 46732801122309) (lf 8053538870) (lf 46732801122309) (lf 46732801122309)) (node (lf 35738356244535) (lf 1130514567211335702) (lf 35738356244535) (lf 35738356244535)) (node (lf 6308954192) (lf 6272613645666841002010) (lf 6308954192) (lf 6308954192)) (lf 3309935)) (node (node (lf 86322065875085) (lf 1080983764853276730) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 1103486373450989606) (lf 47834058006599) (lf 47834058006599)) (lf 61030076604459) (lf 112159514787898))) (node (node (node (lf 4630683653) (lf 85765531271196) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 1080989262411497558) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 1103512765488545886) (lf 5302214727) (lf 5302214727)) (lf 8121139288)) (node (node (lf 1302667) (lf 1035922480349102124) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 1103475376589717516) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 6051198665889813790732) (lf 66526426882133) (lf 66526426882133)) (lf 3195163)) (node (node (lf 10256777044239291965446) (lf 1035940071326974006) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819218590) (lf 1130512368456482842) (lf 12819218590) (lf 12819218590)) (node (lf 57731139264549) (lf 882796791798988838) (lf 57731139264549) (lf 57731139264549)) (lf 94567328546860)) (node (node (lf 4228112407) (lf 1035944469373550656) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 1130512369530224682) (lf 44535120453701) (lf 44535120453701)) (lf 62129856929839) (lf 116557561364544))) (node (node (node (lf 1237127) (lf 918820090991296540) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 1080989262948466788) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436448841) (lf 666607518621007880) (lf 5436448841) (lf 5436448841)) (lf 1810621)) (node (node (lf 3288473609) (lf 126450682822708) (lf 3288473609) (lf 3288473609)) (node (lf 16174686353) (lf 1130488178797658132) (lf 16174686353) (lf 16174686353)) (node (lf 51683154018330) (lf 7453205258689818394636) (lf 51683154018330) (lf 51683154018330)) (lf 3326247)) (node (node (lf 1319049) (lf 125351439925302) (lf 1319049) (lf 1319049)) (node (lf 14161584323) (lf 1130507970812559392) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365607) (lf 972886377069412422) (lf 61029808365607) (lf 61029808365607)) (lf 116557561364532)) (node (node (lf 4362346527) (lf 126451891093568) (lf 4362346527) (lf 4362346527)) (node (lf 57729796874249) (lf 138000521101360) (lf 57729796874249) (lf 57729796874249)) (lf 131407076245678) (lf 109960491778120)))) (node (node (node (node (lf 286739) (lf 126450683002891) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 954875279242330188) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 1130525565414785092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 64877763379250)) (node (node (lf 1155085) (lf 85769960898588) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 1103478674856214536) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1744981) (lf 7453232278088559411208) (lf 1744981) (lf 1744981)) (lf 3178761)) (node (node (lf 10403094675) (lf 126451891093556) (lf 10403094675) (lf 10403094675)) (node (lf 531458844581576726) (lf 1130534358286712852) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 6376087639) (lf 720657309608706068) (lf 6376087639) (lf 6376087639)) (lf 3162443)) (node (node (lf 981870491076804746) (lf 109959216431162) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377247941) (lf 1130512369127571492) (lf 125908377247941) (lf 125908377247941)) (lf 66528037642343) (lf 125351036895243))) (node (node (node (lf 1335443) (lf 126453166194790) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 981901275053113428) (lf 15369281669) (lf 15369281669)) (node (lf 112713566560397) (lf 1130534361910591562) (lf 112713566560397) (lf 112713566560397)) (lf 2023543)) (node (node (lf 253969) (lf 1026915279751872556) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 1103512759717183496) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 8191246156226359771144) (lf 52232775721031) (lf 52232775721031)) (lf 3293455)) (node (node (lf 14295408787) (lf 119852807749686) (lf 14295408787) (lf 14295408787)) (node (lf 35738356211743) (lf 1130525562327777302) (lf 35738356211743) (lf 35738356211743)) (node (lf 1859683) (lf 891797395594592282) (lf 1859683) (lf 1859683)) (lf 3219847)) (node (node (lf 8117414157133615939732) (lf 126450951569466) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217821732469624815622) (lf 134701315129382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 60480320782378) (lf 119856096297018))) (node (node (node (lf 10000375941) (lf 900805692213346332) (lf 10000375941) (lf 10000375941)) (node (lf 1450151) (lf 131948912394326) (lf 1450151) (lf 1450151)) (node (lf 7449731143) (lf 5460866824533992112136) (lf 7449731143) (lf 7449731143)) (lf 2056429)) (node (node (lf 1433735) (lf 116553870131252) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 1130507969470382092) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973385289) (lf 7010429357724455305228) (lf 5973385289) (lf 5973385289)) (lf 3178785)) (node (node (lf 10805764245) (lf 1035944469373550646) (lf 10805764245) (lf 10805764245)) (node (lf 4362584112) (lf 1103503964831989786) (lf 4362584112) (lf 4362584112)) (node (lf 55531914428452) (lf 999890383050244134) (lf 55531914428452) (lf 55531914428452)) (lf 1026915282369413164)) (node (node (lf 10805829783) (lf 126450683002944) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874311) (lf 1103500667370799146) (lf 57729796874311) (lf 57729796874311)) (lf 61030076833871) (lf 131950724382784))) (node (node (node (lf 1188959098322862084) (lf 1035913683047809052) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 783720904639398026) (lf 131949449314410) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7583965257) (lf 7453160220494521352200) (lf 7583965257) (lf 7583965257)) (lf 7986733119)) (node (node (lf 5436219409) (lf 1080973869248479284) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 1130494775867523092) (lf 3557187619) (lf 3557187619)) (node (lf 9224371956933029609626) (lf 7010528436916257636364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260715)) (node (node (lf 972865490509791368) (lf 1080990361923141686) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1613893) (lf 134700912476192) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 111057654382666) (lf 131407143526599) (lf 131407143526599)) (lf 126453166161972)) (node (node (lf 10625612834976808796176) (lf 8855355999663247949896) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 119310502125705) (lf 138000521297968) (lf 119310502125705) (lf 119310502125705)) (lf 62129856716849) (lf 954875280517398604)))) (node (node (node (node (lf 1106053) (lf 8053768199) (lf 1106053) (lf 1106053)) (node (lf 55528357404707) (lf 8486529206778466173004) (lf 55528357404707) (lf 55528357404707)) (node (lf 981897982156300426) (lf 134703462613062) (lf 981897982156300426) (lf 981897982156300426)) (lf 2007251)) (node (node (lf 81000834017446539126980612) (lf 94566053478444) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 1103489669972656136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48384216547348) (lf 7010528434717234380808) (lf 48384216547348) (lf 48384216547348)) (lf 3293449)) (node (node (lf 12013756563) (lf 112155286782006) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 1130494776001740822) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967062686) (lf 8781442893991406600212) (lf 14967062686) (lf 14967062686)) (lf 3342673)) (node (node (lf 18143888236557) (lf 112158239719482) (lf 18143888236557) (lf 18143888236557)) (node (lf 7822338331541218279556) (lf 1103500666968145956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129454227529) (lf 126453166161974))) (node (node (node (lf 1089541) (lf 131950724382826) (lf 1089541) (lf 1089541)) (node (lf 30239724199971) (lf 8855473099850629562452) (lf 30239724199971) (lf 30239724199971)) (node (lf 1062970472097464460) (lf 16845176912) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8121147447)) (node (node (lf 647199) (lf 918828887755554860) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 1130485979237498892) (lf 16040468655) (lf 16040468655)) (node (lf 65427317907527) (lf 972852292208951304) (lf 65427317907527) (lf 65427317907527)) (lf 3293461)) (node (node (lf 14295408773) (lf 131948912050230) (lf 14295408773) (lf 14295408773)) (node (lf 4228341815) (lf 1130491477735243802) (lf 4228341815) (lf 4228341815)) (node (lf 6778806307) (lf 891800694129475616) (lf 6778806307) (lf 6778806307)) (lf 900805696709787676)) (node (node (lf 1302559) (lf 8053932090) (lf 1302559) (lf 1302559)) (node (lf 127007486189767) (lf 1103503965637296166) (lf 127007486189767) (lf 127007486189767)) (lf 16175177901) (lf 9329000506))) (node (node (node (lf 13221666949) (lf 981870486713974812) (lf 13221666949) (lf 13221666949)) (node (lf 11879620745) (lf 1035947768177016922) (lf 11879620745) (lf 11879620745)) (node (lf 16040714443) (lf 6124949611188743929864) (lf 16040714443) (lf 16040714443)) (lf 2105581)) (node (node (lf 1695919) (lf 131948911968308) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491191824) (lf 137998105182220) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14564368585) (lf 666609716033650700) (lf 14564368585) (lf 14564368585)) (lf 3178789)) (node (node (lf 1319063) (lf 119852807929910) (lf 1319063) (lf 1319063)) (node (lf 4765294659) (lf 1103472079396962336) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260004) (lf 7453277332776530870314) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 94567329103916)) (node (node (lf 12819095707) (lf 119853881704512) (lf 12819095707) (lf 12819095707)) (node (lf 57729259986953) (lf 1130534359763107882) (lf 57729259986953) (lf 57729259986953)) (lf 7449927727) (lf 918844284475113544))) (node (node (node (lf 1188989885118226438) (lf 918820093944234012) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 95668988559498) (lf 1130484879457419272) (lf 95668988559498) (lf 95668988559498)) (node (lf 5839167571) (lf 6125012661583527231496) (lf 5839167571) (lf 5839167571)) (lf 7919616062)) (node (node (lf 10805715081) (lf 1026937269984591924) (lf 10805715081) (lf 10805715081)) (node (lf 3557179428) (lf 1103486372243030036) (lf 3557179428) (lf 3557179428)) (node (lf 14832853149) (lf 7453277316283856453644) (lf 14832853149) (lf 14832853149)) (lf 3244337)) (node (node (lf 50031738740763) (lf 109955995140154) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505183301) (lf 1130525562998865952) (lf 55530505183301) (lf 55530505183301)) (lf 135805726941351) (lf 8053489675)) (node (node (lf 1335331) (lf 954873080219074632) (lf 1335331) (lf 1335331)) (node (lf 118760746303624) (lf 1130512370872401982) (lf 118760746303624) (lf 118760746303624)) (lf 140753663541484) (lf 112159515033676)))) (node (node (node (node (lf 1597573) (lf 1035947770123173978) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 1035940072535146572) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388921925) (lf 138001997692998) (lf 44535388921925) (lf 44535388921925)) (lf 2023635)) (node (node (lf 95118293049477) (lf 1035922479140749356) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 1130514566271811592) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237829) (lf 855758702970912776) (lf 121510599237829) (lf 121510599237829)) (lf 3244301)) (node (node (lf 29139004465171) (lf 125351036928054) (lf 29139004465171) (lf 29139004465171)) (node (lf 34088820228122) (lf 1103486372377247766) (lf 34088820228122) (lf 34088820228122)) (node (lf 6376071249) (lf 81370840432660) (lf 6376071249) (lf 6376071249)) (lf 3228009)) (node (node (lf 15944663597068) (lf 125351037157434) (lf 15944663597068) (lf 15944663597068)) (node (lf 8412670172896167501956) (lf 1130534359360454692) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 13282196226605860044872) (lf 9329115190))) (node (node (node (lf 4630585349) (lf 774704901438930972) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 1035947767908483158) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465227) (lf 134704670769240) (lf 5436465227) (lf 5436465227)) (lf 7986798647)) (node (node (lf 1187975) (lf 94566053756972) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 1130491476795719692) (lf 12819226791) (lf 12819226791)) (node (lf 4353854987594686316566) (lf 999873891047030792) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 3277079)) (node (node (lf 47832446984211) (lf 109959216431158) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819218590) (lf 1130500273828397082) (lf 12819218590) (lf 12819218590)) (node (lf 15369789603) (lf 765702103586127908) (lf 15369789603) (lf 15369789603)) (lf 1026906486276390940)) (node (node (lf 6375612447) (lf 1026932871938015296) (lf 6375612447) (lf 6375612447)) (node (lf 1035937878814244998) (lf 1130534359494672422) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1957999) (lf 9329115194))) (node (node (node (lf 188423) (lf 1080949679992520732) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 1080983765390327898) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 630578719991365640) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2007261)) (node (node (lf 2214731789) (lf 8053538868) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 1103512759985618956) (lf 16174686383) (lf 16174686383)) (node (lf 52232909840411) (lf 8781316788803793485836) (lf 52232909840411) (lf 52232909840411)) (lf 3211559)) (node (node (lf 1777815) (lf 8053768246) (lf 1777815) (lf 1777815)) (node (lf 5570650179) (lf 1130496975696117792) (lf 5570650179) (lf 5570650179)) (node (lf 1892455) (lf 104460584615998) (lf 1892455) (lf 1892455)) (lf 9328656436)) (node (node (lf 14966841503) (lf 125351439925312) (lf 14966841503) (lf 14966841503)) (node (lf 48933166948361) (lf 1130512369932877872) (lf 48933166948361) (lf 48933166948361)) (lf 131957436235982) (lf 1026930675532202056))) (node (node (node (lf 106507) (lf 981870486714236956) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 1103469878763061256) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151171) (lf 7305631303900850290696) (lf 5839151171) (lf 5839151171)) (lf 3187075)) (node (node (lf 1204243) (lf 7114244148) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 1130512368053829652) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826911) (lf 999876089399083020) (lf 1826911) (lf 1826911)) (lf 3277119)) (node (node (lf 85232590957989897477251082) (lf 125351036977210) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 112713432342723) (lf 1130494776941264932) (lf 112713432342723) (lf 112713432342723)) (lf 1108016365720846502) (lf 109960223064118)) (node (node (lf 3422871587) (lf 8855464086054305038408) (lf 3422871587) (lf 3422871587)) (node (lf 50032947060803) (lf 1103503967247908926) (lf 50032947060803) (lf 50032947060803)) (lf 140753663541424) (lf 116557561380948))))))
set_option maxRecDepth 524288 in
private def p28881 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6c4c18341136a184c310861b0c9e093c12a8557124626ac1988c030b1226bc771c57f0b06116c2f242579dc6095c163892313063ba6198834e9dc7095c1a08ee317b23b9e4c18ee58662248a771c9830c9a193c167860113693b8628c8b509dbf0b642f485de9dbb18ec76dc5050ced3b66125824f171609ec5ec46b59d3e2fe2359cbf90896301218fc08904ea09cc01780d31b990c760fb827484af095c17ac337065624d2130c1cd1c39095e18e831f05ea0bcc17682610d6a0d0413c8b43152a095c5678de5164203c473c81a516ce06ec0d38af900be050c35c86bf0e5a1c9435986e31db2379c0228ba9049a2e2a12bc27f04fa2e2c12b8bd88d6b0d045a18edb16ce073470e8acf01ba1ad276dc0e50d6937960ea8de48d6b3b5c02e827900de1a3c348872d0e5e1b7435a8de717523b64567827f04fa2e2c1248bd89db3022432581a715f204a40c9818d031e030400d80a4834f022432581a69daf0224325803900762b3c57c81a7821e069c0c74ed5889a11242218e9f16913b4e0eb83449da30b0c1a24ecf81e6013a766c2ed06393b2e59e85a71691145e28b8a7c9d9318042f24ec78c42186c762c5830bcd3b0e22e85189d830d6c00a4ebf889a11247524ebd81e239e275dc2ed05ed38d671a80610d5a1b8c05d85d504813ae605d8e090dd53ab639686e895873ab45618ac89d6f192c5e48a1d178d3ad60fe856b04813ace39586e09d63050c58c4eaf81ce03845394ead850209f45c14eab8da61a4e39586929d53018474a4ea78b4e2eb2752cbad143a2eaa751c05f017638ec0a44e938c9612e47494ea181de02ea74fc64b143a306274ec0eb01ce2a0274dc9e30b92279274cc6eb1d2f390c16a4a698bda158c5344ac384f62b0a4b8c9710b9225b274ac03b00dd3a4e28c8bb89d232eb42b58c149d1f1cbc34e4ddf9bbe0b52746cbab0ac22ef260fc56b0ac6307a745c64b16762d242b58a1d168d3a2660c8e8118653a1e041806103fa398413486df1d0b1cbc3754e399c721b82741c0611cc13a0622c8e4e9cff1a9c396869a9cfb014c0544e7b81c20a0416a4e79810e012c0524e778b8626ba73ac6530ca20554739c151035d19fe01c868b00e608f434780130cfe1c0c1d64e718896113c60a468d8e1a02ec34686b08d171b74372867f0d161a3c3858e329cdf1aac05d41a983520a8c3258e31167a2f1c5e68a8d089e17bc52c89b102ee1a1605d86a70d5619fc342868f0e0e38ce71980729cdb1cac3834e6b851a09ca734c6e50e321c2a733c06100c62eaa732c23d1cc707dc13b4e6183fa08f272fc23b020e397671a86e29cb70d6c25c83b29cb315ac1d64e57805e09da72ace1d16c5394e325844b089e39465f18a1d17bd37960448de49c9f192c28e4e4d8bde17b461b4e4b8a3230ca724ca1d1835391e037800302850b5e16b80ba9c8b1a74721c72f0de9390671d80ba9c6f38dc05d4e3f8e561af24f2c9e90b9a279271ec64f0c9a17e271dc6bd1c731cac3554e378d5a38d66cd814285af1abc16b86f98d161be2719c007075938c60408083167906a607780e71545013e04381a9009d38be39686b89c5b017c01e80e51c5701bc714c0bb1bb7376c3474e278e4a1b2a5c6cb8d150a0f2c5c74e25841a09da711c55f0765388615d83489beb37d436e4e1f8382050a70ec1a51c05386e037803b161d386639686dc9c2f1cbc3634e158532384e10382769c23192c2894e0f88aa1472706c72d0e05382e2208063038a02ec35586850e0e14041d54e098e5e1aa2703c2b5068938160f780bb1bb61b3a701c64b011206326eacdd5032e021c5704e018cfe1a3c0374dff83a20d126fec23b1bf71afc39286e29bf3050c0378df78d7237d6396868e9be71cbc35a4df181ae14726f7c6c103fa08ec6f6c68b0dc937ae29985aa9bd31b9405d868b0d5d37963258de49bcf07f411d4de5822206426f1cdd9187537861698ddf817637763798ddb8e5a1a9a6ecc64b01de0b4c379867f0d4e02ec21f84411ba1375e28c8c489bab064c0ca8197161e2b84027c04f0149374e325844d089237466118a1d185d373e31c86749b9b192c6e5c0890321372622c851c868718c432243418686034c1a04dc78c5a0e1c27c84a49b8b18c433b4dc3858e0d3a6e0c4cb0c8d36fe23b84969b7b082401a4dbb8c7619da6dcc1f3026a06ba6dbc13d02dd36d60f583509b6718f433b4db180f60fda6d7c119022e18a2137c2bb04dd36b615c82709b5713e42dc838f086136a631e83310619369e23b84949b4b006c018839688270dac2094a1d811a114c1b5841a942f285c50e85890b2a287a50eca210b16287250bca1b1432163c50b4cb79b4a32dc1e78cac9b4b367c65d83d31955368e16a8da18dba1cb43794d9f87c60f346584d9d80d60eea6cdc7250d7d082e06580d100690826104820b0c51366603584530775365e2fb8601056e365622e80d89b27074c28a4d918e061cb43894413811a114c2094517953e137c55445138a2e03542894d8f89fa0c8c3344d8d8806138a6c5c2bd04e53626106826e8b5f100c2d74d878af235ea6c2c4cb09a228aa6c1c6370c8d36062438489006935fe323860705ed23be26b88ee8b8f17142e380ba9afb0bcc193831a9af7083415c82469af314046bbc47d09c526ee26584d5137535d64e884c91379) (q (ReplayFast.packedGroup 6 0x15e460c4b83839a075c02e8b8d0e061cb43478b83007a3a5c79d8b669d2f2e0c01e8b8d0e061cb43478f05039a017474b8b5f1e7703940374f2b855e2f5a74bcb8d0e0e1cac35581cd036e01740368083054e02ec0728e9d049e2d8a5c1cb8d0e0e1cac35581cd03ae06dc02e824b17062e2c5ac8083054e039405d4e3386960b62712c64d171f193c3004b8d8d723894719824b01aa031c02e806d0c962e4450e841b171e0d541b284b9171a0eaa5c1cf0504962e0a719c6b900ba075c7128e231e0a0354063864b1d2e2f2475b841b09722f541aa8e329c47035406980cd018e192c5fc8a1d08362fdc01983550972388c1234e978106389435c81cd036e0354063805d0c960a9c7168b6d143a106c5bd8b6b06aa12e4719c3d70755389678286b902e206340e681d7036e021471285a7178a2d7c157824b1c5a2e0a712c6b900ba3894719855f1cb6398c2bc824b171d398e1258b9e9c67035406980cd048e179c1028b9e9c4b021478286b9039a075c0db80d501a638cc2f380851e0a01742af8e5b0af22fdc5b58e25178d38ce6028b7d17ae38961538e2c8f430f2c1d646b99bca07645978f2703ae2c840a38b171e0a2c6415381cd162603940db805d010602ec355872b0e0e1a9c396868f1c4a0354069805d0bce15e42af8b2516620f5c7194147839a07640eb8de5036e034c02e87a1028e2c4c5908b2f01ca0aac79386b91e5602ec355872b0dc21df606980c71bce08ec7318b188d7337940eb814716420aac0e68b1301ca1e8402e8b1d06961df474b4147839a01b435c814701ca3a745b141478f4206dc0a38f39855637e279ac0d3018e379c11d8e6316bd37e602e8e470e321b9411d800f000a37e235cc7a103b206dc06980c700ba051c1558f350d72391c38c86e51bce08ec79bce6317a1391e02e86970d82391a79ac14705561e840e681b701a6017407280dd157e069c7898ae916be040472e8de69e6711446e946b98a061ae271cce39047d1ae60a387a10c963cc449741478f42075c0e681d9036e017476b8b6718020394037868f0e5a1ae428281469e63192c195891c9e5f2db450e8b6a9e5b1afc0db805d0a02051a792cb5f05122d62790c1b7018e0174325814303de03fc79247a19e4207340eb8de500ba2c4c59080e505563cb478e834b1d2e0cdc3d04e979bca073458981d716420d2c0ec8b2f1e4e06dc06980bb0d4e1cb437982d90bd23a5a796cde51e5a2adc01c81d9165e3c9c0eb8b210556073458980e5036e01740698f2b1c55380670086a69e5b37940ec8b2f1e4e075c59082ab039a2c4c07281b700ba034c79580bb0d4e1cb434781a71d2a2b92795c08300fe2c64794cf13156d3c9e3258449089a2c9c50e8b249e4307340eb80d3018e017432583051dae2d9c072806f0d1e1a44396872f0d4e1ae434e8f2101660a7c1528bd9178a0c7c789827704f22b3c01780931e4b064c0c74f2183ae07345b380e503b230040db805d0c963c8457c8101028a12e45fb8a1d17f20214791c44901753c860eb81cd16ce03940ec8c01036e01740d38acf00fe02ec78fc4490886113435a4f1d97b20c1458e4f1b820e07040418317060a05ec77f8e3f0d91382600a80bb1c121a02378c7190de1384e5c38bc30116384a78ccf1916a90a2610382889e330c5c5eb4f1788362f8a78ac7010e193c4e043828b04e51b3638c86cc9e2339fc05d4f0f8e5e3c3635480ba9e170adc2fb426181ca03745ae826115893c2608181011676379458b4f0797860c5c5ec4f0581163bb2144c08b051209d2781ceab03dd3c06349869e9dff041c0a14efd88fa14042724efb8106099a77cc32b069d1b4e02e80e5037607bc0a18e3f0da51bbe39286ee8d4b1c043524ef38e321a8a776c20d057209da772c7190d113a5e6f280d503b21794743cb2f1c4b19c45994ddb87a226ae05d87539bb601c237ac6af01751ba65a18de51641095e17682f8831b192c12b89ab06821d4c7728de51dda2f64590805f0dd22d9c07581bb031a034c06a81d918021bd45e282771c4a00cc5d4841b053e2fe404284491bbe17a42f28ef48deb03ac041829d0dea30142f285e70bd2157c6ef8e87089a2ea42bc8bf68deb114437a418d9bca3bb459086e916ce06ec02f8bd90ea6194c328864b032206340178031021e06d47798bc51d2e3be460286f5087a112c20d8bf88deb0a7404180eb0de93be65b38ef108ba3bde5fd852318013bc6326864f1d913a5e5ec8bc5053a020c07587530c96035c20d8bf91de20b045d48e8703fa157c13485df0dd617a474b4ef197b22f1414e808301d63bc46024ef39bca2c840dd80eb00be192c18f82770146035c14d82bd082e30145fc80851de3112c37acef31bbd1ba63a98eed17b2192c0e68191031a3874017810f03262b3c57c807f01c20104049869d0d361cbc39686f50dd23bc413b829b057a0b5477acc051de717bc5fd4ef1959e01fc5ec8bc5053a09a40fe81fb1752092c5c54eef84ee2f12776c2f51dd53b961a08b431dda0bd617a8ee49ddb0d047758b4293c717bc4da48a793c6229a775c2f513051d4e329864f0116021c14a87529dc701846f3823b1cc62cf24d5c257068226aa4f1c32b116126ae4d582f5058e300c1a786210c2609543278557049e186c45889df05c60b6c4f485891dc6278a4d5c8a705c6) (ReplayFast.packedGroup 6 0x1aa4396872f0d361bac19e8b19062e169c13645c7869a04fc58880811626039459081b700ba3bac7b28b330b9e3a6a1a6c0d3018e07dc0fe82771631078602e813d03ba077c590813f16222c5c0e98b1301ca078404082ab036e035406986e50dba1c6439686af0de60d3478e82d91dd617a42e385e516650d360ee813d03a62c4c072813f1622020458b81df16420aac0db805d0dca1c6435780bb0dc21cac37686a301aa034c32586210c360cf458c81fd062e09b42e88b330bce160c5948a1d087e2c9a19ec13f03ba2c4404081d31626039406980c704e63c4c13c83af156d078604082ab036e035406980c70c961df437286e10e321cac35786fd01760cf418b8b1904ee00cc20d8b27087e2ca209ec1e11e9e0d3409e83051dc6368437183051de6041c18282ab01aa034c063805d1e620c5c7af823f0476157c0fb85e704ee3d8e3388bd69ebf06dc37287190d8214140a44f39860a3ce27adc64b0896113c7974ef397d63d4477989129b4307847a7834d027a0c1477182ab00ba039c6d08f5f0dc63d6c62446e3860a1b8c7714f5b81020aac3258f6317a20c5c48e8f5b12453d8e0db80d501a6031c325827704e600cc13c841b1bc2112c6144f5f80ba0aac18280e71b423b8c040813f036e034c0638f310ce2378c78c8f5584f209ca6d0c0d501a6179c2f2855f0bd2368411f4ee3855604fc06980c71eae3b8c37287190d5e1a5c09f81b700ba2d2c5a980e908860f9c05d800100e53cc63258e5f9eaa247209ec13f06822d0c0f08f4f1dde04f40698f5d1e620d3402e8e5f1ebe30147b18f1d01ce3d927b1c0d501a617942f380c70c96188430d8583143a2fe426f897d13ae0b8c13988ad04ca2f127afc13f16860204777813d036e034c02e864b055a114474d8f1d1ebe08f437287190d5e1c2c05d8f6301ba2fe456784df1e26275c7b3c5a717893a6e156805d01ce02ec35386ab0e5a1cac37986e105b208f42f485c10abe3a6a7b2c29f01aa034c2f385e50abe17a411e8da19b420b6277fc27716bd0d360f0813f01a63bfc7ae834d168637fc59b4f5d83a6077c5b3434d81a604f40f08eff1e623d3c06a80c70682397c1a6829f054a0ab47ae8f1c9ec30ef41e28072869b3bbc02e8f61047a1b9438c870b1ec62fe4224834c9ec70354063864b143a106c5fb8355097211341d94f6181aa034c2af85e7180a3d7e2b18c02869b02040db805d0d5e02ec073834c9cbf3bbc0db805d1cbe035406980c7053e0a941568bd91ebb2f14602827305c61792798cc011bfe2dda77fcf4f03c204fc17a8f311eae1b8c77f4f5b836e0354069864b1eb608fc37287190d5e02ec20385d11852312450e8ec69eb703540698f5a9dff0c1415581b701aa034c02e8eff0e321b9411f8f5b8abe17342f38c489dff01743608efe9de7020415580d3018e017418b817517a209dc1398f1303ee09e456c823b01ba00e40498ef30dc91b8e18282ab036e01740e986e31dfd3d660fe831704f2099a371c6bf0e4a1b8c79a4f5796a2074c59b4f31860a3cc41958f558a1e246a7a7c1e1027e035406980c70c962cec5ae8dff03a62ea45dc8f4f1ea6137c5d68a1d08362eac01984b904ee2e8418b833112353d4e1988f309e9f07845ae81d31772034c6ff8ba9027e2cec06a80c70c963d3c5d082770066106c5d684df1ea3192c497833712f93d3e0f08b5d03a62ee40698dff175204fc59d864b062e25f44bdc50f12f53d363388ba883c30d040f04f479772148c5d846b980ba1ae279ec317067938a634986f680ef38a403b41e1827e078c0f04eef81a6031c0fb81fd1ddd3cb61b183ba83c304f470881e09e13039474bc05d00ed39065bf86b9807a01ba1d7c039075d1a862af85e6875f065c049426197ae0a245cf41478bce2fca09fc1b701aa034c063864b03ae07640e681470d7204fc1d7826117522ee45ae8f3b1e7a2e8418f827704f200bc019818f0836064c5d680851c820d2c7988ba51e5a3c4c3928ac50d42024a720cf3b04c207bc36986d51e121c9457786a1034e024c56243af839a03540698f05075e3c8474b8e409e43020c7904e41875e07347208f051e432d7c2918bcc9c833c8409f86b903ae06dc02e8f4700063b5c0a182a71c813d2e02e8e2a9e930a9c14e8bd89e8f0ebc0e681d7036e01747908e0101760a9c7a2cb671e87148c5fd4e0180ba38027a0cabf034e2ba2790c1cd0e070394368c0e916e10ebe782813f0d7207340ec81d7036e01746008b7717a2039404182a7075e02ec35386ab0e5a1cac36786bd1e420d2c1278bea875f07643258f411852287460d8441186504fe35c8147039a07640eb81b701aa034c06680c700ba192c3688bb918022ddc78280e517a2020c153824b173600f40fd8e2d00de1a3c39687030cfa3d046148a1d0836306c019835506ca091c00a8c0f0abe04fc1e583ae9e83035406984470896306c6248f3f8af2179a5c1c5a718511b460a381cd03ae06dc06a80d3018e01743258b8304c22ea45ae8ebf1e763cf45d0831f04ee09e40178033031e106c0c98bad010a1b44397869d01262b147898ba506960a846f046d18d521b4405d832d03dd3cf60a38f3b1d7e075c5d48261036e017404182a71c553cee01c803b158a069c5774ebf8c963afa5c1c0d501a62e0c74bc451088611346e98b8d8bce))) (q (q (ReplayFast.packedGroup 6 0x80e718818d0406388e5af81d313d319c45e84203836e192c18b866d0ce2080c4f486eb0e5e1aa405d8f5b1bc7113c0e987a09643287461449e98c9a193c13582cf0bf226d2101c64b134a112c27080bb0d521cbc375826d0403080c100860e8da73c1471881b70d6b3d745b38b43180a2f1460081cf1e3e2c8405d81070d521cbc36387110d6a169c26f840f06be06041b0866b8cd60c6430746b5836e3c7c05d86ab0e561c1c71145cb81aa034c71285e506821ad42e5834b1de9172e712813d01aa034c2f283410d6a1b4c78281e1027e38c40db805d1bc604fc09e8f051c6206dc02e85cb1bc11b4e06a80d30bca3bd41678eeb01aa034c2f2813d1e0a170c5eb827b1cc51ad609e80d501a638942f283411e0a04fc32586b51ce227644c289e904ca2f5c59e8bc50ce205e40ba833717a207743698b189ce33c141a58ed917891ad609e8f0501aa034c71285e50682078409f81b700ba1ad471882d7130a27a42e88f1918091ad61a58c051ce21114225844f0d6939c609f813d1e0a38c40db805d1bbd39267388c23088e30ba36bc27b17891b4635380ba867b0d2c18b88a283c33d241508bc4827b04f40e7833d16ba07847a3433d8dae0354069833d0bce157c09e81cf03c204fc02e86d116a22ddc04080e51c92396606a80d30bce192c310861b0b0630cc50e843f185139260db80bb0d561cac37080d3018e1b8c7308f368da31b5c06a80d3067a179c2af813d039e04fc0db80c700ba192c3688b3701ca3b546ff8277006607dc20d86e3010a2d226ffce31167a37760fe86e28da31b5c06a80d3067a179c2af813d039e06dc02e864b010237746f486d10dc611242268f2e9bd3034c06381f703fa3bfa6eec0810dae0354069833d0bce157c0db80c700ba192c310861b01ca160c1d08a1d1bba07dc00281fd04ee3adc2248e2a9bbb1b8c2218da18892309a591c0bb06961df66ee82d88daf0354069833d0bca04f40ed80c70dae0aac14f82a5178a171c5ec46d781aa034c19e85e5027a076c0638ba9054e0a845d08ba50b8f0b8c139433d827a076c19e83af875e0ab41578ba8875f2efc1558c04867b0cf409e81cf03b6078409f81b701a6031c02e83af177e2d545be8c051892374c04080bb0d4e1cb434786d70b8e2f5c13b827303ee081c13c8b9f007a1b8c03982230b1a31322e3c13f16aa02040db805d1ba602ec354872f0dd61b1c06a80c1018e192c18b81fd04ce09e46ea817b02fe004426f8c2f143a106c611836518260f2c7058c3a875f0cf409e81db03c204fc32583af177230045a885c717a20c5c3be844b089e1e867248c288efb171c5e881fd027e2d4404081b701aa031c02e864b01761aa4355872f0e561bac383826d0b4e30a450e841b18360d541b2856b0dfb1e8460745c7827e2d4404081b701aa034c06680c700ba192c13b803303ee081c20d8b9b185200f422586e30176157c2b586a718361cb437e43af867a04f40ed83af0b8e3d343be81db0ce23bba3bec451036e017404081db0dc615ac338855f01aa034c06680c717ee2f1413b80330785171e09e81db027e19c45a143af827a076c0e783af08a204fc0db80830b8e2cec5a18b37167e07f41a58e9a875f114419e813f036e0354063805d0c960ebc0c68b3b0efa38c459e8ecb0176169c50e841b0d563a2c5a3835506ca1cac5a287070f411df609f81b701aa034c06680c700ba09dc789803303ee2aec03f803901761b8c353855f0ad61cb45a386fd8d1e3d821d7c451067a04f40e781b700ba020405d86a70e5a1a3c2e383af0d723c921d7c451067a06dc02e80810176171c353872d0d3604f40ed86710102034c0638bc504e63c4c13c83af159d171e19e80c701aa192c09e81db039e11440db805d010202ec354872f0e22171c20d8355143a1aac39587070dfa2d745b88b6b07a2396237ec13d03b619c47a145c781021144325867117f2137c2d389a5081e0c6433585c6860f0c1c17fc2ff0c1d0d362d389a4867b04f40e78702827b078409e813f036e034c063805d16222c5c5978081069a3c9c19e8b1904ee00cc37e8b33055a1df437180e701ba3ca458e477d81aa03342af856b07862c9237ec13d027e2c440f08b2f018e0354069833d16322c5c1398f27069a02040db805d0bce17942af85cf0dc60a7c1718b1c8dc737a411e433d827a07845978f27162e0d3409f8b11010206dc06a80d300ba0a9419e8b330bce157c11e86e50e321abc05d85cf81d22ca219ec13d162e0a940f08b2f1e4e04fc5888081036e034c02e864b067a2c9c26f85a7134a19ac3388319164237fc58980e501761aa43978711081e171e1af83610c1d0cf61a6813f162202040db80d5018e01743258a1d08362c941aa83650ad62c8c01f83cb075a1c14383872f0e561a0435580150176040c0728ae502c22c4a0f0c13d03ba2c5c1a6813f162202040ef8b210556074c58980e50c3606dc06a80d300ba192c31081e105ea3d4c19e8b330bce157c11e858316521b9450e8719164e1abc21f80ba867b0d3409f8b1101020aac07281b700ba0cf437287190d5e02ec2038445089e3a7c593433d855608f42b18b3083c304f40ee8b17069a04fc588808103be2c8415581d3162603940db80d501a6017432581e1047a157c2e385e7163a2ccc2b58b25143a2c9c22580bb0d4e) (ReplayFast.packedGroup 6 0x25a010c64b0a0600840468a1d08ae105c20d8c1b083a0d541b28c0f007e0f2c2e78c329b231a4c37645cf8102017407484410b9e0a6c1618c01038626aa2e7c44101d217942f385e90abe11cc6c88f68860f1594622426b81ce111c2e540218a0630a427080210102017461980e9087e09ac14d82c105860af45dc8c0117a207f40e180bb0d521aac397872b0dd61b841368de70b520c1a135c503186604f41358e9f17a23dac0e185ce9ed7140c614813d1ed6173a7b2c43f00ba0d6c7b24f6b8bce157c21f80e90102017415380bb0d521aac397872b0d8e1bac38386e10d0a3da460d8f3f1cc22ee27b4c05d1ecb0f441d64e9f8bca04f4326864f011609cc13b802501b20b94300426b8a0630a4619826b1d3e3002135c50308b6306c1e8835b018a032c21f80e90042020402e81c317362f4415380bb0d4e1aa4355872d0e5e1cac38986eb0e0e0eb42af85e10bd211cc20e8403083e10841358c0f15b239f613c8e7c9737017477682771772081c155813f17353d8607380dd15993d7e073844d0aca172a7aec71308e53d3e2918b6c867b09f419e4b8d88861ad602e83d10a020ec20bcc00300e100860bb817900421ad41618ec118011ad609e8ec10b9f0d2460040218042020432585cf011a115c20d83550d6a0a6c1618bfb171a3bd235ac64f0b9e02343258457082e194420d83650876009c09e80d901ea3bc22e7c02109be04f47688bf88043137c32583170b9e00940108027019e034413b86b49d83020418b8bd101163bb415e8eef04ee2ee461481f7040e0aac5cd803d18660174074843f0dc602ec2af86a90bce1cbc22d86811d82306a74fc13d0689173e26f817701020c5c2e78ef301163bb415e827703ee3a7c777c08b057a09dc019864b08ae106a74fc05d182a309c5d6845b01d2110c1558e0b8bce1c0e2af86e28b9f0c5c0bb85cf089a137c040813d0ca2192c3278147011a115c20b841b00660d541b2843b0e0603cc70580d9057a2f320a3c05d1792309c0458eed057a03a40a345cf889a137c040813d0ca2192c32785cf011a115c20b841b00660d541b2843b0e06382c5e682bd04ed382e0408b8d81d20f44705470385360a8406c827701ea2f0a2e7c05d16da2f2461380e501163bb415e814784ee0f445d6820705562e4409fc0bb007a1d4a09ec13f028e03a45a5814701d204f406a80d30c961c0c0e881d30b9e3a7c7a78b8d1eba3bbc6008c2918920c5c1a64eef9eba3d3c0a380e90b9e3a7c38181d10c963d7c4d28f610ce23bba7b0c0d301aa04f40a380e90b9e2e3461d4f5f8e0607440a380e91eba0c5c5fd4f5d81a6035409e814701d2173c5c6870303a607447828f2e9e9f051c07480d50b9e3a7c38181d303a204f40698ef5171a3c94795870309be051c07481d318653d3662484b916653d1e61d86711865262e7958c2e8b9f1c0c0e981cf03a2051c074813d1e0a173c5e6898b0c962fec6198317097226724c5c13d1e0a051c0748bcd0e0607445fd83170e06073c0a380d50b9e074c1d080e901ba031c036864b18662b5c61b84df09720f5c613898b082e10bc1f947038e06051a7a1cb33180a041c18b81809e6f001c0384b838ce22e0a798cb7d180a375418b82790302003c1334f2f9db22f12358c6b101753cae3388c289e530c5c100c5a704013c9e59784df164d3c9662484df1ba13c5e21f8c3a9dff1cac3414ee396d23b8a6e8c64b1ba13bd63258bf71802287426f8bf89de73adc26f8bd09ddf169c5fc4ee3978a0aa46024e879c623b8c0c081071d0d3b8e78c831713d102ae06a80c1018e1944325864f014a02ac00f8053083610c276cc9e917ad051e09e824f028d3a6e20e84169ce32d7c0ca8af09cc701740a24e23831a3b2c5aa440f8b4e103a6f1c671185d374e18a860e96d30a9c79546fd968a1b4e01f83cb00e11ad620d8bc884070d0460041478406051c1a08bd8828f080c06a80d30c9a193c0a38e531d922fca0a3c13d1e0a080c5e182a7027e2cfc18b8e31036e0354069805d0c9602ec354872f0dd6051c5ef8a1d17c63cfc5f985a7134a0806136866d09c20802342c2a7062e00440098181081209b20a3c13f027a3c14718820317860a9c0db805d01761aac395870701aa031c3258bef07ae051c1d6835506b63c5a0a3c0d501a6157c2b0814684070354069864d0c9e3b2410145cb87ae0c2602e86848407172c09f813d1e0a38c40db805d0682078435a8203027a3c141a081e10b9604fc71881b700ba2da418480bb0da61aac59b8b5f0e560c5c4c187070b4e1bf2184c44b06111b4e0e985cb027a0d0478281e104062da409f8e31036e017405d86a70e5a1bcc3388bd104961b4c5cd4b69827e04f47828e31036e01745be8bd703a631246e980bb0d4e1cb43798e630da709ec1694203827a3c141a081e10b9604fc71881b701aa031c02e864b0da6080c5aa8b7d1e32073c0e98b331892041c6e980bb0d521aac397872b0d8e1c1c0c084df185e287420d8c2306aa0d9425c83ab0796304a101c05d027e04f42e583411e0a07843698e31036e080c71185a7061202ec355872b0e0e1bf618480d5018e017432586710b9a1bf40e98b6d143a106c5b5835506ca0eb41e58b688dfb0354063805d0c9630a450e841b18360d541b286fc8613192c7ad84511bc50c0618483010c1d)) (q (ReplayFast.packedGroup 6 0x1aa43978711131a2cc433881c3087a035c065802101022b42598c6a90e5e1c4436381c3087a0314065802101023744130840b062e107420f842102fe304c570819300a6029a568cb9b1852103c5e8498d8d4e1cb43478f888e1b306c3388c22829f070c21e80d70196020422b845b182a2eac15580bb0d4e1aa4396872f0d361b1c3758711029e102c0038685178e38841398ad104f2025a0a7c2ab018a032c040841d083e10846038ad11c42014c5e38f590151051e040805d074211041e881471d8a0ebc3868c01038a02ec355872b0e0e14140a7470d8742051c76283af088200840408171027a017432581c301761aa439786c70e1a03ec4c6808d0836009c01880d905620534743498d8d561cac38386a90e5e1c441d08441004202044c68f6916623a442b5840b081e10845dacba11c422b12598c6ab0e561c1c220898d1ed22bbe74f8bbe931b0d6c4c5470d87423b14355872b0e0e1a9c396868f0e0a0f442208f891ed215ac7d747059892148c5be414f87420eac1d8835506b63e8c7488c2e828f0f44220808100ba051c6008ba9038a053c60283af0ad602ec355872b0e0e14141d8414f88820084040805d08ae2fe41ad814f1eca1a962b28c02829f1c14383872f0e561c44355840b017610841528acf1c422f120a3c3d10882020402e81c3028e0ebc05d86a70d521aac396872f0e561a3c36387070d4a1c344c6814f00e2001c01d8f69161e15ac577498d81a2008409e8e708e1b02040e1805d01761aa439786c701ae032c01081711d0e3d345cd8277097207dc7bd8b168d4b1aac39587070d4e1cb434783d10882173e02e8f36828f070c220808100ba3eb40a385cf01760aac5dc84b9095e2c5c0ac8bb48b9f051c7d6845703860f4422083a100420174036864b0d4e1aa4355872d0e5e1cac34786c70e0e3ea47b48b3102b201c41fb8003131a1414760414788ae070c06b80cb07a21104040805d1f6202ec15382ab028e2e841ad8e2104e60eac56282790e1a108435285ce9f63017435486ab0e5e1cac36387071f520eaa7d6c1c30882020402e8fad01760aac7d7cbb90a462d727d6c45701a20f442208021027a017435486ab0e5e1cac36387071f520eac7b48e7116632cc42b28bb909722c5a598cc4509722cc27d5c0d11ce305340e180d70196020401780ff021a09dc0c0817d062e39c27d4c1c300420204008835b03020c5c0a34fa7817638ec0a24fa585863b2279bcf3707553e8e3258df1811a106a4dac9b10b9226d24d8ce77136126564ca8df09f4317bc6ef499585460ab45d241a980ba01b45e18ba10ad606a24c9c6510c9e023c2108437132a17344c94f9f860a3e762d389229f37116460c4f9980d20acc06c4c0b984e30ec2d38c0a9f2f2b5c7108bcc9f2b2f5c7108ae09d8b188430d8ec49e530f5c61b42018dd60802605c3a10c42186c7948bb082a70234325845508360d941aa808100ba2ec460581fd007e0f2c039868f0e5a19f400a8103020e2c140a98b289e7f0b0479f4f938696260a7c8c6210c360adc2f38e810b053e3e7c5851c9f1b01743814203838602041014e0b80ba382a7c5c45908ba308a7c4c05d1e6d080618b82a7010208027c3c66d0c1d37767488ddc9f0b0b047644ec5856e3b12010ce1100413e0e22e8c3a9f0311045e64f7f827a393a720c13d0c9637245d54df18102017405d813d0c963dfc6f8808b0d4e1cb4347805d04ee081c7204f7f8116017409e864b0ad6147406b82771efb07dc3714f7b80ba3bb2735c2af0102070c02e80bb0d561cac383813d0c962f245d08e6b1b922f1a735c56b1eca2f325cfcb9f07a230ea5cfc08b027a01743258073007200f428e8ae1173e035c73542618d4e1cb434786b904c137e61828df89ef33de460a843f18313de62238441184d3dde15082ab17493996326864f057a3b22607c05d17562f1c04582bd1cc915a6325813d1d85080e0838173860a3a8a010c0210a0605cc2b48c0f04053dd60fe8eed8ad61b8a607cf750102070c18b864b143a3ddc6248c1b089e0aa402e80bb0d4e1cb4355872b0e0e1aa439786eb0e2630cc6078f690ac23112607c2a9011a192c1aa8013083209b420e85c308e515a601085031892192c0b98a1d1836113c046808117a23bb45dc82ad0ad6303c2b48c0103863de2607c50317a2039c60782b117d53de67bb864b143a0c2460d4f778c96287460d83d1186505ce28181731eeb03a46194f738ac226ba7b8cbb91892188430d8c1b1e53161c789c56b135d38861588f1282e7140c61481730405190609e8e068ad304f471041738042140c624844b010201740e182af01761aa439786eb02e63c147948bd082e700842818c49089602040e1805d055e02ec354872f0dd62ee40b98bd10b4e0c5c0fe826c82e7140c5dc80211892112c04081c300ba0abc05d84e102e62fac17fc2ff0bda31122b3c5a30c1d0ffe320860e85ff022c15780bb0d561cac3708ddf04f209d40fb86e3047615a42b382fe82e7022c354872f0d021a9c396869b0a06020402e82b11e2609cc13b8ad904f207dc01c85cf01260ffc0b980149edf023402e864b07a21ad42e084730a0210741d5835508313db62f88c4c9ed70d9407a843a9d3f15946264c0586823012369c05d18461b4c6094c0f81ce03740748bcd17ce3c4c56b45cf8072) (ReplayFast.packedGroup 6 0xebc2c389950176070c602882317b126561e886a70e5a1a3c74b48238bde1b4a350cbf30b4b19c45f54077809e042c326864f1f4a042c027813f027a192c6038076827f19343278f8480ef0f44085808100ba04fc7a48076827f042c09f85a51eee0a7c5d445a5827e013c1e8808100ba02ec1838eef057a1a8441143078102017405d86ab0e561b84354872f0d8e1a9c39686f30d1e00845d08bc506c201cc2af8003000a177c0c0823b0bd20c9c16c413f82162f645e18eef057a3a1a027c10b0042192c326864f009e3c1409f83410bfa230418381c3131a30145e284550bde0c665fc85a714b50c1e010810b009e3c1409f83410c9a193c2fe88c11dc60f44040805d0c9602ec35386a90d561cb4397872b0d1e1b1c383830702f20c5c18c8c050bde296c2d285cd1ed20ec431d835d0c1d05e6010808100ba05e2460c64b1e0e2fcc4d283458b86269a183c64d0c9e17f43258bc517862f5c2f78a5b0ce217345e88f6508aa2f2209fc0d7027a117418380d7027a0d1409f41a997d612e458e413f88ae035c085808100ba1934327813f1e9239f209fc457009e3c1406b810b01020174326864f178a2f0c1508e7c809f0e8408580210c42186c326864f009e17f42c381a90386301436985ef027e2f62369c64b14b6173452c41a98682013c36981a904be0f444ca88c11c222ee24cac25f0da623045cd8ba89183020402e80bb0d521cbc36386a70e5a1a3c010817106c201cc2b58003180a3c640c046d386820eba0d4c64f0ca6042c06b80cb02e20f4402781a904e609dc103829900660e84040805d01761a9c396868f0e262304369845f132a2e7a369c3d10742192c20c841d085e11cc2f786d283530e8430d86210b0e193432785fd03522f5a460cba51c262fcc0fc8f7a809f035c09e845d009e0c1e1a2898c809f035c09e8349009d04fe09e80d70691013e22e83d10102013c5dc8c0105560c1c1b0404f88ae035c06583d10216020402e88c1009e09dc1038e8717522f645c5829f027d3a1e085808100ba19343278f771cfb02ec4118e718abe2fd630085e09183115c06280d701960f44085808100ba3d2405d86a710461cb42af87130bc217a423988c1083a2fe45ec8421083e377c5678e7d17e9013e22b80c501ae042c0108081027a01745e18bc517420a8405d83610d4e1aa47d8855f0e5a1cbc25c85e10d1e1bcc3638b190bd201cc16a8fab007200ec13c8ac9009e2bc2725c64b1c95382e7cd8da11c162fec71cc6710699382e61d8da188b63062620c45d1865042618b8108980f14744c64b7b8a3a0d363258c1b17a2312450e8317069a30a2598c51918011c1627f86710e091fce21087f296430d6c2074add8c962b72568c4b9028927562918b5e8213269405d85a90cde1aa439786c7021206024c6c1c3038a3002460c5051f61042e127810a90471aac39587070d521cbc3638f651ed23ea45fc4821887a1104727835e82171904085481f9c7202ea3a9c2a51bcd051e2918b7a8217051c0858bfa8e1b192c0458f6710450b766028ba90c96188430d83a10ad6161c40f882114ae268c06c85c3056229645e282dd04ca2302085c147027a192c085843d0a3a192c3a98f331892113c2258b210e191d4e21e864b1d8a28746d08c328217042c0a38f7f0042192c310861b08b211747c18f9b1762161c2b589a306562752085c1c30102051c0858f47027a3b1415b85e500d619ac5d88bcd055607f4705410b828e1d4c7a341098216042430747538386051c040805d08ae116c6138bb118320d6c15580bb0d561cac38387031e520eb2381c565186d09863978710829f022c15880d8828f3844010808100ba192c0a3814f06be09846008ba917ee07140358a1d17f21d4c1d78c0501761a9c354872d0e5e1a3c3888ad106aa004c7c483c50e051d4e09e82b70bca179c335855f18062f141f382a506c10d7e3258443087e1e82130c14f028e0d7c1d7870d180e192c50e80810386017405d86a90e5e1c44010875307ca26341308e870386020401086a90e5e1b1c3828f4302b231024c6c3c500d602040e1805d06aa004c381c70307791d4e354872f0d8e1a9c396868f03860084040805d131a1d4c18b817982f206023a9c64b143a0986354872f0e2200840408e7104c10d7e010813d0c963b1415b85e50bce01ac50e855f0cd60d7c3a98bb917420c5c56ec50513391d4e0e18021010204f402e864b055602ec354872f0e220d841f38c2d17aa102c210831715ba1ebc07a80d886c3017405d86a70e5a1a3c03980050dc50d7e0e1808100ba001c1af8bbd07ce2e841b082a7017519ae045827305ca03621b0c05d0ea50d7e00981c30102017415586e2829f051c010808100ba192c06580d7087a053c6008bf7038a287422d8bf9075e301405d86a70d521cb4397869b0d8e1c44568800700220d7c1b08181166219ac5e24b319c4209cc56782790842025a568c40f08162f142108e21159d053e21e81470042020402e864b0386053c1d780bb0d521cbc388870d143a2cc45688e711d0f103c7954e718ce230a45e8840b1c42108456c4ad1828e0174010814f087a02040e183af01761c346038ad1078a1aac39586e101a20d5400983bf0abe08f2598c6a90e5e1bac36381c30102374413086851661301e5dc8b9b8ce22efa568c64b143a)))) (q (q (q (ReplayFast.packedGroup 6 0x2e823d6c021027a192c5a48bc90f43395c0c8440d80420634201840c8c83071c0e58b2f1bca2d42206c08507a2017402780bb0abe1a9c2f0872d0bd23d72027c05d010a1a347b24021809e039c0748be70c82008218ccba9180a192c310861b0b0e2fdc2b58a5682a72efc74f8c22821703740748f96804304f4010804f01ce0374074810b0c962f9c5fd8c3b1f2e0c5c33889a51866169c61384551c95042e02780e901ba039c06d8021027a192c5f38bfb15ae3e5c15b8317010e1eb406c824f08b6368432586210c362ec438185831345013e027840c80ef0d2c4be404f863201dc027813d0c96042c60c8a1d184e1124744410b821601dc21e813f009e111c2268c2702a630ca388cf531ea10c6618c840c8b4b0d2c7a845698c961e82206c077009e192c61d844f0896306450e8c26868b394c5f9431980ee042c1838f811d6e11242b48bd0860f10f473240778682013c5fd8077060e013c0858021062e192c4d2864d0c9e17f41a28c3a80ef01dc782804f17990c1e027840d01020174183810b00ee3c140f080bb0d521cbc37586c706322fec027810b0042020432583170f5e06040bf800f0206064c133827904fa09ec5828ad7172a04fc02a80c501490c667828bcc80ef013c206808100ba0c641d780bb0d4e1aa4396872f0d1e1b1c03b85a517f51a167538bbe8b4b013c206808100420c5c0c08003019f01740374077809e2fec03b8319019e2efc7208824819f01dc027840d0102017418c83af01761a9c39686f3060e0084460808b0e22208c06780d70abe1a1432585cd0b9216944d24685860e020402e80bb0d4e1cb43478dd118461a1403983c50781230603b831900422f5c75b83fb1cd638e2411c08b01761a9c39686f30dc607dc7a9827504f20b4a388c08b16420c1a03bc04f0632042c010807688d309d413c8dde80ef186c31083a10b0e192c326864f176217f461d856b00ee296218ec05d01761aac39586e10d4e1cb43798de71f1a0cc476f4319809e1034040805d02160c647a480bb0d4e1cb4379831d1b420c1c0108bb117f607f47c689950bbd10360e18bfa863b0c640858f49009e020402e8bb117f607f40e187030dc50c66183804f17622f345fd82ab01160af413981c311810c1e0858be7009f013c2208445087e0d7c2b48dd082f30c5c182891c8213192c728404f8682042c326864f021217f40278021027a192c1838469063a3c1418c81790ce22dea0bcc109063a3c14771808100ba0084027810b0c9a193c2fe83070632070c05d86a90e5e1c4437586c70d4e1cb434781710c9605e218ec469027a192c6038109075e0c1c085864d0c9e17f40278021010201742068c0517520c642f788230116157c6ef86e304f20c72206c109075e020402e80bb0d4e1cb437983070216193432785fd0042192c20685ef134e169619582d8881b16940458109075e020402e80bb0d4e1cb43478021009e042c326864f0bfa0c1c206806b08d237443428073078a0f6c7968c128d0b020402e80bb0d521cbc38886c7004200dc00380030072102c0be868515c210740c982790159169608483af0c9611a409e851d0b4911a6183810b0c9a193c08485fd009e008452d8f051dc60c640e184688633192c6028bf7178a17bc50e831888d3020402e80bb0d521cbc38886eb0d8e1a9c396868f1e0a042c326864f021217f4027802102e2192c5cd845908d12e6e3258c23178e17bc18b89a694b70c1c085864d0c9e04242fe804f0042103422c898d0c96008402781090216193432785fd060e103450e83af01ae032c040805d173630145fc85ef14b6377c2d38279173f09cc5e24b9b8042013c084810b0c9a193c2fe840d08b2035c06585a5164309cc460c2790d0920963388bb88d0b020402e80211ea637822d2c08100ba02ec354872f0e221bac36386a70e5a1a3c085864d0c9e04242fe804f004205c43258469869a19c40bccdd117ae3c643428179134e11a4205440d8c42186c611858710450c1e0858109009e2f645ef8bf3060e3dfc2d24307821611642d24109827a3b44027810b0042020402e864b104a0c1c782813f03c2117422b845b131a305460d8bf702122f1a183c04f104a04f432588c1180e013c41288c102160084040805d0c960c1c5fb8ba9143a399414f8bf9178a02ec0fe86a91f1a1cbc2f385df0d8e1c4406480c30bd2377c13c827d04f62b3c5c580510152029420e8193081a09940bf4307821619343278601010201740278825054202ec354872f0e221b1c353872d0d1e2304010864b0bbe0c1c18b81790302269c008800f08d23e342058ea4860f013c41288c10bca0af418383e717a92306010808100ba035c22e845b131a2eac5fb82ab01761a9c355872d0e561bcc37088c10abe17844cac5e91ea60b62460cbab00ba3984607482582160204326864f17b22f7c0e1845b1cca3cfc5e18ba51eee07f47c686010bbd013e1a0804e80ef170c52b404f809e04f43258c0700ee26547828ee30042042c326864f0bfa230402783d10102017432580bb0d4e1aa4396872f0e261c445cd8c05178a17bc590882508e63a6c5fc4b9b80ee26547828ee30102017405d86a90e5e1b1c353872d0d1e013c1e8813d17360c5c0bc4b9b8c962f5c338851917a12656085864d0c9e01dc2fe83a10042020402e86210c36) (ReplayFast.packedGroup 6 0xa8404283d106b602ec355872b0e0e0eac28f84b9169a057c588410b8042063409e805d0c96042c0a38b430dd2301404481911dae00c41af80830552169c5fc8a1d08362fdc21e845510422fec60083d1039226aa1afc1470f420ac45e24147821604f4328864b0c9e051c4608f0505660d7c33f808d082e106c7b58f989183051c010813d0c96230456b808d143a106c5a3803103212b5e460810b075e051c09e864b15ae0d7c28e8b04964301745998bd7177e071c1828def14ad2c1615880210c8229642b486bf8c96022409e819101fe3794010818d00ba021422585a717422c6418281430d7e1c9435680bb01ca03745af8e1d1591296601086410c96022409e819101fe379402e8bd71892295c0418f330d7e1c943568a5901752b5e010813d168e19fc035808b056209cc17080d89183051c09e864b0a3a042c0a38021027a192c56b808d083600c46e688c095af042c1d083af028e00840c6813d1c92269c1af82b11db2020c5c18a5b8c96022409e819101fe3794010864116663d345df83051d46296607280dd14b10d7e32986510c960d7a33fc0211c45051e0a3867f104b035c0658021031a04f43258f8308aa2d2c61381910b4e00bc13b8bcc8cff042c7a381478196042c010813d0c96051c412864114b63c145b4867f0322043c7828b6900421904074843d031a017476c808301761a9c396868f15ae169c2b4c6710ad12b5e074805d161e313401d83e700e1296e0108147104a190408583af14b5209606b80cb0042063409e8f8b1d02115441285a71829296e074843d01ae032c09e805d0c9619fc6f28191005e03fc13b87ad07f6287475b8bab164a020c1828e368f5b10f4010818d00ba1eb404180bb0d561cac35e8a570b4e2eb40b98b2694af01745998173177d1eb621e80d7019601743d68ba11632021418280bb1c763ac233fc0e9087a035c0658021031a01743258b4716aa28747658b4905123884139808516722aec13c80bb007a108473f8096809f0f44074843d01ae032c02e804f0f5a2c04041803b1355051e30d810b0cfe0264068864b019604f40c8802f0c420e8406b857d048d026606b80cb0c9604f40c8802f04ee03fc6f28021031a026422a8147147f071c5998b270d0b169c58c414796d203a421e8021031a01740a386b5010602ec355872b0d7a1a1402e856b166605ce1828142828f03a421e80d7019601740278c2f175a1eb40b98b268133379430d83a10c42161c06b80cb0c9604f40c8802f04ee2da407f80311c06064c1e880e9087a00840c6805d0c82117c20c841d14ae051c797808301761a9c396869b0e2611cc2918add04ca026451f85c114b32df470e8ae0947f192c2828a3e94af00843208b6900ba31245e88bb9165e05ce04181fd060a38d20a3cb6901d200840c6805d028e1ad404180bb0d4e1aac396872b0e261c1c7b78501166605cc5df46b597ae15ac5d0414796d203a402e8f630106051a33fc021031a2d5433f8f050d6919fe0108b55055e0f44074843d031a2cec2b5867f0d6b3b2c22a86b48cff008402e8e210cfe2aea4d3c02111832d5435ac67116a1051e05d86ab0e561c1c35a410b804204f432986510c960adc410810b16862fec0448e030322008c087814700421ba45a18ed700ba10f422b845d08b62fe46008bf706b62302085c10b0e212656328864b0c9e0224043808d157610dc3f98b488e070aac5d0440d8aca2d4a085c821056e008409e86530ca2192c0858b4317f6022470181910046043c0a380210dd22d0c76b818d00ba10f422b845d08b62fe4600899517ed042e41082b7004204f432986510c961c0c0858b4b06bf022470181910046043c0a3ca5701b1042e4108703004204f432986510c9610340858f3f168e022470181911f32043c52b410b856e208438185e70abe042c153825f0042063402e86510c96193c7628a1d028e02240438b3b169210dc21f84030f4e0cec6ff41478c9620843818ec5143a01ac20682b70bca179c2af810b054e020c010813d00ba3e4406c864106be03ec05d86a70e5a1c4c0a38bad185a0f9c1b041478bd22084010818d080611cc1f381471889103615b88210e0617942f485e70abe042c153808300420174325844107a23dfc32080bb081a1a9c355872d0e561c4c3838b8d08e62d44614841d0112105a410c021027a039406e80e916e22b5c70e8b4a8e07008422e864108b6115c21e80cb02160a9c04182b7027a017432580bb0d4e1aac396872b0d1e1af44d38821169631046f281910e062ca24d3c021027a01743258b470322043c74a8afe9043008409e805d0c9610345a48c291bca0644593870381fe2b42085c2b7004204f432986510c96042c3818f05179a2cf441080891c06064408789a71f32295e07a80fb0369269e0108b3d1bca2c643258089027a06440878af10076063402e845708ba116c3d68bd1104a265620488c187a212e403883ab1047383434747a1804204f43258b43178a02243d0470382160adc010813d0e063b142f385e500d60e842af866b1d6e2f345d08bd5010a10fc15583e71d0219041b0470382160adc01080cb08ae117422d8823104a1eb432082ab010a10f415b802100ba02ec355872b0e0e10345a58c410e06379472d8b28904b008409e864b168e1e845e34823804204f43258b3b0f42)) (q (ReplayFast.packedGroup 6 0x2d42010c341004204f402e864b0216013c5a18bd90dd202246f28191104200bc01880ff00e62fe450e841b08322fdc06b843d08ae115420e87a104ee3b8c6028c010106072418e80ba80e7008402786e91686042c4108ed7031a02140398ba91e0a2f140f085a7180a02647a581c91802042622e813e813310f42238f3f17ed01ce0428021009e1ba45a1864b011204f40c8810f15f2380c0c9810b10423b5c75486910e5e1a7403981bb16ce2fec70e8acf08420252039c10b009e2f640108b430c96022409e8191021e2be44108ea90d1e1cb4353829f010a017405d843d08922cc2027c10b004204f4325804f00e63c140f081090132192c50e808d07f6008409e810d1ba22d1c0c88031083611542b4410d8c96023409e805d028e04340c88821006203fc087841b083210f422a841d0d4205cc18e80bb010601fc5e88ac91c3a3c8218ec05d0d4e1aac396872b0e261af418e8b2915a230ca18ec3d1051b17bc239417380ba2f5c5878c3b010600ec6ed410d804204f402e864b167e2c447188b5501ce113c05d86ab0e561c1c0868fa306aa0d945a283cb075612e47704147804201746f28b3f1c622d54073844f01761a9c396868f021a3e8c1b286fc8213115c09f40738c96013c010813d00e60266707864080e7042c7bb864b009e28741fd802100e604245a38bab01ce379458240738216013c7bb80730c96023409e8147032200c420d809908aa3d1a0a3cf7700e60fec010805d16aa2cfc59d8e8b089e039c0868fa306ca2d141e583610d16002c11e410d88aa269a039c64b143a008409e805d08ae3bbc7d1803106ca37345a28b3f168e2cec59e803f0796039c039868f0e5a1b742068e60809f00840c6804f021a3c1433f8de5147e013c0868f050cfe192c044813d0322043c085882116d201740a38b01179200ec0418e01017610f4799851d1851051e027810d1e0a19fc3258089027a0644087810b10422da402e8085028e02ec21e84490896375a0a3c021031a3c1402e86a70e5a1a3c0a385a71d2a2bc20a3c6a70e5a1a3c02e8e1a821b051c027810b004204f432583af021a37940b981c70c82372459241738216013c0a383af021a20846f28aff009e0ebc0858147021a0c740b9844b1e2d05ce18f80850c96022409e819101fe20846f2805d01761a9c355872d0e561a3c35e8a5702e60a3479d806e851b021402e80bb0d561cac37086a70e5a1bcc34d82790042063416a8de10b823d4c371823f080600140fc8305012e2c541468ab682e7017458e817317490c763258089027a064407f8de50d7e2c82086c021027a2d5433f8b3f16922d1c59d8085089604347408640821b039c0458021031a017405d86a70d561cb4395868f0dc204345888305103e08ec2e081f708d104360738021063a04347548ae6863b01ac045802100ba1ae40378b39006e00fc103803506c62d120a3c04f021600840c681471e0a19fc6f28821147e2da4708867f0c96022409e819101fe37941d08e490042063402e831d010a02ec355872b0d7a105c26e85a71e9a051226ec05d15a22f4220bc68516650c7602e8bc9164e30a404184b91f4d06a65f18bc30b4e2fca0a3c04f021600841d781470352190456b8099104906a6085804f075e051c3258089027a064407f802f1bca208418e851d009e0ebc085814701123794410864b027a064401780ff063a0e84724805d0f5a02ec355872b0d7a2304027810b075e051c6f287ad0c96022409e819101fe20841d08e49082e06a418f827909b91eb630d83a10c42161c0428c2f164e30a474884b9101d13761d0861b0c42161c02e8a5b1bc2377c2b58e77064e207a0d4cbe31e3a2c740d480851d45105e0a380891bca2084325813d032200bc07f831d0742392402e84171db229640418ddc863b035c13b87ac828f0e8430d86210b0e3924010864d0c9e2d545a48b3b0ad6051c2fe833b1361051e2b5808500422cfc07385cb16a5013e085804f027e013c56b804f027a192c28e810b009e0c744108ef1057a3ddc02e814717423cec5dc80831d7e38aa0a3c10b009e051c18e80891bca04f4410864b0322008c77882bd00623ddc26e8b0507862b940fe808300ba157c7c68e6108921b945978719060a391a582cdf9164913766fc8b18863b3ddc010813d0c962d2459d851d0042399459e81fd010a2cfc073864116a23b5418e435f89ba183a0a3c04f021604fc027835f1bca2b5c08588211eee051c15e841715ff2eb4572cdf9164d2b5e010813d0c9614743204821827a03940738e551ec1105e1ad8447010a3ddc3258089027a064407f8de500ba02ec35386a90d561cb4397872b0d1e1a0435e86e1082e2084460cb171d260512410c64b011204f40c8810f01fe379402e81fd002a00ec57283051bcd105e3258089027a06440878af11d522e821afc04f021600845a4813f0216008459f813d0c9614740108b3b010a0a843208b511ebe2d4a0a3c3a11d8d013e0858021027a017432580cb01ae10f422e845b104219040a38191005e043c13b81e1009e305457f8085007638aa027c10b01ae032c325813d028e0644017827703c2043c010845d0c820d7c2af804e83c33d240f08bc2809f013c61b8bcd184e2f9c041826a86bf19343278bf4828f008422e86411042116c21e805d167e2d245a58b51168e) (ReplayFast.packedGroup 6 0x845548aa30a462a020f0c64b12462474201891682a7043430d804f01aa3b14310858702a62eb46178e91062603547628c2f03ba3caa0a9c04f01aa3b141d7861b0c42161c7248e67010206dc06980c70ca619442b4866b03a61a940a9825f051238841398277036209e40fb81e10d6a2eac58b8b5d176a2dfc1ad8107032e010c06f80150632024a35ac305164a2c4c55b856b01be1b8a0f0c1e11d1a307c0f0c64b124225840ba885a82a7186c310858702a607845d58ba1177a0c5c2d38f728d4b186c31085870ca619443258bbf1666308c1828c4d0aca24844b08f1902ea38840d8885a8cd715a402780d51d8a19aa2b4c04f01aa3b140ee835f84b615a2189cb27060a2484195893283c30c141af83171631054e0f0813f862e3e72039c021151a0c5c189404f809e008409f404f821a0204039804f01160ac413982791c420a240e1825b02a50b76326864f0bee194421b82dd0d4a19bc26e83050da62ec42f58bbc8cdf19bc2e689708d4b2efc182864b18763e5479284211285054e0108a9f00422ac42258a8900c2054a342c47d1b1919be325896112da100c4a3466b8ace186c31085870c9619ac5df8bab17722ef426f856112c119ae325866b12c2255c60f8f4d184519ae26f84e11892307c4b689210b46190618a8f868ad3008455881778ce22aa2039c021027e013c0bb845b004201cc085417781160ac413b80250cd61792039c08100e6013c04582b104e609e471082891cce3de412d817688d3137c38843199dfe1a7a16ec64f0ca210dc3258f2716522adc2108991066e250a0bbc021153e054e0108a8915462a1453982ab0086108407181519e22025a027c6210c36013c0398e23038626345fc8ba9178a301474085a70b0e2fdc18c856b02ee26ba039c151168601cc3204151931a01ce7408072809f008402781511c460b740a9810b0c9611a461786711b9230a2234c3170742192c23485690cde269420b85a7060a2efa337c3a108d2192c28e84dc8ad311642b3c71109bb137c7938305177111a618b864b123a248c26f85a71f1e31220a9c0210216186c0a886210b0e0b74711804f062e054c5d68b27185e3a44182892082a70b740a88e23009e054a206c84b0662218a0a9c31702a6186c310858706be2efc2d38ee686bf0c145928b33082e3c4a0a9c61b0c42161c49189210b4e054a189c021151229ec7cf8ab085bb0544711804f0c962f145e48ba116322f5c18281e11b9227a20f0cbd70c96188430d8bc70b0e1ad4490896112da05ce18a84e10cda159a0a8c04f0042194432782b702a206345a18b4914fa2cec59e8b111696019407c830503c2116c06c808702e626520f0cb3b16220c140c685a90c9601cc5a38b510972246c4ab81798cde0c4c1af4151809e05440f0806b0742116c74082b70ca2192c327817901f20364043843705ba2fe477a8bfb0fe62b3a16ec64b062e1dec3d787b70f4e3c9c201830517590786039825b02f300843258a8914f62a5428b817882a30adc01086510c96193c5468bc517922e8458c806501f20c140a8845b01b2021c3cc878b02e710dc201878282a32c643258073178e2f4425c84df12ad013e0f0804f1c4610340aa81e1009e388c0a882dd1d020e8420680f900ce051c325846917f22d9c77a8c050e1a169c06c8e7502e622140cb8ace88d33a041d08e231c6211a42b483171d0203e4033864b0896169c3da89a50f6e137c10080d916ee1cbc35480bb01be05cc56c4469862e3a041d080f900ce192c5be8f250f5e036473a817310d2065c570441b8836312216ec40d01f2192c2348bf917ee0b7426f8b3088d3186c310858701f2019c18b8469175a3054617856b13621ecc16f80d888d3192c28e831708d2169c3388f7088d3186c31085871846312426f84dc88371c1461d4151809e0784206815502a10d362d389b482a30784027843d028e38c41a68e811cce05445d68c1508d23dd461741518c36013c3108e3103c210341a68e810b0e13fc0a3815117522fdc602856b0b4e0c644d781751cea222a0a8ce67087a03143258317083605444d285a716fa03b405d86a90e5e1b1c3758f3102fd106e6058e8882a30c5c30d86210b0e399c21e81510b4e08044d7872f0d5202ec0768b5d0ad62daa0a8c43d018a2efc5be81fd01da02ec354872f0d8e1bac13382791baa05ec0818151161d0d3622f83a10d0a10f40a3841b18022ee46248b7718660d3403080ed1e1e080220dc4df1c161c1420d468593162fe226ec64b062e19c457789a2881b008432586210c362a2454a8a9f15620c5c2d389a50a2e3a042c38f131535013e0ab804e827b160c2f0404f828e10345a58b3701da04f47628e81009d103615b81e1028e38c42068ec50bce3a042af84dd177230a45bb8c3300c207f421f867f81da1b8a26ec4dd09be3d3c61344dd95ba0c5c7a2441b8a462d9a206c1e1028e117409e840d08d2106c5bb80ed188111a661380ed16d9106e18b841989be2b72206cbfb01da2d9a18ec021150203b455141e18042096c546417381f239d416d8e78828f051c15382a51751051e3818bc4827b1174718813d013104fe12d8a7c827b10f422d8e6701761aac39586e108ba04f45d48bf70d4a398209ec0210e22096c28b410d8042042e12d8a9481332f344ea8bd080e71174762404f8a46))) (q (q (ReplayFast.packedGroup 6 0x13c0398f77038602043258099021a054c0718b5d16fa14740308f5b0116035c1398b7104f203bc7d041738b46190448940e39eee192c1a581730a3a2efc310861b0c9a193c22c85fd1762161c071417381d60d2c0e180810c9605cc225851d0363018404580d704e609e46f041738696070c040864b0a3a018404580d71f0609cc13c8dd882a7013c039815302e611a45dc41738c960d2c0b981b113ae170c71e89d8836303ac23484e1089601840e1808105fd05ce62484df0b49054e5be867116ed04367bb81c30102192c5d2834517e611a45f5810d0a3904f6030823c821b01845b1808b01ae116413b8be717be07dc0768eec814b022c329864f1c2a09ca04cc64d009e01cc7bb81c30102188430d864f058a043403b809900ca029404380f101b211642fe8e670b0e04f418b817301561aa439786c70dd6054c00781fd030208045df415384da169c5be834b1eda261209ecbd716be2f341a580e38bde2792052c04f00e6194c08686510c9e0a540d880a50626013c0398653021a19440d880a5062e193c14a815300ee192c28e81fd00c20c5c7bb81c30102116409e872f0d52038c0b9cc0b183104f618b80810dd60804133827d15c102963258bd716be2b241a5819710da218c0b98870813300845588a8d1502169c18b8f9280ef013c03980a500ee3ddc04c8319177104367bb864b03522e945e18f0717e61ed44d289830ce20cc41008beb0e5e1b7c7408eb517bd01ce02786530c9e01cc04582bd04e609dc012820705320434079813d0c9e013c03982bd0c9a0354764413d81b2116c310861b0c9a193c300813c821b01cc15e808b04e609e40278f77038602040868bad17c62db4030834b01d60c1c6f0410d809e01cc15e810d01aa3bc2086c64f0ca6022c15e827304ee081c14c81f7004a09e47bb81c301020084183810d08ba0364078833d152104367bb81c301020a2419e80f101b2116c733810d1f5e2ec2086c08103863ddc08686ab0e561b84326864f1ce208f219ec02115122a0474e806106963782144cb6317d6148c5f3407380e6035406982890bc90c4e5ae833d15890a26326804f171d01ce02780730512008416ec167153d0a265e4831717c6192c5b6834b1d86192c4be897b185105fe35680ba828f11a45f540a58ca6194432782950362029418b814702a6137c5bb833d15b1054e325897d114a0d2c13e8abe828f192c5b18acd17d6065c26f8868814b192c5e18ac916be2f440cb834b09be21b203bc0210c962a345488a810a2e0c5c03b40738c9601cc7618ba1062e10645dc4073809e01cc0b380a4815710fc75040a5809e01cc7bb864b014a3b0c04cc0f100c2070c0408099062e07f408686a90e5e1b1c375826704f239e4055819302fe05ec0838f26821b038c5f38b71186603ac79140e3887e02ec07780ed16c502ae07886530ca239cc73c40a58ca6013c328864b0c9e10dc0d88ec30ca6193c14a864b01320c5c2b484df10d226444be88a5012207ac55f40739eee070c040802115122a8c5468a9100c203bc21f831703fa02ec354872f0d8e1bac133827904fa09ec5398a85010e01440398ecf01e629dc0528103032605ea039c64b1d860c4a027c04f018e034c0db807316862d2459d808500c20aac0558e2316aa0a24710827308962ce455d82790086038c0a880df0ce23d5a071c421169502ae59d82ab00c22d2404281b701aa034c06385e71696157c21f80ab1c4209dc55d81f7028d02ae5a48b4b087e034c06a85e70abe2cec0db810d01c603b455d8b3703e202aa086c2ab00c237fa039c073021902ae06a80d3015617920a3c0e30dc501ce039802104b62a7a039c04f00e6194c32882dd03a638840d8828904be186c1af81470c261884326864f086e17dc2bf855702a619bc19b86a5060a2ec44c98bb482a7193432785f718762b846268421142d01ce02782dd06be051c1d7807302a50d360308f1a80e701cc310861b0c9a193c2fb857f07760c5c1a686210c3615fc326864f0bee19445df8b33189a0c1449081e1124a10c42c883ed12290eee5eb8ba10d6a158c5ea42dd86be051c0a983a10776097c71083a10c42186c2bf82dc87773b6418b85670c96248c48e85a71e490d7e02781dd028e0d7a18cc6710835051e02781b701aa034c06385e70bca157c0a38bad00c20aac18c8b27020e0c141dd81fd1cba09021ddc5c717910c6661381cf03ba2db42918c28828f013c06a80d30bca031c2e3866b009e034c06a85e70abe17940a98081036e051c26e81d306321ad418b83bb162e2ec45ae805f020e10fc07680bb0d521cbc363817b032602ae17180aa8777074c01083bb060a096c53d43bb83fa018406980d50bce157c0db80cd0ca2192c32781e1124624741208431080e1b941b187190d5e02ec18e83ed07751ad60e98081036e2f345af8ba1163210fc076867f80c20c1440f43198ca619443278437036219fc18b81e10d4a0c145d88b5d06322b12352cb1316520c6455b467f979a2d7c5d08ac9163210840cb830510a1137633581530742013c06a80cd0042194432787110a2e3bcc26e831703c210c41f68f2c8cd7013c06a80d30bca031c2e3804f03ba073c0408147013211a45dc81fd00c207740e780d301aa179c2af81b71cb22ddc33f8c328ad32b645bb8c330633065c21088668627) (ReplayFast.packedGroup 6 0x3c0c037417381ce3aa20a8c1ad0cce06aa086c10d032e065466a410d99ce0664686410b854203ac1a582d28133020c0e18317013205ea05dce430dd502ae03583c28133026413640a583a6146a04cc6ef0d9501de36686e4809f1cb436240218132013c6f2802100ee2a7c5fc8be3164e094c12c8f7700be2eb45c8830503f208ec37287190d4602940e68e1d1c062b4c0c9807f01c20a040218092814b013c04c807700422a7c1298bad04b22e440fc8bf91eee3794593805f060a08ec36e872d0de62f8c0b8818d16da03ac1a5891305a6099413c831f179101de055825304b2059c6f2810d010a05c403b86e917522d9c5ec8c03171606ec14f80eb03f202946e680d301aa07646008f1f0dc6157c2b185e7180902960fc829f010a05c40c680ff021e2be402280a50dc608f420281b0814b02142b18565180a2fdc22d817317f501de6f2810d015602140b8818d1eee1c442038409080605dc0e3819101a6030403b8b6316ba2d641828de91e6a1b9438c86af0d1202ec0708f410202042a03bc1c71eee37940868077034e05e4075834b0176378435382790e5a39e4367819303dd01de03b80a502a20d2c5618de082a32b345c38bc304fe010c0a841919bca04347bb81770112192c0c880ff021e068c5ae8b5915d20c140fc8045047606c600a8ee50dc9068e32580890322043c7018193038e3ddc6f2810d02f203ac1a58e0482f304345d28af5170e3c740fc8dfd02a505de6f28b13163a2c540de80eb0696378413c827b063e2c62055c08502e206346f28021152a2a4453d80ab0542017c0e38e9d150205dc1a5831f04f207846f040ab810a073470181a3032638746f28021152229ec7578a7314ee0a8402f81c7008205e4049869d0e5e1aa40558aa282f3008413c827d063e2a320bbc0851bca00845488e9d14f62a0402f81c7069605dc53b810102f20764554844901761aac39586bd028a140438841798042379453d805f010a192c701819303de1b5439286ad017610f4224851d155105de0108a8d1522194c325864f034e043c53982951b9a09f445388ad03b2228c2d481791551054e08081428133093c04c410b808a005204cc04f0042026408581cd1c3a05c40c68de504b61c4401086510c9e2a2454f8a7b060a100c21b815281330084085804f04b602620a9c1b11255043602f8061162d02660b8818d1bca02240108a89153e2a0453d82ab037a0c1404c8ab10b4e2a341588277005e37340ec8176813302140308021056e2a8c18e843f01761aac39586e1013209040fb81fd04ee2a3204cc2b70042157c2f3845b155a159454d404f8042013c04c825314f90426176860e8133013c010810d009e094c100831703fe013c78281530212092c0108a910ca6192c3278a8505220262084c0210212145a0a9c02115222a7c326864f156217f40a94201809e3c140108253151907fe127804e821b094c54a407781d6037c56640739d7209b2027c04f00e600840b38a7c809f01cc59d8061169202140278b431eee2cfc0c68b37037a0d2c0758077021a388c5aa808b089602ec353872d0de6378471982790b823df413a410d96862cec0c6810d03c3101c2d2410d810a043407581bd00c22c8a071c08b1b1501de0398b51166e148c5a5407380e6038c03b417383f203bc21f829f00c202ac37186a70abe1cb42ef85e70de617a415e86d705a9038e0108167152901de039804f17f22d9c03b86b3180a2f6407581b917520a7c03080810c42186c326864f0bf215fc60180e30ac629a427086e3103e168c0ff863d0c1d038e6028bd90c42186c326864f0bf215fc60185ed0da501de5ec8b6701d62ea414f806100422a5403b845d04b22e2c0fc80e30bd2393c06380d30bce157c11e86dd0e5a1bcc16a827904f62e7a09fc2bd0bcd038e22e864b01c5043622e864b0bd2038e2f280d30a3901de77b8b6680e7008403b82dd00ee00840398167151101ce027807300ee04fc326864f0bfa074c071817303c2188430d857f1d02307c08641e18c42186c2bf8e4d13c906c619581e0835302ec2f7877c82e7193432785fd0042184c310861b15222e945f38259170e15fc2ab8bef0ac617ac4d88a610da60c54336854709c2183a0a9c021151a2a8c18b85a713c5051e22c8586827f01dc039804f01c61a843388bb90c42186c326864f0bf215fc62285ed0ac62794086c32b1361038e01081671561026613d88a480ef01cc0278f770386020404c80c701a601dc5d68be3185e2db4030834b01d6378c61481dd164e3bac1828913062e17442e18bc91eaa0b5a03bc09901a6031c326804f00e6193c03b81dd01c609cc09f8b5d16fa2c4c182810d05ea0cac2fc85c3124904fe13c871109c23ddc0e18081027e0d2c0758eeb080e054c2d18147162e0c040864153977e051e0308de0827f2e945f98f1d021a0bd419585c31c4a2492086c71109c205cc77540e39eee038c0868b5d16be2df45898305027d043638884e1038602041a580eb1dd6101c20b805f01761ab439286ff021a169c2d18ba1060a080c489863b1ba504360e18bbf17ae0c1479e40e383523c1c7734077809e01dc0a981468133013c0398f77038602043258099175a2f8c5b6834b01d6038c6f18c290a3a10f40d840e397c62db41a58c2f0c9a193c5e483171306170c2fe89848133)) (q (ReplayFast.packedGroup 6 0x16f43714a7383f2189a431c1c110c529a623c849494b7296c629819918e9296e0cd819518a12966395807094af01ac0328c67079e318a344c013000a1a2251fc06b00ce019463983cf18d9285e035806519060f3c63f49e993b227a2502c5b303fd27fe3478e0d075527a6035806513d235b41f38cae93d30f441e78cbe93cb01ac03283f693c738a416a49d981a2033428d4149848237ec0a449d7866236ca38cc3230e312756163825c936b14ec2c145cf8d2a1c241e885ce8c4f0a7c25544a7894e04f2108c6230c4e0842440c4cb110126c60fc8715855a04f22acc5590e2926be22d8200934f031406185e68caf137c0c0441389d2104a2ffc2a504810a2e159828b05b917ee2fd86570bfd26961e185d89347115c1b682f48c1314cc2a544918c1212442a749958a7607fa375c30103fe01643754993864616f405182949323014c05646518ca201c24c6c4d50c8d262e132883a8c7f18fc29c860e930b023404484f70511260e179833710d925f62018d7892f713f421b497189961ffa4b0c4cb1015191631b8644928708b4147492585d60be2491c21b1d75247613f827b19e9246e674827d1a81229e04588a71236065c0cc8d0a9237229c043808b19960654672491789a21b32489c08d011213cc48945b18a66099420185b09227121413348c18b6e0a52453c087011602246708d270336340a34ec4470d3922961938350914700a4063814c911713446c1488580a602a2438c5cd1b9d21b6132831a90cf020c14e86f4863b01840fc831c90c7041c394484b8556072c737483381f6074406c482581f6074c06c48218b321654502481f8b1e164c2c589fe901f14cc2a747f38842107c66847b5859e0d3a3d6cd151a2e169c68946878d0e0eaa3d0c0f319ad1e2e22083d10d0e0ec23c1c27b1df51df62f785178b4e145a3bdc579048d1d4e78080928e5f022c15d80d88e5b04040838cc28e570c7c348472980be3e9a393c1fb04fe3bea05dc29d05a602ec77d4269853a07ec13d82688e4b113c2b083ac8e4717bc16c472183aa04440a646ff88a61bfa38fc0910859144628885d10ce51c6627e80a303691c5e20f85268e2311dc26184968e1f14c42a6470d821e0622383c5c30ce91c1631181fe8e0712146e34701890a068a363c6c710651bfe1b582008dfb086c142439f8c16153a1cac5b30c01007e1ca801f073d1bbe029842f0dd70d941cb46e989e6121416b46e5890a0642371c0a308751b8626886468dbb0e2c0d546bf8c621afa36dc4ff0ce50c3e1758331061d0d9e311830103fe01641b383968db30e3c0d646d7898e125a363c6c70da11b56332865b0bed139e28184e68da701ec1fc46d18c62191a366c4970c0a191a365c53f0a7a00d2363c4cb101d1b1631a86468d7f1304323419f824a067a35ec165035d0c8617683208d6b021404186ae8d6707ac0ce46af8a6616c2356c2bb1da51aae030870b1cda37b4354ce6f001604f2353c08508961012352c4f504cd1a8e1b183eb1b391a8602980a68d3b0d6c1eb86888d1700fc07383e100e11a261d68687904601c2341c5bd08711a062f585610bb108263148209006a14f4119406f869606f4037467d838e0c140a1451784f607ec28b466f8d1e01c2336c03d00e119ae2b785750c51194e27d866880e7020c153831700e519466fa813c86d30da41cb464f80ce076c06c461383be184a320c4590155186e14f85630bda1762309c2c31b29171e23f860e8b83366c1a245a585da0c6a2c3c3631b3915a614f85630bda368c09e4567880a3d722aec3630155156e6fa83188ab31a4c038455788b60d8c100455585860a4e22d80d8851f0a4c332828e8a2f0a7474c826889df024c277869e89e31a4c74b44ef8d26033a276c363073513ae6c8807086d30da41b3862889c3033c6fb831489bb0bac17b44ad847e39a41d644ab80c21b8a254c061103d09ae042826a894f018c34544a5837638b204cc2a7013111a61508e32881f021420742038556080a20dc9bb1ae9054e0dd8152883306ec731441788823da220ac3e51b3d01d602e807480e30174038423b80c208ea04bc07f012d09a6041826882fb02040be4181810206021d6c0630759024e03f80928757018c1d543b380c60eca1d8c063076109060308240847f018411f414980be05220a2c05f0289050e02f814288170214205409580fe0252204c46b084d09b6041826c867b1cac19e44078e561c7a202c72d0da10c76396831c87db1cb438743c38e021ca21e0c7010e450efe3808716877b1c6439343bb8e321c821d7c7190db50c7e397831e86bf1cbc36c40158d1200521a2c68700290cf63418014863f1a0400a431d8cfa0052037c0e500ba01ba18cc0610ea50c56083805f1c3d0c4e27d8db8860f022c6d6426f811609ba056c087015902a604380a8860318ac2ab42ff80d2361a17ac08d0829091e034824684ef022c13b4271811609c2139c08b04e50b760458d8884eb022c13a42d78c5a129a162c64b09d90a2632584ee84cf192c278423d8c9613aa100c06b07790536033814c814f021c05341ff8c5615520f0c62b0ab906c63158558835b18ac2ad41ab8c5a12b20d3c62d0951068e31684a4832318b4255418b8112062a0c4c0890311063e044818e831b01ac1df417b80d60f020bcc36b1b3105de0348d7a80df) (ReplayFast.packedGroup 6 0xd0c17e82f90a922d0a5acc5390b9a16aa5aac09105092d4e048842a96a301440534b4d85d62cf25a5c4cb14512d2643e86310c8e132c43c4b4783d60d4a5a2c6330c8d2cbe1718b2e904304944104b438c1a126259fc5051b892cf610982f696773424688819719bd2ce603d825c9043208424c4b37824a1b32599c4c315cd2cc61b5845305e92cbe1168290965318ec287867691ff115c2fd48e98a0a28f246ec8e911fe23723f5c0170fd51f0600b87c08fcb005c3f24b27823a095a592c4d10c910c6e195831a96470bac17d4b2183c60d4258ec4cb14491b8631886e09633183417b4b1785c60a6258ac63d066219d2589c88b11a52c3e0f880d88d530dbc3544ad1824a095a1b6c36d161d083e1078ad096230e244ca4b0f86ca07fa582c38913f92c060f581a095ff049423c84989447140c2828a2295f30b8c2fe43af899613544f943a5874a0eba57ac5770bf52bc60f5852895df03bc2b346d788ee1b5a574c6351b812b9e282852895cb0cac4d64ae186563b7256ec4c30929245e092891691ff0cac47f4ad1840e0c02567c4c70d892b0e0928924952b3b745244497824a125a118c231035923fe76e88fe9523182c17c4a8d9122049451d4a818b92373a53ec21305f9295e09282f8947f049417e4a1783d6281e19583508ec3005c3b049fd845a07824f4c4cf09a228024ecc277057a17ea3ecc0170fb1246e26784d1098627ea425c2e30c0120ce24b88218c1a0be240fc4d10986240a3c5c4cf09a223c2039c1c300e5173e07485ce8ef7247448d472381de1c8a395c06110951c56074878a8d03113c340470f80862b0a371c06115a1195e0e286568d87162c41046bb856a20ca35bc5b50c0111a60758468881f112c207417383b205ca354c4fd0dc51a7e2c4870e8d370b043bd45ff83be3b422f0c07b07e5177e2b584148b23020404183208a8711643514515826a0642277c63b0ce5129e0738414891f09ec08544158d12129a205c1fd0bfd0fb61bd880e8797165c2c8859b14c50e961d28cb6875f0e9465d841519790e965488a80874728e41bd8a1e873316242cb8595140d0c1e500881f13f9034601c80d0846f1214162418b8a8600d2094c20d060d034606e84ee812b177c06b85e080b70bac30740418ad61c5200bc06700ca005c0208a3f18e1010654a801700ce0f441eb8d22804f1b7c09e4017952a295c5468017004e01040b58a1714ae2a545468017004e27a4020c16b020201a40328cb519223204223835b037601040a286c31e2a0ecc2b28cba8083019425c89d91971009e068802705ea2a3404a801702d6295c0808a9500d2019402d841d085e08dc0c58399192232040dd819b01be2b3c34f8e8f1c7e04a40a280b9074601021ccc017151a05ac4f48a168317005c54a8065031508de032807f0317317c1e78c6082e713a40c54153837603ac39441298d763c341d38144812b29f400bca9514ae00ec546816b046e039404a8017019e0f441e580691a8e00ec08083c501a2033434786911c5e0fb46f98ad30832123c6a783a3074e107421785151a96136c2054017825203941eb83d1079600ec08083c500b6358c6a280cf03f21a3c34880171c5e10bc20c8d6f0746021418f412980b604a41e883d704aa3572094c1bb01ca04040b9829f0d1e1a4c7178e1908320ea41d386a8812b0f441eb80951a020f5c1e880691aa2084c072803b0251025607283d707a200ec080806900b6054c6a880951a89054e07283d101a2033467586b90d1e38bc569851b19fd04a6067819b0076040402d868f0d2238bc6f9815302520c0c17b409580fe025211bc3d107ae34ea04ac1f9012a1ae41d1872a812b07e403f80dd0d721a3c7178e19063a05141d280b502790106020807f020206ec04a80df0d3e1a6c71f833d080a08dc0a14017817e009c00b83990152123c2a282790d6e0ebc1114ad383922b3625c8144952b2b4c54a8acc891f02fc0138017014e0e5c0c9848e95a705ac5694ad9859e0d4a56bc1c71e712b4e5668ad300d634d403583e71a6d123e247812a95a727a45698acd14ae019c0358d210202039401d83c5151a033c3488df30256123c26c4ad394ae033403580230326065456981891a592b4e52b8193159a0f9c5698023019a0622569c19500d634ba566c06500d62b3463f8cab13d3148c4f4409583360252568c08303fa0c7a567c041012b037c04a4acd80d60194566816b19592b360358065082a32aa564c1a502dd2b1627c838f0e0b1c140c84a7d80d6019453e8ac5194529f653e8ca7078e32ea562ccab07b232c253ec3cf14f92b0e1408096957f16cc4ca4abb82d606d255bc2651af92ac62e483311b9d2a8e0f5852c95371a3c0674a8d80d60194546841515362a546554a9b87a60f5465d4a8d951a2a8c54a4a8d80d6019465b8cbc94af2a3452b8a9a955b07f42554aa984360bf2551c3d707a235ca54fc2a51d052a6e5488a9580d62a02548c3d107ae0f546b94a8d94ae01ac0328cb7196201ac0328cb7197a01ac0328cb7079a32ea544c2811bbd295e0b28a56950b181c17c4a8195020f941f38d6a9503359c1f48d6894af01ac0328a5718c634641f38d1a94af295c1e883d71a3d295e0328a5718c929f61e48ca48b0b14ec18045818b0a18742c04a7b801a0eca53bc6310ce5146627485188dc7))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac2d9804d09f60b9c5f783970c0219342fa8d81026607840ff81910c4a18740988208826701345f783970bea0e140998c74872f005c1cb413385ce01342fa8133093a128455d45f58b660e4c5fb43a58b660e92173c5b305ce0e9612a8584872f1f043f287a310e21f821b4c7cd0b261f0a173c255009a13ec2d983010c4604d416b84c105be16cc180853f0c460b9c0f08885009a0e4c1c283670cb6338465686d11486314c65f8c670ced0d9e09a8aba8267269c054404d8b66013455f836717522fdc0f081ff0a7a084c3bf876102662e44656820b006a09c6063851a826704cc31888b483e318c462940578aee18a2026c5b306ce015c02682130aa61bac1d78c81197623c2026c62b0b66161418086210c4a187429f8369009a097412382c10bf5015e12a80568267191c45a405784e232e4173888506820b7c6d285b306ce064c315858506021884312861d0a7a14fc1b48247009a015c1d781f1134617d42f38ce101aa318c09941f1858e07c42fb865b036a05ac1cb86ff196a318a1cbc3a50da226f4633834e83e31b540f841339b9604cc0b58157069909c62d986590c0216cc27b8271072e14f418082130efe23c63688c7111e11dfe3c584dd123509c6173888505be16cc1a084f70cb236940c9801d045e09c42c2824719c224ec2f380d51b961dfc099493b8cb231123bfc16b02ae0ebc1a6c34d0da2290a3b0c761002e13743bf491b9276246a5f7c4fb026a2fba672c5dd04ed33862fb845d0bcd03366e580cd006932fe4de89c113a2106c65ec467178d1f6626887d898c309ec1a74b8f84f6169245acc61171e2e1c19588b4934f269c2fd477b8ef6355467782811a7932de0468cb6997716cc1b38c6311fe31921b6c36d11fe37c262fc18518bd32e6158827298cb0db417a4b8f971e266a099c01b026631921a6cd611a4a354c699834d1ab532de1b28034931313444c44c458b6617da45ac8b50a06311433b86070c7221b453548b59172230c45a88bc98e30bdc75d82eb124d290e281850514852e1e4828ebb135124ee26a893a916b2e1c45a4c538c76314a5c7cb8f18e2125265ac45904010c3e31e830e996312e44314ca5994a22ca497c503125d2e4627b848d030a32b46038266971f2e445c74cad89ee318c16282f5030a082a517cb91171e28ba655c183058924ee49d84d1127d31fe6338c7e922b0cac48a4ca78a0a2682652c939130e260c4f5498989aa2622651c9cb0656266a648c1150c5121c61958870899f22d426788bc9907144c2428c818a2613dc13381830a3611742fd4c7f930e0cdc49c4935926a1734499420f8b660af4107827698e719d4639867298eb13ec6c0803502620b5a478c8f311fa24145c388f083e306d40d981f11b9531c6638899a98e72c541958e5e98e3265c1ba898e98db028c4bd491b9236255248cc4d1123125e64bc83371259319e198832b124d31164cd89a9132e2e1c4c74b0f8c62311255dc4fb15760b5a0f9c1f3161d1a0e27e868298cb372c0a84c6389ee08f2630c9c113b6272c5c389bc95030cac5404c5f891a0b12028c051015124362c585951219314e31c8a4c98a30d8c0c64c4d8b1a29b261dc37b18753126465821b1221311631d863d12bd31062e18bd498770de44f84b9188f22e4258ec4d116392f362608d828a83188c2438bcc831715040c54c378b6a0e1c2184c2f8996134445d4c2d8436306e17e82f7023a182c60d81909853137445049d5861a0d3c11a89d48c9313446bf8a690a921922613c0ef0bde0a8c6ef49ef86f60de44f74c2389fe19da60fc171035d0fb620183ec98370dbc2a74c198662259a58ccb1909c9305629985ac98270e1c5eb429380d60a4a1ffc2eb08fa0ffa5facbf504cd303e2e18b148d7b05ac35e4c0b859a0b240bf442987f610a2603c45505e930162d98584980716cc0f040f3835e06cc07980a89803013412e4bfb8c8e181424a4bf7845e078248dc4cf127d23b6175863706191e2e3c588f1099e23f23c5c78b09aa23b21d7c91b075e2fda5fccd9d0b012fde51684c913ed0c4e27d8135062622140d94bf588aa146a5f9c0c511091026201840897df022404381b297d70e3c5f3c36505e92f8e264852897bf1414264852689df14142774bd98a0a29da5ebc4fb026a135c0d5463588062d62266c63509992f5628784ee97a3047453e4bcd8b0615fc22d8d9c962316e458846038b8616ac301867496f70b3c5bd4bc98c4615fa5a3c2cf168d2f1e2828526978b0b3c2f94bc384262efe29d81b0977b0a0417e4bb9871e16e45d44bb58b7207fa5d8c5030ced23a628188e8975b086c4074bab84a2160228ac4fb0a292ea629f81fe8e0b04d43824ba588763af41f94ba18a7e089c1804a85950a191a5cfc36f101d1ace04886b29737135c16b4b95924a360c08e84c105ad0db62d9836c972311f45164b8f88ee290a1cfc39f05ed2e361bc8494873701641cd4b8b8b9a18e43394b8786ea133c5344b83843635fa215c19908552dfe30886150af92df625c8cda85f7183417d44cd899a191a5bdc35316f60a1a4c6c63113192dee0cd82fc96ef0dbc3694b71899623d25b6cf0b0c012dae31e83311db502b602880ac96d316fc16385fa96cf16fc58a4b63843613725afcaa90da2124c40743ed86f61abc215827f07d92d7610985849687) (q (ReplayFast.packedGroup 6 0x179c3cd8a308fc32ae43f08c5504f6316a3f0c27d04fe321a2c6c58d00851e6e3cd882f0aca1f823bdc08701161dea2c6c58d0eae1f5441d879f156e1efa2c6c0870116250a021c043105a163441a84ad01161e7c04387d50662228c128824d051e1dec3ab48a396ce16023ccccc70a9233422c6c58d00f61fb2021c0430f3229323f5c3370ced1f8606480cb0bce03240158247011a323c04587eb192615844174799819200ac12380c706921e6c3cc882f0f6e159419b8c8c8f37228c064802b048e032c04585e70f361f843f585650f2e0cdc3d947eb9916169c64947e1992e169c650479b819200ac123808d193a31bc64787eb060a1e5a021c043095b0324063834884e3032c13840438abe29343cf87d506621de41758b3d0116325c0438c890fc20a3c17187bf1146093c0468087011212b462e8c9d18f231ac6468c8906b6041c15281fd0086009a256c08d01120c5c63b8c7b18d2111c1ad83050f221e6c2cb84ac95771d5441b82650f712ae662c8c8505023252526c0cb018e146c6578a378a0a2072518c08b193202346548cb30b4e20ea515c65b0cca212a118c5bb072608c21c8c53f04520e42514c2f1023e0be2484caab121230d2512c5f116f1281650288fc90330f441ed8818921b195432e86009033206460e490987a23072483c90d120e163c4844a0586f623ca4f9c4e91b2527a607480e717c927961b1839c9037182c17b46b785c61ada40ccc1100b2278a249c49313010f7e1ef83e51811205e217839c8aa318ac48581251111124e03d83c5103218ac4f2849309a2207c40b881b1492048409385510a96086429a831f0d2201d455549e5903218b4516864512951e2e074820e899f18b43c5862b099e086c4f48a3493c718ac31684ec93ab035432a865d1b2d26f6315862d146a28ec2cb89f6935718ac3168a351476162451c49a385d618f419884dd0426275247ac2131d7522ee315862d1176163c2ca8a30917718ac3168a330b1628da40cc4c1023a18ac31688bb120628b440e8a4910320494441898100f623d44d18a530b1229344d581f3076e0fda4d5c9030c2a1844122857f056e09745a6895e934701ec47a8819103a195432e898916da07ca4c4c6550cba17dc22d83f6930318b41d748bb89a222ea47ac8b70e4205ba45dc4c10c561954316865d144a23d42ca8599145627cc5bb860105c628a45d688ba835303bc0d446538c5a0c8c329497b845a16ec180493b89f20e3c0d1404d88ba013248dc2ef05f11f663ec86b88153140c53b404b809602a2096c5bb025923c62dc81e0917313ec0c848b78cc2197c0d744ad8aca0aac25648b593020cdc49945df889e177a442c0dd00e121c60de80ed0d61218e15e82768fd71fac6a485611a991fae2b285631ac906660cc8b3503362ae20ccc199032a2af23f2c7a9024a1d723f0c82d0eae086c3bc47dd820e0512317c1bb0c5d1f6671482d28fa70aac20247c186b6111c1d641a9854606a205dc1fb04f602ea3d1ca3109a2298a3cec45306d602aa3bfc00d002612aa371c365180d170602f80610621009e3718026861b0c44186805f0b811d8607389e300e11c8e45c86d1116e132c45c4473887e11ca387c05904651c163328300861b0c3418881c702891c0612f85a4894f0a7c253428d81de0a32377c35900920d12375c05d13551b66223835b07551b560e08144846f13cc11b45f581ce01c200bc0170d7e17d436a40178db21b4436c801700d6019426583f70fb91b664f287ea8dab1f4c4eb879c8d0f084c12e468382ea3bf2337c4fb026a2e6a326c5bf14ed18be07281ef1d5601c2312c38b140917d628288188b9f0e2c1fc431d807a0c7433742f385e60c9c18640a7814e0a6224ec5b308730e2c4ca443585461c8a219c0a30d05104627c8c36872f16ec4fe43918b721b621b6c0e10e1d0d3627b8c5e85cf13cc38042df80be38da13ac4350cc610ca107c3db007e01c2008c5cf07a2366c20c801100061a1a0a5c08110c504ce5de8352825b08b42c2404d856e2092010c5b30042013419180a3045a2c5a079c087011a10e2026c02109fa16cc026838f0e09013602687eb0fb21b42026c02101e616cc5d0804d03fe188c312853d026604b401a820b018e146c4c2404d804203cc2d98ba1070601343118625026604b465b803501121a92096c4fd025a317c0c2811b04ce052c208851a82670ebc28984d906821b44107404d8b660c040998213009a084c368878b1d762622107ca43194a319c6b041b385be17742fd41338b660c04099865b04aa1802099c02101e616cc5d08383006a04b427e8133091a061435286ef036504ce01080f30b662e841c18035060209d426c83af026604b427e8193041e06bc0ab83410a26092c1a6420f825a044412c8ac912f504ce12a836c81e716cc1c88bf6804316cc010832305c62cbc10785fa815303c405440cd8a7a0e140ff404d8ef23aec3df40218b6604cc2c28213009a2afc1c285f505ce2e8401080cd0ec231d2066c20917dd00860268133157e0e142fa82e70b662e8424e83970bb631940108c831959008609983970bb631942ee85bf157e0134250849d098216cc17383850bea2e84104853b09f618ac5f780f31da6008406681170c5218bc3238c73197d0e5e17385fa82670b9c2d98ba10266082632d86008267) (ReplayFast.packedGroup 6 0x100c55d8cf10ee604ec14082e91aad04ee06f8ebb0f71037e02180df021a042409d8197019202f417481ef04ca05f20f7c07d0806023404585af0bda355a0cbc7a9159e1eaa09dc1ef00fa037c402804302760dbc0cb8a6882772efc3b882131d761eda084c043021220dc3fb81ef0b362c443f3410982761fe41f187e902121ee21f1c0df100e01f4021859309a620c4534853b06de2ed2084c13b00861fe403e80df100e11e458888310c6614e4084852e8277010c2cd810d07c6163c06480bd05d20fc4167813a87c7010c2c7859b07c61d421f8c7c50f9a2c443e1413b8086037c09d87ef159e1fc209dc04300fa14bc1a981e30b1e166c06f8087011216e409d877b02a104ee06580c9011a00a400c808b02760fc42f188030e8204943d643f18a760fc45888bb50fb60dbc57f452f8ef21d921f8c73716221ce21f1c72316221d22086c0df0086021c04585bb0b9e08b44bd82970b0a0784297832306de0e240f7810d0ff2163c3fa41ef808620dc2c7882e821b01f420185ab084e17ac3b988070f722b443a240df821a037c06387c2821b037c021859b0f9d037e079807d0086023404380df023a04d40f7810d0b361dcc3fc88370eaa1d142018091150a0f8c67e41ef818e173a086c0df026a0474079807d019202f4046808701160ba408687730ff220dc3aa87450806024467b8cf104f60bf2086c04300fa163c08687470e921d4417e838b1785043607982cf021a0bf412b82130f4a1ec43d9410d811a021c3b887650e6a100c0488cf681bf021c04481ef0b9e037c086815103c60fc456c87e887e30fc4021410d83de173c021810d0e8a166c39b45cf8086173c3f4858f025a1f8a2e7c0430b26166c0968830821b01f40f7804301e6037c08683f18b36133440a410d8fd20b3c08641ef89ae0fc436e410d8fae1f9c1a9840303c6043206fc0430eaa166c3a480c780f6037a03ec07d03de173c0634127824e1d9a2e7c019005204ec138898482fb05f402141ef80fa0474489876b04ae1eba03ec07d03de010c0f189130b9e0ff42f28ae70ed1179648985e5166e2b9c3ff45e595ce1cf22e7c91303c6010c4c284ff07fa14a2263c353058e19342fd442195d220521fec4d112e10c8602185990b3620aa179c0430fd216543ef41ef80fa078c0f785290a0a202a0f7c9610085037e26b85ce80fb01f4063c04315d2202a03ec08701120544021807d01be031c39a8771114e07bc0864127898e1da2063c087011205440218127018e1d045a289130e76131c39e40c78086244c063802905e6200c2c98b450fb6130403d814d02dd0bce02181250d9a1e7c0cbc4c71021049e0218087011205446028213024e010c4898743122e2012093c0870112054448981270f3e049426e878881bf021c04481511226010c06f80870112244c02188a7021a065c1908125024620042cc858b0fb601ec52d87c700ea1a3c7568e19153e1e2431b84dd16c623b419682f304323bea190c0430ee207be2d3875f0c6219d4195875c832f010c0cb89130ece1b5c3b441979226010c0cb89250f11065e36b8b43101901f648980870112054402180cb019201f43b181ef0b2a1db439f8197105107be043808902a2032c0648773106e065c3a2407d9226021c04481510196032403e8773106e1d144038197914e043409285a703dd01f648980870112054402180cb0192163c03e85e30e8220bc401876f114e04342d38125167501f6021859b010e02240a8807d032e049a0f7c5e51675065e48987a516221f943d3846b032d05f63a58acf0e99049e48980df8f361cea03ec53b0086166c489808701120544046807d01161fb43a187350e621cec39b82ed12f601ec58887330e720994436832103860be4093812102fa1b24713804f0d261b3c03a8c7d193631641fe80df084205fc0f782af17891fb629d88a70fda0bb4453891312f61ff41328a5710091ff64898a570e951fb63b8897b04ca1d1a3d8c38b177d03ce2dc80f28ec7010c4038595100116c63b88043011a16642d8876308221d923cdcacf0e7904360468087011204343cd8d290336338a0cbc0870112343c683819719ad1e7e3cd88a70196032404380890b4e2cec17e8213180a179a3cdc08d010e02240868d0487e3198c1c580cb005a265405583f081e713e41c780f28ef7047417c82ed05fa1ecc5ae858c8ef3010c3b985950b36163c3b6876316221dba3a7c0430f9616543e7458d80861ec42ca87b88977010c3aa85950e9d010e0218913104e12ec3fe883b080635e440e44bb808613e4046808704ea36ac21b8387105a16d43f685971079010e51b8043101212ec23b881c897720241d0881d098612b631d84ba867f16f46c740d185c628ac25640438faa163441e879f0192031c3df833f064e010c6e183270ef20224068879b1a550346043808b059e1dec3ab404380861f543cf87bf064e0324063833f0b1a20f43bc8087106a228c16785f101a233ea451c0870116355426e8cf5123a034241ac7d5064e370a2c6c7d50b1a1efc3cf82e30eae262c6be479b8ef205d44138913158620222c6c7790f3e1f5406480c7010e022c3df833f0b1a1dee47a828e8b1b0c9c3bc8757169a1dea256c087011623021d2c2650f7d010e021858d095a14ec4bd80c9017a0e9417444ad895a163412d80cb0192))) (q (q (ReplayFast.packedGroup 6 0x1cb45668cda8aef1a3c2f1857685b30a8c16c45e399ba0ff406a80e70d163a5c66883e907ae33643518cd2862b073c0e683148bb3076c0eb8315862a33022d8c4430dd5142e0ef81d30a1512ce25c83b0829712cc0e8814b198915de1298c4e8967094c259808119860734285c555198912ce6278ccf055e155466281cd03a6330c66d84510a1600f466382490966039c666450b83a6336c22882af00be06dc71580e707f9052e12981df19b611440eb8cc3010206dc06a8c4f01ca142c0a54555849e155218ac315198515560698ccd189e333c1a582a101ca092c66387d904f209ec16e8cca85b317b416c44b3810206dc2598f4a829732c40a58cd28a170a8c1fec24f1999052e040814b1e9612c401f83bd99b21a8c6684357895609062028005153503e6035801901b21cbc15f82b519963324666808303fa090407383bd0c4d03de156845908a6336c66b8cd507ce03a42858356806708346658205198e00ac01280330af203dc1fe8cd2806708346658205198e00cc015802509d2334c25c8cdb08ba184c07c80a501f914762bc84e988b602aa259c03d0b191296259814319b206ec0b58cc4878709441f68ccc854b0f141f0820106c63342120c0190aca158c669855519bd052615c8ccb01060acc66682c119be017c14d80d701a603bc22285ef0d623c341e18e170bb2169c3388cd519b6147426d84e919861cb418b8180801f071c02f8305029239bc7518eb3001e09020a4c009001605220aec5ef15dd03de041857919a6018c66e80db018a030406180bd054a313c07b806519ae331466684410be20a7413d8ddf02ba0b562928cd8854b15e46698cdd01b600f41eb80710d1e1a5c15286f9199a0a7413d82d50be2335a152ccd7054a11042228cd30af2337a152c0fb198a335c06d80c5018200f42af8083156a2acc1528cd30e2a12941548cdf0ae215dc2d8861b198116c60a681131921129602e84a5080a33040dc872119850a9607d8cc519ae031401e8cdd07ce0fc42af82130d1e1a5c70c83bb054a33242bc8cdf19ba0f9c2f5859d0a4a1e643518cd8854b07ec152813c81f3335c2f180db01f2313c66b80fb198a16c466480c30c66334c2f282468c6703ec66280f9189e335c06d80c50182004430dc4b90a36336a2f2c033018a02aa2f1c43f0882173e66a879d19a516c604181bb054a129479c8443088a333c66d85ff19bd12be25c842082ab07240df8cc1198a05542578c4e8b5f383417f817719a6157c1d8859b87ae33722c6c24b198d161612c8cc680cb019407c80d88ad306f415084048ab3020c1538e6e8a5f37d411f415d837605746604507879e3372269c56519b912be0b48ccd01de00f4038868f1c1a0c4466f845d08ae336c66a86d9097212bc660815919b1133607b87a1189e05a425dc03d07e111ce01e869c8843053466043fd8c262df21fac00f04750fc6074807087db0a3466e416987a20f34627816919b10f8e13d82d487ab020c55643bf8ad6113c7368eb3075a004c02043bd8ac62a7c37383c3077e169c1de8cd4877f186c139c44519ad09be2f6856304de020c0058ccb0ad20aec13c827284df0a7c03084ab1bbe07dc0fe827904de332a1deccd7051a334c50e83bd198606e40e08cc502ae33021dec4e906d3142c66d43658002002c3284357810a10fc1b043559d2e313a190cdf919810a3614684350ac20f3c15185ef01de11040318321075a1c2c73683bb077a16742cf86810d6a0d5473743218bde0a8c0778561079e1104031800d06420ec43858e6d077639bc2cf8355866a142c6e24321801a0a8c077844100c60c8473785070c760cd433b43218026001c2f782a301de0a3416a82790ac20f3c3498eb300e204f46278cc9049a331c13d812919950a362b083cf08821bdc37d8e6d077e1c941d8828d06aa0d6c282841d19aa301c66d4311999a0a8c07783d10bbe33241258ccd19ba15841e885ef01de331c01e80710e2a1a5c1dd8ae90b3d0bce0ad815f189e0f5466c42e98882335a132c04119a508ce1198931066e25fa119c3310656247a0f7c8b506620cac490419798fe05f60be832b066224620bec4d112f104ee547834b1525049e4e58873024a23aa084c4f71955037e074855900f903461ab87248153040416f405380a618ac3168365102d01f620f84728087014c4f1402d8662245200cc0190086037c06580c9005a179c08485fb058e0d3c19887810b261e5a016c07d0086034400c80df005a30140658d9d024e04ec5fc85bf015104ee1248af4824f092c4da410986d2010a06fc07b0032034401680cb01be010c1fe86d081bf0e2c26b8abf01560fd2068c04301be034403e8109024e1d2c3248746824f0424021807d01be0234043813b0ee21d9c1f6876504ea0dbc0938da70ed104ee1fe8b828213010c068813b02122ba43d5413b95d21d32084c07d0032037c49185b081a3034400c40df8eda1f2c06f807b13461e4206fc0430fbe1334406401981be1d3c06f8043021216543b6832105e601ec06480bd003200ac09d84bb04660ba4167825d046a1e4417586371b060d4c17c84c103c604746db83108277037c02181090b2a021c045813b04260a3c163834f0b1a0c9c3c8413b81be3aec2c6410d8a8e183a084c4210085037e03e80c9017a0234043808b021a042406f88370eaa) (ReplayFast.packedGroup 6 0x332c0fe82b7199a05141618ccf01ae044466181150226073c55a8ab30abe19ac669842100ee04f205dc0070176333415882b31996332407b86df038a157c54f41c581ee1b7c00380bb199a0acc66482b1199607f4132800701ae00c405540f78222330c00380bb199a0ad466782b119960c5c1598cc903fa06e406b81cf01fe00c47428e1704da06042d38348817702ec66981c51992001c06b8031048a02aa05dc1c5199202ec627805d0222330c00382bf199e05140dc8081039e113c37a86f9049a0d2c07b424d828a0b6466e40bb8222330c00381c519920afc66782b919960c5c6678167198a0d2c0a280bb049a331a184c1450ad629cc2c242f39d2e0f146ce41c584e601840a281b90222330c04081cf0dea1be40e28ccf05e6313c0b38cc508d217b466e42f3837201840888cc30102073c737800701ae00c41848cd305e60efa184c0ab1b3a157c1e28360838b05141378cdc8373001c06b80c30222330c0e78023005202bc05b81c50372070c66d8cc5199e184c0b382bf19be313c664830919a6166c2ef4309801e03e607c8cdc82ff33542af879c80af05a42ef8c4e800f003c0e68111198603fc017800702fe389c02b845d08ae0c2466d405782fe389c00382390222330c02b8cc9022a044c0178ab515660c542af866b19a6076c210c1c3039e03fc018831707aa0ef60c084470693136c6f88cd4862b179c003430999aa195c18b81da85bb13a4669417f800e08e40888cc30386015c66480610102045408981cf156a2acc0bf8cd7088210fc6698cd50cd61e72153c44319ad001e11c800683b709dc665400799be076c003867119b507de2b18cdc800f07dc018864119a6015c664856b00c204446618081039e070c73786931cda056c1798007189d07de227844b0b9d076e2af8cdf0222330c0e180571992073c0178277199609cc1ea4057822a044c0178ab51566091c02b8cd303ab15cc2bd862880af2acc55a8115022600bc123805719be044466181cf0742076c1298c4f047207dc0e28cdb08aa335466b81d5062108e60278cd683ef2acc55a805704a6313c66f844f0abe02040fb41db95662ad408a8113005e091c02b8cdf03b6313c1e18cd683b700a4011800f01b2036c5598ab5022a044c017824700ae337c227855f0222330c04081cf03b607de2cd830883b700a4011800f01b207140dc8cdb198a1e84412831083ab334c12382490abe2eac6638c4f08e633720e8c0310a39073e14d802f001e09dc66582a7039b0d2466740578ae2015a07bc157198900ae2b180f6804b00bc00784210abe00941218cc8804b009402781f70056003c15681cd010602146658cd50562081c2298cc700ca313c09e8e190d1e1ae20e6c2ad088a013c0fb84aa804b00ac01281c90376071c66d8cc5199e116435d41b78abe15e420b8cd282f7092466340b3888a0abc7374033810609ec6ef401182da335c0b382d51989003e0db80331992335c027800f0022336c0ee81df03b233046678cc30e5a0aac182808108c60b7a008ccd70022313c0b38523198900460078cd70022334c06a83e507b60ef2007ccd7009e003c2218cdb0166123c62740b399ae003c21f8cd50022334c0598cd907de05e2059ccd7001e110c66d81d30a4a3312007ccd7039a33140078ccf03be080a007ccd7009e05ec0e78c4f039a3314007850d1981003e0198cc919ae013c00781b7055619fa007ccd7009e0044669803319920354042808101663354661836b03aa075c0ec8cc1199e336c00784b11b3a0fbc66c41cf839a331466b804f091e080a0e6ccd7009e05ec0198cc9036e059c0e681d1189e330c667808105560d82027c0e901da013a0bdc55f0022334c66b81cf189e059c662817b07de0b520bdc01119a603540bd41cf8abe004466981b701aa08e40ed82010dfe0d8c66a8cd1010a073a11cc03319920aac11c8ccf0a1617620edc55f05ba336466e81db00020c5216ec01119a606dc1f58cd1007e1bac04282dc839f00fc375400780e2001c1d6401199ae004466081cf198a14360ee82038a46336a008ccd7088200cc66481b70406331407680110972336c0ef81d9199e330c39682ab060a020416f401199ae080c66280ed088200cc6648061036e155466781d7198602042bb80111cde39b428383b0802300cc664829f199a335c1018cc5088203b4008850c8aef00cc2698cc88aab335c1018cc5088203b40198cc90556134c007420399ae11040198cc902ce07340e981d1189e330c66d8ccf01d212e4101450d84b6313a285cdf71d2d076e0198cc9091e336c1f48e970d1e1a4c717872b199e076c0eb8cc1198612c439686d4862b00cc6648061036e38ac0408cc303aa075c18a448f806633240db81dd03be3304196cf39199d0c561908cce85bb1e7466a414b87ce16c2019c3fd0066051607580e7009f33140b38c4e8067034c129824b189e331c2f186970df200cc667804f1982073c662848f0216332c13c82dc809f094c0198ccf0542313c2f186970df2142c66d869300ba092c6638577009e38bc0a5855519be33140e683150e5a0b4c569827b19a60bfc66540338aee38bc0db81db03ae1794660872d19a6052c0a28cdf00661a6a18ac1b7039e07340e883151982330c3968ccf065a0c9c0a280810302143473745e5836e076c0eb81df1982)) (q (ReplayFast.packedGroup 6 0x1a42c08011189e334c1eb8067198217fc66d844d000612ca015c011189e01a466480670472333c1558028804b01f466f80190022313c0078065004a33242c0802b029e03646658239056a020c54f8ccf1d6638643478e970022313c1f083e919a233642a182730e56336a012c06500fa337c00c800f1f3200946698cd7009e02ac0bd4025800a116422983b919ae336c66a80af006e009410540af810a004462782b3001e335c1f3804f00ba0fc43498523198a147c66c81591982072405981cc80cb019407b40ab8022313c1eb803d087a0014007869d00e2335434784551c1a336c25783b080cb01f466f8011189e003c156802b029e332c11c8a9f1c321a3c0328cd3089e02aa032c011189e0a94032402b855a0044627843d047202ac0158cd281570f5c20a407d80320044627800f056e335c06c804f07ce116c22b8cd300eb33547b28f150d320196008835480af00d41b1836b19a233541ec807c80670b1c66f845719aa117466d850706b60214031804f087a08d4102820d198e332c14e815500661bd473785f10de239b413483ab075a16a425b856c809b33342f8814508b6114c66f8cd5048e08141068cc70a2e332a020c3e700ba0214151843d02ba1bac3f9803706c6082a018c24f08b23334055836319a200fc1b58cd5006233641f280df0be23372018c543022233443ce803f19aa33741278ccd0be2037a009ce191c1a01040098724805f051427840299982071c190400387ae1c2478a8d9b0d322b4c00180748047003c03486970df21a3c02e801901b23e6416082bf199a337c66781450d4e0cd416c40079e723322002c00519a60ba466b8239005e0454664800519a6001c66081cf004633140dd80ae804700146698115199205a401480230062337c0588cdb009a33340b38c4f09a6129a018ccd7000a334c08a8cc90ad608e401780071982073c03281bb198a059c02b402f8472001466980071982045466480b119b600c466180ff005e06ec0a08cc502ce044c62780bb19be33542b5835b19ae105c3848d9b094900be08a8cc9005e333c0028cd309a6045466480311986073c1ea86ad199500be0028cd3000e330408a8cc9060a045c01784d3039e04542548cc8822f02c466d80311986003c06b8117010a146466a4117822a33240038cc100be073c7378eb3022e337c15e83191995045e0028cd3039e15ac11f41158162336c007811519be117428d411599ae0454627800519a6093c1884115800a0f0c669411388ba029205dc45513e502c60588cc9000e33040e4800519a612e40e7824f199a0514129824b0226313c663803d00e21a6405d86eb1e2a157c53d411384a633741eb8c4e816308e4058402f805e020c0ed40b1800e33040e4800519a612e40e780af89a60196355877f076500c60328cdf006233240038cc1038202040028cd3039e03fc11c8cd7088232c416f811319b5019611c800519a6113c0188cc9000e33040e0808100be073c37a8ded00ca333418480410482313a032c007198200c4664800519a6113c0e081cf0102017c37a8ded0ad609544d88cc6806308e401880af000e33040e08081000a334c0e7806519be094c66e8c4f0ac2172a032c031005e0192057c00519a600bc2278cdf00cb0b04123403199ba001466982e90472157c0038cc1038202040028cd3039e094c2e58c4e800b001c660805f039e2ad4559800500ca02c40188cc90af2337c66e80af198602040e082390dea1be408a8ccf049e333419882d8822b01940188cc9048a0712057c11702320752018c115189e01942af8005000e330401883050372333c05781c90382336c66184590d5a332c54f8e190d1e0bca0dcc007198200141828ccf039e01942af80b103720716007834683730ad415d8ccd199605141ea4115800a001c66081b9022a019405880071982059c66281bb19ae013c2af8ab51566096c12c8ccd198e3374539826f0102337c66185750ade36ba0dccccf060a04561298cc8816300140038cc119ae11142218cdf19b602c46648113860a17fc66740658062019405540bb839e05dc66580830dd501960038cc1039e03fc21e845908a6336c66a8cd703920214027872919ae013c0038cc100be10f422c8cdb0392073c2298cd5010a101434780310962063466c83eb07de33441078c4e800b001422c8cdb000e330421e81c919ae013c07f81cf08a6335404282de800b00c46ce83c50226366c34a81b9189e00146648065199a051474b40b1888a02ea032c06504e602ea002c1b9189e044c6cd86950d8237b41e281cf022a001466680b100c906e60b383ef198a0b5466b4005878a073c0028070822b17d4002c0050475044e0038cc10226072408a8cda81f303e466f4115801e146a089c007198203fc0a14065800e330407f8065056e0acc15a82b119be33246678ccb19ba158c2058ded0d8219f2032c0071982073c07f80230052003c06c806501b603ec66b8c4f198a06ec0a182df1b36000434a807102230f9c66e40f7849e332205dc1d119bd01de182823a800f00c405d8cdf00ee0b7400380bb19be0b0466482bd199607f40e780f709a604f207bc0070176337c1608cc900c2044466182c3199e0af46658317056e33340a281b901ae02040e780ff00621b7c7598e17077a39ba03bc0070176337c1608cc9057a) (ReplayFast.packedGroup 6 0x1aea0e0c0170c25036600b80d8806b005c01a41b9802e36020dbc21b005d06a62de80a3052d069e4fb8c3b140106362368e08831713cc37241898b76194a0bfc32718c235f20bdc323052105ce19180a30b7a0a620b4c5b91589057627d81aa82b3197432a85f682ab3c14148411b8c2e186408d414f86f610b20a6c0bf034d052e246848b0069042e6c28a53098628ea03ec30502160a8403e86f682930314060851a80e301c4059803b0001051620f85aa828311140ae413d918e232c2c488c48233196c3328af8822f196c332884b064621ac439888311220cac31d8707111d04561c386d28223135c38140ff85c6196c1ca40fd86da391473d40118a76004207cc0f9081903ee112822b006903e61958337109903de0cd842c81c3271c2e689c881bf07ac45240db832a281a06bc32b1d99034619b8edc819f1404064c47d095902fe0978137006902f60738e9681770f9c25d40b98b7a2c1205bc8bb135502ce01c88848163111461340af8b762cba055c50513f1020e0bc843680ab01546de408183821f7203ece3f1d660fd433e407781c22a2203ac1390262062a037c47914d21c5c271406b8a0a1faa034c20710c5019e1fc855d07ed0196242866e80af11646d8404f8702068a026c11d183d01061958b28807f00fc53685cd14dd00fe2e185c914d500de04882868067371436880318a420d42017c81b0a9900960318024805727bc4fa8377141900a60c4818f03b208f2009c013088227fa001c003079600a42cc859314c100a61e58a670a8a0f2c626402581a2113c34640238b6e08ac58b4005800a33e4676827b19e500462dd81ac801b0dbc1fd8432801716f46364009948619ca003c44303961012002c0051ab209fc6a14005850209f469f4003860e1b0c1cc8a0880030004664824f0022000c002400180020aac66782ad19be335c0018cc50bfe080a001c001000603ec666829d19960a8c66f829f199202e40158cc10022313c0038cd300121a3c2d784b90226336a004c00301f633340038cd300020a7c66484cd0b19001e000829d19960a8c66f829f05fe3322002c0fd0005000600080b70056330400180db0022313c1398cd719be110c0028cdb199217fc196400585d2334c0088c4f0886111466d8cdf0af200c2000c0010006030c0e240018056330400180db0022313c66781c7000e0ff400180db0022313c0158cc1199e071c003802b1982333c0e38011189e017400180db00021014347800919a2002c01b803d198e081400180c3017e02f40088c4f000a091c2af8035196e0d8c66a8cd304d63372005c02b1982333c0e38011189e017400180db000238aa004c011189e00fc0064001999e00ac660800100160024663800d0d1e386403b824b1991003600180db0022033c6274009858e0044109825d0006333c0128cc50f42020c66581770022313c0068009005633040e3800301b61ae4011868f0d2e383437c81b719be0cc421a40258022313c0408cc3010a335400480010056330400180db000a01bc35c81930d1e05cc7178cdb0a0a1062011c1431bee1ae2007c4cb09a2270a001c02519a6000c007845906d1003e0128cd30022313c001802b1982071c6678029001e0704661808900d6072466d861301f1000e66b8029004a334c001802319920a7c0088c4f028a00bc668803f07b61bac1b2808502fd00be0208ccb011600a40128cd300d6000c0118cc9053e0044627814500ba003c1b1802f1cde021466a845301b20af466f80330abe0d941e281788067008c66481f70d8d00be0128cd3005e3674017802519a6114c66a8085031a157c019404199ae00a40128cd30006008c664829f0022313c0a2805d001e020c0fe83d510ce39bc2af86f10d261e2c6688363005e1bfc4d7820119aa337c06b85a7035209b419581cc805f00446278003078a00ba019c0290006008c664829f0022313c0a2805d06ad00a666b82a719b6000c0118cc9053e05140088c4f005600a4667802519a601ac222843f19be3354046861280570014007814c804b335c001802319920a7c0088c4f028a0f4422084d30829008e00182c70022313c01282c119be335c011831119a5008e01980250582337c0018cd7057e333c15c8ccb053605140088c4f19ba0f9c0158245198e1bfc0114033804a0b0466f800319ae17bc22282b91996020c15f8ccf0536032403481450022313c002800f078a00ac663820507da334c66e803319b600c42af814d1982071c0a440338022313c02e80050396052c20280370e26015a015c08300ba00f413d81fb00e21a3c34b8ead0df209a477d802b05a60ca42e28404804708140018011189e009415c8ccb0582337c14d80d7019201a40028cd50b4e008c3458cd100b200d41b18cd307ae15841228a02804b335c0348003058e003c66e801901b200940268cd3051a00cc12340258022313c66e8003028a0014007804f19a615e422c845319be336c66a8243029a0094020404f8abe004462783e7000605141468cdf08ae01d2015c29d07c500960e48cc08007000c666401387a20fc2001ccdd01ee000c00c800f0ac6159466f8cd3056e0a4a001c011189e0094033806900d6330411c8cc919a60f5c0018795060a333c12a8cc703f200f4038868f1c1a3864009813d19be02e42ff84b319b5000e012802b00d6)))) (q (q (q (ReplayFast.packedGroup 6 0x28408880fb0da2130400786d3085e005c639403182aa097200ec2e30b6e0a6414a822519c9006e00e8225014d001e01680750062001c2d9801909f618941c5801b0c4609340e64007800e18c4368817d0cea012c2e6856311ba23b40198934806301d409180070da20384318802d00ca0534103858b0062082a0a6c4cb1762255a091c00701ff18c407086d10cea012c2c585cd0ac605bc4b3404b81c600c402540e18466162c0f74075805a01d407085b302990386016800700ea071c36881230356162c0cb80e111ca08e427980fe835700b40038075038e1b44091803113ba00b400381c711ce06ac4374123800e048c2c580e110b222744a2826b0f1e1e34469893116b22e2c50b81eb0d660cd451484490cae0d4c7138c0a82471b1c4b288d51266251c4b6889f0f26216c0198a290122086c01b81eb066a0ccc14281a1101e0b34263826302460dcc2848e08838f16d427c8387046a10420cbc331162a17342b1816f91da2372070c0e11832277a07cc4d111f1038e268894e80eb1b44003807481c309ac01889de80eb18c40cb8675009636d407c404b89a20382003c02d00961b4426081150032001c03a807b17ae04d4337838d0c3e06e412181fd0afe177407181c7042205bc12a8721040a0c4a0c0c581166208f430f8bc882230dfc1da83f28097012c31886d1032e0d3c5b4867481f303e40f983508097012c31b800f0c8d012e370892c800f00b40258b11157e0dbc6028213078a157c2f485450b3a1c6c38e8261022223740038637093a191c2688292800f2334423875b0eb2224c0488631085a2d4c01b8b5501de100c200840f053a29dc0038674822300b40258c050426127408884dd10a62b3c42a4111805a0f142af85e9009615142ce83bb180a084c55f836f1622127426e8213147e22644a08785022224b4139803716aa1184236833510cd044644c871f1281012e02581110c6e191c574803111c5044657488d0809706040258637041e06040258b6315d2210a025c18100960444428885910ba20fc10d8b830982203c1b782e710ae25f442a41818302012c08882eb0abe17a401683c50356167438e8d8305f2130408e811f02460bdc374828703f208544768331115d0a1e17586370b8200b403d89a313be1f244df89d3063e100c281848309c506ae5b1872316c60bac0168d8305f2130408e82f70dd2152414d88b1115a100c21584e6830304442af85e9005a0f140d5859d128a22744b3878f0f1a24c438e83c10c6228a40488e1703d60d4c5038351033a0b2416683350302144435841ab83562ba444d41ab8222012c10d8d7f05fa0bdc2608643023a182c374854f06de06ac14382c7040616fc53b8c73125d0a1e143803703360d4c495427595d22562025c6e10096225446e88cf1306236a025c6e10096214c43d8b63108109ce6da892c80971b84016804b129a01ec4d189c480971b84088855f005a012c26e829b04e9012e51483c51132250449689510f0e1e1410d80910dfa0a1c6bf82c9059a203c12f8263058e13041be837300962964013807b18ae092c3f04111805a044413942759156086c4e241118b6a13e41c3841108763af41f98111143909ce13982750c6e191c1468292853701ec4d1429380622382146c27304ea00b46c1807b1346003a13ac02d113225344a888cf043614cc36884c116ee153a139c27306de13445fd427384e600b413a8ebd179a0fe2139c273051a211c42c885d16be20fa146c273051a0dbc48b88dd101e234a146c02d04ea3af41fc84c1166e1b14468427384e62274449883f0a922082139c273108e086c42c427384e613440c342758b6a09d421d84f5143a1782139c549122e234a07fc2eb0c7e11d45ca4055871e015207ac5b705c603fc4fe822d01ea0a62120c241052109be6c1896e805b2634016403193ae0cc4018426d95d22572135c9311b6a2162132c12505f6125a0c3c495093611dc09288d0802f005c0c386a4847f0dd450c422f9b0625a2057c0ff015d07561c18bb4819b006406681d50345089e10980cc80ab13ec2dc816911e204c402a41d5890e122401a41b180f6135c1fc4035845e089c01a40cd8362078431181d48037006c1c9823f00ab0334315801903fe188c310861d00a9093609888b8848f0e2c5eb414d8716135c0a640f58d4203d44d3424589962662120cb5105290536066801903fe188c29f814c847f00640f0830104770e4c0e641f5818a03540fa423993ba26fc4e9863513bd012e4c8804b07f108d63ce8ba4841f2204323420d89961344513420b8996273a104c4d71b61081e4748676840b1994104407589f6188c03a82d68407198c32c85f880ab01540c8420180b230020fec5db076e16020fbcae91201076e2658a4683ab198c0d1417386de11ac38f40ab91ea05ca035c06b005b02ac01681d50da2076c4dd8637114a07ce290867683b725dc6da886483ab00b44278db5125102ae01681d503b618dc6c184c1026a1ba433b85030155076e0ea83af1b0507560168b3f127901ae4c7893f0c7a01ac4fd402d805a24a4016833712ed07460f58aa30be20d4a0e7c2db05c203620d4c5010a55052e19181a8802f005c0a5414d802e053202ac01700a903ee00b80fa817f005c05f4075802e01d20e6c0170d95072e00b89d4838f005c0f941c5802e) (ReplayFast.packedGroup 6 0x13746d48451037e29ca010c5b30041074610d8b7a81f30cac4f640dd81f2220a038c0dd0ea601c20cbc19711b1072e29e81ac838f22a419588b2801b170c00640a98c76141423b84c315ce36fc5e386730cee06f40768445055e02a425e41b992ea16244b5419191060ea443a41398c46154c0c840e7920e04e2059c0e704d200f427540a18ab602ca027c469009e1bca04fc0a1013d06ce5858b090cd10036299800c82e70cac0b941b1934228b4568890282f72a34488407580ea26ca099c1330341053e75d8213069e1694163825f02f5052e5938b210e3101d64878ebb13ce0cac2d2821303660b1c12f827b118e01d41478323029605ec0478291143e29b453585bb14c606c41d185331472053c2f8854a83673be44f341b193ce0cac03a832309f606ae50381e3009902ae77c82c7015501d6446809b13cd008603a8020834f2a442d6419790c204944aa417b8b6e05ea09cc139121506360728f031e11061e00b89748303136c289413f827e225a042c063010a111c737417d802e290a0b9c5c30c0619e426f80d682df05e46288430828f11740a340c5818a20ea03ac38b00ea07fa0b4c5bb0a7e08a40d641558c4608c40dc40679772019a0a6c4c91979019e03380bf02d1050611d8074827f22f40928844801b182400685aa827324442c4890e813f207c47e409d813e027450441238116021c14a404d84ae013476640258792009203ac62300ea22e208cc0911179035606a82f4822b266c26189a0822322f426188be81ff2554261895e81f322fc0488a1481eb22240f589e0818f031c0d340e394921c4451a40e181220a0a06dc9e1059e231206cc2d70c3e1502066c4c510f9029e00b8c7e805700ac05340cb8936124424a40c7818e28d41ba83791435031e1bb8379141d03161d28756813f11bc04f40c38a0a2942004c1f1001102e65fa82c4814f08fc5194039918a165c46540138072004a04fca0908d627c204ec4671441026e06b80db04ad01fe1b7842c80f30dcc0c640778116021c14b4075827204c40e64069871e23c2025c3c5009500c6062803080cf14f40ea406585460502009c3d10025013e075856880970f9c40c4033810a1bba018c0cb039500b603f8076804f001c32240178686001e00b800700661b4200bc027005a091c00b4027804e165413a80078c6e191c003802d002e2f5c1b780311826019401385950996291450884091479003e2e184ee800f001c6c1800f0063013c01680310872198c1c5804a809f00c40968d83185e13441228983169500c6016801700620e2c27d804b979a0332018c0270b1e01d2013c00704da00c400b8637000e00b4013866f08ea07dc1758d8303b6183c2a382f6806300b400b8247004f001c04f4017804e00b406380170b2a00c44408031002e16542658275002e16544e68db5064e267a018c04b002d009e00b858f004e00c446a863701f2191a018c017004e165401680311622019a018c0310da2005c027802c80cf2c4c47b4027802e16542c7802d00ce01a401386370c8e13043d183890da501a6033802d162200c2033c0170b1e00c4033806900eb18dc106864680d3253c42d80e300f1019e0188017005a009c6c1804f825a132c26884c1185e21e450581730da500ce2688074804f005c018858f009d005e016801700660e2c0338007004e00b2033c067005a005c019838b0146026a033c017006600b41c58bbf0426001c0338d7e804f0f1447786d2802f001c0fb8027000e027400b8d82804f00b40188027070e01a2051c4c10da501a60d8802c804f00c403480a31b0613041758637124a137410f82190a8e183c265811d020a1ba417586370abe001c5278a131026290420184830d5e37ac18682a9004d028e003826c80d3001c034409b800e2d1413740678716026c03340a189a22dc203ac4cb129500ce003803300ea235a019c0070066027e6c28d82813b25a42c5896e8137360c17584c1044e0bda027c09b013a2154027885c813b134403c409b92a2013c4a54079830e0494132836f0dae084c5df895a80eb222c47d40338066254a034c1db045d019e265895c809f170c5ec4017802e162c0ed404b8b2a191c31b893103a22162019c91710bd00c6003800f0da1008e1c58396802f132c525400f9b0a165458e400b8716300a003c0170016001c2db802d00320b8c515860100461964007401d89ae045200bc00705c617ec2db86010cb200b40058019002e003e11582250372135c00782d6802f2ce42bc8208801f135c02780be8017001c0078017003a002c17189930bf623fc09f401d802e003c00380a306460b8c00e85fa802f001c0078323005a005c17185b7025a08b40114017800e003c00b802d0da213046d889e50da5008e59c801b82ee0a4200bc323013e008a007c0070b6e003c17282050bf6005c04e829900d20a5200bc00f018a030c003802d05ca17ec2f38205002e01e400d86bf07ee0fe41da839c8037026c011400f800e00b400782e30bf6116c35f8db0801f001c016800f002f04b405c80f4801f03fc003800f0c620b8c2db80170036090467282771e0a080c069851b03021b442688a2302fa19da00bc0070c6204642df864702fa19d2007c02d00f6003c35f8066801f001c2db82e3005a01ec35b865b006208942fd85bf0c6200640d980d9003a)) (q (ReplayFast.packedGroup 6 0x140bb824b0012014c4f480050cc21974148806d17da2e745e9803d078a242411a86ff18961df4615403d80120014330865d04960a440368bed17a60a740298b9d007a1d842f78095189501b6315800702790166315808713c1014e12580051556001c3158009151e2a842f88a670cc21974541801b1891001602c8aab0012001403680590abe198432e8c3500a6312c2bc8c1d1212025c125809280a7185430885bf00a615f2002c06d00b202ec0028579186a312c029c05304962e72029c5ef054618ac3168053078a0f6c608801f0086107407e8ada80a700f42f781db054618ac31687610436299c5928a32800b002405d89e9048601b402c855f0c5630d460e8b7f1212025c22085bf0e1e1a245ce803d0bea1a3c3488e0d06be1f04615805302522f4c00280b31bd6088a05dc0591555025e48483f300d5024e14c8b9d00a600f42fa8c2b10463d92036c05900122fb202cc24b00da002402c8a8f17ca0f9c2af8b8501761a5c1dd820480db002402c8a8f17ca0f9c03580e90abe1984316865d0bd62fc42bc8bdd07e60fdc22084c104961a245c280bb007a1a3c348869d1c1a3a3c1af8be1082e014c1ae8acb053204a405b82230442025c0498595092e046202cc55f017a01642f685f1187215e460b83d700d60fcc00489e9018a00f4336869d0d223094747845700a62b541b6841d17cd01662af80bd00b20f1410283c100d903161258b9280b318ac316806b004e0f5c1f38c17181213b42bc801f0086016461c841d15aa03145c940bd8c5618b455085f1017a01ac01383cf152e2a6400f804309da15e420e8a7100b22abc54180c5854603f205ecaa10be2157c06286d1154a0f1455085f1001218ac330865d0b3e299c38d8e0d04962a0c05e8c4907d60a6454c80530f822a72062c62d021503061e28204817b2a0c2a48a96816f00241038acb158209ec56340a180d61354267408b80120972043c21b11d501de31581b880db1a6405e4031853e14bc2fa4019802e28ea004c00900d600c4036801900ee116c2c3825b004e2a5a03bc03100ee096c54c407780120064018806b079e096c550401980620062036c24f04b601b40188007155501b603680310012197c32e807500ee05bc0a9406d8c2a18442bf806d16fd01de01880090c5618b403b406d8cba0024018865f0c5618b41288249155e2aac541800700da020c03bc01f018e2a5a036c007006200240bc8a9d0c56010c1458a97151615242d38a64806301b4004865d02f2197c03b8031010501de315862d0012007c03583df09b201da040c719109101b6036800900d62424004806b07ce0f5c60b4077981a0f8461f4057982e0f5c61a4031808610c2013c3e107b22a8200cc25b15550026004808b0cba198400c8087078a093c12d825517762aac5e98adb00ee031401380a0802726e42e189b68013197c30b808100120edc0ac845308b20302004c01700ae130403d80810caa197400484570bee2dfc1f98239007e0dbc0298107016e2abc61c8c2115be11ec23b80128013015c260807b010218ac004803108ba0fcc5bf836f00ea042405b810708ee08c2084cc4b183a15ac1278bba8013020432f86150c22185c11e845f0012093c2c140098b7e0022083c495016d015e03d80811312015c6d8865f0c2e0edc22980c188b608f400b8a43007e311a040c0810182005c31581070a0a2922083c1cf058e31fc1a780e591d6039449c40c1802e020406040e596c622ca069cad715ed030628d8e07045d020606080d300f60f1432f8617049e095408481c50c9e077c0eb82c502fa077c0eb8325078a18ac5ba8b2d154e310c5db8b99169e0394784803d03f2041c34786910d2e13841128e2f06be0eec181830b010211fc00b810c8213005c08481d8821b043411189e10f6a16820ecc62b161e08bc0ee81d303b231fc5498b65163e2d045d38b8901ca3c24083803d0d1e089454a84e11c5e14d418185c7010108be63f8bfe821318b4163861709fe05f4084801718fe0d3c11781fe8473025401f8c4a82b3116c0ac4235986a2aac03589090aae0f6c6084153950e2a642b58aae820b0cac0ea405b8c7214c402d8b15124a0cc418789d706a23ba408285d70baa12d40a94211854203bc10840f3956203ca119c0ef041108c65298589149108be4e881270e2108564d6821b11bd06fe2eb815280d301a426c40eb962a275c228833105d60d3c1a884dd1b5203ac0df82148457005c03a41ff802e272a0e5c38503950576109815d11f9023e0ff808e81e707fc079404f83fe013a054c1ff015101e60ff8078804b07fc012406583fe0192114c1ff10e1089e0ff8e08844b07fc18e40b183fe02c210ac1ff14e5054e0ff8152842307fc2b3420f83fe0d12106c1ff080900560ff8014841707fc19e420983fe377a103c20704fe0a045e04207970209f45c24205800e167a101c8910b86223a0ffc0170eee16443de41fd96062bcc2f78b0c83f7242c47e8a05019507de43b81eb1381057675d899a811f01843e9407f89f614ac29381e3098206d40ae808f00fd07ce57485050c7619cc06885c312e50656766819504ad07be14e81fb0f0507561a78ebb058e084c380829081e70cc4774835105a20752033c0f300cd076e00b891080f3118403c40af8b662e8405782e313b107561758b1513ae) (ReplayFast.packedGroup 6 0x1f5208dc01714a5046600b895e8227005c4d0410d802e240a085c017130d042600b89ec820f005c4a44101802e23ca07fc017142903f600b89c081f7005c51040f5802e1fea078c01710ed03a600b889081cf005c42240e5802e223a071c01711d5036e00b88de81a7005c46c40cd802e23f2065c01713d5031e00b8a6e818b005c41c40bd802e294205dc017127102e600b88bc816f005c46540b5802e22ca059c017119102c600b89b6815b005c4cb40a1802e22a204fc0171371025e00b8926812b005c4cd4093802e1efa047c0170f75022e00b88a0810f005c4394083802e21aa040c017117d01f600b889680f7005c4244077802e220a003c00700d5013600b89b714de1ed41a888c903c60c8c0ea8663009901d61a6800480e31214002406d823a01960c5800480c308f4002405d846e001202dc2a30411016619a80b080af13140354053829a01aa025ca4913c22b9476e4043971e3aea01ec17f1d7500ee00b89d08003000419f4039800219a2018c4f50009007e77c827b0635006e195814e800b005c00f8a55170e084c00d803114be16dc002832305c60a4412f85fb0b7e305452e403193b6241407989628057086c1cf401f8036007c0578a5e803f006c096807513522a044ed401b918626a452e898312c5002602d80ea800b001400b89da800f11bc264852c800b0014443800510d20cac59f887e800b07ac50389a915d22672001cbe300d5000601d8001000a185430880030056006a001c0010012195432e85fd00d6001c3158b7f000630741e68c34800f0004002862b0c2a184400f803b000e30fc001802b84a615fa00fc03b003d006e00d806b0002002432a865d0bfa197c315862d00061bfc6258bed186a304421885ef0055007e31684d8800300ec002865f0cc2195432e806b02da058c0008b0703660f4c1ee8afd00362bea000c00502da00f40008981001230fc48689bc80030014018865d00121984000829904a603c4148812304f2058c0ad816d009601ac01e865f0c5618b430b801f16e62fa45958bb300fa2ff40e086ad058a22dc07a8a2f171900c612c8004800300140b1816d00d600f4004862b0c5a000445e8031003e30fc486803880632bac0508b068003012c00281630cbe19840008ebd035e05b401e803100b202840048be9008609ec3568bce800300140b1816d009601ac01e865f0cc218b40da8053016e000402b8b5715822e5c0cd80cd0925015e330800502c6012c32f81b5007a01dc0b6805300d618b410d88fd109223ac0cc86ad003e010a000c00915d62bcc140800080a701ac31688bd027e2c1c26288be8097059c002404380122ff45f4834b16e500f601d89810da100ee03d8004806326045cb4027802e28b200fc4c509250016002800780122432002c0090c5a00f4013800700ba27a40218e970d1e007c0b5815700620b2c00b80050076027c07980fe807730c45958c3d088607241064005800a009c003801f02c2055c01e804300620b3c00b804b0076074c32f86150c22185c0898513014a02e40fa8147034a064c01f807115bd012e00489e915da07f457185ff01a500c600f816b02c218b40ff8031160601b461840318012010c01e80050be21a1c315834313c200bc475401f8012001412e8017007a010c02b801f042600c4315862d01c60b3c316862b05fa225c47e881f03d607ec06586a9109100c600b88eb164624e200fc0270086001c01e8005003e005c02b8213007600244f4862b009609e40298061006213744b54061823a18b431588fd00da07ac04081fa80631a7c01785f1175e13740184057944a2dba029ce970d2e1be431681ff11d60b4c09280b5053e06345ad404b8096039410982cf1852225a025c62b01b5010e0c38009000a1a1c26e81da800f010c53a8007004e01ac0b283f88087012c0b580428097001c01383f900d5010e08e8007152e2a8453f8523154e010c20e841f084a2a74538808d004e01ac00280090cbe198412e83f907e6057c1b584130d7a046c07d80ac8087009c0218aa1000a2a1c030803d14fe148c553800700d600241fc815f14f206ec0328aaf0bfe2a4c09d8305126d010e01e8aa10be22aaa003c01f04260dbc550803d0c562aac2f8800714de203c5334027800a002412e83c50c5618b40138043152e2a841cd836315320f3c5554043804e2a841ec8aaa804f010c0258c09004e30d2025c043078a015c315862d000a002410084ec8087012c00fc0050115006e316862b003e197c32e801a807b00245f28a8f007a0f9c5f6403d807a00245f2816502c2010a01ec00915e62f945478005174627a401e868f0c5a005c029817b032e020c43e812708ca36d4197808e810718b40048a8f000a2e8c4f4806d17d2057c58d812715ae0d3a03bc62b0c5a154451a405380122f945478005174627a40048193007600f43488df300a62c6c56b8101025601b45f4816b16c20d3c317406d8986124a029c00902be055c021cbe90a4a2d8201ece9700121e2c5ed865f0c5618b432e83c507a2007c5ee801b8086020a002c005001200f45f280c5003609ec0bb8bca80370024002803d186a092c330865d003601b201ec005049600f40bb862b00a6039c0038075010e137403b4087800e18ac07380090436299c2f885eb012a2fc2029c00917da2e7413d8bd2807b))) (q (q (ReplayFast.packedGroup 6 0x1c7c5aa80370a9e203c077853700e5025604a80a31dba00ea051c017002a36d403b8b2902ee01c4616807a813f005407d811b12fa05dc03881d6812b02d46da80e6811f00ec6da807680df005400e806f0322066c0538edd00762a8c03b408b802a308c02e406f814e01bc115801506820074047808b003a13e40b6816301b1023e00e82530117327c0c98d5e80df005400e818d01be051a003c09f03ce001a033c015009600c42e181e30ce613fc2818019004e024421440618186037421640578202032c1cf404b818603fa024c17700e2306a019c067002900c6061811a804f01c4030401b8a0619ca002c17700e2001200cc5050101005600d8027002a006407481db027a2084419836f0982046c3698056803f045c0af401580de005401380a8802b006c013804b00de007c02180310b86049417e808b06560ccc0478a57104228a448d81a70c1601242d583590066005471386f10e4e181c0cf86570ce5022e33a860714ad00c6021808302ae03c419580d702e6180c33c817100620fec087404b809601be04a81ff004e2d2404d80cc8097010c01385c30096023c04180db14ae045451f882114521834177806f034e01241b8820b0be61bb40f7406f89320be430581448097009c025808715a2038a025c02700860cac383863b027e01da01ec32b0355009e053801b0096009c07a806f0146022c01e81868117009c07a804b014e01bc05b81c9011502de07a80a701e6028e0e480b480df029c00d806f021202ec31e807f8cea170c021406f814e012c013832300de06aa01ec03d016d012e013801b013e042c0798096804f038c00fc01b03b605e4069401b81a2006c03f80da80370344025801b004e0bb475d80a3003e02e2051cebb05da028c6d3801f0221028e00f80808097034402580948037034400d80c50146025c05389d7162a249418780eb1dd20d442848121037d031600d81d501a1006e06880950276006c06240d183fe009c01d847715b9009e01380e302160344093825681a3009c06880b503fe1aa40f680fc81a3009c071836f021607ac75d40a9824e1c4401d402786de009c0548095019a006c05c809503b216cc0ae81e08153041406d810d01a202a2082c02702ce16dc19186a9020a07b61bd80af002d041608280ac82cf059c051808082cf0dbc0b381eb8426086c601801682cf3aec025c0a30225009e0f68027009604cc59980808097059c025807701472dac054402786de2d2401381eb0366028c57341ed801e07b404a809b169107b600781d5022a1c4408941d5801e095c00785b7024a0cac0d1c11703a9012e092804a805301c40bb84d70376068c1c080058052001202ac38b00a9079e0f58082800b05f4603800483c713bc03b417f85ae130426b80c7178d043e27f817e81ab18240214029821e00a406a870c83bb203c02141d99246005a0bccc0f008504560418125012901be0f1817909f607740f381d9022a01ba0ecc17903ba079c0f181d9065601bc261803a83cf078c27d81dd02f202540ff832b03b1078e27e8101015a03f475d82ed0cce198c18d8ef9020a09ec39141d98cee18140ec41df8076046c3da808083bb140c0bc41d99b1a010a0ebcc2d03b5074e046817c82c3086c0b041cf92fa010a0a5cb29010103e604f80f90212052c0ed405780ae36fa0e4c86d0085071e2be822a838b310402141c18382109c065406182ee01820e0c39f020201f438f807a837701c40bb82d6837304040db8722836714140c58af082cf059c06d41b1878a0eaa035c3a700d506be1e3806a83370f3c035419988e201aa0cbc46300d5064e1e8806a83230f4c035418f88de01aa0c6c3a900d5062e264806a830b165c035418389b6063a002c2c5000905fe144800482fb099c002417b830600120bcc4f7000905de2798004825b192c002407986fa01e202ac4d70345003e06d8043001e01542e985d101c60cac13c812d140e0d3c0f681e70411015607180db065619d431d810c801b0154006416f80fe038a0b3ca1700f5059600781da82c32ca4086400f8086003c0864055803a01ac02a8597002d057e08280828267039c0f580b48233366c107410786ee01aa07ac2ed05d6025a06fc03b0232037c08940e581fe0ffc08340cb8202086c39140c788ce01aa062c1ff1b6a2d22061cbdf00d502f607a815301fa03fc2778edd15ce14141a985d1066a1324108852a8167061400240b1814e3b74089407f95c2043202cc0af002e013405d810b01a200ea026c3230b6e0164026810c80b301640048ae1012d016657080da808b14cc09480fd01c6042c31d850509de095c1768ebb0cee174c2e8811d008a183c10c833b00fe120423f846d044d013608281128087010c06588dd00b2039402680c7003602c2026c8dd00b203942f480cb01620cac0264059819602f40218279018a030c0f58db509de14ac02c8352808702cc05880cb06560d3c02188dc809707ac0994017802e012a009c0170025057600b815c82b7005c10a4111802e04420acc017194d055e00b820282a7005c0fb40f9802e03e206ec01701b9053600b81c6828f005c0c8413f802e06c2061c017018504f600b8a8c822b005c08a409d802e027208bc017022d00fe00b803e824f005c093413b802e328a096c0170ee904ae00b881c8253005c3e84123802e) (ReplayFast.packedGroup 6 0x2e0048001000616ec00a800b039600342508169017d0036260809d002a00341b7849f00220054025842707f6009c27f8526802319ec00180010b7600542818181186634740c48039022e05ac69c80f702a5003600080150006019400881f1007e006a005c003045a0002004c0030002005400e839102aa24ec1168068800700040018009006603f2004c00301c6005401d8123000210740048021001a002c02940098056000e00180090032004c005801f00960054061806101ba01dc1b7806d1601007e00180090032004c00585e90086031c05e400b802a05dc0008625001614f400281388027002400a800300e205dc000801300aa0272009c1650012004c021801f0456006400a8003000218ec033838b0f622f4403240138032004c040401f800600542af8639008600fc29c85ab07f61b6c01340198006006400a800102ee01c400f8025016605043828003004a05ec0048015005e04d400a817700ca06d45f98028805f000c00a8071004a06941b34029800200545f5851b004d00960018009002a05dc038805d02fa1b8c28a4019802a000c038800100320e1428a4019802a000c0bb80710012006401280b300ea05f422a80a502a205240284025802a0004001817700e2007c01a4019802a000c0bb80710032007e04481d2803300540988035000100362818bd5001a35da00bc11b039e03ea009c077168e046a006c0430d0a168c072400980660002001c003022618ec28780a70ced000e000801506560104095810d03be00dc01080768003000400c850f08fa18ec00680030012005c594804109c613941988335029a036c0ad82fd097e040c0094019801a00040018017005e0204089810d02c23aea009c05f04362aa41cf82f7008e0d64177811902850036007800d0002004c00c8b29003e044a009c003000200bc0e78024801b0c8c02c800f002a13ec0008003007a044c0098bd4800300c400a800d000200a2018c01500e219bc006c0450002003476e80fe801b01240068017030a000c000803101fe03ec0c5850515e2032c02680f08063013c00b800d0a920114063803100a610b40898081021a09fc2d24031818e011400b800d030a000c00780530062053c089404f80a6037c03b4049802e041c0ee4045804a000c029802e804b000c000832b015900360128001002e00340dc4025804a01640224025808a17a401240458002005c04e800d0095009600080170086182408380bc803f000c04d80950b6e068a006c10701a9000e08580e30006021c000801f01f9000e00a803b0002000c1918017008a010a001c017016a042c49180e2800300040068003005e0094027402f8656044a012c003002a00740d94003802a000c281801d001200ec20d80c8801b00040128003001a0d4401781e7008201da012c001002a007403d80e303660432001c0250002005400e804902b2042c08981e7000501260008015003a005c024832b06760ce4094803b010e010c31d82ed0a66030c75d82570c1e06640cb8219043e047c23f822680930004024863b011d012604581711d9900be1a8803703cd00b604d81128033003401680371652044a006c03b010e1a0c0854001804a000400a801d002e010c00c8059001a03e200cc0170012005400c81130142056c0c580cf00e22e7c28a401986560064491814a80330cac00a80710a2a0dbc5d68081003236ea000c10b002e000449180b48003005400e841b00760024067812d0002016433d4009802e005403180b100920074004803b083601ac0c685051dba13bc2938529067206bc0cd818f045218244d240098012009401780b1015601260588009005e0c8c0128015002e010c0248045002a13ec01e4049816200240178323004a005427d803d007500be00b8009004a012402b80150226086c27d83a1185a13bc017861f0c4616fc2b081c680af01240ec8024809302d40508ae1010100960b780da80130094037800f0012021c07e810b003f0bb400a803b05f21a0c08e817700e205fa004c025001e00242db801f004a003c04d80250012044c13c84ef0bd2044c0248335066619c4227805b03d20d4c02b852a80b717a4031820903ce0d4a024c63b00c60d3c1a8867503ca07a4227805a8013009400b802b001e00b404d8009012d00de0ca8350805b01dc07480830c760cac03f402b807604240f9810a804b01bc00b8015012a0094015802d0076021c08480fd01c606dc10d8049006e17b45ea402d805a013e1958082805b005c01681d1013e010a016c32b01b500ae0a68094804b02540378017004a02d4199833501ce1c8c05a85e900c601f4514802b0432013c016813306a500b6391806300ae10b40e084470059015e03184410465013e00c813300f214aa015c01501020e7c0248d79083e04cc0d44025812a01bc00b8015004a01dc078807b0436012417b802b1af2143c4be82f105de108c58c80990df900960378017009e015c037809501fa0cd41998153002e005407f80fd06a60b340dc8101019600945ea8048809f005c027810706de0e842f0404f8bd20254031801700e606f438f8b53088203b41ad804f01c21564736840701aa11040cd81b1018215842774073812a005c04880630e3e2d4c220835b033a06840e1810300e6087410b821b041602141a980e2810b0a84077808480e7)) (q (ReplayFast.packedGroup 2 0x8c0018001015e000c00780090002005433d809d001600140dd8503030230cc6b881890836005c0e2802d00ed001600580090002005409a812f001a0e142518005013a19ec00180010b76140c0c08183186635c469880390836045c0ba80070225003600a8137000204bc0e6811d0006003c2dd8a7d0359) (ReplayFast.packedGroup 0 0x2a00040468123025609c40498041004d000600080150006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28881 : (runProg 6 (evenMask 217) (s28881,get4 s28881 0) p28881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h63 h64 h76 h84 h92 h93 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1437 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28881 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4568,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z828 1),(R Z5696 u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1877,Z6592,Z1877,Z1877⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5023 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5972,Z1088,Z1088⟩,⟨(R u57 Z2099 57),(R Z6788 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3319⟩,⟨⟨(R u1 Z389 1),(R (R Z5387 u90 90) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1353,Z6148,Z1353,Z1353⟩,⟨(R u48 Z2402 48),(R (R Z7029 u104 104) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3613⟩,⟨⟨Z625,(R (R Z5516 u93 93) u96 96),Z625,Z625⟩,⟨Z1740,Z6354,Z1740,Z1740⟩,(R Z2662 u116 116),(R Z4324 u91 91)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z885 u20 20),(R Z5750 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1928,Z6650,Z1928,Z1928⟩,(R u121 Z2958 121)⟩,⟨⟨Z292,(R (R Z5220 u91 91) u124 124),Z292,Z292⟩,⟨(R u7 Z1137 7),(R Z6010 u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,Z6855,Z2177,Z2177⟩,Z3376⟩,⟨⟨Z450,(R (R Z5426 u91 91) u93 93),Z450,Z450⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6200,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u48 Z2461 48),(R Z7273 u104 104),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3799⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z5557 u93 93) u107 107) u124 124),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1765,Z6404,Z1765,Z1765⟩,(R Z2692 u20 20),(R (R Z4371 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4927,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R Z5793 u107 107),Z943,Z943⟩,⟨(R u7 Z1984 7),Z6700,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z320 71),Z5287,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z6046,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,Z6884,Z2242,Z2242⟩,Z3428⟩,⟨⟨Z512,(R Z5454 u91 91),Z512,Z512⟩,⟨(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),Z6258,(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2547 121),Z7513,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4104⟩,⟨⟨(R u7 Z716 7),(R (R Z5606 u96 96) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1816 u107 107),Z6450,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2826,(R Z4422 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4964 u91 91) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,Z5854,Z1025,Z1025⟩,⟨(R u48 Z2032 48),(R Z6729 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z5342 u90 90) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),Z6100,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2313,Z6920,Z2313,Z2313⟩,Z3501⟩,⟨⟨(R u92 (R u76 Z584 76) 92),(R Z5483 u91 91),(R u92 (R u76 Z584 76) 92),(R u92 (R u76 Z584 76) 92)⟩,⟨(R u1 Z1678 1),Z6306,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2619,Z7791,Z2619,Z2619⟩,(R Z4266 u90 90)⟩,⟨⟨Z754,(R (R Z5641 u96 96) u124 124),Z754,Z754⟩,⟨Z1834,Z6510,Z1834,Z1834⟩,(R (R Z2873 u117 117) u127 127),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4584 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z5705 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,(R Z6610 u104 104),Z1888,Z1888⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5045 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z5980,Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z6797,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3325⟩,⟨⟨(R u1 Z404 1),(R Z5405 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1360,(R Z6162 u116 116),Z1360,Z1360⟩,⟨(R u63 (R u48 Z2409 48) 63),Z7067,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3647⟩,⟨⟨(R Z646 u93 93),(R Z5522 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1750,Z6366,Z1750,Z1750⟩,Z2667,(R Z4332 u91 91)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4680 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z897,(R (R Z5757 u107 107) u117 117),Z897,Z897⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6664,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u121 Z2964 121)⟩,⟨⟨Z296,(R (R Z5233 u93 93) u124 124),Z296,Z296⟩,⟨(R u7 Z1145 7),Z6020,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,Z6863,Z2186,Z2186⟩,Z3384⟩,⟨⟨(R Z461 u12 12),(R (R Z5431 u91 91) u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1556,(R Z6216 u104 104),Z1556,Z1556⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),Z7301,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,Z3825⟩,⟨⟨Z689,(R (R Z5564 u93 93) u124 124),Z689,Z689⟩,⟨Z1773,Z6416,Z1773,Z1773⟩,Z2738,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4950 u90 90) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),(R (R Z5805 u107 107) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),Z6708,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z325 71),(R (R Z5308 u117 117) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1184,Z6056,Z1184,Z1184⟩,⟨(R u48 Z2247 48),Z6888,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3445⟩,⟨⟨Z519,(R (R Z5462 u91 91) u124 124),Z519,Z519⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),Z6272,(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨Z2576,Z7612,Z2576,Z2576⟩,Z4208⟩,⟨⟨(R u7 Z723 7),(R (R Z5613 u96 96) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,Z6472,Z1821,Z1821⟩,(R u63 Z2830 63),(R Z4447 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4971 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R Z5863 u117 117),Z1046,Z1046⟩,⟨Z2042,Z6748,Z2042,Z2042⟩,(R u126 Z3210 126)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5348 u90 90) u96 96) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1232 u96 96),Z6112,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2336,Z6950,Z2336,Z2336⟩,Z3517⟩,⟨⟨(R u76 Z590 76),(R Z5496 u91 91),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1695 65),Z6320,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2631,(R (R Z7825 u104 104) u116 116),Z2631,Z2631⟩,(R (R Z4280 u90 90) u107 107)⟩,⟨⟨Z772,(R (R Z5647 u96 96) u117 117),Z772,Z772⟩,⟨Z1838,Z6518,Z1838,Z1838⟩,Z2878,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4608 u107 107) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,(R Z5719 u107 107),Z859,Z859⟩,⟨Z1899,(R Z6622 u116 116),Z1899,Z1899⟩,(R u121 Z2949 121)⟩,⟨⟨Z267,(R Z5054 u124 124),Z267,Z267⟩,⟨Z1124,Z5988,Z1124,Z1124⟩,⟨Z2145,(R Z6813 u104 104),Z2145,Z2145⟩,Z3352⟩,⟨⟨(R u65 Z424 65),(R (R Z5415 u90 90) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1365 u28 28) u155 155),Z6172,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u63 Z2415 63),Z7081,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3663⟩,⟨⟨(R Z651 u93 93),(R Z5534 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1757,Z6380,Z1757,Z1757⟩,Z2672,(R Z4348 u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4700,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,Z5774,Z909,Z909⟩,⟨(R Z1971 u104 104),(R Z6674 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z306 7),(R (R Z5243 u96 96) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),Z6028,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,(R Z6867 u116 116),Z2196,Z2196⟩,Z3390⟩,⟨⟨Z473,(R (R Z5437 u91 91) u96 96),Z473,Z473⟩,⟨(R u63 Z1560 63),(R Z6228 u116 116),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2509 57),(R Z7389 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3898⟩,⟨⟨Z702,(R Z5578 u93 93),Z702,Z702⟩,⟨Z1790,(R Z6432 u104 104),Z1790,Z1790⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4955 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z5812 u107 107) u117 117) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1997 7),Z6715,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1202,Z6076,Z1202,Z1202⟩,⟨(R u48 Z2254 48),Z6893,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3470⟩,⟨⟨(R u76 Z574 76),(R (R Z5469 u91 91) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6284,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z7625 u104 104) u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4236⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5623 u96 96) u107 107) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1825,Z6484,Z1825,Z1825⟩,(R u63 Z2839 63),(R (R Z4461 u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4987 u96 96) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1072 u117 117),Z5954,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u48 Z2048 48),(R Z6759 u104 104),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z361 71),(R (R Z5361 u90 90) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),Z6124,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2346,Z6976,Z2346,Z2346⟩,Z3524⟩,⟨⟨Z599,(R (R Z5503 u91 91) u117 117),Z599,Z599⟩,⟨Z1717,(R Z6332 u104 104),Z1717,Z1717⟩,⟨Z2652,(R Z7843 u104 104),Z2652,Z2652⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u76 Z785 76),(R Z5661 u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6530,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,Z2897,(R Z4520 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4614 u107 107) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z873,Z5740,Z873,Z873⟩,⟨(R Z1922 u117 117),(R Z6636 u104 104),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 Z2953 121)⟩,⟨⟨Z271,(R Z5212 u91 91),Z271,Z271⟩,⟨Z1128,Z6002,Z1128,Z1128⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6822,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3359⟩,⟨⟨(R u65 Z431 65),(R (R Z5421 u91 91) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,Z6188,Z1464,Z1464⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7153 u104 104),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3756⟩,⟨⟨Z657,(R (R Z5542 u93 93) u107 107),Z657,Z657⟩,⟨Z1761,Z6390,Z1761,Z1761⟩,Z2680,(R (R Z4356 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4713 u117 117) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,(R Z5781 u124 124),Z935,Z935⟩,⟨Z1975,(R Z6686 u104 104),Z1975,Z1975⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z316 7),(R Z5266 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z6038,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R Z6875 u104 104),Z2207,Z2207⟩,Z3422⟩,⟨⟨Z484,(R (R (R Z5441 u91 91) u96 96) u124 124),Z484,Z484⟩,⟨(R u63 Z1568 63),Z6240,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u57 Z2518 57),(R Z7480 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4080⟩,⟨⟨(R u7 Z707 7),(R (R Z5584 u93 93) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1803,Z6440,Z1803,Z1803⟩,(R u126 Z2815 126),(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4960 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z5829,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u71 Z2021 71),Z6719,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5325 u90 90) u91 91) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1207 u20 20),Z6092,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),Z6897,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,Z3489⟩,⟨⟨(R u76 Z579 76),(R (R Z5475 u91 91) u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u1 Z1666 1),Z6296,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2610 u116 116),(R Z7641 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R (R Z4253 u90 90) u91 91)⟩,⟨⟨(R u71 Z746 71),(R Z5629 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1830,Z6500,Z1830,Z1830⟩,Z2848,Z4474⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5012 u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1076,Z5962,Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z6770,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z366 71),(R Z5377 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6136,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2391 126),(R Z6990 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3550⟩,⟨⟨Z618,(R (R Z5511 u93 93) u96 96),Z618,Z618⟩,⟨Z1726,(R Z6342 u116 116),Z1726,Z1726⟩,Z2658,(R (R Z4308 u90 90) u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z5672 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6580,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R Z2926 u116 116),Z4544⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z830 1),(R Z5698 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1879,(R Z6596 u116 116),Z1879,Z1879⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5027 u107 107) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5974,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2100 57),(R Z6791 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3321⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,(R Z6150 u104 104),Z1355,Z1355⟩,⟨(R u63 (R u48 Z2404 48) 63),Z7056,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3642⟩,⟨⟨Z629,(R (R (R Z5517 u93 93) u96 96) u117 117),Z629,Z629⟩,⟨Z1744,Z6356,Z1744,Z1744⟩,(R Z2663 u116 116),(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4636 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),(R Z5753 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1931,Z6652,Z1931,Z1931⟩,(R u121 Z2961 121)⟩,⟨⟨Z293,(R (R Z5222 u93 93) u96 96),Z293,Z293⟩,⟨(R u7 Z1139 7),(R Z6012 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,Z6856,Z2180,Z2180⟩,Z3378⟩,⟨⟨Z457,(R (R (R Z5427 u91 91) u93 93) u117 117),Z457,Z457⟩,⟨(R u126 Z1546 126),Z6204,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u48 Z2463 48),(R (R Z7285 u104 104) u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3800⟩,⟨⟨Z679,(R Z5561 u93 93),Z679,Z679⟩,⟨Z1767,Z6406,Z1767,Z1767⟩,Z2731,(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4928 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z947 84),(R (R Z5794 u107 107) u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1986 7),(R Z6702 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3079⟩,⟨⟨(R u71 Z321 71),(R Z5290 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z6048,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u48 Z2243 48),Z6885,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3430⟩,⟨⟨(R Z514 u12 12),(R Z5456 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),Z6260,(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2548 121),(R Z7520 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u7 Z719 7),(R (R Z5608 u96 96) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1817 u107 107),Z6452,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u63 Z2827 63),(R Z4424 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4966 u93 93) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1030,(R Z5855 u124 124),Z1030,Z1030⟩,⟨(R u48 Z2035 48),Z6741,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5343 u90 90) u96 96) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1221 84),Z6102,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6926,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3503⟩,⟨⟨(R u92 (R u76 Z586 76) 92),(R (R Z5486 u91 91) u124 124),(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,⟨(R u65 Z1689 65),Z6308,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,(R (R Z7810 u104 104) u116 116),Z2620,Z2620⟩,(R Z4268 u90 90)⟩,⟨⟨Z758,(R (R Z5643 u96 96) u117 117),Z758,Z758⟩,⟨Z1835,Z6512,Z1835,Z1835⟩,(R Z2874 u117 117),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4592 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R Z5708 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R Z6612 u104 104),Z1893,Z1893⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5047 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,Z5982,Z1105,Z1105⟩,⟨(R u121 Z2126 121),Z6806,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3326⟩,⟨⟨(R u1 Z405 1),(R (R Z5406 u90 90) u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1361,(R Z6164 u116 116),Z1361,Z1361⟩,⟨(R u63 (R u48 Z2411 48) 63),Z7070,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3649⟩,⟨⟨Z647,(R (R Z5523 u93 93) u107 107),Z647,Z647⟩,⟨Z1752,Z6368,Z1752,Z1752⟩,Z2668,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z902 84),(R Z5758 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6666 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z297,(R Z5237 u96 96),Z297,Z297⟩,⟨(R u7 Z1146 7),(R Z6022 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R Z6864 u104 104),Z2187,Z2187⟩,Z3385⟩,⟨⟨(R Z462 u12 12),(R (R Z5432 u91 91) u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u63 Z1557 63),Z6218,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),Z7344,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,Z3854⟩,⟨⟨Z699,(R (R Z5573 u93 93) u117 117),Z699,Z699⟩,⟨Z1787,Z6424,Z1787,Z1787⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z4388 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4952 u91 91) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5808 u107 107),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u7 Z1993 7),(R Z6710 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z326 71),(R Z5310 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1191,Z6058,Z1191,Z1191⟩,⟨(R u48 Z2248 48),Z6889,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3446⟩,⟨⟨(R u76 Z520 76),(R (R Z5464 u91 91) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1614,(R Z6276 u104 104),Z1614,Z1614⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7618 u104 104),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4216⟩,⟨⟨(R u7 Z725 7),(R (R Z5615 u96 96) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,(R Z6474 u104 104),Z1822,Z1822⟩,(R u63 Z2833 63),(R Z4448 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4977 u93 93) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,(R (R Z5864 u117 117) u124 124),Z1047,Z1047⟩,⟨(R u48 Z2044 48),Z6755,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u63 Z3228 63)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5350 u90 90) u96 96) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),Z6114,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2342,(R Z6954 u104 104),Z2342,Z2342⟩,Z3519⟩,⟨⟨(R u92 (R u76 Z591 76) 92),(R (R Z5497 u91 91) u124 124),(R u92 (R u76 Z591 76) 92),(R u92 (R u76 Z591 76) 92)⟩,⟨(R u65 Z1698 65),Z6324,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z7828 u116 116),Z2632,Z2632⟩,(R Z4284 u90 90)⟩,⟨⟨(R u48 Z774 48),(R (R (R Z5648 u96 96) u117 117) u124 124),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1846,Z6524,Z1846,Z1846⟩,Z2884,(R Z4506 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4611 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R Z5722 u107 107),Z864,Z864⟩,⟨Z1919,Z6628,Z1919,Z1919⟩,(R u121 Z2950 121)⟩,⟨⟨Z268,(R (R Z5193 u90 90) u91 91),Z268,Z268⟩,⟨Z1125,Z5994,Z1125,Z1125⟩,⟨Z2151,Z6817,Z2151,Z2151⟩,Z3353⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5418 u91 91) u93 93) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1458,Z6176,Z1458,Z1458⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7107,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3689⟩,⟨⟨Z652,(R Z5537 u93 93),Z652,Z652⟩,⟨Z1758,(R Z6382 u104 104),Z1758,Z1758⟩,Z2674,(R Z4349 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4703 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),Z5776,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1972 u104 104),(R Z6680 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z309 7),(R (R Z5245 u96 96) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),Z6030,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,Z6868,Z2198,Z2198⟩,Z3412⟩,⟨⟨(R u76 Z477 76),(R (R Z5438 u91 91) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u63 Z1562 63),Z6232,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u57 Z2512 57),Z7392,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4056⟩,⟨⟨Z703,(R (R Z5579 u93 93) u124 124),Z703,Z703⟩,⟨Z1791,Z6434,Z1791,Z1791⟩,(R u126 Z2809 126),(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4956 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z5814 u107 107) u124 124),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u71 Z2016 71),Z6716,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z5321 u90 90) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1203 u20 20),Z6080,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2256,Z6894,Z2256,Z2256⟩,Z3471⟩,⟨⟨(R u92 (R u76 Z575 76) 92),(R Z5470 u91 91),(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6288 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2596,Z7627,Z2596,Z2596⟩,(R Z4240 u117 117)⟩,⟨⟨(R u71 Z740 71),(R Z5626 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1826,(R Z6486 u116 116),Z1826,Z1826⟩,(R u63 Z2840 63),(R (R Z4462 u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4989 u96 96) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5956,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2053,(R Z6762 u116 116),Z2053,Z2053⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z362 71),(R (R Z5371 u90 90) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),Z6126,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2380 126),(R Z6980 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3545⟩,⟨⟨Z606,(R (R (R Z5504 u91 91) u117 117) u124 124),Z606,Z606⟩,⟨Z1718,Z6334,Z1718,Z1718⟩,⟨Z2655,(R (R Z7844 u104 104) u116 116),Z2655,Z2655⟩,(R Z4304 u90 90)⟩,⟨⟨(R u76 Z795 76),(R Z5663 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6532,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4615 u107 107) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R Z5741 u124 124),Z882,Z882⟩,⟨(R Z1923 u117 117),Z6644,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z2954 121)⟩,⟨⟨Z285,(R (R Z5213 u91 91) u107 107),Z285,Z285⟩,⟨Z1129,Z6004,Z1129,Z1129⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6823,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3372⟩,⟨⟨Z436,(R (R (R Z5422 u91 91) u93 93) u107 107),Z436,Z436⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6190,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7156 u116 116),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3793⟩,⟨⟨Z663,(R (R Z5549 u93 93) u124 124),Z663,Z663⟩,⟨Z1762,Z6392,Z1762,Z1762⟩,Z2683,(R Z4360 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4716 u117 117) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R Z5786 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1976 u104 104),(R Z6688 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z317 7),(R Z5268 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z6040,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2210 u171 171),(R (R Z6876 u104 104) u116 116),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3424⟩,⟨⟨(R Z491 u90 90),(R Z5444 u91 91),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u63 Z1569 63),Z6244,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2535 121),(R (R Z7481 u104 104) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4084⟩,⟨⟨(R u7 Z710 7),(R (R Z5589 u96 96) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1813 u107 107),(R Z6442 u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u126 Z2816 126),(R (R Z4413 u93 93) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z4961 u91 91),Z88,Z88⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z5832 u117 117),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u71 Z2022 71),Z6720,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3203 126)⟩,⟨⟨Z334,(R (R Z5330 u90 90) u93 93),Z334,Z334⟩,⟨(R u84 Z1209 84),(R Z6094 u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2295,Z6898,Z2295,Z2295⟩,Z3495⟩,⟨⟨(R u92 (R u76 Z580 76) 92),(R (R Z5476 u91 91) u107 107),(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,⟨(R u1 Z1672 1),Z6298,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,Z7682,Z2611,Z2611⟩,(R (R Z4255 u90 90) u91 91)⟩,⟨⟨(R u71 Z748 71),(R (R Z5630 u96 96) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,Z6502,Z1831,Z1831⟩,Z2857,Z4476⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z5015,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1077,Z5964,Z1077,Z1077⟩,⟨(R u57 Z2091 57),Z6773,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R (R (R Z3315 u96 96) u112 112) u124 124) u127 127)⟩,⟨⟨(R u71 Z368 71),(R Z5379 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6138,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u126 Z2393 126),(R Z7004 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3551⟩,⟨⟨Z620,(R (R (R Z5512 u93 93) u96 96) u107 107),Z620,Z620⟩,⟨Z1729,(R Z6344 u116 116),Z1729,Z1729⟩,Z2659,(R (R Z4316 u91 91) u93 93)⟩,⟨⟨(R u1 Z817 1),(R (R Z5678 u107 107) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R Z6584 u104 104),Z1871,Z1871⟩,(R (R Z2927 u104 104) u116 116),(R Z4545 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4576 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z5699,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1883,Z6600,Z1883,Z1883⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5032 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5976,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2115 121),Z6794,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3322⟩,⟨⟨(R u1 Z396 1),(R (R Z5395 u90 90) u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1358,(R Z6152 u104 104),Z1358,Z1358⟩,⟨(R u63 (R u48 Z2407 48) 63),Z7062,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3644⟩,⟨⟨Z632,(R (R Z5518 u93 93) u96 96),Z632,Z632⟩,⟨Z1746,Z6358,Z1746,Z1746⟩,(R Z2664 u116 116),(R Z4329 u91 91)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4640,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z891 84),(R Z5755 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1937,(R Z6654 u104 104),Z1937,Z1937⟩,(R u121 Z2962 121)⟩,⟨⟨Z294,(R Z5227 u93 93),Z294,Z294⟩,⟨(R u7 Z1141 7),Z6014,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,(R Z6858 u104 104),Z2183,Z2183⟩,Z3380⟩,⟨⟨Z459,(R (R Z5428 u91 91) u93 93),Z459,Z459⟩,⟨Z1553,Z6208,Z1553,Z1553⟩,⟨(R u48 Z2472 48),Z7287,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3823⟩,⟨⟨Z680,(R (R Z5562 u93 93) u117 117),Z680,Z680⟩,⟨Z1768,Z6408,Z1768,Z1768⟩,Z2732,(R Z4376 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4935 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z950 84),(R (R Z5803 u107 107) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1987 7),(R Z6704 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z322 71),(R Z5301 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1177,Z6052,Z1177,Z1177⟩,⟨Z2244,Z6886,Z2244,Z2244⟩,Z3441⟩,⟨⟨(R Z515 u12 12),(R Z5458 u91 91),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z6264,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2560,(R (R Z7559 u104 104) u116 116),Z2560,Z2560⟩,Z4112⟩,⟨⟨(R u7 Z720 7),(R Z5611 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,Z6460,Z1818,Z1818⟩,Z2828,(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4967 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R (R Z5858 u117 117) u124 124),Z1032,Z1032⟩,⟨(R u48 Z2038 48),(R Z6743 u104 104),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z339 7),(R (R Z5346 u90 90) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1224,Z6104,Z1224,Z1224⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6934,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3505⟩,⟨⟨(R u92 (R u76 Z588 76) 92),(R Z5494 u91 91),(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,⟨(R u65 Z1692 65),Z6314,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z7822,Z2623,Z2623⟩,(R Z4272 u90 90)⟩,⟨⟨Z761,(R Z5644 u96 96),Z761,Z761⟩,⟨Z1836,(R Z6514 u104 104),Z1836,Z1836⟩,(R (R Z2875 u117 117) u127 127),(R Z4498 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4600 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z5714,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,Z6614,Z1895,Z1895⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5049 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5984,Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z6809,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3328⟩,⟨⟨(R u65 Z415 65),(R Z5409 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1363 u28 28) u155 155),Z6166,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2412,Z7076,Z2412,Z2412⟩,Z3651⟩,⟨⟨(R Z649 u93 93),(R Z5524 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1753,Z6372,Z1753,Z1753⟩,Z2669,(R Z4345 u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4688 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z903 84),(R (R Z5759 u107 107) u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6668 u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z298,(R Z5239 u96 96),Z298,Z298⟩,⟨(R u7 Z1148 7),(R Z6024 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,Z6865,Z2188,Z2188⟩,Z3386⟩,⟨⟨(R u76 Z467 76),(R (R Z5433 u91 91) u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1558,Z6222,Z1558,Z1558⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R Z7378 u104 104),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,Z3866⟩,⟨⟨Z700,(R (R Z5575 u93 93) u124 124),Z700,Z700⟩,⟨Z1788,Z6428,Z1788,Z1788⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4390 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4953 u91 91) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z999 84),(R (R Z5809 u107 107) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1995 7),(R Z6712 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u71 Z327 71),(R (R Z5316 u90 90) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1196,Z6060,Z1196,Z1196⟩,⟨Z2250,Z6890,Z2250,Z2250⟩,Z3447⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5467 u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z6280,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7622,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4220 u107 107)⟩,⟨⟨(R u71 Z733 71),(R (R Z5619 u96 96) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1823,(R Z6476 u104 104),Z1823,Z1823⟩,(R u63 Z2836 63),(R Z4452 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4983 u96 96),Z141,Z141⟩,⟨Z1049,(R Z5866 u124 124),Z1049,Z1049⟩,⟨(R u48 Z2045 48),Z6757,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u63 Z3229 63)⟩,⟨⟨(R u7 Z343 7),(R Z5353 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),Z6118,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2344,(R Z6957 u116 116),Z2344,Z2344⟩,Z3521⟩,⟨⟨(R u92 (R u76 Z592 76) 92),(R (R Z5499 u91 91) u117 117),(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,⟨(R u65 Z1704 65),Z6328,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u179 179),(R Z7830 u116 116),(R Z2635 u179 179),(R Z2635 u179 179)⟩,(R Z4292 u90 90)⟩,⟨⟨(R u48 Z778 48),(R (R Z5650 u96 96) u124 124),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1848,(R Z6526 u116 116),Z1848,Z1848⟩,Z2885,(R Z4508 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4612 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z869,(R (R Z5723 u107 107) u124 124),Z869,Z869⟩,⟨(R Z1920 u117 117),Z6632,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2951 121)⟩,⟨⟨Z269,(R Z5198 u90 90),Z269,Z269⟩,⟨Z1126,Z5996,Z1126,Z1126⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6818,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3355⟩,⟨⟨(R u65 Z428 65),(R (R Z5419 u91 91) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1459,Z6180,Z1459,Z1459⟩,⟨(R (R Z2449 u107 107) u112 112),Z7122,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3691⟩,⟨⟨Z653,(R (R Z5538 u93 93) u117 117),Z653,Z653⟩,⟨Z1759,(R Z6384 u104 104),Z1759,Z1759⟩,Z2677,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4704 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R Z5777 u124 124),Z917,Z917⟩,⟨(R Z1973 u104 104),(R (R Z6682 u104 104) u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z314 7),(R Z5256 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),Z6032,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2202,(R Z6869 u104 104),Z2202,Z2202⟩,Z3413⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5439 u91 91) u96 96) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u63 Z1563 63),Z6234,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2515 57),(R Z7469 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4060 u90 90)⟩,⟨⟨Z704,(R (R Z5581 u93 93) u117 117),Z704,Z704⟩,⟨Z1794,Z6436,Z1794,Z1794⟩,(R u126 Z2812 126),(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4957 u91 91) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5826 u124 124),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u71 Z2018 71),Z6717,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z5322 u90 90) u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1205 u20 20),(R Z6082 u104 104),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u48 Z2259 48),Z6895,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3472⟩,⟨⟨(R u76 Z577 76),(R (R Z5471 u91 91) u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1659,Z6292,Z1659,Z1659⟩,⟨(R Z2607 u116 116),Z7634,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4244⟩,⟨⟨(R u71 Z742 71),(R Z5627 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,(R Z6488 u116 116),Z1827,Z1827⟩,(R u63 Z2842 63),(R (R Z4464 u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5000 u124 124),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5958,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2083,Z6764,Z2083,Z2083⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z363 71),(R (R Z5373 u90 90) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1254 57),Z6128,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2382 126),Z6983,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3546⟩,⟨⟨Z609,(R (R Z5506 u91 91) u124 124),Z609,Z609⟩,⟨Z1723,Z6338,Z1723,Z1723⟩,Z2656,(R (R Z4305 u90 90) u124 124)⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z5669,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R Z1868 u116 116),Z6572,(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z2913,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4616 u107 107) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z5744,Z883,Z883⟩,⟨Z1924,(R Z6646 u116 116),Z1924,Z1924⟩,(R u121 Z2955 121)⟩,⟨⟨Z289,(R Z5216 u91 91),Z289,Z289⟩,⟨(R u7 Z1132 7),Z6006,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,Z6850,Z2164,Z2164⟩,Z3373⟩,⟨⟨Z440,(R (R Z5423 u91 91) u93 93),Z440,Z440⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6192,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7164 u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3794⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5551 u93 93) u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1763,(R Z6394 u116 116),Z1763,Z1763⟩,(R Z2689 u20 20),(R (R Z4362 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4724 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R Z5790 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z6690,Z1977,Z1977⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z318 71),(R Z5275 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z6042,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2212 u171 171),(R Z6879 u116 116),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3425⟩,⟨⟨Z493,(R (R Z5445 u91 91) u107 107),Z493,Z493⟩,⟨Z1574,Z6248,Z1574,Z1574⟩,⟨(R u121 Z2541 121),Z7503,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4088 u107 107)⟩,⟨⟨(R u7 Z713 7),(R (R Z5596 u96 96) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1814,(R Z6444 u116 116),Z1814,Z1814⟩,(R u126 Z2818 126),(R (R Z4415 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4962 u91 91) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5833 u117 117) u124 124),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2023 71),Z6722,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,(R Z6096 u116 116),Z1212,Z1212⟩,⟨Z2306,(R Z6899 u116 116),Z2306,Z2306⟩,Z3498⟩,⟨⟨(R u76 Z581 76),(R (R Z5478 u91 91) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1674 1),Z6300,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2612 u116 116),(R (R Z7725 u104 104) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R u71 Z749 71),(R Z5638 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1832,Z6506,Z1832,Z1832⟩,Z2858,(R Z4478 u107 107)⟩⟩,⟨⟨⟨Z194,(R Z5019 u124 124),Z194,Z194⟩,⟨Z1079,Z5968,Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z6781,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3317⟩,⟨⟨(R Z386 u104 104),(R (R Z5380 u90 90) u124 124),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6142,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2394 126),(R Z7022 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3609⟩,⟨⟨Z621,(R (R Z5513 u93 93) u96 96),Z621,Z621⟩,⟨Z1731,Z6348,Z1731,Z1731⟩,(R Z2660 u116 116),(R (R Z4319 u91 91) u96 96)⟩,⟨⟨(R u1 Z823 1),Z5693,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1874,Z6586,Z1874,Z1874⟩,(R Z2928 u104 104),(R Z4548 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4580,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z5700 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,Z6604,Z1885,Z1885⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5034 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5978,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2117 121),Z6795,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3323⟩,⟨⟨(R u1 Z398 1),(R Z5403 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1359,Z6154,Z1359,Z1359⟩,⟨(R u48 Z2408 48),(R Z7063 u104 104),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3645⟩,⟨⟨Z638,(R (R (R Z5519 u93 93) u96 96) u124 124),Z638,Z638⟩,⟨Z1749,Z6360,Z1749,Z1749⟩,Z2665,(R Z4331 u91 91)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4644 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),(R Z5756 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6656 u104 104),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u121 Z2963 121)⟩,⟨⟨Z295,(R (R Z5231 u93 93) u117 117),Z295,Z295⟩,⟨(R u7 Z1143 7),Z6018,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,(R Z6861 u116 116),Z2185,Z2185⟩,Z3382⟩,⟨⟨Z460,(R (R (R Z5429 u91 91) u93 93) u124 124),Z460,Z460⟩,⟨Z1554,Z6212,Z1554,Z1554⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z7295,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,Z3824⟩,⟨⟨Z683,(R Z5563 u93 93),Z683,Z683⟩,⟨Z1770,Z6414,Z1770,Z1770⟩,Z2735,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4937 u90 90) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z969 u91 91),(R Z5804 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1990 7),Z6706,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z324 71),(R Z5305 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,Z6054,Z1182,Z1182⟩,⟨Z2245,Z6887,Z2245,Z2245⟩,Z3443⟩,⟨⟨(R Z518 u12 12),(R Z5459 u91 91),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z6268,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2564,(R Z7607 u104 104),Z2564,Z2564⟩,(R Z4192 u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z5612 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,Z6468,Z1819,Z1819⟩,Z2829,(R Z4432 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4968 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R Z5860 u124 124),Z1044,Z1044⟩,⟨(R u48 Z2041 48),(R Z6746 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z5347 u90 90) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1227 84),Z6108,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6940,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3506⟩,⟨⟨(R u92 (R u76 Z589 76) 92),(R (R Z5495 u91 91) u117 117),(R u92 (R u76 Z589 76) 92),(R u92 (R u76 Z589 76) 92)⟩,⟨(R u65 Z1694 65),Z6316,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2626,(R Z7823 u104 104),Z2626,Z2626⟩,(R Z4276 u90 90)⟩,⟨⟨(R u48 Z768 48),(R (R Z5645 u96 96) u124 124),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1837,(R Z6516 u104 104),Z1837,Z1837⟩,(R (R Z2877 u117 117) u127 127),(R Z4500 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4603 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z5715 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z6620,Z1897,Z1897⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z247,(R (R Z5052 u117 117) u124 124),Z247,Z247⟩,⟨Z1123,Z5986,Z1123,Z1123⟩,⟨Z2136,Z6812,Z2136,Z2136⟩,Z3351⟩,⟨⟨(R u65 Z418 65),(R (R Z5410 u90 90) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1364 u28 28) u155 155),Z6168,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u63 Z2413 63),(R Z7077 u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3661⟩,⟨⟨(R Z650 u93 93),(R (R Z5530 u93 93) u124 124),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1755,Z6376,Z1755,Z1755⟩,Z2671,(R Z4347 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4696 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),(R Z5766 u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1957,Z6672,Z1957,Z1957⟩,Z3018⟩,⟨⟨(R u7 Z304 7),(R Z5241 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z6026,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z6866,Z2194,Z2194⟩,Z3388⟩,⟨⟨(R u76 Z470 76),(R (R Z5435 u91 91) u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1559,Z6224,Z1559,Z1559⟩,⟨Z2507,(R Z7381 u116 116),Z2507,Z2507⟩,Z3868⟩,⟨⟨Z701,(R (R Z5577 u93 93) u117 117),Z701,Z701⟩,⟨Z1789,(R Z6430 u104 104),Z1789,Z1789⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4954 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z5811 u107 107) u117 117),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u7 Z1996 7),Z6713,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 Z328 71),(R (R Z5317 u90 90) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1197,Z6068,Z1197,Z1197⟩,⟨(R u48 Z2253 48),Z6892,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3469⟩,⟨⟨(R u76 Z573 76),(R Z5468 u91 91),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6282,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7624 u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4232⟩,⟨⟨(R u71 Z736 71),(R (R Z5620 u96 96) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1824,Z6478,Z1824,Z1824⟩,Z2837,(R Z4460 u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4986 u96 96),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1070 u93 93),(R (R Z5869 u117 117) u124 124),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u48 Z2047 48),Z6758,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u63 Z3230 63)⟩,⟨⟨(R u7 Z344 7),(R Z5360 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1244 57),Z6120,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2345,Z6973,Z2345,Z2345⟩,Z3522⟩,⟨⟨(R u76 Z594 76),(R Z5500 u91 91),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1712,(R Z6330 u104 104),Z1712,Z1712⟩,⟨Z2651,(R (R Z7835 u104 104) u116 116),Z2651,Z2651⟩,(R Z4296 u90 90)⟩,⟨⟨(R Z779 u12 12),Z5660,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1853,(R Z6528 u116 116),Z1853,Z1853⟩,Z2888,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4613 u107 107) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z871,Z5738,Z871,Z871⟩,⟨(R Z1921 u117 117),(R Z6634 u104 104),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2952 121)⟩,⟨⟨Z270,(R (R Z5206 u90 90) u124 124),Z270,Z270⟩,⟨Z1127,Z5998,Z1127,Z1127⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6820,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3357⟩,⟨⟨(R u65 Z430 65),(R (R Z5420 u91 91) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z6184,Z1461,Z1461⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7127,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3696⟩,⟨⟨Z654,(R (R Z5540 u93 93) u124 124),Z654,Z654⟩,⟨Z1760,Z6386,Z1760,Z1760⟩,Z2678,(R Z4352 u91 91)⟩⟩,⟨⟨⟨Z35,(R Z4712 u117 117),Z35,Z35⟩,⟨Z928,Z5780,Z928,Z928⟩,⟨(R Z1974 u104 104),(R (R Z6684 u104 104) u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z315 7),(R Z5259 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),Z6036,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2206,(R Z6874 u104 104),Z2206,Z2206⟩,Z3418⟩,⟨⟨(R u76 Z481 76),(R (R Z5440 u91 91) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u63 Z1566 63),Z6236,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2516 57),(R Z7472 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z4076⟩,⟨⟨Z705,(R (R (R Z5582 u93 93) u117 117) u124 124),Z705,Z705⟩,⟨Z1797,Z6438,Z1797,Z1797⟩,(R u126 Z2813 126),(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4958 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1008 84),(R Z5828 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2019 71),Z6718,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z5324 u90 90) u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1206,(R Z6084 u104 104),Z1206,Z1206⟩,⟨(R u76 Z2283 76),(R Z6896 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3488⟩,⟨⟨(R u92 (R u76 Z578 76) 92),(R (R Z5473 u91 91) u107 107),(R u92 (R u76 Z578 76) 92),(R u92 (R u76 Z578 76) 92)⟩,⟨(R u1 Z1663 1),Z6294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u116 116),Z7637,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4248 u124 124)⟩,⟨⟨(R u71 Z745 71),(R (R Z5628 u96 96) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1828,Z6492,Z1828,Z1828⟩,(R u63 Z2843 63),Z4472⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5010 u124 124),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5960,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2086 57),Z6766,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z365 71),(R Z5376 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6134,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2384 126),Z6986,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3547⟩,⟨⟨Z615,(R (R Z5509 u93 93) u96 96),Z615,Z615⟩,⟨Z1724,Z6340,Z1724,Z1724⟩,Z2657,(R (R Z4307 u90 90) u124 124)⟩,⟨⟨Z811,(R Z5670 u124 124),Z811,Z811⟩,⟨(R (R Z1869 u104 104) u116 116),Z6576,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R (R Z2925 u104 104) u116 116),(R Z4540 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4630,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,(R Z5745 u124 124),Z884,Z884⟩,⟨Z1925,(R Z6648 u116 116),Z1925,Z1925⟩,(R u121 Z2956 121)⟩,⟨⟨Z290,(R Z5217 u91 91),Z290,Z290⟩,⟨(R u7 Z1135 7),Z6008,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2173,(R Z6854 u116 116),Z2173,Z2173⟩,Z3375⟩,⟨⟨Z446,(R (R Z5425 u91 91) u93 93),Z446,Z446⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6198,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u48 Z2459 48),(R (R Z7165 u104 104) u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3795⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5553 u93 93) u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1764,Z6400,Z1764,Z1764⟩,(R Z2691 u20 20),(R (R Z4364 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4922 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z942 u20 20),(R Z5791 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1981 7),(R Z6694 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z5283 u107 107) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z6044,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2215 u171 171),(R Z6881 u116 116),(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3427⟩,⟨⟨Z509,(R (R Z5452 u91 91) u124 124),Z509,Z509⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),Z6252,(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,⟨(R u121 Z2542 121),(R Z7510 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4100⟩,⟨⟨(R u7 Z714 7),(R Z5602 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1815 u107 107),Z6448,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2825,(R (R Z4416 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4963 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z5835 u124 124),Z1023,Z1023⟩,⟨(R Z2024 u104 104),(R Z6726 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5338 u90 90) u93 93) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1215 84),Z6098,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2310,Z6900,Z2310,Z2310⟩,Z3500⟩,⟨⟨(R u92 (R u76 Z582 76) 92),(R (R (R Z5479 u91 91) u107 107) u124 124),(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,⟨(R u1 Z1677 1),Z6304,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2613,(R (R Z7789 u104 104) u116 116),Z2613,Z2613⟩,(R (R Z4264 u90 90) u96 96)⟩,⟨⟨(R u71 Z751 71),(R (R Z5639 u96 96) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1833,Z6508,Z1833,Z1833⟩,(R (R Z2872 u117 117) u127 127),Z4492⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5021 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5970,Z1082,Z1082⟩,⟨(R u57 Z2097 57),Z6786,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3318⟩,⟨⟨Z387,(R (R (R Z5386 u90 90) u107 107) u117 117),Z387,Z387⟩,⟨Z1352,Z6144,Z1352,Z1352⟩,⟨Z2401,(R Z7028 u104 104),Z2401,Z2401⟩,Z3610⟩,⟨⟨Z623,(R (R Z5515 u93 93) u96 96),Z623,Z623⟩,⟨Z1739,Z6352,Z1739,Z1739⟩,(R Z2661 u116 116),(R Z4322 u91 91)⟩,⟨⟨(R u1 Z825 1),Z5695,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1876,Z6590,Z1876,Z1876⟩,(R (R Z2929 u104 104) u116 116),(R Z4556 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28881 ok28881)
