import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s16222 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543707692) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 108861583835156) (lf 15369281669) (lf 15369281669)) (lf 101553901350691461164236816) (lf 3490133)) (node (node (lf 95118293082253) (lf 126457259802696) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446959) (lf 114362363281476) (lf 62126769446959) (lf 62126769446959)) (lf 120410684874907) (lf 1026915279751708683)) (node (node (lf 46732801155093) (lf 17047437396) (lf 46732801155093) (lf 46732801155093)) (lf 175926223028272) (lf 16040878283) (lf 125353386082390)) (node (node (lf 8117414157133615890572) (lf 8191029983444245594120) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 119311039013001) (lf 3260681) (lf 139651667558424))) (node (node (node (lf 1204359) (lf 112162266251316) (lf 1204359) (lf 1204359)) (node (lf 1351817) (lf 7969786155846221561878) (lf 1351817) (lf 1351817)) (lf 8265082710607389065360) (lf 3457393)) (node (node (lf 1695889) (lf 2080852) (lf 1695889) (lf 1695889)) (node (lf 16174817457) (lf 130856380121176) (lf 16174817457) (lf 16174817457)) (lf 123710025195679) (lf 100064618528822)) (node (node (lf 100065692762246) (lf 123159933026400) (lf 100065692762246) (lf 100065692762246)) (lf 14161600707) (lf 17114718415) (lf 131950456012912)) (node (node (lf 14966579355) (lf 7674737322161552801800) (lf 14966579355) (lf 14966579355)) (lf 1679437) (lf 3293463) (lf 125352379449368))) (node (node (node (lf 10000375941) (lf 1026919677798547508) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 7453376403172240179226) (lf 97318390292645) (lf 97318390292645)) (lf 1540282755513507862) (lf 9060401163)) (node (node (lf 5435957257) (lf 2080888) (lf 5435957257) (lf 5435957257)) (lf 12148056213) (lf 123710025212113) (lf 15033491552)) (node (node (lf 10404098780955983101962) (lf 91269531746326) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 125907571875973) (lf 1859763) (lf 139649519812632)) (node (node (lf 106113677893777) (lf 7305631306099873546252) (lf 106113677893777) (lf 106113677893777)) (lf 990906280989720716) (lf 3227943) (lf 112160655638556))) (node (node (node (lf 79791760533807327459983364) (lf 125356540198966) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 7453376409769309945894) (lf 3154468903) (lf 3154468903)) (lf 66526426865737) (lf 9060679704)) (node (node (lf 10134659219) (lf 1026930674257133640) (lf 10134659219) (lf 10134659219)) (lf 12685058221) (lf 1859779) (lf 1080973870792310856)) (node (node (lf 1279038238836817932) (lf 5534689829625983565832) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1646665) (lf 140204243271902) (lf 15301640216)) (node (node (lf 11476983971) (lf 7305631310497920057364) (lf 11476983971) (lf 11476983971)) (lf 16040714443) (lf 3547567) (lf 139648446398492)))) (node (node (node (node (lf 155659) (lf 918828887621337132) (lf 155659) (lf 155659)) (node (lf 56628540137507) (lf 118757188632596) (lf 56628540137507) (lf 56628540137507)) (lf 132505178595529) (lf 3539287)) (node (node (lf 112710479093893) (lf 13690896460) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124826914795126800) (lf 7969903275824812474438) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 990912328639266970) (lf 12080701492)) (node (node (lf 98966516703378) (lf 139653278367828) (lf 98966516703378) (lf 98966516703378)) (lf 12953575585) (lf 15973564586) (lf 9329115222)) (node (node (lf 2080595991) (lf 7305631303900850290696) (lf 2080595991) (lf 2080595991)) (lf 972891882211819656) (lf 3195149) (lf 125351037141016))) (node (node (node (lf 1335435) (lf 125356405981236) (lf 1335435) (lf 1335435)) (node (lf 10994466657705893576714) (lf 8191246163922941165590) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 8855446076609772716176) (lf 3408249)) (node (node (lf 1302663) (lf 983126) (lf 1302663) (lf 1302663)) (lf 12148170915) (lf 140202699612319) (lf 12886007872)) (node (node (lf 13745439023113) (lf 1080989262948466788) (lf 13745439023113) (lf 13745439023113)) (lf 1613893) (lf 202317723713616) (lf 918820090991050776)) (node (node (lf 35736342749209) (lf 8191291192222633558024) (lf 35736342749209) (lf 35736342749209)) (lf 114912724082885) (lf 3162395) (lf 6641602571436743295004))) (node (node (node (lf 13221666949) (lf 1026919677798563892) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059277) (lf 91270202834976) (lf 103915460059277) (lf 103915460059277)) (lf 48934106603593) (lf 94567060045848)) (node (node (lf 10805715085) (lf 105561170034752) (lf 10805715085) (lf 10805715085)) (lf 170428463505430) (lf 123709890961617) (lf 983051)) (node (node (lf 120407194820755) (lf 118757993938976) (lf 120407194820755) (lf 120407194820755)) (lf 1026930679425286276) (lf 17114783927) (lf 119858847449112)) (node (node (lf 864779649745649808) (lf 7969885229540465754124) (lf 864779649745649808) (lf 864779649745649808)) (lf 5302214727) (lf 3391789) (lf 123155772080156))) (node (node (node (lf 221195) (lf 109964048269376) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 8781541983078813581350) (lf 7449600047) (lf 7449600047)) (lf 53332287234073) (lf 10469212171)) (node (node (lf 10403111059) (lf 119860458618956) (lf 10403111059) (lf 10403111059)) (lf 1564735) (lf 23891583012) (lf 1026932874287022156)) (node (node (lf 103914386186389) (lf 7305577260705321746440) (lf 103914386186389) (lf 103914386186389)) (lf 48933703852103) (lf 1148553160883421374) (lf 105558753935384)) (node (node (lf 1351717) (lf 7305658332095684329492) (lf 1351717) (lf 1351717)) (lf 1712209) (lf 3293511) (lf 1008892086491807772)))) (node (node (node (node (lf 548883) (lf 119858310840364) (lf 548883) (lf 548883)) (node (lf 12282290339) (lf 7305631311597431685142) (lf 12282290339) (lf 12282290339)) (lf 132506252353741) (lf 3408225)) (node (node (lf 7526974222789667537028) (lf 13691191372) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686383) (lf 114362497499206) (lf 16174686383) (lf 16174686383)) (lf 15101305037) (lf 918833285130780683)) (node (node (lf 47830433718291) (lf 14630715478) (lf 47830433718291) (lf 47830433718291)) (lf 12953460897) (lf 16175194343) (lf 1035951068658057312)) (node (node (lf 6375596055) (lf 7305658325498614562824) (lf 6375596055) (lf 6375596055)) (lf 13893214411) (lf 3162383) (lf 123151745466392))) (node (node (node (lf 7158066364012550996100) (lf 7527136372163099492404) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 122055857782806) (lf 783720904639398026) (lf 783720904639398026)) (lf 186922882998292) (lf 3506553)) (node (node (lf 1695903) (lf 16107913328) (lf 1695903) (lf 1695903)) (lf 819754100241744018) (lf 1843297) (lf 13690830855)) (node (node (lf 48929945346057) (lf 108860778528776) (lf 48929945346057) (lf 48929945346057)) (lf 55530505183301) (lf 16175186128) (lf 85769960259608)) (node (node (lf 35736342700049) (lf 122054918258696) (lf 35736342700049) (lf 35736342700049)) (lf 112713566560397) (lf 3391773) (lf 98966515908636))) (node (node (node (lf 188423) (lf 1144037462734798900) (lf 188423) (lf 188423)) (node (lf 792728653582860428) (lf 118757993938976) (lf 792728653582860428) (lf 792728653582860428)) (lf 66526963769431) (lf 1138712)) (node (node (lf 14026940553) (lf 109956934828104) (lf 14026940553) (lf 14026940553)) (lf 9076653868811560468630) (lf 1013431976714764496) (lf 2080779)) (node (node (lf 981870491076804746) (lf 1605700) (lf 981870491076804746) (lf 981870491076804746)) (lf 56630687883331) (lf 3080313) (lf 139650056749080)) (node (node (lf 1008911880453079184) (lf 5903633724897170210836) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 7449731143) (lf 3424565) (lf 17046929436))) (node (node (node (lf 1269899) (lf 125357211287616) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 118758665027626) (lf 11745452199) (lf 11745452199)) (lf 15034163400) (lf 85770967367708)) (node (node (lf 7748434236364146507923) (lf 14630436948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 140200686117039) (lf 125909249589412) (lf 123154362794068)) (node (node (lf 103914654638221) (lf 81372987424776) (lf 103914654638221) (lf 103914654638221)) (lf 48933166948361) (lf 3318163) (lf 109956800512024)) (node (node (lf 10773132750418740527108) (lf 7969786154746709934100) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 62127843418185) (lf 3457357) (lf 810742496564248620)))) (node (node (node (node (lf 1138821) (lf 1144037462197927980) (lf 1138821) (lf 1138821)) (node (lf 1368229) (lf 7305649325995941199894) (lf 1368229) (lf 1368229)) (lf 123709085524113) (lf 3391845)) (node (node (lf 81605370723245044590002182) (lf 15033172052) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686381) (lf 130855172161606) (lf 16174686381) (lf 16174686381)) (lf 1576312652513787934) (lf 98965107179572)) (node (node (lf 84023517438318590189256710) (lf 139653009899606) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 13624713411) (lf 140203907735783) (lf 139653278367755)) (node (node (lf 12819112095) (lf 93467615510536) (lf 12819112095) (lf 12819112095)) (lf 13893198019) (lf 3293455) (lf 17047437336))) (node (node (node (lf 4630585349) (lf 918833285667848244) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 7305658335394219212826) (lf 26941055082509) (lf 26941055082509)) (lf 52232775721031) (lf 3416479)) (node (node (lf 2214731789) (lf 17047486560) (lf 2214731789) (lf 2214731789)) (lf 169328347742228) (lf 1585320401457315920) (lf 1138772)) (node (node (lf 10330573015638421454868) (lf 108861046964236) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 125907571876035) (lf 2023651) (lf 94563637493784)) (node (node (lf 87046200935750735069642768) (lf 7305586270103599759372) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 121509793800333) (lf 3277089) (lf 810733702887145500))) (node (node (node (lf 1237127) (lf 109963377180726) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 7969885242734605287460) (lf 3288719403) (lf 3288719403)) (lf 66526426882073) (lf 123154362794008)) (node (node (lf 7674638256168252833928) (lf 1008916274136924232) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12886393012) (lf 1876195) (lf 119860190306376)) (node (node (lf 18143888236557) (lf 1769560) (lf 18143888236557) (lf 18143888236557)) (lf 927851487757353094) (lf 1802428) (lf 688152)) (node (node (lf 11208532131) (lf 8191029990041315360788) (lf 11208532131) (lf 11208532131)) (lf 14966989007) (lf 3522871) (lf 119857237098524))) (node (node (node (lf 80999653353768227677749252) (lf 13422461000) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 108864402407486) (lf 16040452263) (lf 16040452263)) (lf 15034163400) (lf 11543085067)) (node (node (lf 29139004497941) (lf 17046356052) (lf 29139004497941) (lf 29139004497941)) (lf 864796144030826654) (lf 1108016365720846502) (lf 9060679764)) (node (node (lf 8117288054694580748428) (lf 6493929528659879837704) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 114912455614661) (lf 3547567) (lf 139651399090200)) (node (node (lf 125906229436579) (lf 7969876226739257507860) (lf 125906229436579) (lf 125906229436579)) (lf 53331750363153) (lf 3375445) (lf 112161729380396))))) (node (node (node (node (node (lf 155653) (lf 17047060524) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 111060607123476) (lf 125906229502117) (lf 125906229502117)) (lf 123709085573325) (lf 3539285)) (node (node (lf 112710479126669) (lf 131954818023496) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416605713) (lf 8191327254005001420868) (lf 35737416605713) (lf 35737416605713)) (lf 999920078253867210) (lf 1035922481355735084)) (node (node (lf 46732801187861) (lf 1026943867054456916) (lf 46732801187861) (lf 46732801187861)) (lf 175926223028256) (lf 16040681643) (lf 126452897726550)) (node (node (lf 2214846487) (lf 82472499068936) (lf 2214846487) (lf 2214846487)) (lf 7969930299079227113608) (lf 3293449) (lf 5772050456))) (node (node (node (lf 1335431) (lf 12080283700) (lf 1335431) (lf 1335431)) (node (lf 1450121) (lf 107762206408726) (lf 1450121) (lf 1450121)) (lf 8855378520966094717072) (lf 3482023)) (node (node (lf 1302667) (lf 1785942) (lf 1302667) (lf 1302667)) (lf 16174686353) (lf 140202833862863) (lf 1035927978913873974)) (node (node (lf 100066162565254) (lf 125358956281956) (lf 100066162565254) (lf 100066162565254)) (lf 15235342531) (lf 17114718383) (lf 17046757496)) (node (node (lf 14966579351) (lf 7969885227341442498568) (lf 14966579351) (lf 14966579351)) (lf 1495239061920104516) (lf 3408153) (lf 139653278367768))) (node (node (node (lf 11074117765) (lf 98964100251700) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511147) (lf 108861986488346) (lf 103915728511147) (lf 103915728511147)) (lf 1540279456911376406) (lf 123154362793995)) (node (node (lf 3288604689) (lf 918839885153534016) (lf 3288604689) (lf 3288604689)) (lf 846776247694688404) (lf 123710025179345) (lf 15033524320)) (node (node (lf 1270031589404983306) (lf 108861718052886) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 125907840311429) (lf 1728691) (lf 12080021528)) (node (node (lf 123705863938193) (lf 7969714092754625363980) (lf 123705863938193) (lf 123705863938193)) (lf 5436465223) (lf 3309863) (lf 10469670940))) (node (node (node (lf 9740205138888510980100) (lf 17047142454) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 7969885243834116915238) (lf 7449468971) (lf 7449468971)) (lf 48933972287513) (lf 17046757400)) (node (node (lf 10403094675) (lf 112158239785036) (lf 10403094675) (lf 10403094675)) (lf 12685058205) (lf 1859747) (lf 109960223457352)) (node (node (lf 1279039888305586188) (lf 5903624711100845686792) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 44535120453701) (lf 140204243271870) (lf 16107044888)) (node (node (lf 12013887651) (lf 7969714097152671875092) (lf 12013887651) (lf 12013887651)) (lf 14966972615) (lf 3162439) (lf 85769960734748)))) (node (node (node (node (lf 286731) (lf 918828887755554860) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 122055723565076) (lf 56628540203047) (lf 56628540203047)) (lf 123709085556937) (lf 3162463)) (node (node (lf 112711552835717) (lf 14631403596) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702701) (lf 111063962566726) (lf 11879702701) (lf 11879702701)) (lf 15101305051) (lf 12080021515)) (node (node (lf 98966046916740) (lf 126451891093588) (lf 98966046916740) (lf 98966046916740)) (lf 106115691323553) (lf 15168258218) (lf 17046757462)) (node (node (lf 4228112411) (lf 7969714090555602108424) (lf 4228112411) (lf 4228112411)) (lf 972891882211803272) (lf 3244301) (lf 8053751832))) (node (node (node (lf 1597579) (lf 131953475846196) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 108861718052886) (lf 11745468587) (lf 11745468587)) (lf 14698569923) (lf 3424633)) (node (node (lf 1433735) (lf 2080854) (lf 1433735) (lf 1433735)) (lf 12148170899) (lf 1008928926708908190) (lf 12885426187)) (node (node (lf 48929945346069) (lf 82472499068936) (lf 48929945346069) (lf 48929945346069)) (lf 46734412128323) (lf 202317723713584) (lf 85767544340504)) (node (node (lf 35736342732825) (lf 114358336749576) (lf 35736342732825) (lf 35736342732825)) (lf 121510062301387) (lf 3195163) (lf 94568469331996))) (node (node (node (lf 13221798021) (lf 1026940573888315444) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511117) (lf 7674737335355692335136) (lf 103915728511117) (lf 103915728511117)) (lf 66526426882133) (lf 98965106622488)) (node (node (lf 11879456909) (lf 8412724209487914467392) (lf 11879456909) (lf 11879456909)) (lf 170427993604118) (lf 123709890961569) (lf 1138808)) (node (node (lf 711654513434574986) (lf 1310752) (lf 711654513434574986) (lf 711654513434574986)) (lf 1026932878448541828) (lf 16577781943) (lf 1008905279020367896)) (node (node (lf 1008894837821505680) (lf 108861046964236) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 6375989323) (lf 3178801) (lf 125354795368476))) (node (node (node (lf 352267) (lf 112163071557696) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 118758396592166) (lf 11879702699) (lf 11879702699)) (lf 66526963769369) (lf 10470121500)) (node (node (lf 14161207443) (lf 1008918474770874444) (lf 14161207443) (lf 14161207443)) (lf 35738356211759) (lf 195719848296484) (lf 1026932871938015243)) (node (node (lf 88521223348365) (lf 7674512142180183867400) (lf 88521223348365) (lf 88521223348365)) (lf 44535120453641) (lf 3162371) (lf 105558888153112)) (node (node (lf 55528894275619) (lf 7969741118750436147220) (lf 55528894275619) (lf 55528894275619)) (lf 53331750412365) (lf 3408201) (lf 1080949680529866780)))) (node (node (node (node (lf 548899) (lf 1008900880974118956) (lf 548899) (lf 548899)) (node (lf 15503646887) (lf 7969714098252183502870) (lf 15503646887) (lf 15503646887)) (lf 123709085556881) (lf 3440993)) (node (node (lf 7527046280383705464964) (lf 17047322700) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607919) (lf 8191327255104513048646) (lf 132504104607919) (lf 132504104607919)) (lf 15101304989) (lf 98965106884660)) (node (node (lf 30238650343447) (lf 17047437398) (lf 30238650343447) (lf 30238650343447)) (lf 869299194305052832) (lf 17114734831) (lf 123154362990688)) (node (node (lf 6375858207) (lf 7969741112153366380552) (lf 6375858207) (lf 6375858207)) (lf 120410282221763) (lf 3211535) (lf 125351037157400))) (node (node (node (lf 872488965) (lf 864790090139303988) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 7305631313796454940698) (lf 1417261) (lf 1417261)) (lf 1531272257522401300) (lf 3539321)) (node (node (lf 1695919) (lf 1785976) (lf 1695919) (lf 1695919)) (lf 1482805) (lf 53332690018337) (lf 13690830859)) (node (node (lf 18143619751945) (lf 118756383326216) (lf 18143619751945) (lf 18143619751945)) (lf 55531042054213) (lf 16175186096) (lf 810742494416699416)) (node (node (lf 53330676293657) (lf 130851011411976) (lf 53330676293657) (lf 53330676293657)) (lf 121510062301381) (lf 3440925) (lf 7527082315773431414812))) (node (node (node (lf 319495) (lf 8486529193584326639668) (lf 319495) (lf 319495)) (node (lf 846773498580123788) (lf 130852622024736) (lf 846773498580123788) (lf 846773498580123788)) (lf 53332287348761) (lf 109960223064088)) (node (node (lf 11879587985) (lf 1008916274136907848) (lf 11879587985) (lf 11879587985)) (lf 1499317) (lf 1013431976714764448) (lf 918844284206678088)) (node (node (lf 981871590588432522) (lf 118760544075846) (lf 981871590588432522) (lf 981871590588432522)) (lf 56630687948871) (lf 25233924184) (lf 12885426200)) (node (node (lf 1008911880453062800) (lf 6051207677487115059220) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 7449862223) (lf 3506485) (lf 8412580074508629049372))) (node (node (node (lf 1400971) (lf 12885884992) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 7969885249331675054128) (lf 12819226795) (lf 12819226795)) (lf 1835225) (lf 1035913685262712860)) (node (node (lf 1220629) (lf 123151745466452) (lf 1220629) (lf 1220629)) (lf 140200686117023) (lf 15369535652) (lf 125353386082388)) (node (node (lf 121506840682637) (lf 5903633718300100444168) (lf 121506840682637) (lf 121506840682637)) (lf 48933703852041) (lf 3449251) (lf 109956934729752)) (node (node (lf 11611185315) (lf 96766955749396) (lf 11611185315) (lf 11611185315)) (lf 62128917192781) (lf 3178833) (lf 981883686356418604)))) (node (node (node (node (lf 1204357) (lf 1080958476622889004) (lf 1204357) (lf 1204357)) (node (lf 1450151) (lf 90170020102166) (lf 1450151) (lf 1450151)) (lf 132505178546321) (lf 3506533)) (node (node (lf 1187975) (lf 15301640276) (lf 1187975) (lf 1187975)) (node (lf 132504104607917) (lf 118760812511306) (lf 132504104607917) (lf 132504104607917)) (lf 1576312102153994270) (lf 139650057429044)) (node (node (lf 84023517546408279848181766) (lf 125352379449430) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 14161584323) (lf 140203907735727) (lf 1080990363466727526)) (node (node (lf 14966595743) (lf 7969786148149640167432) (lf 14966595743) (lf 14966595743)) (lf 14698537163) (lf 3162391) (lf 1026943867054456856))) (node (node (node (lf 2483134469) (lf 8412634130898297126964) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458404) (lf 8191102050933888303130) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 52232775720983) (lf 3383707)) (node (node (lf 3288473613) (lf 131956697071716) (lf 3288473613) (lf 3288473613)) (lf 169328347742228) (lf 1585320401457315872) (lf 1106006)) (node (node (lf 10330573015638421454856) (lf 1146892) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 125907840311491) (lf 2023635) (lf 1008900880973791256)) (node (node (lf 106113677910173) (lf 82472767504396) (lf 106113677910173) (lf 106113677910173)) (lf 990906280989769924) (lf 3178789) (lf 1144013271868014620))) (node (node (node (lf 1368199) (lf 112162400469046) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 108862657576996) (lf 3288719399) (lf 3288719399)) (lf 53332287332425) (lf 125353386082328)) (node (node (lf 1543675923) (lf 109959216545864) (lf 1543675923) (lf 1543675923)) (lf 12953559221) (lf 15369789635) (lf 1008916276754251848)) (node (node (lf 15944730714125) (lf 1818718) (lf 15944730714125) (lf 15944730714125)) (lf 1035937878814244998) (lf 140204310388959) (lf 704536)) (node (node (lf 11476967587) (lf 82473304375316) (lf 11476967587) (lf 11476967587)) (lf 16040730831) (lf 3350935) (lf 1008892084881096732))) (node (node (node (lf 81000833945388945089052676) (lf 13422477384) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 118760007204926) (lf 16040583343) (lf 16040583343)) (lf 122610379350219) (lf 900814492534374444)) (node (node (lf 46731190542357) (lf 125358956118100) (lf 46731190542357) (lf 46731190542357)) (lf 1144019320927797406) (lf 1071983720075411622) (lf 17046757460)) (node (node (lf 8117414157133615939732) (lf 7010438362724686807048) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 119311039013061) (lf 3178761) (lf 112155823800344)) (node (node (lf 12148121765) (lf 107762072190996) (lf 12148121765) (lf 12148121765)) (lf 101553310987325458780586000) (lf 3391829) (lf 11543412780))))) (node (node (node (node (node (lf 286725) (lf 864785694508711980) (lf 286725) (lf 286725)) (node (lf 125906229436549) (lf 7969930269934786052116) (lf 125906229436549) (lf 125906229436549)) (lf 132505178595533) (lf 3359063)) (node (node (lf 112711552868493) (lf 13422755912) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446957) (lf 118760409858116) (lf 62126769446957) (lf 62126769446957)) (lf 999920078253867162) (lf 94567060668460)) (node (node (lf 810733704834072708) (lf 123153356161108) (lf 810733704834072708) (lf 810733704834072708)) (lf 175926222913568) (lf 15973761226) (lf 131950455947350)) (node (node (lf 4228128799) (lf 84671522357256) (lf 4228128799) (lf 4228128799)) (lf 936859236700815496) (lf 3326217) (lf 14630420504))) (node (node (node (lf 1597575) (lf 14631206964) (lf 1597575) (lf 1597575)) (node (lf 96768164659336) (lf 7674737329858134196246) (lf 96768164659336) (lf 96768164659336)) (lf 8855446076609906966672) (lf 3252619)) (node (node (lf 1433739) (lf 15033172054) (lf 1433739) (lf 1433739)) (lf 132504104607889) (lf 140202833862815) (lf 100064618807350)) (node (node (lf 819742003734659206) (lf 1026943868396666976) (lf 819742003734659206) (lf 819742003734659206)) (lf 14161633475) (lf 9372026984762097385646) (lf 774704900767711256)) (node (node (lf 14966841503) (lf 108860778528776) (lf 14966841503) (lf 14966841503)) (lf 1495239061920104460) (lf 3490073) (lf 126451891093528))) (node (node (node (lf 13221601413) (lf 139650057011252) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 118757591285786) (lf 97318390292621) (lf 97318390292621)) (lf 1777753) (lf 9060679691)) (node (node (lf 5436219409) (lf 105558888316992) (lf 5436219409) (lf 5436219409)) (lf 1499191) (lf 123710025179297) (lf 15301640203)) (node (node (lf 120407194837147) (lf 1228822) (lf 120407194837147) (lf 120407194837147)) (lf 1026932878649893058) (lf 135255098540210) (lf 918833285130780696)) (node (node (lf 123708011454621) (lf 7305658327697637818380) (lf 123708011454621) (lf 123708011454621)) (lf 6376005711) (lf 3162411) (lf 10469687324))) (node (node (node (lf 900799099506311300) (lf 1144026467752575030) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 8191246172719034187814) (lf 4228243495) (lf 4228243495)) (lf 66526426865689) (lf 810733703893778460)) (node (node (lf 12013707411) (lf 112158239801420) (lf 12013707411) (lf 12013707411)) (lf 12684992669) (lf 1876069) (lf 139651399606344)) (node (node (lf 88521223397525) (lf 6124985639985762959368) (lf 88521223397525) (lf 88521223397525)) (lf 48933166964805) (lf 140204243140798) (lf 983064)) (node (node (lf 15235113123) (lf 8191075026037589147668) (lf 15235113123) (lf 15235113123)) (lf 16040714439) (lf 3227975) (lf 1026940572277702684)))) (node (node (node (node (lf 548875) (lf 981896880496148524) (lf 548875) (lf 548875)) (node (lf 10846928735012479320070) (lf 130851816718356) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 132505178579145) (lf 3277151)) (node (node (lf 112711552966797) (lf 125358016593996) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030849709) (lf 7969930297422576746566) (lf 132503030849709) (lf 132503030849709)) (lf 14832853197) (lf 12080734260)) (node (node (lf 810733704834072708) (lf 131949449314388) (lf 810733704834072708) (lf 810733704834072708)) (lf 12953559217) (lf 1957999) (lf 125358956118027)) (node (node (lf 6375596059) (lf 8191075019440519381000) (lf 6375596059) (lf 6375596059)) (lf 1663051) (lf 3260685) (lf 17046339608))) (node (node (node (lf 1597587) (lf 12080578612) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 114359276273686) (lf 11611234467) (lf 11611234467)) (lf 14698569875) (lf 3449251)) (node (node (lf 1695879) (lf 15034171488) (lf 1695879) (lf 1695879)) (lf 12282388643) (lf 1144037465621381278) (lf 13422878792)) (node (node (lf 18143619768329) (lf 87970057289736) (lf 18143619768329) (lf 18143619768329)) (lf 55531042021443) (lf 202317723467824) (lf 1008892084880637976)) (node (node (lf 53328528777241) (lf 118756383326216) (lf 53328528777241) (lf 53328528777241)) (lf 114912724082829) (lf 3277083) (lf 774704903452196892))) (node (node (node (lf 1105927) (lf 139652607934516) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 7969885240535582031904) (lf 103915460010125) (lf 103915460010125)) (lf 48934106603545) (lf 100064618266648)) (node (node (lf 14026940557) (lf 1026926276210622528) (lf 14026940557) (lf 14026940557)) (lf 1396149973036613654) (lf 123709890896033) (lf 2080775)) (node (node (lf 8043492070650799079562) (lf 1441840) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1026932878649892996) (lf 139654554501302) (lf 1026919677798285336)) (node (node (lf 1008911880453079196) (lf 111060070252556) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 7449731147) (lf 3211569) (lf 131951865233436))) (node (node (node (lf 614411) (lf 12885590080) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 108863060230186) (lf 12819243183) (lf 12819243183)) (lf 66526426767385) (lf 900805696441352220)) (node (node (lf 12013756563) (lf 1026932873280389196) (lf 12013756563) (lf 12013756563)) (lf 35738356211743) (lf 15369781444) (lf 112159246712908)) (node (node (lf 103914654638229) (lf 7969660047360073564168) (lf 103914654638229) (lf 103914654638229)) (lf 48933166964745) (lf 3187075) (lf 1026926274868150296)) (node (node (lf 55528894341157) (lf 8191102047635353419796) (lf 55528894341157) (lf 55528894341157)) (lf 53331750412361) (lf 3457353) (lf 139648446693404)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94566053740588) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 8191075027137100775446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 132505178579089) (lf 3490145)) (node (node (lf 7527046286980976582794) (lf 704596) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12953460909) (lf 118760544075846) (lf 12953460909) (lf 12953460909)) (lf 14832738461) (lf 98965106901044)) (node (node (lf 47832447000599) (lf 1026943867054456918) (lf 47832447000599) (lf 47832447000599)) (lf 5033730115) (lf 16175194319) (lf 1080989262411497483)) (node (node (lf 10805829787) (lf 8191102041038283653128) (lf 10805829787) (lf 10805829787)) (lf 13758980291) (lf 3244303) (lf 8053768216))) (node (node (node (lf 1409359877) (lf 981890283963154484) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 7969714100451206758426) (lf 26941055131661) (lf 26941055131661)) (lf 186922681532436) (lf 3187075)) (node (node (lf 7600842271574581133446) (lf 2080986) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 20669964324) (lf 53332689952801) (lf 1106004)) (node (node (lf 48929945329673) (lf 122054918258696) (lf 48929945329673) (lf 48929945329673)) (lf 55531042086981) (lf 132507124760752) (lf 11543085080)) (node (node (lf 53330676293649) (lf 7969660049559096819724) (lf 53330676293649) (lf 53330676293649)) (lf 114912724033677) (lf 3178785) (lf 981883685282676764))) (node (node (node (lf 581639) (lf 8855464075059188760628) (lf 581639) (lf 581639)) (node (lf 846771849111306380) (lf 7305658340891777351716) (lf 846771849111306380) (lf 846771849111306380)) (lf 66526426882121) (lf 9060384792)) (node (node (lf 14027071633) (lf 109959216529480) (lf 14027071633) (lf 14027071633)) (lf 1581239) (lf 1013431976714698912) (lf 109960223162440)) (node (node (lf 1286173) (lf 1622086) (lf 1286173) (lf 1286173)) (lf 98531217785703672605851654) (lf 25233924184) (lf 13422362648)) (node (node (lf 2617548835) (lf 7305586274501646270484) (lf 2617548835) (lf 2617548835)) (lf 14027448523) (lf 3522869) (lf 864776898415689756))) (node (node (node (lf 1663115) (lf 17047224384) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 108863462883376) (lf 16040452267) (lf 16040452267)) (lf 1777864) (lf 85770967646236)) (node (node (lf 46730922074131) (lf 125351037157460) (lf 46730922074131) (lf 46730922074131)) (lf 140200551833775) (lf 61029808136231) (lf 126452897726548)) (node (node (lf 121506572181645) (lf 6124994647185017716744) (lf 121506572181645) (lf 121506572181645)) (lf 12101460473106039095364) (lf 3482023) (lf 1008916274136809496)) (node (node (lf 15369281699) (lf 7969849205141493235732) (lf 15369281699) (lf 15369281699)) (lf 53331750395921) (lf 3244369) (lf 8412526040109193527340)))) (node (node (node (node (lf 1335429) (lf 105565196386356) (lf 1335429) (lf 1335429)) (node (lf 11879637129) (lf 7305658333195195957270) (lf 11879637129) (lf 11879637129)) (lf 132506252353681) (lf 3285391)) (node (node (lf 1302673) (lf 16107044948) (lf 1302673) (lf 1302673)) (node (lf 132503030833297) (lf 118761215164496) (lf 132503030833297) (lf 132503030833297)) (lf 123710025195727) (lf 12214919222)) (node (node (lf 100615985488019) (lf 126451891093590) (lf 100615985488019) (lf 100615985488019)) (lf 15235326147) (lf 17114718439) (lf 126452897874022)) (node (node (lf 10671579287) (lf 96766150443016) (lf 10671579287) (lf 10671579287)) (lf 14698504387) (lf 3227927) (lf 123153356161048))) (node (node (node (lf 9463472261) (lf 1144026467618357300) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510458380) (lf 7305676349792728727578) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 48934106488855) (lf 9059893259)) (node (node (lf 2214731785) (lf 17047519332) (lf 2214731785) (lf 2214731785)) (lf 12148170901) (lf 1585320401054597152) (lf 1138774)) (node (node (lf 10330573015638421438472) (lf 87970862596116) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 125907840344261) (lf 2023603) (lf 1026915279751708696)) (node (node (lf 123705863954589) (lf 7305604284502109274124) (lf 123705863954589) (lf 123705863954589)) (lf 990906280989769868) (lf 3195173) (lf 105563585773596))) (node (node (node (lf 1630343) (lf 12214501430) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 118758262374436) (lf 4228259887) (lf 4228259887)) (lf 66526963769429) (lf 126452897726488)) (node (node (lf 1812111379) (lf 139651399204936) (lf 1812111379) (lf 1812111379)) (lf 12953559213) (lf 15369789603) (lf 1026930675263766600)) (node (node (lf 18143888187405) (lf 1949806) (lf 18143888187405) (lf 18143888187405)) (lf 1035941177416278150) (lf 140204310388927) (lf 1785880)) (node (node (lf 12013838499) (lf 7969687075554907602964) (lf 12013838499) (lf 12013838499)) (lf 13893198023) (lf 3440961) (lf 1026906483659014172))) (node (node (node (lf 81000834017446539126980612) (lf 14631370824) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 108864805060676) (lf 1450033) (lf 1450033)) (lf 122610245066955) (lf 94567060373548)) (node (node (lf 29138736029701) (lf 131956025983060) (lf 29138736029701) (lf 29138736029701)) (lf 1581121) (lf 1108012517094375590) (lf 14630838358)) (node (node (lf 8117414157133615939724) (lf 7305586267904576503816) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 114912455598217) (lf 3211529) (lf 1026932871938015256)) (node (node (lf 15369347237) (lf 7674737328758622568468) (lf 15369347237) (lf 15369347237)) (lf 101553901283135817486237712) (lf 3424597) (lf 14631141420))))) (node (node (node (node (node (lf 548869) (lf 1144024268058198060) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 114359142055956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 123709085573321) (lf 3408215)) (node (node (lf 95118293049477) (lf 17047289928) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215908654132681342992) (lf 122058944790596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 999920078253801626) (lf 819754097288069172)) (node (node (lf 85771907383428) (lf 125352379449428) (lf 85771907383428) (lf 85771907383428)) (lf 12953575613) (lf 15973761194) (lf 9060679766)) (node (node (lf 6375612447) (lf 6125039683181291503624) (lf 6375612447) (lf 6375612447)) (lf 972888033719779464) (lf 3178765) (lf 123151745450008))) (node (node (node (lf 1204363) (lf 123157382692916) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 7969885235038023893014) (lf 1400875) (lf 1400875)) (lf 8855446076609906933904) (lf 3375481)) (node (node (lf 1695883) (lf 15301640278) (lf 1695883) (lf 1695883)) (lf 8855301943827497320592) (lf 140202699612367) (lf 139650191646774)) (node (node (lf 18143619768341) (lf 139653010096224) (lf 18143619768341) (lf 18143619768341)) (lf 15235375299) (lf 1974385) (lf 10469212184)) (node (node (lf 1318945) (lf 7969930263337716285448) (lf 1318945) (lf 1318945)) (lf 1495237412451287052) (lf 3522841) (lf 131949449314328))) (node (node (node (lf 11074183301) (lf 1008905279020646452) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059301) (lf 7305658338692754096160) (lf 103915460059301) (lf 103915460059301)) (lf 53332287348821) (lf 85770966892568)) (node (node (lf 9731940489) (lf 105561170018368) (lf 9731940489) (lf 9731940489)) (lf 34638307581975) (lf 123710025113761) (lf 1106040)) (node (node (lf 120407060603027) (lf 108862389141536) (lf 120407060603027) (lf 120407060603027)) (lf 918844288368394372) (lf 17114783975) (lf 98961818288152)) (node (node (lf 123708011454609) (lf 8191102043237306908684) (lf 123708011454609) (lf 123708011454609)) (lf 7449747535) (lf 3309867) (lf 14631010332))) (node (node (node (lf 106507) (lf 139650191228982) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 108862791794726) (lf 7449468967) (lf 7449468967)) (lf 66526963769417) (lf 819740903148535836)) (node (node (lf 14161191059) (lf 1026940575498928204) (lf 14161191059) (lf 14161191059)) (lf 864795044384964764) (lf 23891583044) (lf 112159246417996)) (node (node (lf 88521223397517) (lf 7231790284410349322248) (lf 88521223397517) (lf 88521223397517)) (lf 40136939708425) (lf 140203706269886) (lf 2080792)) (node (node (lf 8338730055520019054755) (lf 87970862596116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16040845519) (lf 3260743) (lf 8412724189696705167388)))) (node (node (node (node (lf 286739) (lf 1144026467081486380) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 7305604289999667413014) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 114912724066449) (lf 3318163)) (node (node (lf 6346382602072256233604) (lf 131955086458956) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460911) (lf 8191291226307494019142) (lf 12953460911) (lf 12953460911)) (lf 14832853149) (lf 900818890580885556)) (node (node (lf 98966516703364) (lf 125358956118102) (lf 98966516703364) (lf 98966516703364)) (lf 12953559201) (lf 62129856897071) (lf 126458468032614)) (node (node (lf 4228112407) (lf 87970057289736) (lf 4228112407) (lf 4228112407)) (lf 120410416455883) (lf 3293453) (lf 14630436888))) (node (node (node (lf 1597603) (lf 17047126068) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 118757322850326) (lf 11745452195) (lf 11745452195)) (lf 186922882998340) (lf 3473785)) (node (node (lf 1433759) (lf 15302606948) (lf 1433759) (lf 1433759)) (lf 12282388627) (lf 1144036915530023070) (lf 13422911560)) (node (node (lf 48930482233367) (lf 96766150443016) (lf 48930482233367) (lf 48930482233367)) (lf 46734412161093) (lf 132507191877809) (lf 1026906483658555416)) (node (node (lf 53330676293661) (lf 8781623031379431981064) (lf 53330676293661) (lf 53330676293661)) (lf 121509793849541) (lf 3293467) (lf 1144008873821437980))) (node (node (node (lf 73735) (lf 8412724202890844700724) (lf 73735) (lf 73735)) (node (lf 846773498580123812) (lf 108862389141536) (lf 846773498580123812) (lf 846773498580123812)) (lf 53332287348809) (lf 1105944)) (node (node (lf 10805715081) (lf 918844283200045128) (lf 10805715081) (lf 10805715081)) (lf 12282290327) (lf 123709622460577) (lf 2080903)) (node (node (lf 981871590655615114) (lf 108864805060676) (lf 981871590655615114) (lf 981871590655615114)) (lf 56630687899719) (lf 25233924184) (lf 98964099989528)) (node (node (lf 8265006124671624773776) (lf 118756651761676) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 6375989319) (lf 3391797) (lf 10469965852))) (node (node (node (lf 1155211) (lf 14631305280) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 8781541985277836836906) (lf 16040468655) (lf 16040468655)) (lf 15034163400) (lf 85770967351324)) (node (node (lf 14161240211) (lf 1080976068808933452) (lf 14161240211) (lf 14161240211)) (lf 140200686117047) (lf 15369781412) (lf 9060401236)) (node (node (lf 121506840682645) (lf 8191020976244990836744) (lf 121506840682645) (lf 121506840682645)) (lf 44535120437257) (lf 3195139) (lf 105561169854488)) (node (node (lf 55528894275589) (lf 91269397528596) (lf 55528894275589) (lf 55528894275589)) (lf 53331750395977) (lf 3391821) (lf 98967589650476)))) (node (node (node (node (lf 1106053) (lf 139649520140332) (lf 1106053) (lf 1106053)) (node (lf 11879637157) (lf 87970996813846) (lf 11879637157) (lf 11879637157)) (lf 132506252353737) (lf 3514795)) (node (node (lf 7527046286980775231620) (lf 1785940) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686289) (lf 122059079008326) (lf 11879686289) (lf 11879686289)) (lf 1826911) (lf 119858847449099)) (node (node (lf 84022336846697872777953286) (lf 123153356161110) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 13356277955) (lf 16175194287) (lf 125353386246244)) (node (node (lf 10805829783) (lf 91268592222216) (lf 10805829783) (lf 10805829783)) (lf 14698520779) (lf 3260687) (lf 17046355992))) (node (node (node (lf 2483101701) (lf 8412580087702768582708) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 7305649328194964455450) (lf 24741897609229) (lf 24741897609229)) (lf 1531272257522401300) (lf 3219847)) (node (node (lf 1140957193) (lf 131956428636256) (lf 1140957193) (lf 1140957193)) (lf 20669964308) (lf 53332287299617) (lf 688139)) (node (node (lf 48930482233353) (lf 81373255860236) (lf 48930482233353) (lf 48930482233353)) (lf 112713432342723) (lf 16174940336) (lf 918828887084204056)) (node (node (lf 87045020344130017658339344) (lf 81373255860236) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 121510062301325) (lf 3244321) (lf 8412526031313100505116))) (node (node (node (lf 1122439) (lf 1035926878395613236) (lf 1122439) (lf 1122439)) (node (lf 846773498580074636) (lf 7674737337554715590692) (lf 846773498580074636) (lf 846773498580074636)) (lf 48934106505241) (lf 9060401176)) (node (node (lf 14027202705) (lf 139651399188552) (lf 14027202705) (lf 14027202705)) (lf 1581237) (lf 1013430876934635680) (lf 109960223178824)) (node (node (lf 18143888236565) (lf 118761215164496) (lf 18143888236565) (lf 18143888236565)) (lf 98531217821735768159698950) (lf 1810621) (lf 13690830872)) (node (node (lf 2886000675) (lf 7969669061156398088212) (lf 2886000675) (lf 2886000675)) (lf 14027448519) (lf 3359031) (lf 918820091528314908))) (node (node (node (lf 42334217805837) (lf 112163608428616) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 118759067680816) (lf 12819226791) (lf 12819226791)) (lf 15034163400) (lf 810742499986800684)) (node (node (lf 46732801122323) (lf 8053768276) (lf 46732801122323) (lf 46732801122323)) (lf 140200551833759) (lf 1108016365720846534) (lf 131950455947348)) (node (node (lf 6936696433977169445004) (lf 6272568599774962565128) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12101460473106039078920) (lf 3514795) (lf 109959216431128)) (node (node (lf 125905692565667) (lf 7305793440084505690132) (lf 125905692565667) (lf 125905692565667)) (lf 62128917192777) (lf 3342673) (lf 109962706092076)))) (node (node (node (node (lf 1597573) (lf 109963242962996) (lf 1597573) (lf 1597573)) (node (lf 1450149) (lf 91269531746326) (lf 1450149) (lf 1450149)) (lf 8855446076609906966728) (lf 3441009)) (node (node (lf 1433745) (lf 983124) (lf 1433745) (lf 1433745)) (node (lf 12953460881) (lf 122060286967896) (lf 12953460881) (lf 12953460881)) (lf 140202833862875) (lf 100064618512438)) (node (node (lf 86871553228934) (lf 131949449314390) (lf 86871553228934) (lf 86871553228934)) (lf 13624729795) (lf 16040911055) (lf 139653412872294)) (node (node (lf 12819095707) (lf 107761266884616) (lf 12819095707) (lf 12819095707)) (lf 8043708269824413548682) (lf 3277079) (lf 139653009899544))) (node (node (node (lf 13221568645) (lf 119858847711284) (lf 13221568645) (lf 13221568645)) (node (lf 1351104630041640972) (lf 7305793443383040573466) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 52232641372183) (lf 9060384779)) (node (node (lf 3288473609) (lf 17047617648) (lf 3288473609) (lf 3288473609)) (lf 12685058197) (lf 123710025212121) (lf 1785867)) (node (node (lf 1269787) (lf 118757188632596) (lf 1269787) (lf 1269787)) (lf 112713432342661) (lf 1859795) (lf 94566053412888)) (node (node (lf 123708011454623) (lf 7969687071156861091852) (lf 123708011454623) (lf 123708011454623)) (lf 990904631520952460) (lf 3162407) (lf 109961632350236))) (node (node (node (lf 9739988966106397196292) (lf 123157516910646) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485359) (lf 7305676356389798494246) (lf 7449485359) (lf 7449485359)) (lf 53332287332377) (lf 131950455947288)) (node (node (lf 1812127763) (lf 1008916275747618888) (lf 1812127763) (lf 1812127763)) (lf 12953559197) (lf 1892579) (lf 1035937874518523976)) (node (node (lf 1279039888305635340) (lf 76974940848136) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 1035941177349128326) (lf 140203773386943) (lf 15033171992)) (node (node (lf 15235063971) (lf 6125039689778361270292) (lf 15235063971) (lf 15235063971)) (lf 14966972619) (lf 3522881) (lf 85769960718364))) (node (node (node (lf 95117487743109) (lf 123158724870216) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416622125) (lf 7969930296323065118788) (lf 35737416622125) (lf 35737416622125)) (lf 122610245001371) (lf 94567060389932)) (node (node (lf 46730922074117) (lf 14630715476) (lf 46730922074117) (lf 46730922074117)) (lf 35738356162593) (lf 1108016365720617126) (lf 123154362794070)) (node (node (lf 8117414155484147122316) (lf 7969669054559328321544) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 119310502109321) (lf 3227913) (lf 112158239719448)) (node (node (lf 15369412773) (lf 7969885233938512265236) (lf 15369412773) (lf 15369412773)) (lf 101553901350691461298454544) (lf 3473749) (lf 125355869110316))))))
set_option maxRecDepth 524288 in
private def p16222 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x75c1144125833a03a4092411b83062ba408d4b4d833e09cc17c4b4b892a02340c04b49888e10c25a3c61909d1043e071814a8213043c00d8108968b0cf42764b4384ea091a1a6c0cd08490d161a2801f06992d060668092967f0c641a34b3d8c32139a1d3c335074d0b6e16d855896732ce42184b3b89b21412595c48d165510a625e84290aa52ce62fb86310aa52cde3148552966b0ca427344db89ba136c0184b3388a2154a14ec45d086210bc079832903020f040d383e909790a36146829c9663154c2ee83028387070c0de80b4965f0a1411e4b2d82060582595c39709052ca626c84ee964f144c29843a580da019c1f983a482bf06bc0af462187b2107405a45e980a617a42f286210b2a002c1074b2580da0f342f04b23891a1222590c0450121073e06a81ce8bc70d542f18062963f137c2824b1d8926060258dc03d01212c660ce80e902952c5e076814a822f063c163811681df052c0a780ef090514962bd806289fb13f429245bf89c616fa191c3d909590c8619183210a892b86570820e962b05cc0b8c1710ab12c4e2bd83c50bc12c461868558961f14842b04b0d89b213b2585c5130a112c261d0807a960f02dc019805e839f131c0e74b05834a0be2581c26d034a2bea563c1a5158d2c0629284df0a152bc628a80b487c70f8c1af4ac784f62b1a573c4d90a1513f626f84fc95832bc40dc458f846a163a1fec5e107f918e631c82f88aff15fc031463984f6158231bc3d706bd18d620b85368c47010c064824d02e2023a30ec55f0959185e2bf805e8b1f01e42c78228863b12440e7431b863a0c6c2a2418d831a178230ac0d5084116661b084768b2f15ec2cb814080ab014c2cc400780aa001a307c18315cd018603380608b43060c2d045f380ce17ca2cfc3730b3d18360238ac080c7013c031405f809e017a106c053041901f6033807c828301a40a0414380d2050a1aac05506a901e6033807886af01541ab411980a2046208dc0510235045e028811680f7019c03d43a387e60e8a2f7c6390bdd172631c85c88b6318e42d845e18c6a183a2b5c6350ad5177e2f085de8bab17842ea45a78bc2169a300c6170c2917de30b86008be3188c2f845ed8c4617b22edc5db0bed16f630e860c8b7318742dc40158c6e00522b7c6370b7900562b780148ad715ac00a4ad380e62b4a123c073048d0e7e03a839e812f01bc04b409380de024a10ac05b042908c60398230824b0164092406580ae0192048c06f0121023e037808e812b01bc04a411f80b2047a0a6c0710299052e038814a82a301c40a8435b80ba0d6a1aec05d06b90d6618f835883c3016c0f045bf89c200c2070c0e1024301640904179817e16fa091c059024505de0bc855702ed2bfe02c819702450d7e02e835e95fb144c2b345a98a7615922cbc6350b51034601f80d0841f014c10740998b2e026257dc0d707b202d257cc28f01690a4614880b48bc7178c2bd4af780e609ac05a4591809e02642c886350af6018c0028598853b0a7405a459d8132167408c4aed858e160a2f9c03300f90ff62f983fc95c702642c886350af6018a307c591013116662cc820e8b87013c01b805e8b4304b405e825b0b07013c2c1860f0b860834007800515c5160e02785830b422bb22dac015013216d42b745c78c1e171a2c9c59301312bd62ee830480c3013c05b807900c22bce2bf858a845301ac114458f8b8e183c2c745dd8c5617722bbc5770c0118b621484ba8c5718b431545fb8c7217ea312c127056d15b6063856c8b8b18d42e245c18c4a1702578c5b70aff18942bf45bf80a616fa577c0d5099e074231dc2b50b9718ec2a845bf806a017a2c4c6370b110a262e582888ae302ec11c82888adb01bc01e808e800f16fc2e1856d0ae215ec2f480068b2b165404c4007800e018a2f2c6250bc92bb602f8003022d17362c486370b992bae03a83d501692ba604c859d8b3a18942ca4007800e0d522cdc6350b352b9e0288037017a04b42ecc05f013217642bd45ad8c3a16b2570cae10b7d2b9631a85be8b5718dc2d545e38c6a178a2dac6370b2506de06181b7013217642da414f80e2053a571c11700be166c570c6350af52b7e06182868c4315c42e145998b8602642b88598850f0a1c2e5c0990b96176631a85908aeb15d4310415380e2054a2bcc5790bb115de2bb863095bb06b425d463b8c52173e31c85ce8ae718ac2b985dd0601175e31d85d695b712342ac4ad9822a0b222fec4150a6916ce2d9862d0bf916962bb85a495af071426b46058c7618122e8c5b30c5a174256ac2a5052602d2569c27304612b4624683970775184e2a784b9085318ac3168612883f107c0508428959f11242174acd803600b41a3424783b6091c1184abb863e2aea565c2dd0ab1167e1b489a483bf18742cf41dd83ba077c2a2435980ba0f741ac4ac985820412563c3e701692b1624883bc9587066c2554ac18582043a305c6350c15074e24883c0839b074c04e81cc957f034c1534abd84de149255dc07507ba0e7a55cc4cd0ab12ade2608558840b07fc27940d180ae03441be806483f308140fc8030956b11ac2a94ab3892a2ac61728558955f0b7c556c4950ab12aae2a88aa989d218a430cc6390c312a9e2488558880f101c20c80b4954b11642a94aa3850a14b20f0c1e104e2085211dc2850475) (ReplayFast.packedGroup 6 0x269402b8357935a015c1b489aa82db008400b82bf02da041211ac025002e12441a34009895a0f2425f84ff0dce0022008c05b15250026260800900ae1c444af400980b6015c4cb871300ba015c4d28361013602b42118ab700ce131c02c8057009a260c4c7843d025e060c05c80110a5e26cc13383d109ea0022008c05700b2260c21e899d00220d5c4cc82350cfd0d5e05580230461004602b84c7131e01644c1843d01520b94087898502b219c2004c59d001200441ab471380ae26b2388c09b002e2dac2ac46e794660f22321c2a705ca04122e5c5cb056d13fe02b89b0897f13fc02b89b1079212fc25645998dd21b9c19886f289ff12b41e481190b320d9c1b7805d09fe130c54b44ff80ba01640108017151e2894262810b020e292c1608155017a04b40c184ff14ad16661e484ad0b3212fe25f85e7931a15622ccc361150e009400b8a33068d13fe56085c2895b16642f3811909fe0dac32184ad0e2113fe02b84ff1359190e1a786fe8bcf046438983610de211845e544ff823213fc38945e5804a005c1a345d995220dcc54a43c98792113a27fc4550dfd113e02e8a00879304641b080ad0136016c02c8bbd06d60d9c1b68a09140e27ec4f789db1416130c321842708420ea41da83b3140626dc1e484ff006602dc38884f5141a14bc2ac89f304b617620efc43d0cad046e4b6836912d504661b080570962046c22789a708de25b2004c5e70bca077c2ca80090231269e25889a697570b045aa49a782360d844d38a9f815a026c51984209527015c1124a338042005c08585c7020d269e5e080570b32113c4d3498180da183a23cc26515d9046e5e0836102361664256844f08f112b61b080ad01360db454e8a9f09fe109a23cc0ad0152026c02e8a93151a12b4213411b82360d842278bca82370d841b3836d023611dc542411b86da2f041b080ad013611e454e84210766046c528861d9302156208dc36d06c211e4056809b17822a7421083b5139e02dc1d48a9b079201b402d8a6b153e016451980a9009a04b45d5834f09ea046c550861d14f52eae309871c946711e451745d98bb226044f345d9809a2eac0c185d889ff02b405484ad8a3212b227dc4ff0a7213ea4e0c0a9013607424dec9bd1466056c4e049bd82ba055c4de4bc58aaa15dc5674bc1978a0dcc5e083611797017423b8a9497932ea42aa4bc7872e141208dc2c704ca046a227c467089e1c1a5e2cbc11787015c02e8930878302341e04bc180ae0dac1b48599135914662a385188c5b18b42aa47178d0a1a640f68716977f18a42e782b4977b015c4b845e3802600142f14bbb80b2015c4c14bb980ba01641b58a27025a29325dbc05d00ae0e2236dc6db088e116c36b46db8db6112437f49af80ba015c4d784f5134511a65db8bb90dfe11a436b4bb988a6115c36d4bb78cb2194c2278656931b008400b810705c6042a4c0c0a90136074416f81ca92df016402b8981131a049c4b74b4b85ca2d2a5dac5cf056d2eb613e8224975701645a4c12d0266276a2fac115142d146602e805b0a3213fa2e3c2e3155916be5d58bac8b5b123c2ac420f82022d22003c007041d163e29f854303cd15fe0ea8267041d0fee1fd857f0be900f601e80c700c9163628f84df09ed09661d8822986320e7a0a0c5490ac5003e11a82290282000c0078258845316bc2d685c70b1a08a4002807884b309642c74bb3864e15120b4c0490695043e0b4810e9763071c20984d4975f0b940be8b1d01c6054a3eecbaf17621cbc08087dc976303e40818788975f1d343db80fb10812eb632386550206192a5d5cbab0cca04043374bab81f603e43494ba9967a18a22d9c0770b652e9e2a385608c6f0e1c31b838a8c0710cc2eac6030baa0ae25d2c49309a92e8e2a482ef0ac92d460cc8b5097430ccc59e4b4389b22b9c5a18504973f0e5c1df4b3f89de13b40258b3e973b1364115850697370b94046825286830ce41a080308b67058c2d984349733173c15c4b9780ea01cc5734ae195c2018a5cac2e90ac52e4e03a8071091e121a5c2c49117092e0603a807315ce01bc015801917012e4619a84e6971f12541de4b8d866a10ba255c4ab0acd2e2e28885329707122c5c14b8988ca04043654b81877e0ef4205834896f7040c365c2b70d87175435ec6330aa51a3607c82b68ca31944365466b85be01bc0388b808ca30b5c328868d0d8619ac07c82b70ba617dc35c8b7f0d791b0e346865116f607143618ab50c52173c15b81010d712e1e0f68aaa970b01d4037841107792e0e03a8071093e121a5c0c493038a05f25bfc44d08612df615b85d50c052dee0378027003201c4085817696ef0b845bb4b7980ea01cc5854b7783f609525bac2c90aa615e43194b738aee10c25b8c5130a692aa6554854e96df056c4e14b6d808a024a0f1c1e303ca15125b5cb4105ca02422b5c05303aa15aa4d4c06d0796178225bc4b3096e26a20f8c1d503e12da602080cb048a024a5b3c19f02952d960698b63833202d25b0c0d3033602d25afc3e506b92d76135824116b7076c118430b833209b418582f896b32a8453584f515292d5e0f082248dd32d5c36983330dd12d5e19a832f0db92d56023810a96a709b417c4b098c2e162a0e7c0b70066073c263842102aa2c225a8c07304e602d25a7c0150af91676028859c95d3)) (q (ReplayFast.packedGroup 6 0x460088bc30006017405c8a75031e06e40088003178601ec02e8361015a026c00b816d0bb210845b58ab880f701ec06d8129017e0d8405680a90136017402d804d0bb2272c0eb8a671516096c0bc857b0afa166c2c4811714f20c240e781cb152d075e012801707520d1a0e5c1911351063e1b08003178600440b980b900f604a431e818f06122704262812900ba016c0268a67152229d454b825b018205e40c88b12831f01ec02e805b14ce2a4453a8a7904b603040c741b980222f0c02e8361061a05cc0874183850a0c120b9c0ad0152026c26781cb0842125430e410f94fa0dbc54840b980ba0d840128017021e02e41a3830c82e3087c27740b98622270426580b8821f0c440b880b981720c4405580a90136008c0e4855905ca08c410f805d00b228ac52d8a6d139604a411b864881730c4402e80b9021e05b20b8c0a90136125418e416d8bb20ed4186410f8152026c4e081c9099605c205cc09b002e0244049817315610046008805d128d0046008810f178606e400180bd006a02e403d410f89622f02008c1b900222f0c001805900ba28940c180bd006a0d84087816d096211c20dcc00302aa075c0dc4249891a0ef20ebc0210152052a0dcc15700ba290a05cc18302d90046008818300f7016402e8a2a80232f0c001803506c202b404d805d017210841d0801100f6075c2c581b883af04cc05e80350c2d01ee056809b06c210841db855880bf2c2403d401180220d84056809b017210841d08bc3000604cc05e803500ba017c2be8589037301ec49c4011815a026c1b080b9084e10845e18003026602f401a805d0156008c1da83ad00be15ec2be8011049a08c44a7803500ba016c02c804d14ce28ac5458a6d01b6075a008c0bd00ba02ac026802300220a6429782310372092454c8b2515150926133826114dd06e602e805b00b228745308a5f14aa29a40368263079a183a05ccbc3000604cc05e80350172185c2db40b989622f0c0018133017a02a402e80210372055405c814b137902e60aa809b002e024424883b5075a156404d8155002e023c0ab8133017a00d4054805d00b601640268021049209340a58a41146e28f451f8a39141e0c542e180db017215f21b2c26115d1075e18a80b880f7057403d40b980d6075c00a407b817201ea001c00306c211d21abc3610b3108e616385a082db04b408dcac100bd01f611c807c80130164511400380060d840128021002e00242488493068e046c083816c82df15dc217411b8042005c083805d00ae046c4b4837113ed046e1b6836512cd0026004800306c202b404d84210766046c234816d80ba015c4b689ff06ce27e208dc361153e002208cc1af09790026001800900ba046c0b6816f06ae04641b48a8d149a2ee425a865886d30d8402e80590db60dcc512843b0ddd05be054809b02de072a0b6c021002e124c0834003821e01641e883c906da28bc004836907a20f2c1e4836d0872125c5048a7702da000c55c812d14a110e602d8a6a8793017402c8a2b00120da41e883cb092e01741e48131025a27fc526816d15710f261e8800906d20f2c24b83c90876195a1e4c05d079227fa001c3cf009a064421f8641017e096c2f0859d0af6000c02f43cb88720d84056809b08420e8402d805900ae013401080170796092c5048a7714d628bc1d483b5017e096c0c88a9b139e26a401982250b0e01ec160815502090f2e21c8361015a026c21083a1084e149c02e805b00b20134010801713fe29cc5138a63061a02fc0c8825b07520ed454489c900da0f2c4d480330512161c03d823902aa2b2452c443986c211a21e8c36107a211a438943d18012125c5de83c98ab205b60b684d286d3015c1b4897106d2113c1b68a088237017408d83c913fe0dcc4fe43c986da0dac502411b80ba015c08d896886d300242ac810f06d2125c1b080ad0136017402d8059043e05b42698427084214bc27d83c906da29ac5178aa1087e13d438143c980ba0c341d4805d00b6016454c8a5b14ce28ac5278a8b07a6099c4c04369892e0d84056809b00ba016402b816d09a6109c2978369134625f44c4843b09661bfa1b4c05b00ba13ec02c805706d225fc4c989af087e1c0a1b4c05708721bfc259898e86af015c23c8356861b29f41b88a9484970d9c1b68a848233125c02e805900ae26244d184b712fa10ec37f410f80ba015c087859f02320da44d0411986da26aa087c713087a0da2004c36102320f2425684bf00120f441b5836706da13042638a9d06c20dac1b3836d098215640b680ab0152026c02d8059061a087c52e8a5114d628bc01b80bd025a060c02f857b0b022b942dc81b9021e0a9c2978aa109ea15fa087c24b021e273c0ac8a44898308d454184c114fd13fe0eb8054898f0f2425f800907a20db42ac816d015602a402d805914a229ac5178a77017a04b40c185a104b62bb416284ff14f511e61b6843d86d62a721e8c4bf001201742ec8009095a0f241e884c709820174527843d0ab211e42c18a7888f3016402e8a2b030604b405e805b08f2299a2c1c0ab015213fe18382f8887b016402e8a2b030604b405e805b14ce02ac04d8021002e0b142d08a75087a156415f830d0c8510f602e80591456016c533852f1532099c2c143d180ba2a5a1b4c05d0bb1063e0c78aec801312fc02e80570012) (ReplayFast.packedGroup 6 0x15c01080170d3a10fc4c481290216278234ec09b015207440ae468997461a72263c64f0d361b1c34486c108a6154c34e86290b9e02a404d8ba303a2131c02c896f0df6279409689d88df704a40998a148d371a6c38586c10cc6114c39185530c5217ec10786fa9363114c33049af88e624e2353c1e904491a8e35385470d4526a60628304934f0e5c59149a385be16b2365c5af0d950e0e19483e907050d9e1b38a8093430d441a985b4933b13d450f498f8252049c4c7456b83fe286a292c0370ad614924cccb4f00c5265e14d85328177017402d84fa807702ec01d4463891e118a277c48b09dd187e27684dd0681073e0e7861e93270b842ac498b838e237a4c2c0f90d95257e1378b6091bf0bcc17880b489df127c26a44bf92be13bc172808d03fa12fa277c4ef1619122603880750911092e12589ac89df136427788df12be0ea4277821f0a6d260629d853d01e125fe1a1865292bf1dbc4af400f8176003a108c2df1191079e10881e691bb112c46e496b85be071458e442187aa10824b4c0490215251e03a894688c7051c231496784d609bc283495f92be2ca2378c26b0461067604e86f0823f067408f495f89b22cfc46f494f833e054a4a3c3190061116e18c845b073d24e647889e312da04b44eb48f191e225fc0998a1291e3049c094898a864b0c941cf45a194a226b453b8a2f0b4229aa46fc4d91676142c0ed88d891b7051424248d38a6e234c299463d88ce18f246cc50b0a2e08c2154c2a9055600c2469c3db08411dae0a384888ed31da43b548c989261562073c08d171d039607280e70a8901864d68061139d1de624784828edf13641e4410f838602d4040810e88c710b4242445788ae1de423184490f2d115e47c878d08ae235a3b5c76f118d1da63b4844b0ed211943b547838f061e3e22584650f1d1de646e844d0ef1231600b802500ae01741a583868ed3231422c87688f071e1422c88f08eef234c3bb8463089a236a3b7c8c9089a1dba0bfc46108da1e0a013c02702fd234e47b878b08ae23523bbc77708921e521adc0030cf50c5e18b835a919f105c1c44847865200223c8c3350f2105fe00c810b02fd072e24b81ca8f230ccc4674775834e2e923b6c413080602d23a5c4590f3d1d1e232844b0f211c4e2fd8b7e8e23040415b46ff888e2e32378c0b1084112ae059827509551b9e0d984ba8bb30d042764283850a14aa13fc1010bb10266141827f01311b8e1978ace8db70fa424b84b88d8714342b04653840213ca2f9c0030ca50dce2f9837308ce1e2c02f88f68be71b6c2f986c28db723cc482845511a51b0e46f8449122d196602b805d013602b432c468f8cda1d2c22c88468cdb11ac22887468cb310941c2464387ce2b0a233c46b08a2119c3b9463d8c7a116423688d88c7b1dd422a879082ff01c4037817e8c570fdc551461d82f605fc06481d0846f06bc25d416180ee03e411b816082bf01dc0af44dd89ba07d4277461b89ba07dc27745d584fa175230bc3351679183e2228388898312442604437886e186a2f9c44b08c223622f1c0af039117860f685dd977e154a2eccb7d037117560d3830485230a8c148440d881a14c22e8c4110a61170e02180968b730c945d945b7882e14c22cfc0430121167622e859b866a2f222ccc45d1671162e1ea84d08b0f033404844378bee10da2c1c1e90569116e1ea845a82df05bc2a94479856e11e42e94581866a00222bfc1af03561e6a2b9c6c305710f061e087d28a23000c37144cb811a0b9414e44c781e60ada14ec29d0aa1130e57a85528983104426844bf8532095a14ec4950c5218c42fd8601053910d621a84b38bee186a193c327096512de19484ec896b0674074814c89670c6427644ad8c52154223cc5f7086911c62ea843088d317742a8445b87c214d2227c45d086d10ee1998ace88730cf427843fb882214da1e8c44b16f50f3622e8b7a832b065405a43cb80061a3a1e4c1fd09dd0f060d6876c876f000c33643b380061b521b9c45b08ba111c46d437182062df421b436d88a21e0a186c0c107f5043e2498bae801f0974007407d87d2043a01dc03b00f9092e125830c86d312345cf431d806e07c2136c26d16c901860198060862b12541e0426789222e02131c0b70be509361f38275016908de2e882b6846b0fcc25c41df83da08fa0ebc1b90aee2a920e7c62b0aa1072e0e28ba4837304045bf418f85de0502003c0bf0bc6001a0bcc047021905ce14582068237112c22140db81b62dbc51a410f86d6043a063c0c7163502f627083950a0902e62498ab080f70114047405f889a114c22c890480231bc422886ee80132ea42a8400380b2004405c800317760db451740038172004402c805700060d9c4c14003823602e40088003031e01641b58a2d00b20d840b98009142e0d8402c807b015a026c21083a1006a02f4099805f1375046e05c8011000605e40c784c3099e016408d815d030e28c20aec059142d046e2678059142e0d9c1b080590236288c02c807b1375046e09980bd006a12c40ae811a831f015c05c8059125505e605c8bbb002202e402c836b1459059e0b3809081730d8423a80b882db15cc2aa41578a2213ea08bc4c90ab102e600180b90252193a06dc15d02ae26fa05cc0030e2604ac0ef801080f702b404d8017076a10845b582350ab1))) (q (q (ReplayFast.packedGroup 6 0x28ae1948b0c918b017402d80570712089420581fd118928861748afc919f017402b88ce93571164385471382721c4c2d149a589261ba617185588dab119422c86ee858f0b1c59846ad80061ab21abc6e906ae1b524b0c05b00ba055a43bc05d00b62d621b3c05d00ae111422e8389082e1b021b1cbc70a7e2caa03ec07d13560d9c548407d80fa0d8c4d24843908621dc1f9888290870fbc1fb888e817f06c426180bf02791ee607d8158832b01c40ca46db8ac20bea23ec47d07be0c921b6c05f06d9162e2a2842b885a10ac01844af8ac612ba268ca53149e13d452441798aca134c2c584d0809305e402484f087730ee459045eb883a14d2271c4e3045a141a126c07304990636034818c8893067c58b43e795a21b6c59543bd8ac60f9c2b2407b8922104429b83bd019601ea21bc335086e2e4203dc3bd00f60eea1bac449159e17ac1ba43e187c208a20f3c22d09c6079a2e6c1a1029d15c61f9852c8077058c12e803b0b9a15c2097c12f12c1186e0d5813112c5176630d85d88f0b20bc0adc7d102062282007c15b001d1d26566804888bf117c3c281030e911dde3dc87770e851ee607c80fb10451d3e3a787b901f603e4421474f8f161cc4081874e924f279c4c78a16909f213c3db81af106d240e0d981ab0f911dde3bb87c302021c9a3bbc10301f21d6213cc1e1042a09e434e458b81aa249a255c26512050c6e1c9831a871f122c2c5418b815e12aa007c18b001d02de245838e806700cc05b434d87aa0d32138c05b04e1143e2488bb0876b03341da44ab85e212aa0bfc17f0eed059e064816685030a04287852a8dff09f41f4852c89671bfc2598b90927b03ec49e443b944210ea513c49315ad288e07d8b388fbf124c3ef492787b6249a304c4430276169c3044a218966139a2d9c33501f616ca211c98908461342022c345069201145624a1d89520f9250ac0b5094e14841f24a13894e2c3a47cc51d163d2346239841708e912fe26c8b45097d1dce47c84650f2d05fe3b8845502fd1dc63b8845908ca23423b8c77108961dca4fac1ed168d27c64f9853f134d27ae56a859093af116436b42af8a820abc15685d892db0cf4279423993ea27c44eb896d13c608e44f5427784ee2c122f1c09f0bc52836289818e8c7318e42b24a0b87aa0e7a0bdc17d008205ea2c3c0410b0d07e6216842b03f10aa6154854484b3142c12a83e104b1281e25088da940b00bc11882750179280e1cb8b0a9403138c4f9465387e614a230fcb2900962c321a0c61f09ba136c1a0865293ff145c57849fd85c20aa416149ef83562cc2479c25104ae155c4f747d9805a007c082445f88be1f6407c883e88bf03ec08087b480bf017c22f846508d623ca22fc05f08be245a3a3c40b03a5117e02f845f11ed0db61b6879d0f16111c3ca436d8e8e11741b644ff835e2522130c26109fd27ee286869c93f329ac1638a2e93ef112c5c649f3872e142a4e8c0cd011d249e13d8b628b230b7c189400b80161642481c2c704191eb62ad854487cb158429c850486bf0f941af47a98182018a27fc06b09fd002e000800b15c11ce61728ad28e5b144c2b1472b8e561cb422e87308e6711942358902826f22843b3845f08ca249a098c131026a04dc4e847258e4a1ccc3d681010f511cce07c80fb0fe11c9639c872502061cca46dc48f11b50436025834a809301240864019803209524cfc96706d7145c29942db85b60b7c084436386d60d8c4cf49ef8a060ef230ecb3f068911ee1d7847b0c39279603b8936840f0fcc25e4159889610c206dc06f00e62dda014c0db02b1006600c80290532081a4eecb010a11028e05280a30ca20be24e9c11513a5276e03a80730a1513de2a384df09ed0ac6017802d05610c6e016842b16460c6c241438f871e1274241409184aa032c04849d985c207ec127426395e6098a4e5c3910a0907560ea82b48fbf071426943b5876a2c823dcc7df02021ee23c9c4650f250b462a582d09393137c28349c189be147428349bf84e62c124dec51d09be151c27c49b7860214345ca44f78a3a13da3c3c1e915551d1e3a38786936b173c15a895f83d22ca21f3c3e712bd26ce1b0863c829b122c249814c816f02dc031435d87ae0d724d8c8df0ac9266e19884e69313134406a84d282b326d44ee815913c5073e0e7852c92f325e409b812d144125e64bc812f133525be26c896715f5251e16f817c9027067c077461d87be08a22f4ca0b087e28020f1c1e315a50d5604e80b108450c6e0d0814a8597068c0914197805e00b4158831a823f079428440e98c3a065c0bd405581d2047a009c3dd063e0d7a006c5e906aa0034009805480a70f4c1e384b880a3014402982ca8e77122c24f84848b1712742c584828df707a42ee46e787be0e7a363c6c70e76117439c46c788d6119440946a7873a120a1d6c04b128d0d361d6834c800f096c003404f809e2b8a138c07304e202d20f2c23103ca141205dc51d01751a7626c85068d37144c29946898a26141a2f5c5fb0bd5193635385dc88a71aec36086890c9a114c08a864e8d1311444d8464d80b211cc51744c7817e018a229c6c1098e125c326864f0d8e114c55286310c021b9c354464d8d820b54343864d0d4a2a9431485fb041e1a7a263c69b0d12193c36084c703661aa2263c4c7013602a40e8864f00ba) (ReplayFast.packedGroup 6 0x169c35e400580b2015c02e897d000202fc00186a9004606cc0d881a90d820034130849304ca25dc4bd87390ab1000602c80571306004405686a9006a06cc36081a90362069c00a84450aa618bc2ba86290c32017402c8021026600040028037007201344ea8bab1431013602c8353009a13ac50d867f03fa1c02002c011015a1b0400a84450d52154c3178575017e0554001805900c615f42c285890ade176c027800500f202ec1e783530e161bf424f8a308177017402c8021002e27545d5810b14320acc0f84079815a00443608015088a1aa42a9862f0aea000c04d805d00b2005c11980930742102c0268a25078e0a0c200404f80f2017402c8943009b13d41a982830e161bf4382841709dd001602c89ba8003004400a84450d52154c31985df0c5217ec30c804f0002001401b803909d602ec008844500b201342ca85c1041a0b1416c856b08661bca027c011002a11142a986270c0a000c031857b0c1603d402786410932110207ac011002a111435480c18aa618cc2ef80bb84ca096c1804035802a004422286a90aa618cc2ef86310b4a18bc2ba80bf02aa000c054809b00ba01640268017027204ec01a80bb1422074457784c50962289451480c1078a1ea4186857b0afa16141d085890bb60ffc0c18079050226e40c68167141d02ee00a8011088a1aa42a986310b4a04e409d80350c66177c05f8155000602a404d805902ba074457784b1145a03041e187a90afa16142c485db07fe2c540c1807913750056055871d0cc21aa4054809b00ae02ec37c810101fe03d434c82d30d4a044400a81d1131e057200ac0ab0e3a198405d86f902021a6416986a500b60164383811512820044055871d0cc21be405d81010d320b4c3528707022a12c435480ff01ea04443228445000602a402e8059009a082400a8a110c12110c57784c50c0e289451485fb01820f141868999065610ba00ac01101561c7433086f90176040434c82d30d4a082408a86a901fe03d40888645000602a402c804d06a200542be8bbb0f52285c5778a2c8223191402e805b00b2015c0268133024e06c40d4897d12ea082410589a10e0d02ee05d80570042005c3308707022204b408a86a505a6042c4b841118df202b400886a9017619840d986c10e0e111402d805902220fa420b872116fe17fc2fc85750c0a110c4ce852882231be400886a9017619840d986c10e0e02fc0d38445022217e43028441092e2e92088c70716fe198205dc011088a198437c870701761a9408a87128177004405d86c10222131438386f90cc21114010801705a6042c34c82050b4604e402e85e8840b17ec0dc41118e0e1984010801702221a94169810b13cd044602c85f4817f02fc33a80bf0c8e19c4054809b0392016410285af02220b4c2fa8666840b02fc3388647154a18a42fd8b7f0cdd0446323805900ae04cc093892a817f193c054809b03921aa402c81ab040a1be43778a170d522a9431885a501561bd431f8021002e041c054809b03920044222800300ba016c02b811502221a7c16986930b5e15cc05f896313be27841a88524840b1aa40d580a9013607240108017020e24f205dc011096211ca056c475002102ae05d86ce80230814008835701761c8c055805d00b613ec05684fd06b626ac331435b8a96016433186a30e16045451741ff83fe2ca21abc20500221c7c32e871d06ae1164381435786ae1aa432e835b034e06ac339849309a6127c387435b86ae000c36f805700ba0e2438e86a90e361974054809b06b607243818aa50c66177c0c1868305ca2ae21adc35700ae197402c8021002e24e4083898d11910d5e38e865d0d5202a404d844e840b004400186a900ba015c10285190dbe197438e8389119e0fa436081b308d610a2102c01112c21c7a0e7c05900ae04c44b9812b12c50046008805d00ae073c1c387070df21984010844d040a045435282d30d3225a4080893e840b016451741cf8a22004600181cf00220d5c2a886330bbe08142f986dd1652087c0fe835b0d52016402b828512f2060a102c6a9039e00441ab85510c5e15d402e805707120fa4551820506ce14a4286887708b21c021b3c1cf00220d5c35485510c5e15d402b805d07120fa4551820500ba015c35485510c5e15d41c483e9154602ac04d805b0ede0a9c33e822508ca07a40ff85dd0ced081632d876f0c91004610286290aa60ecc1b388cf00210ece1028629000617cc55286d6840b073c00185cf0bf60edc4eb85f30dba13cc10281e907960aec08083b2876f0ca41db85f3119e1b0432a845d085d0ede35480a901360edc1d988cf089f1b040e8846b036629421dbc32900060edc46785e50db2130424f86e4876f1194054809b00b2015c36081d111e2113a1abc00300ba015c32f86e1070e0ca437b846502dd073e2a886290c32073c27483b7108e13944eb80090152026c02c805707660d5c23285c71466072449c43b78aa218a430c84e5076e0e84273832914690ede42386a9000602a404d805900ae008400b89d70dc21b4c1e58b870cf628dc18a81c9076e041407c861b127128de2088452946b0d5c4ebc05d00ae0e1a274c05d00ae17cc59a8386839f1544314861900b6015c27481e9175a15443178575000614ac0e7850d0be6275c43b438385ca023412b41cf80ba015c0048383039d)) (q (ReplayFast.packedGroup 6 0x9320cac001032907c6000858a83cb000421541e380020ef20f0c0010bb10756000829083a3000415741cf800227f20e5c00103f1070e00082a8837300044f541b1800227fa0d4c00115d5064600083ac831b000426d418980022be20bcc001136105ae000896e82cf000446f41658002262a0aec00106810536000876c821f0004087414b80022d4209ec00115ed04ee0008b608273000413641318002070a097c0010c4104b60008ac6824f000458140b5800202d208dc001080d00c60008030822f127c59540218002144c5bc8397140600840898a1d04560a342fe8a148227144c1cb8a03178e079429c82730e59008600080b3014202c401041118a262bf42b0853b0a7215242428b4d0d11042e289849f004a015c57e853b0a921a245a6873a820b0fa455140ef81de121a07fc48b093e00e4211853b071d03f61f4877481eb11942cd40df80022e1420884a5051a2dc2060c47509ad02fe0468254817709cc0f2809b03c5005658580150d1102b600085130a621a6c5bc83e50a0a2c0c29c872c81570a6434d40a989ee2aec47c409b8a760c9423e8b0e808b0114568408f8bf628ac217407980ee24ea031c48d072e204c243405d91aa1e44470405b88de256202cc00108561a9c01840578916127c29f853909061404012404f8a8a013600085be8073000424f8b8302f2009201bc48b0ab1009624f856080430e6c50a401589c21b9a008c22713f500164428021034e21f4443801510fe13bc1f4848b093e134c222854f0c5e15d4002850d0a260042002c887000a21a443e801510fe122c24f8021034e134c222854f0c4e175c4ad800311022e8c42c84ef0ace257443d835d05d2255427a843f0599005601080150f7e06b43aa4023891a0e5c5958487155e10b40a54021910a0004443800510d221f43578021141a144c01285390a8e1a245e38505110207841cd835900462bf446f82a50a6a17ac30a84d08047000443e88870042144c01285390a0a0e6c00288690d5e12a456a869a804321f400a802310f60084012853b090612144ad83591632255421f8944804b0014434888710f600842b283091295008e43e848b091a21fc20f88430c7a11bc4ab402190fa221c24b849f10fe11443164015800a21a44d1887c800b21f400a848f000a1ba440f4017893e134a00ac7bf002a06ac3aa4015910a221c43e801510fe1dc435e85df0916127c002881f098609f418182e90aca2bf42b3853b1106120c142850313b21fda00ac7bf035e12c444282fd0eaa07342358477129100462948882800b1d5443d827f10f1000e28e8ba68003001400a8025002e087c0008b2906950006000800300220052002c6ad0002000c00a82a1000a1964008c49516210016356805700ba00541c280170042000416b810b00060a5404d840b012625aa001c0230022000c00286cb0c95000e0118001002a0c4400b80210022041402c8057006e19c434a898501f2000a01bc0370cca075c3374037954a18a42fd8459130a1ee43494023802e00840088105013600540008295011e016433086850cea1c1c34c80f9126e01dc376802305aa14444b686a50e2e274a011c21f002b005402b805b044a07a433080110d321be408082b90ba617dc0dc8706802b000416a86ad0022008c01b844508a6133c2a986270bae00e434986ef0caa1a7c4c28ad9002a19ba01cc02300221114000803905be045a01cc5530c5217ec2d78430806f114c02b80010152026c02c8021002e102c08588c5012625ac01b84cd000a24e4323814d005100de2d780170042042c000805b00b2015c2ac830f060e001411c40238022008a01ac20304ad008e01186ad000200dc16a8687006a18a431385fb0c0a2edc32584730002111434986950f72045433281cb088100de356802300b6015c5db84450c9900d602e80570c1e154a011c6ad00221a64330805d00ae0e1419486f9020211e200ac2e90b21004616b8000801b08d432984970d85002e089819316e9001e199843a800b1b5432b844b0ca9000e098812f039d000632786bb0d6a005400884450aa618a42fd80010006049c5bf40038022111400a85530c62169431485cf0002001c08a80230d3e0b4c349800301fa04f401b82ba800700143548011088a005400585530c66177c0118001000e045434f82d30d260c0c31485cf03aa12ac572857b060a000c263800c8047000400380150022111400585530c5217ec5bf8129001b017402b892d1262131421f8934800f004422280150aa618a42e786ef000e1c4434a400b88e60042003c0050002005400884450d520b4c16386a0800b0044239805700b60004002812d024e25944c688c9017d00160088001017e124c001805b000e002c0068129000a179c4ef400582aa016c26289ed02ca05ac51d89c703120012006c05b00ae261c26289948017000421f86ba800f055402e805b00ae26445238129098a27a4532816502d6064451c89c5000b037c2cb80328003016c02c8a1f002a02ac00884450002001438186f50aa6189c302811b079e1102002c001000a002c05586a9002a004422280030e061bd42a986270c0a046c00384c280171aa400a8011088a000c0d881a90182002a002c001002a02ac008844500ba016402b897d001a1c0c2a986270c0a11041e78004801b005400884450276) (ReplayFast.packedGroup 6 0x151c28e84df09f214742a3800304ee158a07ec32b044d00be45788971116167445640158a26005429c86890a0a144c34d85310de200bc50540e185ae0b4c04c80fd01c2045408b836d08e604cc2a986290bf6098417185ad002a14f416180f30862226a130c1cd075a2522099c13305c616b400a853d058603cc2a986290bf610c444b4133826621ac2c0886c82670734239894912061d7c3ab859d0eb1005628980150ac1045e08a82d705a6026407e85130b8e10341b9811310de044c0e684731292240c3ae411585ae0b4c04c80fd0a26042c2e885b702fe22bc44b859b111503f616982d701320a2407e815f022a1d84438888d11761ffc44d8553050a1af431484c30bbe17ec0d388af06020ecc218801709de127c174800502660e0420c8567054e24ba08ac5c700c622ba07ec115071e1af42a985df0c5217ec08b82ed01fa21ac2cd886c81fb0b8c2a9862f0aea098407e87fa84c32aa40f485531672166c07987f9058614f41b3411784c2045c1de4261913a1004218411784c2166c3e082910ead03f65518183112e127c07e41158b8e018c3c1811480c7127c08b80630b51045608a8553113a10045b941158d7a15542ef862917520ca41de811504c31d643e182610ff504565d0800508162b4408a43bd8f7a1d4c148886c865711941de42ed911e2e3444e42eb911e22dc2ce889c85130db423989588413225c08ac7c705221d72070c21f0d3502660ff8098818b06cc0d587e88133082404c88c1134a1f443b380c50356154431985df060a09f431a8428818b0b5c43a409985ae0824293809903f60a6422088c10ece21d445c81b308d608cc36886cd10c60bac1768ab5098618c430080c50fa20e0c44984bd07ea0fac14440c5836611ac19580c481330b5c21082e30882200c45c8767118211ac43a81b310c61b4436682ed0aa6130c31888b50c02123c25d84bd078a02642de849b022a03844a2444191820db416b88751172154c31985df060606cc3b3420983fe230422081fb117e154431785750ece228445e84650012166c19488930412288c3e8444191820b5c2a886290c5e18642ba88b5100622fc4508875117a00245518b9106520fa45688892886b0cd421a8b90887f1e043c6859d0f3d03ee07d88148877281c05a443385c2095a200c7cd113a03ec3b143ff88020ffc4b8442988520012198c02f066110ae0a480f0884310843b34429917a228400388aa883f0794242439589c228141ca417582ea095a198c4e1083d0a9e13782a682eb05d44c940918122093a197c331065e241a211c50b04ea1412197c32f066623b2198c3310666238a210c8c1114211943e888c11446228220fc8d90a0910563ca879d0f161e84259877e873314841cc8504880f206c20387a688130a8431a440791de24343f585b312510e561ca850a880b24144758437124904a65048129135910065a48926801f29dc5228a7114f6282400789ce86df107c1a28005150a2a741b789ac87ff263c4c143fd94f627e42d043f986b22d7c59d427584ea08c21f8c5070a1201d402643ab87561082125ca85135a092c1b7835d1539041e016801f020d06b63ca8917035a1f8a1f6c3f106eb0cbc1a7837487cb152401c43e3882202ec26a43dd8a92009211fc1e9047d0f3e42e885f10c2167442d43cb869e254a00bc48b002d06de22e84bc80a70fcc3298207046a14b4029825f030e06da037c07300de09521e0c32907810066039806f0032094a1e1c58704ad0f060f48208877b11743af43b78916264a104c20907050ece197842e875b0eb42bf83c111950d0629e83408637067c0a74259891a0c6a0b5c2590a0d03a65cb816a81c3038407443ad8fa61cbc0d987e6871f0e3c22584650eb50e3e3ac845911290e26371890e8683150c1a0873a825304a4517426584ca1154236879686cf18cc2ef862f0aea0a144db828286bf0714249896b01c6251a1adc1450c710d5e0638b5682b3040c0ac4353824e1582184c1bb05a10bee39983088373027c04e80a103820bec0dc435188ca1f6a192c07706490d0624f84490ac90cae25e83f907da0a22192c0fb126d0c462308004861b0d7c1f1856083031a7457380478a420e7a021c043008e060217ac2f50a360502183c4dd040200c215dc3070ab109763c689850fc1089e44a845111310636018818d067613b20c9c415080a02d20b1c54905ee089a0afc2bb0f2623d20a1c72f0efa01dc39e40dd839a11cc4a440c588d6154c31985df0c62180431485b103662b7425e84c306060f14062819304ba0a241fe859300ee057c2d5816301ba050a184c79b08ba1e22049c01b01250bbe0bd8093128d0b46204841b01690b3617a80b4858f1dcc22584590f190b16162891908d61e5a162c4510e9500e62458038857711642258788857312741cd8482855f2efc599405580aa0b42154c10308e10a462328a22851b124426b4281873a1412139c1c50b2109b608185ca84cb237446b40df8a3e16341ee8b1e802b144c00a872c8177128c06f401581760052130c1ab0305096e14582970169093605080b10391028e17780a302cd089e2528564841f15943218562841b054c4a3420b89461294178810e84131bfc18a4205969617541c140bf85ca02fa074c12501d1062614f81888407083c2bb8b3283f3032c04a40018002)))) (q (q (q (ReplayFast.packedGroup 6 0x3f402f414d824207ec010886e8177053405d841115fa0c2c5b840c5818a20ba10ac49706c507e6289840c8243007c09041a18a1e05e2090c1a1042a04840fd81f90f8e225c1e688ac824307ec10d80630b9604843e3421b83f60b7456d88b4842b06840fd882503f30b7456d41a183422e1c2e587ab02061fea0d0c1a103f6002419485510c6220944118601104e0e5c568836908ba0f9c4e8853f003a108a0d0c1fb03f22e1c0d080630ff907e60fd882f00c6209203dc07b03f208545c386c716f61fea10ac1fb105e008441241f98f6206a43d881fb0042031203dc1fb00f607e4412420d83da1ff203dc39700f508265d4832915a1022e045833f06d107fe00f8b29031707ec0c5414182c6152403b85610282128c16640f981f21d720fdc1fb0aa218a42e781ff0b9608243eb868d0ef508265c481030e5107fe00f87b310720a443a241fb803e002419a81fb0b9604cc3e141fb803e208a0fccb870e4a172a0f1c01f0d1d073e12f8ade839b2144422859d107906a65c387fc8343172c40b81030f5d062e3ee85cb10821d342328b3882eb1d4442280f5107903965c380e482d70a7c1478651016905a62458aca829b12441f1403585c200d20a5c55705b5016606f8058826705543bb412182aa117a08ac619024227d408a4121907a266c0024115900e266c407410b8a761de2083c0cd1682036c00d894e81ff02b434d851305360a4c152853103520bcc57e84a9002903ee3e5889b07a2229a076c66b09260ae421d40eb970e2064407859d102d03963a0880f01ea205a070c2b10b71037e0388075090d03762308bc48127024c06340db838a124c16f82ee8093039402440c7838a124c1af820c813318bc2ba86290bde0262062c5510c52173c3c282b6817b0014499843d12a502ae1cb8bc713e608b401881e516462cac07687ac8153098c58340998746194c1c6850d1675025e34e8b3b046202cc114407d80fa0e140024091972e01da03cc3db07b2159a03bc5230a4202d2030c72b08d60d4202fc237035e125c510830280bb062c5ad401f85ae007c1698115013100de0a68ac4803f00dc2e3805d05ae00dc00f805f017a21ca02fc0631165017600f88c080830cbc02e40398a1614142918b5a806f00dc055848f0dd100de01c82d700820734079803703f6007c594836d08e6018420284ff0f9d010605583b7006d00e601b82e103f60b0c169809901560d0415581210a820f2400f82d70082088c0638432806f0b4c04c82d7006e07fc01c82bf00be041c0b485130d3602b408585590a62088c151801302660eaa02fc03905a6026401b81070a2602b450585308073007c01b82d3012e0b5c04c801502160db423981cd0eca036c44887cf018a270c4f1807701f500de169809705ae007c01c80f3015201e4030805f012200e415f80368123007c01c8091015300e41608b288073007c169809705ae01e406d80bd003e0b4c04b803900f31cfc3bf80790e6100e616b801f05a6025c06d81ff0152026401c8125024203ac39d88b281531fac0d5840680730b4c04b82d7003e036c06e83ff11660b4c04c80a900720e0427740dd8bc62afc4a682851001017e02f80c501b9036e40287d511860c9446340bd839a1d94062894a8157007c45940978b8607e42b68095012e089404f801d042902a623a80fe812303cc4748923086a23fa03fc23115a602bc0598523095e15a2030c8cd0ed2230c21b88c6808307341b689af082900ce283850909c20e7a017c14f033e06842b2401f81c20b4c04c801f0a3a138c26f854701b60b840fd802f017a26f410d82570116073c0728030805f03841698099003e23e42a380db03f626f427b80df01520c7c017821b086500be28e84e309be151c01782bd008207c2017c51d1392073c03f827109522e9a00fc0e105c2007c5538288803f0384169809901560384170801f1192089c0fd823305660db4239802f00c2088c10d836f06c226b45358a5d063a16ec2b785c50afa0d940198a7116d2273a030c0e105c207ec0ba402f81c20b4c04c82e1003e2324239836d02aa089c06d81fb0586150c2a082ab024200bc111828b052e01842478047016a0e6c253848280c30dbc1b0806102d6142c009838680c308cc122812900c100be07082d303f60b8416185410a86026400f80db04ae276404080870456073c1cc80b5005e011e25488da805f089c070801f05c22324017401f81c20b4c04c82e103f6007c023851305320f0c29a4047808e0db40238227003e041c0b4847304c2088c31b836e808f038417080370411007e16b80e105a6026417081fb058614f42a0828103c603840fd82e105860aac11382d705a6036c04c826104460a5c00f836d08e60dbc1c5838707ae109200fc5410682052c048850b0a0e007c02341e381c207ec17082c30556089c16b82d301b60264194826104460a5c5908255054e04840a581cd08e624e42a886290bf610bc3ac414b824214f41a08277049a052c0f142a78012057a140c5130e5a1a244df856084ef0ffc3ae426181c20b4c17081fb04ae0d5c4ec422781c207ec59440e183fe03820cac55b0dce1412099c38511a20e1a026c3f100e601341408030824f144c5bc872d0ac214c4093869a822f0fa4568403981320b5c24f848b002e00e44c485e3049a14ec0ca873a822b) (ReplayFast.packedGroup 6 0x23414e875d0006005a057c0030eb902b6172814681570d8412540a38a720652049c14d1651018e2a886290c5e17242ba801184760044141405795a203341b4402584b202aa00bc01f104e22643af827f1149000e24f800300ae13bc00b8b830126058c2a4802501c9015e04983dd0a922e0c02b85210261015e04983e5099e058c031848b0392034c06780c90ab2127c245816301de0d0400f83dd0a920f940318b8305ce04842dc850304a2015c07f854508ea10b40f08106812b1d3c01087dc8127007c16c80639706127c0498063037e05940e380b50a46159a031c093093e005c27780630ace028c20c847480c713bc05685230126035c5c180af09de005c05a8063012a00d41aa837b161902565c1809302d2028c24f8ba302f214ec39d8125027e007c05784ef002e02540958114812b0c4c005814b08ea03b4205809481db007c23a87dd08160e0449b83ff0285035e2458b10815f13bc24f80af04e615942b3826f01ae03b2057c4ef0126028c056c41908ea005a049c169093e2e8c24580b3014202c405684ef07aa100c03c83db012603ba056c0b1093e122c0e2839b01dd00d601a84910ab202b400f8299054212fc17340ad87f600d630f80ad0a6e107426c84ed165207a434d8635015e124c24584c9099a0ee422d8347025a04bc01a84570052047201ac035066104be1608748825b2ca4110821909b213b434d84b50636007c3a48457026d02be5948559168602b426c84ed0c6a1872056c4d9172e02b409785b709da105c057851507c204e424584d5054604b2097c12f015b1364594850b048202b20a6c14d0d39024e36d809301db14ec0764119836a26a425e4117822e0462047c08f0c51054e5c48908828f021c12941318262009624f802504f6159204bc3e1012d05164af85dc827b07943b58030826b051c21689a681b70b9412b824f010e036a074c0e91216247413f87a481d3007c42b40af815e03a429b411d8fda17743dd40e9843e2ca2057c4d9161a02bc20b861c815f2c34594804b07aa08a40578075025e106c0a280e9026a13740c880590c1a14ec26c81d1023a0b444b3813c823b0474215413d883604f44c0811d036214ca09ec4d9027904d65868b29009601d418c84d903a20dec09a854503e210b424081db0d3a14bc5aa836d001d04d60e581c281d32c3409a8b29015e0f5411484d9009607a418c80e900ea13740f280590386228445587d11172111c154882e829b2d74299414580962db42cf81f700b104d60978b0d165203a409a837902ae153209ec149133e0b4209ac21703b22e2c13c412f961a136430e412b91221f3c4008161105902be03a84d9015e03a4191899f025d02be1ea8b0d04522ca423d80e9015e066c0d184a1033a0df41bd812b026904de3c28238826b086409b83fc82572ca426c852f0ab2091c28340e995fa144c1ef8b0d0a6214cc11484a901d102b60ed823116ba0daa00ac51316f202b434d8b2701ae0f5400a812b0d1214e41a9872c825709ac09e84a90222123c5ad81fe82530d641ae831707750486190830c823704a409581351305045639f877f02121d3c04a89e50e61043626e897f0319041e086838481b3021406c40f5855a03d2081c33f01120da207fc09f00c6020c1cb803681f30e5402240f583e6079a073c4a70169039608d8474803b0e5c5688369084600744e840e38722047a06dc22d00b1031e2898b710e5a15840d28192816f124424480b7016900fe01f834880a7099c00f831501ce0e4402981bd018d014e04682e5092a2d2c029817c818f04c412d822b1735030e00f82d88177102c1464045872e011203dc01f05b2002e00f800a80b3123c23180588017008416f8aad0015014e0718968803312541cb8145090d002e029800b004211141b68019052a071433587df04e6005c1054019838a1f7c5138017094612940b58273020e031a005c07b001622245c487568017006403d80bb0aaa18a431785750c4e175c30b80c313ea18c430082fd0042055406d805105d6226435b800a81b713941e740c3852a008413982e910ba1d6456c889481771554314807b13ea02ec404880b03ae1cda05dc07b0aaa18a430b89f50ff501ee41085550c52185c411405380f60b144498019017622fc2aa86310c0218bc2ba86290bde08cc17e8053046a081c2b883a50ca60f4c0c3825f01861b34143405380f622e2005c235040e15c4329805307a6002c0e740c58c62180431785750c5217bc1d280528177031403dc07b00420a5413982e9058e153c31385d710c61d9c56c88aa8127036c049815280f703940ba401981fe139401082df00f6006414d80b901f214dc4cb841b0a2e06c405d81bb05d2073421f80f50aa218a431385cf0bae0b2421f8625129503d643280f510cd03e601081b90536234a075cb870ff501ee03d8409018b03ac0e640bb85420b7c3288309062501ee08a8265166d017e03b89ca8043007c010805f018a04840fd807b01f2172a03dc5510c6218042e5810300c621b4004832915a2226407e83e902310086062802103f61f343e380630aa218bc2ba820907d21f243e2852908a2143410a861280bf048406281fb0f6220942a886310c02018c0048329104e207456881af10460fa40db402183f60314010807b017622b42a886310c6618042ef814d0f8e)) (q (ReplayFast.packedGroup 6 0x143413e8285092e069c427805300861fd2028c017000e152403d802d114e001c2a4807b005a0f3400a836d0aa618a4024888d0bf6080c3718053079e189c2eb80510c62180411a849707e618bc2ba86290b9e03142b882b500d22a8c13e81e901b61ffa00ac549000e01ec00a801f105601ac414401586da001c2a4807b0092154c31485cf0bf600b402e805f002a0ad202fc8e7071203ba00ac1e903fe002c2d682e500290176003854900f622ea024c02b06da014c1b0805a805b0db40038029811e154a003c0070056005c44f802d005209fc057402d8052001c1b688f7005a1c2429c853b0092247c289850507361a6c0ea8371008e1f8a024c42f11ca14ec2ff85fb0be218441d18235040e0e3424b87790359001e0038910805b23941948335161a246a003c8ff1242001c2a380e900a623a41f78374800f23fc488800712460db42a380e90a722d1423783f90796014a003c00700a500ae29c853b178e156c5954029803e20b2005c0950ede0254594809503ea00b404a84d900720e445cb802b0016068404a802b09b200b4557801f0092017c01c400b801600b404a802b09b22d14557801f009200e402e83af07620aec014405f89da0254005802b00fe1a742af84d9005a2d1455783a9075e0ec401484a50122071c0604029805e083c1b9846f005101765868094805b00ac04a800b003e2ca416a84d90072026c07081dd00fe0602015c02b04220172015c065012a017c594800b003e170c03c802b005a1f640a8815d02fe11d40144079812a017c0058181012a017c594800b16b6076c13a82f10145019604a805f0a7201942768b290c3a00e2032c095165208040fa805d0a9206fc09181c50a72002c00f84ed06720424328814f130200c202fc05d154e0c3c04a853909da025402e84910a92194419d833d00be2abc005801f060e11d408484d3019a17344c0405f9652025202ec09500ba0bc42ae869d16b62ca2014c0290f8d017604a85390016017429c807900ca02542a38b4507f211bc1b9805f01aa02f202fc0950a722d141b9846f00f201942a383f900d62e5c02f84270179017e058805e80cb02545a280cf161a0d0c03240798a72025404e807904422ca204ec0950016017602e8b2880f3025429c8b4508ee027404a806b01da01e421340ed812a151c1fc836d0179027604a853902e20c4c0768b970a9214f429d800b013a053c091814b01e20432076c095155e2ca429c800b00bb00e402e83270301028e051856681930d840294095801603b2011c5510c5217ec5d482fb085e226a005c01f1346002c06482d50129002e4d18023092e0324001801f05aa002c17d85530c5218c42e78601002e02bc15b8add0f6d008e011810f03822e4c085809d031216441748ba30016032400182fb0d7a15e443080af15b2229a087c10b1726059c0bc85670a76011c03b410b8736042c509402382221594179802303fe07a4064810e8223032429d8b2b03fe07a4087c0031746002c00f806d85f601b2064c9a3000611cc064801f0212043c49f40c9821e2ca40f4801f0bba0322087c00306d9041e06f841e820b2aac1e0800880ab084c02a40f981f22ca2075c89b01d6208a07cc1e90c75019e03385b481df03bc45880f900d622ba07cc88b00120cd444b40ef800a07e4458409791f609b43f24053812e1dbc04b88b301de035c00280f9020a102c451889707a2014c3e341058126007c45781fb09260b9401380c302c603fe0a0809f0142043a07cc8af01de035c00b886f155611a42e581e901e6225c2ce83cd111608143e340ef8ede03b645780e785aa002a072c8f303fd025e06b800501ca024c59481f5161a136401c833d012d039645781a91165035e00f882481271e644898901003e09fc426406d8bba20a2035c5130125019e3648067095901a62c181fe80cf1adc072806b0d661afc0368067072e007c3458069011a2732035c06b01da2ca2035c0e70b92035c364806700d619e400e81df165e08f413e801f0d221a5c41584110c6a03e2073c5c901ae019c03586810dd62cbc386871502261c62072c0e70bde039435b40d781ae154436440e580da019c1d340698b6201a403380e481db19e42e4806700d608fa06bc6290d561b2406b800b01cf007c36289b50d150396596866881af0b5435540a7849e095c06d822b010212a40734059971202ba021c4e305ca123c06d804300b1007600f801d058a1784417801d970e007c412801f03c6002419485550c5e15d406b80a7003a20c42cd8832803b035c00b81e30aaa007400f848f0c66177c318860101ca20ac0888b79092e12a425384b907d207545b840e5830606cc3a140a7803e08cc5688113103a0414415401d802e078c2aa86310c02007c05382330f6a0024555832903d200740ff40d7802e007c5c380d70cda155206bc01f0016063c2868017170e035c415862f0aea14a41f4865300120ca44128ad11041035e506800a814f05545c38aab03d207fc0048329003e005c0aa82330aa218c430088250d1e00761f3853f0039029642a884910820fb441d407580e601d405280a713b9034e12d80d8819b2bfc16584d2819304cc3d840af8ece02bc3ad80c90ec2007c3a18765165207a4157801681931d9400f87430eb61d641c785530c5217ec0ac89f70e4e1d5c5c3873505ca) (ReplayFast.packedGroup 6 0x24a003c48f011a0e4c19b83be80030004008801f000e002401080fa8013008441440078002004400f818b000e002417a872d16f2031c17b8299001a0752004c5510c62180400580010022003c009889910da2274004802306521f0c07e8116801300240294013802a14fc009800f0aa218c4300805b06c205bc194805307ce005a00ac9db0aa218a42fd8013085e10c400780010022007c3ee801d06661c94002805301160092009c00f06550046017800b003e01ac014886d0aa618a43178575165217240f481fd00210026005800f10da22642a886310c0226cc00083f7097a06bc3e1400180020b9400940018012003c03d80330002002c01680150aa618bc00b888d0aea00fa00ac00f001201ec01982fa8027002400a801908c6123c06f8001001e002c00f8033005a001c01a839d00722704020804303d209540158081010e0d3403b834b0062011c009858f043a01f2021c07b00d9010623185690a0e0fc429f80ad008e2d4a01cc463091e140c115822d0ad2013417c819f033205ea01ac48f00160d6c2434019801e005c007802d001201ec01982fb0aa618c430084970002223411a88ba8003002c007800900f600cc00a802d000e0e5c09a82fb0aa618c43008019092e129c01a80010a0a142429f854100e6013c0448103084e0922000c4a70952148c05a800100e227c201ac07b05f60e5c041805704920ca41f4840f0972001444c80dd1229006600380190c7100ce00a84d90ede00cc1cb8039165100ce00780150ede2e5c26c802d165200e41ce830708c6125c0178b2903d2007c2ee80171056184c1f98820805f003c07e4015802a1dbc01a4015801201ec457800f002a002426c801f005e001c5868b29032e2d6c0c08b4506e5005600a800f002d005601685550c5e15d4005801510da23f4029862b1021005601684d9002a13c4194816e802b002c00f81e90c760052017c007003e148c0178033006a1a74117807e806b002402040338166138c1158b9d00662e6c18a80bf009605ca017c0b3013e00b400780c9084d00b600381268013001c00780090a26158424b872d05ee0ba45bc82f50aa218cc2ef86310c02002c016889910da0c0413e8b7107d20b4423384b8805b003c1958009005a001c2898561092e15443188601001e00bc1f484b9002d00be14c8b70805b001c00485130ac2125c035872d05ee2de417a85510c62180431485fb001e007c08f83df016a00bc23f801701d603f431684310972069c07983e902ee032c5b84009806a2ca400480351566007c26c81e900720e5c0164035801215443178575003e00d4075889d020a226a01ac009001e007c02c8035105200743f74035801e132c00b400d8a42038a004c00f003e00d400481e9002e117400685dd1041003601a800f0012005c22e800703d2154431886010c5e15d400f800d0bba20aa004c035001e2ca4005801f002e117402182e500de0144015827d00920024554888c80a3222c2ce88ae801311742a886330bbe18c4300862f0aea0124447886b10421ac4446852b023205b418285cb03d607bc004832d0a5a0f1c134818501ee019a024c5510c5e15d42b8859d1175010e00b85510c5e15d4021888d007f22ec01f8570808715443148619003a2e443fc403f8ffe22ec1428870806b003c2a8862f0aea18a42e7801f1132225c35c889d1046222415a857103d209f459480eb00570b94053400f806a003c00f802b05ca00fc2498026807f058c00180fe806b002c061402b803e000c41280f9003e000c017400f8016003c00f802b05ce2a9a017c02d006a209200ac015105500ae00f8048801f007c00180430ede099c01581630282021420981d3001e104c14680a108ea0dfc069400f803e000c015800b0922099c0a08413010a001c2a886290bf618cc2ef81d302c6027c01b8319007e0ba42b1856500a2140c050802f02761314084800e80a3028404f844509ae04ec072878702bd00fe194803f034e0144181876880a32cc4028403f8652104c146844500a20c0413e80d906fe00fa028c42f10d90126001804383fe07a4016c63b104900ae3b78021003e000c42580210006025a00ac02b1069001e00380150006035a015c0630fe5005600a80070a7200ac0168aa700860514222831101760cf421c86230e8d010e2a48007000600ac020c07b115d00b60158015000e000c3c7802b000e00b405c86fb03fd00d610688ae805b00b40158015000e000c2ee85530c5217ec01a88e70712014a01ac1ed0b362032016c02b000e005400180c9165207a418885dc805700ac594800700060324015802d03fa14e459f8038805b00ac29c8b4500560054057817f02022ca40f48a2b0c0500ae015802d00820d144a8402d805a151c074802b000a0d3c003849102522552016c0070006244200ac007000623fc0168007002a00d400f800b10da2ca40f485510c5218bc2e48575002318ec3f88011105500b600a8539079100560038003002a23fa015c0070006032200ac0070006152403d88fa800f001c00a854900f6226c003802b06da0512015c36d000e00542a98549113201ec29c801f108201ac415802d107200ac41f402d896e026200ac549000e01ec005836d0a8e007c02480150a4e154c31786310aea18040168051002e214c41b883b0ca615c411a8207014a))) (q (q (ReplayFast.packedGroup 3 0x2d9c55e854300a90046001829907f6000c14c838301ce0042003c0150006006c17282b3092a009c0058103000e0e5c00c813c8037006c2a88629176a005200dc00102b6005200bc001002a0acc3c28015002e226413680611671005e00a859900020b1412e4011800200541598785002a154431483a11732149c00b80af01fa166443680110f8500661168a00802b007c000882e801b006c1cb81e5001a00dc04280b680272acc001c015170e005400e80030025005600088028027007c41740118aa218cc2ef86290b6227bc0d5830505fe00ea001c0030015003e00081530f4500362508149020d002e45980098002) (ReplayFast.packedGroup 2 0x1c0088013002e005400682b307d2124408480050aa218bc2f683a1046605fc23a8019077e0ca40688377139e282411282cf023602a200cc007000a01ec01e83b5044a084c055400d80060004201828b001a090c4ee800b872e002a006c403156e000c14580f50922000403a800b072e00341b18b2b090e)) (q (ReplayFast.packedGroup 1 0x20b2001c89f0003005407c8015001e00142a886290002000c30b8892800b000445040038f0e001c2728013002e000c00482590089000e005800300f6) (ReplayFast.packedGroup 0 0x2007c0024001800202bc13f80028003000445440058002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16222 : (runProg 6 (evenMask 217) (s16222,get4 s16222 0) p16222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h61 h64 h76 h84 h93 h106 h107 h116 h117 h118 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R (R u61 (R Z5947 u52 52) 61) u116 116)
  have u92 := (R (R u61 (R (R Z6563 u28 28) u52 52) 61) u116 116)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s16222 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5233 u29 29) u93 93) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z906 84),(R (R Z7156 u52 52) u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,Z2056,Z3713⟩,⟨⟨Z287,(R (R Z5527 u29 29) u93 93),Z287,Z287⟩,⟨Z1191,(R (R Z7810 u52 52) u116 116),Z1191,Z1191⟩,Z2339,Z4231⟩,⟨⟨Z456,(R (R (R Z5767 u45 45) u63 63) u106 106),Z456,Z456⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u117 Z2757 117),(R Z4598 u107 107)⟩,⟨⟨Z704,Z6761,Z704,Z704⟩,Z1862,Z3355,(R (R Z4858 u63 63) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5329 u29 29) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z7244,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,Z2078,Z3829⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z5550 u29 29) u63 63) u93 93) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1226 84),(R (R Z7851 u52 52) u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2431,(R Z4334 u107 107)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5821 u45 45) u124 124),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,(R u65 Z1700 65),(R u117 Z2865 117),(R Z4722 u124 124)⟩,⟨⟨(R u71 Z746 71),Z6864,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1924,Z3428,(R (R Z4892 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5376 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,Z7377,Z1103,Z1103⟩,(R (R Z2212 u41 41) u59 59),(R Z3939 u107 107)⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z5586 u29 29) u63 63) u93 93) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u92 Z1328 92),Z2482,(R (R Z4394 u29 29) u93 93)⟩,⟨⟨(R Z621 u45 45),(R u61 Z6183 61),(R Z621 u45 45),(R Z621 u45 45)⟩,Z1754,(R u121 Z2962 121),(R (R Z4783 u63 63) u76 76)⟩,⟨⟨Z798,Z6939,Z798,Z798⟩,(R Z1976 u118 118),Z3501,(R (R Z4968 u29 29) u93 93)⟩⟩,⟨⟨⟨Z163,(R (R Z5425 u29 29) u93 93),Z163,Z163⟩,⟨(R u7 Z1141 7),Z7612,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2256,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u65 Z415 65),(R Z5696 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u126 Z1544 126),(R u121 (R u117 Z2550 117) 121),Z4502⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6731,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1818,(R (R Z3258 u125 125) u128 128),(R (R (R Z4820 u29 29) u76 76) u93 93)⟩,⟨⟨(R u65 Z849 65),Z7075,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2019 71),Z3620,(R (R Z5020 u63 63) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5258 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z932,(R (R Z7168 u52 52) u116 116),Z932,Z932⟩,Z2062,Z3724⟩,⟨⟨Z291,(R (R (R Z5532 u29 29) u93 93) u106 106),Z291,Z291⟩,⟨(R Z1205 u20 20),Z7819,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2346 u125 125),(R (R Z4258 u29 29) u93 93)⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R (R Z5778 u63 63) u106 106),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,(R u92 Z1638 92),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4616 u107 107) u124 124)⟩,⟨⟨(R u7 Z716 7),Z6786,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1869 u116 116),Z3373,(R (R Z4862 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5334 u29 29) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1044 u29 29),Z7275,(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2082,Z3859⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z5557 u29 29) u93 93) u107 107) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1270 121),Z2443,(R (R Z4370 u29 29) u93 93)⟩,⟨⟨Z548,(R Z5860 u124 124),Z548,Z548⟩,Z1712,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4740 u76 76)⟩,⟨⟨Z764,Z6875,Z764,Z764⟩,Z1951,Z3441,Z4921⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5384 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1110,(R (R Z7421 u52 52) u116 116),Z1110,Z1110⟩,Z2244,(R Z3982 u76 76)⟩,⟨⟨(R u71 Z362 71),(R (R Z5623 u107 107) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2491,(R (R (R Z4415 u29 29) u93 93) u124 124)⟩,⟨⟨Z638,(R u61 Z6335 61),Z638,Z638⟩,(R Z1762 u106 106),(R u121 Z3057 121),(R (R Z4791 u45 45) u76 76)⟩,⟨⟨(R Z805 u76 76),Z7018,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u7 Z1990 7),Z3528,(R (R Z4972 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5509 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z7617,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2260,(R (R Z4067 u29 29) u93 93)⟩,⟨⟨(R u65 Z424 65),(R (R Z5730 u45 45) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1553,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z4530⟩,⟨⟨Z684,Z6741,Z684,Z684⟩,Z1823,(R Z3263 u125 125),(R (R Z4828 u76 76) u106 106)⟩,⟨⟨Z864,Z7100,Z864,Z864⟩,Z2030,Z3649,(R Z5040 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5269 u45 45) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z945 84),Z7195,(R u84 Z945 84),(R u84 Z945 84)⟩,Z2070,Z3759⟩,⟨⟨Z295,(R (R (R Z5540 u29 29) u93 93) u124 124),Z295,Z295⟩,⟨(R u84 Z1215 84),(R (R Z7825 u52 52) u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u126 Z2388 126),Z4271⟩,⟨⟨Z497,(R (R (R Z5794 u45 45) u107 107) u124 124),Z497,Z497⟩,(R u92 Z1649 92),(R u117 Z2852 117),Z4654⟩,⟨⟨(R u7 Z723 7),Z6811,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u117 Z1900 117),Z3382,(R (R Z4869 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5341,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u93 93),(R (R Z7290 u52 52) u116 116),(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R (R (R Z2159 u41 41) u46 46) u58 58),Z3863⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5563 u29 29) u45 45) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1282 u93 93),Z2454,(R (R Z4377 u29 29) u93 93)⟩,⟨⟨Z555,(R u61 Z6003 61),Z555,Z555⟩,Z1724,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨Z775,(R (R Z6881 u52 52) u116 116),Z775,Z775⟩,Z1957,Z3452,(R (R Z4938 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5402 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z7484 u52 52) u116 116),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2248,(R (R (R Z3996 u29 29) u76 76) u93 93)⟩,⟨⟨(R u71 Z367 71),(R (R Z5663 u106 106) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1393,(R Z2501 u128 128),(R (R (R Z4419 u29 29) u63 63) u93 93)⟩,⟨⟨(R Z650 u93 93),(R (R u61 (R Z6623 u52 52) 61) u116 116),(R Z650 u93 93),(R Z650 u93 93)⟩,Z1779,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R Z4798 u63 63) u76 76)⟩,⟨⟨(R Z809 u76 76),Z7038,(R Z809 u76 76),(R Z809 u76 76)⟩,(R u7 Z1996 7),Z3566,(R (R (R Z4978 u29 29) u63 63) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5515 u29 29) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z7683 u52 52) u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z4086 u107 107)⟩,⟨⟨Z436,(R (R (R Z5753 u45 45) u106 106) u107 107),Z436,Z436⟩,Z1588,(R (R Z2611 u118 118) u122 122),(R Z4562 u106 106)⟩,⟨⟨Z692,(R (R Z6746 u52 52) u116 116),Z692,Z692⟩,Z1833,Z3326,(R (R Z4839 u76 76) u106 106)⟩,⟨⟨(R Z885 u20 20),Z7124,(R Z885 u20 20),(R Z885 u20 20)⟩,Z2042,Z3675,(R Z5198 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5297 u63 63),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z998 84) 92),Z7208,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,Z2074,Z3776⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5544 u29 29) u93 93) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1221 84),(R (R Z7832 u52 52) u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R Z2425 u45 45) u63 63),(R Z4306 u124 124)⟩,⟨⟨Z515,(R (R Z5801 u63 63) u107 107),Z515,Z515⟩,(R u65 Z1692 65),Z2856,(R Z4691 u63 63)⟩,⟨⟨(R u71 Z739 71),(R (R Z6827 u52 52) u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u117 Z1909 117),Z3388,(R (R (R Z4882 u45 45) u63 63) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5363 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,Z7325,Z1088,Z1088⟩,Z2194,Z3875⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5571 u29 29) u63 63) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z2475 u46 46) u64 64),(R (R (R Z4384 u29 29) u93 93) u106 106)⟩,⟨⟨(R Z569 u28 28),(R u61 Z6075 61),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1741,(R u121 Z2955 121),(R (R Z4774 u76 76) u106 106)⟩,⟨⟨Z780,Z6910,Z780,Z780⟩,Z1968,Z3472,(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5419 u29 29) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),Z7548,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2252,(R Z4022 u76 76)⟩,⟨⟨Z386,(R Z5673 u107 107),Z386,Z386⟩,(R (R u92 (R Z1443 u76 76) 92) u124 124),(R u121 (R u117 Z2538 117) 121),(R Z4482 u45 45)⟩,⟨⟨Z654,(R (R u61 (R Z6695 u52 52) 61) u116 116),Z654,Z654⟩,(R Z1813 u107 107),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R (R (R Z4816 u29 29) u76 76) u93 93) u106 106)⟩,⟨⟨(R u65 Z840 65),Z7050,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2012 71),Z3579,(R (R Z5013 u45 45) u106 106)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5522 u29 29) u93 93) u106 106),Z268,Z268⟩,⟨(R u71 Z1174 71),(R (R Z7780 u52 52) u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R Z4199 u29 29) u93 93)⟩,⟨⟨Z452,(R (R (R Z5760 u63 63) u106 106) u107 107),Z452,Z452⟩,(R Z1600 u93 93),(R Z2661 u116 116),(R (R Z4582 u106 106) u124 124)⟩,⟨⟨Z700,Z6753,Z700,Z700⟩,Z1845,Z3339,(R (R Z4848 u63 63) u76 76)⟩,⟨⟨Z899,Z7148,Z899,Z899⟩,Z2048,Z3707,(R (R Z5224 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5234 u29 29) u63 63) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,(R (R Z7161 u52 52) u116 116),Z908,Z908⟩,Z2058,Z3715⟩,⟨⟨Z288,(R (R Z5529 u29 29) u93 93),Z288,Z288⟩,⟨Z1196,Z7812,Z1196,Z1196⟩,(R Z2342 u125 125),Z4234⟩,⟨⟨Z459,(R Z5768 u106 106),Z459,Z459⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u117 Z2761 117),(R Z4602 u107 107)⟩,⟨⟨(R u7 Z710 7),(R (R Z6762 u52 52) u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1866,Z3357,(R (R (R Z4859 u76 76) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5330 u29 29) u93 93) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z7270 u52 52) u116 116),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,Z2079,Z3830⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z5551 u29 29) u45 45) u93 93) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u84 Z1227 84),Z2435,Z4350⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5826 u45 45) u124 124),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,(R u65 Z1701 65),(R u117 Z2866 117),(R (R Z4730 u63 63) u124 124)⟩,⟨⟨(R u71 Z749 71),Z6865,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1945 u46 46) u54 54),Z3433,(R (R Z4893 u63 63) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5380 u106 106) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1104,(R (R Z7381 u52 52) u116 116),Z1104,Z1104⟩,(R (R Z2213 u41 41) u59 59),Z3947⟩,⟨⟨(R u7 Z342 7),(R Z5606 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1339 u122 122),Z2485,(R (R Z4396 u29 29) u93 93)⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R u61 Z6207 61),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,Z1757,(R u121 Z2963 121),(R (R (R Z4785 u29 29) u76 76) u93 93)⟩,⟨⟨Z799,Z6942,Z799,Z799⟩,(R u7 Z1984 7),Z3505,(R (R (R Z4969 u29 29) u93 93) u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5430 u29 29) u63 63) u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1145 7),Z7614,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2257,(R (R Z4046 u63 63) u76 76)⟩,⟨⟨(R u65 Z418 65),(R (R Z5715 u106 106) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u126 Z1545 126),(R u121 (R u117 Z2551 117) 121),(R Z4506 u124 124)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6733,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1819,(R (R Z3259 u125 125) u128 128),(R (R (R Z4823 u29 29) u76 76) u93 93)⟩,⟨⟨(R u65 Z854 65),Z7078,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2021 71),Z3642,(R (R Z5027 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5259 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R (R Z7170 u52 52) u116 116),Z935,Z935⟩,Z2067,Z3750⟩,⟨⟨Z292,(R (R (R Z5534 u29 29) u45 45) u93 93),Z292,Z292⟩,⟨(R u84 Z1209 84),(R (R Z7821 u52 52) u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u126 Z2377 126),(R (R Z4259 u29 29) u93 93)⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z5781 u106 106) u124 124),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,Z1640,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z4618 u63 63) u107 107)⟩,⟨⟨(R u7 Z719 7),Z6789,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1870 u116 116),Z3375,(R (R (R Z4866 u76 76) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5337 u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1053 117),(R (R Z7276 u52 52) u116 116),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u121 Z2126 121),Z3860⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z5558 u29 29) u63 63) u93 93) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1271 121),(R Z2449 u107 107),(R (R Z4371 u29 29) u93 93)⟩,⟨⟨Z550,(R u61 Z5963 61),Z550,Z550⟩,Z1717,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4741 u76 76) u106 106)⟩,⟨⟨Z770,(R (R Z6876 u52 52) u116 116),Z770,Z770⟩,Z1952,Z3443,(R (R Z4923 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5391 u45 45),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1116,Z7469,Z1116,Z1116⟩,Z2245,(R Z3986 u76 76)⟩,⟨⟨(R u71 Z363 71),Z5632,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2493,(R (R (R Z4416 u29 29) u93 93) u124 124)⟩,⟨⟨(R Z646 u93 93),(R (R u61 (R Z6343 u52 52) 61) u116 116),(R Z646 u93 93),(R Z646 u93 93)⟩,(R Z1763 u106 106),(R u121 Z3059 121),(R Z4792 u76 76)⟩,⟨⟨(R Z806 u76 76),(R (R Z7020 u52 52) u116 116),(R Z806 u76 76),(R Z806 u76 76)⟩,(R u7 Z1992 7),Z3545,(R (R Z4973 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5510 u29 29) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z7628 u52 52) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2261,(R (R Z4068 u29 29) u93 93)⟩,⟨⟨(R u65 Z428 65),(R Z5736 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1558,(R (R (R Z2584 u49 49) u52 52) u58 58),Z4531⟩,⟨⟨Z689,Z6743,Z689,Z689⟩,Z1825,Z3317,(R (R Z4829 u76 76) u107 107)⟩,⟨⟨Z873,Z7103,Z873,Z873⟩,Z2032,Z3653,(R Z5054 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5270 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z952 84),Z7198,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2071,Z3760⟩,⟨⟨Z296,(R (R (R Z5541 u29 29) u63 63) u93 93),Z296,Z296⟩,⟨Z1217,Z7827,Z1217,Z1217⟩,(R u126 Z2390 126),(R Z4274 u106 106)⟩,⟨⟨Z499,(R (R (R Z5795 u45 45) u63 63) u107 107),Z499,Z499⟩,(R Z1656 u128 128),(R u117 Z2853 117),(R Z4666 u124 124)⟩,⟨⟨(R u7 Z725 7),Z6814,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1902,Z3384,(R (R Z4870 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5342 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,Z7300,Z1076,Z1076⟩,(R (R Z2160 u41 41) u58 58),Z3864⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z5564 u29 29) u45 45) u93 93) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1288,Z2461,(R (R Z4379 u29 29) u93 93)⟩,⟨⟨Z557,(R u61 Z6015 61),Z557,Z557⟩,Z1726,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z4768 u76 76)⟩,⟨⟨Z777,(R (R Z6883 u52 52) u116 116),Z777,Z777⟩,Z1961,Z3454,Z4941⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5403,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u118 118),(R (R Z7488 u52 52) u116 116),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2249,(R Z4002 u76 76)⟩,⟨⟨(R u71 Z368 71),(R Z5665 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u92 (R u84 Z1422 84) 92),(R Z2503 u128 128),Z4470⟩,⟨⟨(R Z651 u93 93),(R u61 Z6639 61),(R Z651 u93 93),(R Z651 u93 93)⟩,Z1782,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R Z4813 u29 29) u76 76) u93 93)⟩,⟨⟨(R Z810 u76 76),Z7039,(R Z810 u76 76),(R Z810 u76 76)⟩,(R u7 Z1997 7),Z3569,Z4985⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5519 u29 29) u93 93) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),Z7714,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R (R Z2291 u76 76) u106 106) u107 107) u124 124),Z4102⟩,⟨⟨Z440,(R (R Z5754 u106 106) u107 107),Z440,Z440⟩,Z1589,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4566 u106 106)⟩,⟨⟨Z693,Z6749,Z693,Z693⟩,Z1836,Z3333,(R (R Z4840 u76 76) u107 107)⟩,⟨⟨(R u84 Z891 84),(R (R Z7126 u52 52) u116 116),(R u84 Z891 84),(R u84 Z891 84)⟩,Z2044,Z3689,(R Z5200 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5310 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z7213 u52 52) u116 116),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,Z2075,Z3782⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5545 u29 29) u93 93) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1223,(R (R Z7838 u52 52) u116 116),Z1223,Z1223⟩,(R (R Z2427 u45 45) u63 63),(R Z4310 u63 63)⟩,⟨⟨Z518,(R (R Z5805 u107 107) u124 124),Z518,Z518⟩,(R u65 Z1694 65),Z2860,Z4698⟩,⟨⟨(R u71 Z740 71),Z6835,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u117 Z1911 117),Z3422,(R Z4883 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5367,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z7329,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2196,Z3881⟩,⟨⟨(R u7 Z337 7),(R (R Z5574 u29 29) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2477 u46 46) u64 64),(R (R (R Z4386 u29 29) u93 93) u107 107)⟩,⟨⟨(R Z571 u28 28),(R (R u61 (R Z6095 u52 52) 61) u116 116),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1744,(R u121 Z2956 121),(R Z4777 u76 76)⟩,⟨⟨Z787,(R (R Z6915 u52 52) u116 116),Z787,Z787⟩,(R Z1971 u118 118),Z3488,(R Z4951 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5420 u29 29) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z7550 u52 52) u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2253,(R Z4026 u76 76)⟩,⟨⟨(R u1 Z389 1),(R (R Z5678 u107 107) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u126 Z1539 126),(R u121 Z2541 121),Z4486⟩,⟨⟨Z657,(R (R u61 (R Z6703 u52 52) 61) u116 116),Z657,Z657⟩,(R Z1815 u107 107),Z3254,(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107)⟩,⟨⟨(R u65 Z843 65),(R (R Z7051 u52 52) u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2013 71),Z3613,(R Z5014 u106 106)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5523 u29 29) u93 93) u107 107),Z269,Z269⟩,⟨(R u71 Z1175 71),(R (R Z7792 u52 52) u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2323,Z4206⟩,⟨⟨Z453,(R (R Z5762 u45 45) u106 106),Z453,Z453⟩,(R Z1605 u93 93),(R Z2662 u116 116),(R (R Z4586 u63 63) u106 106)⟩,⟨⟨Z701,Z6755,Z701,Z701⟩,Z1855,Z3351,(R (R Z4849 u76 76) u106 106)⟩,⟨⟨(R u84 Z901 84),(R (R Z7150 u52 52) u116 116),(R u84 Z901 84),(R u84 Z901 84)⟩,Z2052,Z3708,(R (R (R Z5225 u29 29) u93 93) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5245 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z910,Z7163,Z910,Z910⟩,Z2059,Z3716⟩,⟨⟨Z289,(R (R (R Z5530 u29 29) u93 93) u124 124),Z289,Z289⟩,⟨Z1197,(R (R Z7813 u52 52) u116 116),Z1197,Z1197⟩,(R Z2344 u125 125),(R Z4246 u124 124)⟩,⟨⟨(R Z487 u76 76),(R (R Z5772 u106 106) u124 124),(R Z487 u76 76),(R Z487 u76 76)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4610 u107 107)⟩,⟨⟨(R u7 Z713 7),(R (R Z6777 u52 52) u116 116),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1867 u116 116),Z3359,(R (R (R Z4860 u45 45) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5332 u29 29) u45 45) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z7273,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2080,Z3854⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5552 u29 29) u93 93) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1228,Z2437,(R Z4362 u124 124)⟩,⟨⟨(R Z545 u107 107),(R Z5841 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u65 Z1703 65),Z2876,(R Z4734 u76 76)⟩,⟨⟨(R u71 Z751 71),(R (R Z6867 u52 52) u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1948 u46 46) u54 54),Z3437,(R (R Z4896 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5381 u63 63) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R (R Z7393 u52 52) u116 116),Z1105,Z1105⟩,Z2242,(R Z3967 u124 124)⟩,⟨⟨(R u7 Z344 7),(R (R Z5608 u106 106) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1341,Z2487,(R (R Z4399 u29 29) u93 93)⟩,⟨⟨Z629,(R (R u61 (R Z6227 u52 52) 61) u116 116),Z629,Z629⟩,(R Z1759 u106 106),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4788 u76 76)⟩,⟨⟨Z800,Z6964,Z800,Z800⟩,(R u7 Z1986 7),Z3517,(R (R (R Z4970 u29 29) u93 93) u107 107)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5463 u63 63),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1146 7),Z7615,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2258,Z4058⟩,⟨⟨(R u65 Z421 65),(R (R Z5723 u107 107) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u126 Z1546 126),Z2560,(R Z4510 u63 63)⟩,⟨⟨Z679,Z6735,Z679,Z679⟩,Z1820,(R (R Z3260 u125 125) u128 128),(R (R (R (R Z4824 u29 29) u76 76) u93 93) u124 124)⟩,⟨⟨(R u65 Z856 65),Z7079,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2022 71),Z3645,(R Z5030 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5260 u45 45),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u20 20),(R (R Z7172 u52 52) u116 116),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2068,Z3754⟩,⟨⟨Z293,(R (R Z5536 u29 29) u93 93),Z293,Z293⟩,⟨Z1212,Z7823,Z1212,Z1212⟩,(R u126 Z2382 126),(R (R Z4260 u29 29) u93 93)⟩,⟨⟨(R Z491 u106 106),(R (R Z5786 u106 106) u124 124),(R Z491 u106 106),(R Z491 u106 106)⟩,(R u92 Z1643 92),Z2825,(R Z4627 u45 45)⟩,⟨⟨(R u7 Z720 7),Z6790,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1871,Z3376,(R (R (R Z4867 u63 63) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5338 u29 29) u93 93) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R (R Z7285 u52 52) u116 116),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u121 Z2128 121),Z3861⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5559 u29 29) u45 45) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u121 Z1276 121),(R Z2452 u107 107),(R (R Z4374 u29 29) u93 93)⟩,⟨⟨Z551,(R u61 Z5971 61),Z551,Z551⟩,Z1720,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4744 u76 76)⟩,⟨⟨Z771,(R (R Z6879 u52 52) u116 116),Z771,Z771⟩,Z1954,Z3446,(R Z4927 u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z5396 u45 45) u63 63),Z88,Z88⟩,⟨Z1119,Z7470,Z1119,Z1119⟩,Z2246,(R Z3990 u76 76)⟩,⟨⟨(R u71 Z364 71),(R Z5641 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1367 u25 25) u59 59),Z2495,(R (R (R Z4417 u29 29) u63 63) u93 93)⟩,⟨⟨Z647,(R (R u61 (R Z6527 u52 52) 61) u116 116),Z647,Z647⟩,(R Z1764 u106 106),(R (R Z3069 u107 107) u124 124),(R Z4793 u76 76)⟩,⟨⟨(R Z807 u76 76),(R (R Z7025 u52 52) u116 116),(R Z807 u76 76),(R Z807 u76 76)⟩,(R u7 Z1993 7),Z3546,(R (R Z4976 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5511 u29 29) u93 93) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z7671 u52 52) u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2262,Z4074⟩,⟨⟨(R u65 Z430 65),(R Z5741 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1559,(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4546 u124 124)⟩,⟨⟨Z690,Z6744,Z690,Z690⟩,Z1827,Z3318,(R Z4832 u76 76)⟩,⟨⟨Z882,Z7104,Z882,Z882⟩,Z2035,Z3656,(R (R Z5056 u63 63) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5275 u106 106) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,Z7199,Z969,Z969⟩,Z2072,Z3762⟩,⟨⟨Z297,(R (R (R (R Z5542 u29 29) u93 93) u106 106) u107 107),Z297,Z297⟩,⟨(R u84 Z1219 84),(R (R Z7828 u52 52) u116 116),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u126 Z2394 126),(R Z4278 u107 107)⟩,⟨⟨Z503,(R Z5796 u107 107),Z503,Z503⟩,(R u1 Z1666 1),(R u117 Z2854 117),Z4683⟩,⟨⟨(R u71 Z733 71),Z6815,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u117 Z1903 117),Z3385,(R (R (R Z4874 u76 76) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5344 u45 45),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,Z7303,Z1079,Z1079⟩,(R (R (R Z2161 u41 41) u46 46) u58 58),Z3866⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2463,(R (R (R Z4382 u29 29) u93 93) u106 106)⟩,⟨⟨Z561,(R u61 Z6019 61),Z561,Z561⟩,Z1729,(R (R Z2928 u118 118) u128 128),(R (R (R Z4770 u29 29) u76 76) u93 93)⟩,⟨⟨Z778,Z6897,Z778,Z778⟩,Z1963,Z3469,(R Z4944 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5405,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u118 118),Z7494,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2250,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u71 Z369 71),(R (R Z5670 u106 106) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 (R u84 Z1425 84) 92),(R Z2504 u128 128),(R Z4474 u106 106)⟩,⟨⟨Z652,(R (R u61 (R Z6647 u52 52) 61) u116 116),Z652,Z652⟩,Z1788,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4814 u29 29) u76 76) u93 93)⟩,⟨⟨(R u1 Z814 1),Z7046,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2007 71),Z3570,(R Z4989 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5520 u29 29) u63 63) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z7716 u52 52) u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R (R Z2292 u76 76) u106 106) u107 107) u124 124),(R Z4114 u124 124)⟩,⟨⟨Z444,(R (R Z5755 u106 106) u107 107),Z444,Z444⟩,Z1597,Z2632,(R Z4570 u106 106)⟩,⟨⟨Z696,Z6751,Z696,Z696⟩,(R Z1839 u52 52),Z3335,(R Z4842 u76 76)⟩,⟨⟨(R u84 Z894 84),Z7141,(R u84 Z894 84),(R u84 Z894 84)⟩,Z2045,Z3691,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5327 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1002 84),Z7220,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2076,Z3823⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5548 u29 29) u93 93) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1224,(R (R Z7844 u52 52) u116 116),Z1224,Z1224⟩,Z2429,(R (R Z4314 u29 29) u93 93)⟩,⟨⟨Z531,(R (R Z5809 u107 107) u124 124),Z531,Z531⟩,(R u65 Z1695 65),(R u117 Z2862 117),(R Z4702 u124 124)⟩,⟨⟨(R u71 Z742 71),(R (R Z6837 u52 52) u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u117 Z1914 117),Z3425,(R (R Z4887 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5372 u63 63),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z7336,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2198,(R Z3895 u76 76)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5576 u29 29) u63 63) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u92 Z1317 92),(R (R Z2480 u46 46) u64 64),(R (R (R Z4388 u29 29) u93 93) u107 107)⟩,⟨⟨(R Z572 u28 28),(R u61 Z6111 61),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1750,(R u121 Z2957 121),(R Z4778 u76 76)⟩,⟨⟨Z788,Z6925,Z788,Z788⟩,(R Z1974 u118 118),Z3489,(R (R Z4966 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5421 u29 29) u93 93) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z7562 u52 52) u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2254,(R Z4030 u76 76)⟩,⟨⟨(R u1 Z392 1),(R (R Z5679 u63 63) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u126 Z1541 126),(R u121 Z2542 121),Z4490⟩,⟨⟨Z663,(R (R u61 (R Z6711 u52 52) 61) u116 116),Z663,Z663⟩,(R Z1816 u107 107),Z3255,(R (R (R (R Z4818 u29 29) u45 45) u76 76) u93 93)⟩,⟨⟨(R u65 Z845 65),Z7064,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2016 71),Z3616,(R Z5015 u106 106)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5524 u29 29) u45 45) u93 93),Z270,Z270⟩,⟨Z1182,(R (R Z7801 u52 52) u116 116),Z1182,Z1182⟩,Z2332,(R Z4214 u106 106)⟩,⟨⟨Z454,(R (R Z5765 u45 45) u106 106),Z454,Z454⟩,Z1606,(R Z2663 u116 116),(R (R Z4590 u45 45) u107 107)⟩,⟨⟨Z702,Z6757,Z702,Z702⟩,Z1857,Z3352,(R Z4853 u76 76)⟩,⟨⟨(R u84 Z903 84),Z7153,(R u84 Z903 84),(R u84 Z903 84)⟩,Z2053,Z3710,(R (R (R Z5227 u29 29) u45 45) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5257 u63 63),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z915,(R (R Z7165 u52 52) u116 116),Z915,Z915⟩,Z2061,Z3718⟩,⟨⟨Z290,(R (R (R Z5531 u29 29) u63 63) u93 93),Z290,Z290⟩,⟨(R Z1203 u20 20),(R (R Z7815 u52 52) u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2345 u125 125),Z4254⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z5777 u106 106) u124 124),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,(R u92 Z1633 92),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u7 Z714 7),Z6780,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1868 u116 116),Z3372,(R (R Z4861 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5333 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z7274,Z1023,Z1023⟩,Z2081,Z3858⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5553 u29 29) u93 93) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1232,Z2441,(R Z4366 u63 63)⟩,⟨⟨Z547,(R (R Z5852 u63 63) u124 124),Z547,Z547⟩,(R u65 Z1704 65),Z2878,(R (R (R Z4737 u29 29) u76 76) u93 93)⟩,⟨⟨Z758,Z6874,Z758,Z758⟩,(R (R Z1949 u46 46) u54 54),Z3439,(R (R Z4901 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5383 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,Z7416,Z1107,Z1107⟩,Z2243,(R Z3974 u76 76)⟩,⟨⟨(R u71 Z361 71),(R (R Z5615 u106 106) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1358,Z2489,(R (R (R Z4414 u29 29) u93 93) u124 124)⟩,⟨⟨Z632,(R u61 Z6323 61),Z632,Z632⟩,(R Z1760 u106 106),(R u121 Z3055 121),(R (R Z4790 u76 76) u107 107)⟩,⟨⟨Z804,Z6968,Z804,Z804⟩,(R u7 Z1987 7),Z3524,(R (R (R Z4971 u29 29) u45 45) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5472 u63 63) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z7616 u52 52) u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2259,Z4062⟩,⟨⟨(R u65 Z422 65),(R Z5726 u45 45),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1547 u93 93),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R Z4514 u106 106)⟩,⟨⟨Z680,Z6740,Z680,Z680⟩,Z1822,(R (R Z3261 u125 125) u128 128),(R (R (R (R Z4825 u29 29) u63 63) u76 76) u93 93)⟩,⟨⟨Z859,(R (R Z7080 u52 52) u116 116),Z859,Z859⟩,(R u71 Z2023 71),Z3647,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5267 u63 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),Z7181,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2069,Z3756⟩,⟨⟨Z294,(R (R Z5539 u29 29) u93 93),Z294,Z294⟩,⟨(R u84 Z1213 84),Z7824,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u126 Z2384 126),Z4266⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R (R Z5790 u45 45) u107 107),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,(R u92 Z1644 92),Z2832,(R Z4630 u45 45)⟩,⟨⟨(R u7 Z722 7),(R (R Z6791 u52 52) u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1899,Z3378,(R (R (R Z4868 u45 45) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5339 u29 29) u63 63) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),(R (R Z7288 u52 52) u116 116),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R (R Z2157 u41 41) u46 46) u58 58),Z3862⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5560 u29 29) u45 45) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1277 121),(R Z2453 u107 107),(R (R Z4376 u29 29) u93 93)⟩,⟨⟨Z553,(R u61 Z5987 61),Z553,Z553⟩,Z1723,Z2914,(R Z4745 u76 76)⟩,⟨⟨Z774,Z6880,Z774,Z774⟩,Z1955,Z3447,(R Z4936 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5397,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u118 118),(R (R Z7472 u52 52) u116 116),(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2247,(R (R (R Z3994 u29 29) u76 76) u93 93)⟩,⟨⟨(R u71 Z365 71),(R Z5661 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 Z1375 92),Z2498,(R (R (R Z4418 u29 29) u63 63) u93 93)⟩,⟨⟨(R Z649 u93 93),(R u61 Z6603 61),(R Z649 u93 93),(R Z649 u93 93)⟩,Z1773,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R Z4797 u76 76) u124 124)⟩,⟨⟨Z808,(R (R Z7032 u52 52) u116 116),Z808,Z808⟩,(R u7 Z1995 7),Z3564,(R (R (R Z4977 u29 29) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5513 u29 29) u45 45) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z7672,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z2289 u106 106) u107 107) u124 124),(R Z4082 u106 106)⟩,⟨⟨(R u65 Z431 65),(R Z5750 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1586,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨Z691,Z6745,Z691,Z691⟩,Z1831,Z3319,(R (R Z4836 u76 76) u124 124)⟩,⟨⟨Z884,(R (R Z7105 u52 52) u116 116),Z884,Z884⟩,Z2041,Z3672,(R (R Z5194 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5276 u63 63) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z997 84),(R (R Z7200 u52 52) u116 116),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2073,Z3763⟩,⟨⟨Z298,(R (R (R (R Z5543 u29 29) u45 45) u93 93) u106 106),Z298,Z298⟩,⟨(R u84 Z1220 84),(R (R Z7830 u52 52) u116 116),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2401,(R Z4283 u45 45)⟩,⟨⟨Z514,(R (R Z5800 u107 107) u124 124),Z514,Z514⟩,(R u65 Z1689 65),(R u117 Z2855 117),(R Z4686 u124 124)⟩,⟨⟨(R u71 Z736 71),(R (R Z6816 u52 52) u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u117 Z1905 117),Z3386,(R (R (R Z4875 u63 63) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5346,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,Z7313,Z1082,Z1082⟩,(R (R Z2162 u46 46) u58 58),Z3868⟩,⟨⟨(R u7 Z335 7),(R (R Z5569 u29 29) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2472,(R (R (R Z4383 u29 29) u93 93) u106 106)⟩,⟨⟨Z564,(R u61 Z6031 61),Z564,Z564⟩,Z1739,(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z4773 u76 76)⟩,⟨⟨Z779,(R (R Z6899 u52 52) u116 116),Z779,Z779⟩,Z1965,Z3471,Z4946⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5410 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1128 u118 118),Z7547,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2251,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u71 Z370 71),(R (R Z5671 u63 63) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u92 (R u84 Z1431 84) 92),(R Z2506 u128 128),(R Z4478 u107 107)⟩,⟨⟨Z653,(R u61 Z6675 61),Z653,Z653⟩,Z1791,(R u126 Z3209 126),(R (R (R Z4815 u29 29) u76 76) u93 93)⟩,⟨⟨(R u1 Z823 1),Z7049,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2010 71),Z3572,(R Z5002 u106 106)⟩⟩,⟨⟨⟨Z267,(R (R Z5521 u29 29) u93 93),Z267,Z267⟩,⟨(R u71 Z1172 71),(R (R Z7728 u52 52) u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2293 u76 76) u107 107) u124 124),Z4190⟩,⟨⟨Z450,(R (R (R Z5759 u106 106) u107 107) u124 124),Z450,Z450⟩,Z1598,(R Z2660 u116 116),(R Z4578 u106 106)⟩,⟨⟨Z699,Z6752,Z699,Z699⟩,(R Z1844 u52 52),Z3337,(R (R Z4847 u76 76) u124 124)⟩,⟨⟨Z897,Z7145,Z897,Z897⟩,Z2047,Z3696,(R (R Z5223 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5328 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z7225 u52 52) u116 116),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,Z2077,Z3828⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z5549 u29 29) u93 93) u106 106) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1225 84),(R (R Z7849 u52 52) u116 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2430,(R Z4330 u106 106)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5814 u107 107) u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,(R u65 Z1698 65),(R u117 Z2863 117),(R Z4706 u63 63)⟩,⟨⟨(R u71 Z745 71),(R (R Z6861 u52 52) u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1919,Z3427,(R (R Z4888 u63 63) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5374 u45 45) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z7370,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2207,(R Z3935 u106 106)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5585 u29 29) u63 63) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u92 Z1326 92),Z2481,(R (R (R Z4391 u29 29) u45 45) u93 93)⟩,⟨⟨Z599,(R u61 Z6155 61),Z599,Z599⟩,Z1751,(R u121 Z2961 121),(R (R Z4782 u76 76) u124 124)⟩,⟨⟨Z794,Z6928,Z794,Z794⟩,(R Z1975 u118 118),Z3498,(R (R Z4967 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5424 u29 29) u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1139 7),Z7571,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2255,(R Z4038 u76 76)⟩,⟨⟨(R u1 Z398 1),(R Z5691 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u126 Z1542 126),(R u121 (R u117 Z2544 117) 121),Z4494⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z6729 u52 52) u116 116),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R Z1817 u107 107),Z3257,(R (R (R Z4819 u29 29) u76 76) u93 93)⟩,⟨⟨(R u65 Z847 65),Z7069,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2018 71),Z3619,(R (R Z5019 u106 106) u124 124)⟩⟩,⟨⟨⟨Z285,(R (R Z5525 u29 29) u93 93),Z285,Z285⟩,⟨Z1184,Z7808,Z1184,Z1184⟩,Z2336,(R Z4218 u107 107)⟩,⟨⟨Z455,(R (R (R Z5766 u45 45) u106 106) u124 124),Z455,Z455⟩,Z1614,(R Z2664 u116 116),(R Z4594 u107 107)⟩,⟨⟨Z703,Z6760,Z703,Z703⟩,Z1859,Z3353,(R (R Z4857 u76 76) u124 124)⟩,⟨⟨(R u84 Z905 84),Z7154,(R u84 Z905 84),(R u84 Z905 84)⟩,Z2055,Z3712,(R (R Z5229 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16222 ok16222)
