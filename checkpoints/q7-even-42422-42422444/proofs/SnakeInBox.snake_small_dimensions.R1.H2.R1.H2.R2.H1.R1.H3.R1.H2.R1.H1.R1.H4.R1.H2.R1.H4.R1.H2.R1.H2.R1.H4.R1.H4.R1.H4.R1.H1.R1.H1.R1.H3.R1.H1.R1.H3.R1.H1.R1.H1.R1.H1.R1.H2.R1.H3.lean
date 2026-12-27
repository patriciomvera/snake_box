import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s29058 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8633995046589074866204) (lf 90117) (lf 90117)) (node (lf 10625473221738958618640) (lf 134701181108260) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 48933703852041) (lf 7969903254934091546656) (lf 48933703852041) (lf 48933703852041)) (lf 2039929)) (node (node (lf 1155085) (lf 1116991671688036404) (lf 1155085) (lf 1155085)) (node (lf 12416589989) (lf 7969714090555602108424) (lf 12416589989) (lf 12416589989)) (node (lf 14027448525) (lf 909834889216999492) (lf 14027448525) (lf 14027448525)) (lf 3309863)) (node (node (lf 10134659219) (lf 9150503897146556252218) (lf 10134659219) (lf 10134659219)) (node (lf 16174817457) (lf 7453205258689818394636) (lf 16174817457) (lf 16174817457)) (lf 14698561738) (lf 94562832187403)) (node (node (lf 119307280507017) (lf 9150611997831264501844) (lf 119307280507017) (lf 119307280507017)) (node (lf 1597507) (lf 828753600967917590) (lf 1597507) (lf 1597507)) (lf 7181451338) (lf 1117024658043895920))) (node (node (node (lf 1335431) (lf 9150395803058917769260) (lf 1335431) (lf 1335431)) (node (lf 7084274890716363292816) (lf 134704134553680) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1053962173398221003) (lf 7674755351953225105444) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 3260675)) (node (node (lf 918828891648401540) (lf 9150639001836842729524) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90068884532267570048622602) (lf 792708308187611144) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728659) (lf 891820484667686980) (lf 1728659) (lf 1728659)) (lf 3342661)) (node (node (lf 83417800140907063963435012) (lf 8634031095177303195712) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 7305793435686459179020) (lf 1482805) (lf 1482805)) (lf 7181475939) (lf 1116991671687872523)) (node (node (lf 32437673631771) (lf 9150666050922397696102) (lf 32437673631771) (lf 32437673631771)) (node (lf 46734412161093) (lf 891795196571336726) (lf 46734412161093) (lf 46734412161093)) (lf 16175177933) (lf 9150422813661565763608))) (node (node (node (lf 4630814725) (lf 981879282807144492) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 134704670687320) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 7453376409769309945894) (lf 112713566560397) (lf 112713566560397)) (lf 3326221)) (node (node (lf 1302663) (lf 136347495497782) (lf 1302663) (lf 1302663)) (node (lf 24741830492172) (lf 7969885227341442498568) (lf 24741830492172) (lf 24741830492172)) (node (lf 1098997070629994644) (lf 972886378143219782) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3277145)) (node (node (lf 6641530511650192507012) (lf 1026937269984591944) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64874877435926) (lf 7231844334202947633172) (lf 64874877435926) (lf 64874877435926)) (lf 57181383442468) (lf 125351037042699)) (node (node (lf 18143888236565) (lf 134702523580428) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026932878448541828) (lf 101165405290522) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1974385) (lf 9150539907251877609496))) (node (node (node (lf 1122439) (lf 981883680853508148) (lf 1122439) (lf 1122439)) (node (lf 99517413499013) (lf 7969660047360073564168) (lf 99517413499013) (lf 99517413499013)) (node (lf 6375989319) (lf 7674755355251759988778) (lf 6375989319) (lf 6375989319)) (lf 3326231)) (node (node (lf 10805715085) (lf 1117018059967332406) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 6272559594774731063308) (lf 3288719403) (lf 3288719403)) (lf 1549304248486395928) (lf 136348502523915)) (node (node (lf 13745439023113) (lf 1117019159478976584) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824091) (lf 891794096388620308) (lf 12550824091) (lf 12550824091)) (lf 127008828350631) (lf 1026940570868416602)) (node (node (lf 1302559) (lf 134700241584150) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 7453250305681208459296) (lf 48933166964805) (lf 48933166964805)) (lf 679987) (lf 8043591149838238384156)))) (node (node (node (node (lf 286727) (lf 9150539909450900865052) (lf 286727) (lf 286727)) (node (lf 88521357631641) (lf 134701315325990) (lf 88521357631641) (lf 88521357631641)) (node (lf 58829979623499) (lf 7453232293481722200100) (lf 58829979623499) (lf 58829979623499)) (lf 8121139288)) (node (node (lf 81000834017446539126980612) (lf 8412670159695316156468) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 828759099600830600) (lf 738665112659066888) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 132505178579089) (lf 936857586492899398) (lf 132505178579089) (lf 132505178579089)) (lf 3244331)) (node (node (lf 10403111059) (lf 9150639005135377612858) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 828753600296828940) (lf 1466419) (lf 1466419)) (lf 1576312102422429726) (lf 1053936877918584843)) (node (node (lf 119307817394325) (lf 9150639019429028773972) (lf 119307817394325) (lf 119307817394325)) (node (lf 13356277955) (lf 882806692101259286) (lf 13356277955) (lf 13356277955)) (lf 15906726115) (lf 8043483061248158040088))) (node (node (node (lf 1597603) (lf 981879282806997036) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 1103492972534120516) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 828755801064947750) (lf 44535388921925) (lf 44535388921925)) (lf 3350935)) (node (node (lf 253969) (lf 1116994970222805046) (lf 253969) (lf 253969)) (node (lf 102266125508770) (lf 936849886690279432) (lf 102266125508770) (lf 102266125508770)) (node (lf 48933972254741) (lf 909834883848290372) (lf 48933972254741) (lf 48933972254741)) (lf 3260743)) (node (node (lf 117108257235091) (lf 9150611986836148224064) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557064724) (lf 891789699013197836) (lf 3557064724) (lf 3557064724)) (lf 15772459235) (lf 119855827861558)) (node (node (lf 85232590957989897410068490) (lf 1103469878763061256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926090784102505085681668) (lf 909809595080851478) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906480301) (lf 918817891968155672))) (node (node (node (lf 13221568645) (lf 1116987273641525292) (lf 13221568645) (lf 13221568645)) (node (lf 11611185315) (lf 5903588682303826657288) (lf 11611185315) (lf 11611185315)) (node (lf 130305886822541) (lf 7674755353052736733222) (lf 130305886822541) (lf 130305886822541)) (lf 3260687)) (node (node (lf 1187857) (lf 1117004865827602486) (lf 1187857) (lf 1187857)) (node (lf 130304007577771) (lf 7969903241739952013320) (lf 130304007577771) (lf 130304007577771)) (node (lf 14497235142) (lf 972888577166475338) (lf 14497235142) (lf 14497235142)) (lf 3244383)) (node (node (lf 7822230220957683957892) (lf 1117009263874179144) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 7453223277486374420500) (lf 16711622837) (lf 16711622837)) (lf 1099008066820260036) (lf 954875280248963148)) (node (node (lf 17594132414484) (lf 134699570413580) (lf 17594132414484) (lf 17594132414484)) (node (lf 1630279) (lf 7674737332057157451802) (lf 1630279) (lf 1630279)) (lf 7583957040) (lf 8634103130781108699160))) (node (node (node (lf 1122313) (lf 837768491569725492) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 828744803935240200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893198023) (lf 909828291610361904) (lf 13893198023) (lf 13893198023)) (lf 3277083)) (node (node (lf 11879456905) (lf 1117021358502264886) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446959) (lf 7305577262904345001996) (lf 62126769446959) (lf 62126769446959)) (lf 14564368537) (lf 954846692946640920)) (node (node (lf 48929945346057) (lf 8855392030659290234956) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581215) (lf 909808494898135060) (lf 1581215) (lf 1581215)) (lf 66527500755045) (lf 1117012562409111563)) (node (node (lf 2080595991) (lf 134700510019610) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874311) (lf 891813892027105312) (lf 57729796874311) (lf 57729796874311)) (lf 2007219) (lf 1053928081825644572)))) (node (node (node (node (lf 548883) (lf 9150611967044938924060) (lf 548883) (lf 548883)) (node (lf 88521223381137) (lf 134702523875376) (lf 88521223381137) (lf 88521223381137)) (node (lf 120410282221763) (lf 7453277329477995986980) (lf 120410282221763) (lf 120410282221763)) (lf 136905573990584)) (node (node (lf 95118293082253) (lf 9150566944242804670516) (lf 95118293082253) (lf 95118293082253)) (node (lf 101166882275464) (lf 7453232278088559411208) (lf 101166882275464) (lf 101166882275464)) (node (lf 6107603027) (lf 936859785516154954) (lf 6107603027) (lf 6107603027)) (lf 3211569)) (node (node (lf 14161240211) (lf 981890277923422272) (lf 14161240211) (lf 14161240211)) (node (lf 3959840803) (lf 7453250294686092181516) (lf 3959840803) (lf 3959840803)) (lf 14564335777) (lf 98965106786356)) (node (node (lf 101715631349897) (lf 9150639022727563657306) (lf 101715631349897) (lf 101715631349897)) (node (lf 13624729795) (lf 7305793441184017317910) (lf 13624729795) (lf 13624729795)) (lf 15772442795) (lf 9150359763266782461976))) (node (node (node (lf 1409359877) (lf 1116987273641377836) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 134703328591940) (lf 15235063971) (lf 15235063971)) (node (lf 43985633099844) (lf 882806693175001126) (lf 43985633099844) (lf 43985633099844)) (lf 3260681)) (node (node (lf 385031) (lf 1116998268757737526) (lf 385031) (lf 385031)) (node (lf 128655344099490) (lf 7305793433487435923464) (lf 128655344099490) (lf 128655344099490)) (node (lf 48384216432660) (lf 972885278631592004) (lf 48384216432660) (lf 48384216432660)) (lf 3178833)) (node (node (lf 99516339658901) (lf 954875276826345544) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 909804097522712588) (lf 101716973625493) (lf 101716973625493)) (lf 15504007363) (lf 1116998269764829248)) (node (node (lf 120409073885339) (lf 1103492968507588616) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111747289283) (lf 7453205266386399789082) (lf 117111747289283) (lf 117111747289283)) (lf 16175161551) (lf 1035911484024619032))) (node (node (node (lf 11074183301) (lf 9150539918246993887276) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 5534689829625983565832) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062962225558880396) (lf 7305703380186586021930) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3195157)) (node (node (lf 5435957261) (lf 1117009263874179126) (lf 5435957261) (lf 5435957261)) (node (lf 97318390243469) (lf 936823496263729160) (lf 97318390243469) (lf 97318390243469)) (lf 14094483606) (lf 3309929)) (node (node (lf 84022336846697872777953286) (lf 1080983764853276744) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1116998273120764056) (lf 7453277320681902964756) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 1099008066820014244) (lf 1053954470104891403)) (node (node (lf 88521223397517) (lf 134702523645972) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217785703672605851654) (lf 909811793433018394) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16174948529) (lf 9150620972045170425880))) (node (node (node (lf 9740205143286557491204) (lf 8633941016587685855284) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 7674521149379438624776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62127843434573) (lf 7674737344151785357360) (lf 62127843434573) (lf 62127843434573)) (lf 3244321)) (node (node (lf 14027202705) (lf 918836583665827898) (lf 14027202705) (lf 14027202705)) (node (lf 11216124835161333678096) (lf 666609716973174796) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 16711885013) (lf 1116976279532273688)) (node (node (lf 48930482233353) (lf 9150611993433217990732) (lf 48930482233353) (lf 48930482233353)) (node (lf 532528) (lf 828747003898052630) (lf 532528) (lf 532528)) (lf 66527500755017) (lf 1080989262411497483)) (node (node (lf 10805829783) (lf 1103492970118201376) (lf 10805829783) (lf 10805829783)) (node (lf 57729259986953) (lf 7305793446681575456800) (lf 57729259986953) (lf 57729259986953)) (lf 134155586912434) (lf 9150449837458353291292)))) (node (node (node (node (lf 1204357) (lf 9150666010240467468316) (lf 1204357) (lf 1204357)) (node (lf 12953329821) (lf 134701986414640) (lf 12953329821) (lf 12953329821)) (node (lf 129207314800843) (lf 7453376408669798318116) (lf 129207314800843) (lf 129207314800843)) (lf 3187075)) (node (node (lf 112711552835717) (lf 9150611980239078457396) (lf 112711552835717) (lf 112711552835717)) (node (lf 58826892337187) (lf 7453250292487068925960) (lf 58826892337187) (lf 58826892337187)) (node (lf 14295916739) (lf 114361558171728) (lf 14295916739) (lf 14295916739)) (lf 3178821)) (node (node (lf 29139004497941) (lf 1116998268757803072) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 792710507210866700) (lf 12148170899) (lf 12148170899)) (lf 1704096) (lf 1026919677798285323)) (node (node (lf 7969822186296669536392) (lf 8855491123045232099428) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 15235375299) (lf 7453376400973216923670) (lf 15235375299) (lf 15235375299)) (lf 15906726117) (lf 837753097467379736))) (node (node (node (lf 2483134469) (lf 7822284272944942678060) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 1103496271471706186) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082885) (lf 972878685722574886) (lf 114912724082885) (lf 114912724082885)) (lf 3195149)) (node (node (lf 81605370723245044590002182) (lf 125351037042742) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 882780300064096264) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098997070630109380) (lf 7969930297422576746566) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3342673)) (node (node (lf 117110136316053) (lf 1053954470104891464) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098977826827436180) (lf 7969669061156398088212) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 8634112179769926238370) (lf 112155286896651)) (node (node (lf 981871590655615122) (lf 1103463281961631756) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 125907840311429) (lf 7453232287984164061210) (lf 125907840311429) (lf 125907840311429)) (lf 15772475599) (lf 9150503878454858579992))) (node (node (node (lf 73735) (lf 9150638997438796218412) (lf 73735) (lf 73735)) (node (lf 15369347237) (lf 7231790284410349322248) (lf 15369347237) (lf 15369347237)) (node (lf 5436465223) (lf 7453367404769078444074) (lf 5436465223) (lf 5436465223)) (lf 3211543)) (node (node (lf 3288604689) (lf 1117012562409111606) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907620) (lf 5682263784414951669772) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 66526426865689) (lf 3187075)) (node (node (lf 10671546515) (lf 1080989262411497544) (lf 10671546515) (lf 10671546515)) (node (lf 3959832602) (lf 7453367392674450538516) (lf 3959832602) (lf 3959832602)) (lf 65427854647335) (lf 1053958870097805396)) (node (node (lf 87971467575444) (lf 134702523662358) (lf 87971467575444) (lf 87971467575444)) (node (lf 15503777987) (lf 828753601639006240) (lf 15503777987) (lf 15503777987)) (lf 974931) (lf 774704902646890524))) (node (node (node (lf 106507) (lf 981883680853655604) (lf 106507) (lf 106507)) (node (lf 12416508069) (lf 828750301493461000) (lf 12416508069) (lf 12416508069)) (node (lf 101553901283135817486237712) (lf 7969903263730184568880) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3162407)) (node (node (lf 1812111379) (lf 1035930175722291258) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 7305604284502109274124) (lf 106114751766673) (lf 106114751766673)) (lf 52232909840411) (lf 954848891969896476)) (node (node (lf 119307280507029) (lf 9150566961834990714964) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953526433) (lf 7305631311597431685142) (lf 12953526433) (lf 12953526433)) (lf 66528037642313) (lf 1117019160485757030)) (node (node (lf 1302679) (lf 1103478676735262756) (lf 1302679) (lf 1302679)) (node (lf 57730333745221) (lf 7453376406470775062560) (lf 57730333745221) (lf 57730333745221)) (lf 2007221) (lf 1035913683047874588))))) (node (node (node (node (node (lf 155653) (lf 9150503880653881835548) (lf 155653) (lf 155653)) (node (lf 10625612834976808796176) (lf 134702523793446) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729796874249) (lf 909815091967901728) (lf 57729796874249) (lf 57729796874249)) (lf 66528440295513)) (node (node (lf 42334217805837) (lf 8633995059783214399540) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879620745) (lf 720650714149552136) (lf 11879620745) (lf 11879620745)) (node (lf 16174948559) (lf 936856486981271620) (lf 16174948559) (lf 16174948559)) (lf 3326247)) (node (node (lf 10403094675) (lf 9150539925943575281722) (lf 10403094675) (lf 10403094675)) (node (lf 16174686353) (lf 6272631652368769122316) (lf 16174686353) (lf 16174686353)) (lf 14698561690) (lf 918828887084204043)) (node (node (lf 119309428007063) (lf 8634112170965712289876) (lf 119309428007063) (lf 119309428007063)) (node (lf 4765294659) (lf 7453232285785140805654) (lf 4765294659) (lf 4765294659)) (lf 7181451306) (lf 1117024657037197323))) (node (node (node (lf 1597575) (lf 94562832269356) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 134704671424600) (lf 1335331) (lf 1335331)) (node (lf 1053962173263995074) (lf 7969903257133114802212) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3293443)) (node (node (lf 918828892453732493) (lf 9150666023434607001652) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90068884532267569981440010) (lf 882806691161735176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569923) (lf 891820485338775620) (lf 14698569923) (lf 14698569923)) (lf 3162439)) (node (node (lf 83418980732527781374738436) (lf 8855392024062220468288) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557179428) (lf 7453367388276404027404) (lf 3557179428) (lf 3557179428)) (lf 7181492323) (lf 9060286518)) (node (node (lf 50031738724379) (lf 9150666053121420951658) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505183301) (lf 7674755344256643710998) (lf 55530505183301) (lf 55530505183301)) (lf 16175177901) (lf 864774696171208728))) (node (node (node (lf 9463472261) (lf 1026915279751938092) (lf 9463472261) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 134704670769240) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 130306155323589) (lf 7674737338654227218470) (lf 130306155323589) (lf 130306155323589)) (lf 3162383)) (node (node (lf 1695879) (lf 981896874993221686) (lf 1695879) (lf 1695879)) (node (lf 26391299260428) (lf 891787499318853640) (lf 26391299260428) (lf 26391299260428)) (node (lf 14564352199) (lf 108858631241798) (lf 14564352199) (lf 14564352199)) (lf 3342681)) (node (node (lf 7822122132367603810436) (lf 1035944469373550664) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526453) (lf 7305631310497920057364) (lf 12953526453) (lf 12953526453)) (lf 55531914428452) (lf 126450682888203)) (node (node (lf 18143888236557) (lf 1103489670241091596) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276495052932) (lf 7453367395972985421850) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129454063665) (lf 8412697165899917639704))) (node (node (node (lf 1237127) (lf 1053941275965177908) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 666607517949919240) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027448523) (lf 7969903260431649685546) (lf 14027448523) (lf 14027448523)) (lf 3162395)) (node (node (lf 11879456909) (lf 1080990361923141686) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 6493920523659648335884) (lf 3288719399) (lf 3288719399)) (lf 12691900403601361141784) (lf 702645113813434392)) (node (node (lf 48929945346069) (lf 1080992560946430024) (lf 48929945346069) (lf 48929945346069)) (node (lf 12550758555) (lf 891794097059708948) (lf 12550758555) (lf 12550758555)) (lf 15503777959) (lf 1035947770123173978)) (node (node (lf 2214846491) (lf 1103489671180615706) (lf 2214846491) (lf 2214846491)) (node (lf 57729259987013) (lf 7305703374689027883040) (lf 57729259987013) (lf 57729259987013)) (lf 64877763379250) (lf 8412526031313100505116)))) (node (node (node (node (lf 286731) (lf 9150566931048665137180) (lf 286731) (lf 286731)) (node (lf 10805829789) (lf 1103478677137915946) (lf 10805829789) (lf 10805829789)) (node (lf 99739700883462732043010058) (lf 7231889378995314442276) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8121024600)) (node (node (lf 81000834017453136398098442) (lf 8634031088580233429044) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 101166882275492) (lf 828753600028393480) (lf 101166882275492) (lf 101166882275492)) (node (lf 16174948497) (lf 972886383511928902) (lf 16174948497) (lf 16174948497)) (lf 3260715)) (node (node (lf 12013723795) (lf 9150666026733141884986) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 7453232280287582666764) (lf 3691421747) (lf 3691421747)) (lf 192420910940190) (lf 1080958476085461003)) (node (node (lf 101715094446217) (lf 9150666041026793046100) (lf 101715094446217) (lf 101715094446217)) (node (lf 13624713411) (lf 909828289865531414) (lf 13624713411) (lf 13624713411)) (lf 15906726091) (lf 9150287705672744402968))) (node (node (node (lf 873787397950718084) (lf 1026915279751790636) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11208532131) (lf 1103496271069052996) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 7453250308979743342630) (lf 44535388921869) (lf 44535388921869)) (lf 3178761)) (node (node (lf 385041) (lf 105557948629046) (lf 385041) (lf 385041)) (node (lf 128654404575394) (lf 972878683709308936) (lf 128654404575394) (lf 128654404575394)) (node (lf 48384216547396) (lf 7969930296323065118788) (lf 48384216547396) (lf 48384216547396)) (lf 3293511)) (node (node (lf 99516339626131) (lf 9150620994035402981440) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740197) (lf 7674755338759085572108) (lf 101716973740197) (lf 101716973740197)) (lf 15369789635) (lf 131950455947318)) (node (node (lf 120407194837147) (lf 134702523547656) (lf 120407194837147) (lf 120407194837147)) (node (lf 97926681079912863791333380) (lf 936831192845123606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8855504637150434525356) (lf 954846689523990552))) (node (node (node (lf 10000375941) (lf 9150503889449974857772) (lf 10000375941) (lf 10000375941)) (node (lf 12148056227) (lf 6493884492663606050824) (lf 12148056227) (lf 12148056227)) (node (lf 1062963875027697860) (lf 7969903258232626429990) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3293455)) (node (node (lf 1140957193) (lf 1035944469373550646) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 909801897828368392) (lf 95119232770189) (lf 95119232770189)) (node (lf 14497235094) (lf 972891875701358672) (lf 14497235094) (lf 14497235094)) (lf 3277151)) (node (node (lf 7822230220957885309060) (lf 1026940568519524424) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526425) (lf 828753600833699860) (lf 12953526425) (lf 12953526425)) (lf 1099008066820260004) (lf 1026932874287022156)) (node (node (lf 17594132414476) (lf 134699570495500) (lf 17594132414476) (lf 17594132414476)) (node (lf 56629748359235) (lf 891797395594592282) (lf 56629748359235) (lf 56629748359235)) (lf 62129386946608) (lf 8855464059666025971736))) (node (node (node (lf 9739988966106397196292) (lf 9150422829054728552500) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540137507) (lf 7231799291609604079624) (lf 56628540137507) (lf 56628540137507)) (node (lf 1695947) (lf 7453367408067613327408) (lf 1695947) (lf 1695947)) (lf 3326235)) (node (node (lf 14026940553) (lf 1117024657037197366) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446957) (lf 7453151215494289850380) (lf 62126769446957) (lf 62126769446957)) (lf 2040025) (lf 1026904286984699928)) (node (node (lf 18143619751945) (lf 9150539935839179931724) (lf 18143619751945) (lf 18143619751945)) (node (lf 1532063) (lf 909808495569223700) (lf 1532063) (lf 1532063)) (lf 57731273498697) (lf 1035953267681312868)) (node (node (lf 6375596059) (lf 134702523744288) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 909828290536620064) (lf 44535120453641) (lf 44535120453641)) (lf 1859795) (lf 1080949679992520732)))) (node (node (node (node (lf 548899) (lf 8634112140179386712092) (lf 548899) (lf 548899)) (node (lf 10805813401) (lf 1103489672657010736) (lf 10805813401) (lf 10805813401)) (node (lf 129206375243971) (lf 792723701350400036) (lf 129206375243971) (lf 129206375243971)) (lf 2007277)) (node (node (lf 112710479126669) (lf 8486529193584326639668) (lf 112710479126669) (lf 112710479126669)) (node (lf 101166882259080) (lf 747672311913824264) (lf 101166882259080) (lf 101166882259080)) (node (lf 6107586627) (lf 972888582535184458) (lf 6107586627) (lf 6107586627)) (lf 3244337)) (node (node (lf 7748434236364146507923) (lf 1026926274868215872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 7674611223571009454092) (lf 3959840787) (lf 3959840787)) (lf 1769680) (lf 98960878764043)) (node (node (lf 119307817394313) (lf 9150666044325327929434) (lf 119307817394313) (lf 119307817394313)) (node (lf 14161600707) (lf 7453367393773962166294) (lf 14161600707) (lf 14161600707)) (lf 15772246187) (lf 810731500642664472))) (node (node (node (lf 2483101701) (lf 837764093523214380) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 1103496271203270726) (lf 11476983971) (lf 11476983971)) (node (lf 43985633099788) (lf 891813892429758502) (lf 43985633099788) (lf 43985633099788)) (lf 3293449)) (node (node (lf 385055) (lf 112155286896694) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 7453367386077380771848) (lf 1417261) (lf 1417261)) (node (lf 119311307530389) (lf 107759119614020) (lf 119311307530389) (lf 119311307530389)) (lf 3211601)) (node (node (lf 117108525703317) (lf 981896874993221704) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098979476296319140) (lf 5903633724897170210836) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15504007331) (lf 1116998268757737483)) (node (node (lf 120409073901723) (lf 1103496267042521096) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377182403) (lf 6272631660065350516762) (lf 125908377182403) (lf 125908377182403)) (lf 1974503) (lf 1080947480969412632))) (node (node (node (lf 13221666949) (lf 9150566939844758159404) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436579) (lf 5903624711100845686792) (lf 125906229436579) (lf 125906229436579)) (node (lf 1062963875027648652) (lf 7453277332776530870314) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3227925)) (node (node (lf 2214731785) (lf 1035947767908483126) (lf 2214731785) (lf 2214731785)) (node (lf 130304007577741) (lf 972852293282758664) (lf 130304007577741) (lf 130304007577741)) (lf 1777753) (lf 3342697)) (node (node (lf 10256524826167014998022) (lf 1117012562409111624) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1531963) (lf 909828289731313684) (lf 1531963) (lf 1531963)) (lf 1892455) (lf 1026937272333533268)) (node (node (lf 86322065875085) (lf 1103489670777962516) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736542807803314182) (lf 909811794104107034) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 132507057660081) (lf 8855491081263790243864))) (node (node (node (lf 9740205143287027277830) (lf 9150449850652492824628) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15503515811) (lf 7969669054559328321544) (lf 15503515811) (lf 15503515811)) (node (lf 62127843434569) (lf 7969885249331675054128) (lf 62127843434569) (lf 62127843434569)) (lf 3277089)) (node (node (lf 7674638256168252833928) (lf 954865381221662778) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460909) (lf 666609717644263436) (lf 12953460909) (lf 12953460909)) (lf 14564368537) (lf 1116976278524854283)) (node (node (lf 88520954929301) (lf 9150621000632472748108) (lf 88520954929301) (lf 88520954929301)) (node (lf 532512) (lf 7453178242589612261398) (lf 532512) (lf 532512)) (lf 66528037642341) (lf 1117018059967332363)) (node (node (lf 1319071) (lf 134700912590880) (lf 1319071) (lf 1319071)) (node (lf 48933703852101) (lf 7453367399271520305184) (lf 48933703852101) (lf 48933703852101)) (lf 2040053) (lf 918820090991411228)))) (node (node (node (node (lf 1335429) (lf 810742495758942252) (lf 1335429) (lf 1335429)) (node (lf 10805780625) (lf 134703329247300) (lf 10805780625) (lf 10805780625)) (node (lf 129207314768067) (lf 7674737337554715590692) (lf 129207314768067) (lf 129207314768067)) (lf 3195139)) (node (node (lf 112711552966797) (lf 8634112153373526245428) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831877675) (lf 765686710423339016) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 118759604682840) (lf 14295916691) (lf 14295916691)) (lf 3195205)) (node (node (lf 46731190542357) (lf 9150503900445091135552) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824099) (lf 882806691430170636) (lf 12550824099) (lf 12550824099)) (lf 14497218720) (lf 1053941277911760948)) (node (node (lf 7969822190145161576584) (lf 9150639028225121796196) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1613893) (lf 7674737329858134196246) (lf 1613893) (lf 1613893)) (lf 15906726093) (lf 83567715991576))) (node (node (node (lf 4630618117) (lf 9150449846254446313516) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 134703731163210) (lf 15235113123) (lf 15235113123)) (node (lf 130306155323595) (lf 101166210596902) (lf 130306155323595) (lf 130306155323595)) (lf 3244301)) (node (node (lf 1187975) (lf 126450682888246) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 882780300735184904) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098997070630109332) (lf 936857580453101638) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3178841)) (node (node (lf 99516339626117) (lf 1080976068271767624) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098979476296204436) (lf 675621314945531924) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1876069) (lf 116557292929096)) (node (node (lf 981886983952629915) (lf 1103472078054785036) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 125908377182341) (lf 7453250302382673575962) (lf 125908377182341) (lf 125908377182341)) (lf 1925327) (lf 8043735262827291246616))) (node (node (node (lf 188423) (lf 9150666019036560490540) (lf 188423) (lf 188423)) (node (lf 12148056197) (lf 7305577260705321746440) (lf 12148056197) (lf 12148056197)) (node (lf 6376005711) (lf 7453376411968333201450) (lf 6376005711) (lf 6376005711)) (lf 3227927)) (node (node (lf 5436088337) (lf 1035953265466703926) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907596) (lf 5903624713299868942348) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 66526426767385) (lf 3219847)) (node (node (lf 711652314142883974) (lf 1117018059967332424) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959767066) (lf 882786897804951572) (lf 3959767066) (lf 3959767066)) (lf 531481937547378758) (lf 1053958868151468043)) (node (node (lf 87971467575436) (lf 1103489670912180246) (lf 87971467575436) (lf 87971467575436)) (node (lf 15503843527) (lf 7305658338692754096160) (lf 15503843527) (lf 15503843527)) (lf 974899) (lf 8633850931400998748188))) (node (node (node (lf 221195) (lf 1026919677798449204) (lf 221195) (lf 221195)) (node (lf 12416589991) (lf 7231844327605877866504) (lf 12416589991) (lf 12416589991)) (node (lf 12396716465226540220432) (lf 909823888060923952) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3211559)) (node (node (lf 1812127763) (lf 1053944574500208698) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 7453178237092054122508) (lf 132504104607917) (lf 132504104607917)) (lf 50033349713947) (lf 1035913683047514123)) (node (node (lf 88520954929289) (lf 8486529211176512684116) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953460897) (lf 7453205264187376533526) (lf 12953460897) (lf 12953460897)) (lf 13282196226605860044900) (lf 1117019159478976523)) (node (node (lf 1318945) (lf 134702523777060) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 7674737335355692335136) (lf 48933166948361) (lf 48933166948361)) (lf 8121147495) (lf 1080949679992668188))))) (node (node (node (node (node (lf 286725) (lf 8043735265026314502172) (lf 286725) (lf 286725)) (node (lf 10625612834976808763408) (lf 1103489671985922086) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 57730333745161) (lf 909815092638990368) (lf 57730333745161) (lf 57730333745161)) (lf 66528373178456)) (node (node (lf 80999653353768227677749252) (lf 9150503893848021368884) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416491657) (lf 7305649318299359805448) (lf 12416491657) (lf 12416491657)) (node (lf 16174948557) (lf 107764488405060) (lf 16174948557) (lf 16174948557)) (lf 3162411)) (node (node (lf 12013707411) (lf 9150611983537613340730) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607889) (lf 7453223273088327909388) (lf 132504104607889) (lf 132504104607889)) (lf 14698496154) (lf 954857684640038923)) (node (node (lf 88520954912905) (lf 8855473099850629562452) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033730115) (lf 7453250300183650320406) (lf 5033730115) (lf 5033730115)) (lf 7181254698) (lf 702645109585575960))) (node (node (node (lf 1335443) (lf 918828887084285996) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 16443179112) (lf 2617548835) (lf 2617548835)) (node (lf 1053962173398212802) (lf 909817290991157284) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 3318163)) (node (node (lf 918828892453707908) (lf 102259413696566) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102815948431523) (lf 891813890416492552) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569875) (lf 7674755369545411149892) (lf 14698569875) (lf 14698569875)) (lf 3211591)) (node (node (lf 86321931657363) (lf 9150539929242110165056) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557179412) (lf 7453376395475658784780) (lf 3557179412) (lf 3557179412)) (lf 6913024067) (lf 112159246352438)) (node (node (lf 85231410240267290920763402) (lf 1103463281693196296) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042054213) (lf 7969903249436533407766) (lf 55531042054213) (lf 55531042054213)) (lf 15906676941) (lf 8633941001194523066392))) (node (node (node (lf 10000343173) (lf 1035922479140896812) (lf 10000343173) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 16442523742) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724033677) (lf 7969885243834116915238) (lf 114912724033677) (lf 114912724033677)) (lf 3211535)) (node (node (lf 1695903) (lf 1026932871938015286) (lf 1695903) (lf 1695903)) (node (lf 97318390292645) (lf 891787499989942280) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564253847) (lf 7969930299621600002122) (lf 14564253847) (lf 14564253847)) (lf 3162463)) (node (node (lf 7822230220957885309074) (lf 1053958868151468104) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115288703129) (lf 7453205263087864905748) (lf 106115288703129) (lf 106115288703129)) (lf 125909316706469) (lf 128649974579211)) (node (node (lf 15944730714125) (lf 1103490769752735756) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172895966150788) (lf 882790196339834906) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7584153680) (lf 9150566928849641881624))) (node (node (node (lf 1368199) (lf 1080962874132054068) (lf 1368199) (lf 1368199)) (node (lf 125905692565637) (lf 666607518621007880) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448519) (lf 909820589526040618) (lf 14027448519) (lf 14027448519)) (lf 3195163)) (node (node (lf 14026940557) (lf 1117019159478976566) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 828743704692031500) (lf 3154468903) (lf 3154468903)) (lf 1777877) (lf 810731504870522904)) (node (node (lf 18143619768329) (lf 1117021358502264904) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816283967642) (lf 7674755343157132083220) (lf 102816283967642) (lf 102816283967642)) (lf 127008761233574) (lf 1035947767908483083)) (node (node (lf 2214846487) (lf 1103490770692259866) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 7453277327278972731424) (lf 40136939708425) (lf 40136939708425)) (lf 2007267) (lf 8633886960198017777692)))) (node (node (node (node (lf 548875) (lf 8486529180390187106332) (lf 548875) (lf 548875)) (node (lf 10805829785) (lf 1103492970789290026) (lf 10805829785) (lf 10805829785)) (node (lf 99740291179273090748661770) (lf 7453250307880231714852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16712106200)) (node (node (lf 81000834017453136196747268) (lf 8855392017465150701620) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 96768164659336) (lf 7231871349203642138632) (lf 96768164659336) (lf 96768164659336)) (node (lf 1080978823360118928) (lf 108863999950918) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3309867)) (node (node (lf 14161207443) (lf 918839882200711232) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 7231889365801174908940) (lf 3959857203) (lf 3959857203)) (lf 192420910841886) (lf 1116987274648551468)) (node (node (lf 119307280490633) (lf 9150612001129799385178) (lf 119307280490633) (lf 119307280490633)) (node (lf 14161584323) (lf 972878684648833046) (lf 14161584323) (lf 14161584323)) (lf 15906726059) (lf 774702703623634968))) (node (node (node (lf 1089541) (lf 1053936877918666796) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 1103500669115629636) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 828759099599880230) (lf 42336231399437) (lf 42336231399437)) (lf 3211529)) (node (node (lf 647185) (lf 954868679756480566) (lf 647185) (lf 647185)) (node (lf 128655344107691) (lf 101164197330952) (lf 128655344107691) (lf 128655344107691)) (node (lf 48384216547348) (lf 936856480941473860) (lf 48384216547348) (lf 48384216547348)) (lf 3342663)) (node (node (lf 117108525670547) (lf 9150639008433912496192) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740181) (lf 7969903243938975268876) (lf 101716973740181) (lf 101716973740181)) (lf 15369789603) (lf 1035930175722176523)) (node (node (lf 102814874558611) (lf 1103489669972656136) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926681115941660810297348) (lf 7231844337501482516506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175161575) (lf 981868287690866712))) (node (node (node (lf 11074117765) (lf 8634031084182186917932) (lf 11074117765) (lf 11074117765)) (node (lf 15369281699) (lf 7305541231908302716936) (lf 15369281699) (lf 15369281699)) (node (lf 936861435992506508) (lf 909818390502785062) (lf 936861435992506508) (lf 936861435992506508)) (lf 3326223)) (node (node (lf 2214731789) (lf 1053958868151468086) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125925) (lf 909801898499457032) (lf 130303739125925) (lf 130303739125925)) (lf 118761350283414) (lf 3318163)) (node (node (lf 1237015) (lf 1035947767908483144) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 7453232284685629177876) (lf 16711688377) (lf 16711688377)) (lf 1099004218327990436) (lf 1026932871938015243)) (node (node (lf 15944663597068) (lf 1103472078591655956) (lf 15944663597068) (lf 15944663597068)) (node (lf 56630151028807) (lf 7674755346455666966554) (lf 56630151028807) (lf 56630151028807)) (lf 16175177937) (lf 9150611964845915668504))) (node (node (node (lf 79791760533807327459983364) (lf 864790089333997620) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 7305586267904576503816) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695943) (lf 882802290967740464) (lf 1695943) (lf 1695943)) (lf 3178785)) (node (node (lf 11879587985) (lf 864793387868880954) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 7674512144379207122956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1777817) (lf 1035911486239457304)) (node (node (lf 48930482233365) (lf 9150566957436944203852) (lf 48930482233365) (lf 48930482233365)) (node (lf 12886425758) (lf 936830093333495828) (lf 12886425758) (lf 12886425758)) (lf 66528037642343) (lf 1035953265466703883)) (node (node (lf 6375596055) (lf 1103489671583268896) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745223) (lf 972878685319921696) (lf 57730333745223) (lf 57730333745223)) (lf 1859763) (lf 9150422815860589019164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150620974244193681436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 1103492971191943216) (lf 106113677893777) (lf 106113677893777)) (node (lf 129207314784459) (lf 909828290805055524) (lf 129207314784459) (lf 129207314784459)) (lf 1999084)) (node (node (lf 112711552868493) (lf 8634103146174271488052) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 6494019600652427411464) (lf 1400875) (lf 1400875)) (node (lf 1745107) (lf 111063023206474) (lf 1745107) (lf 1745107)) (lf 3309873)) (node (node (lf 1220629) (lf 1053947873035092032) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 765688909446594572) (lf 12550840499) (lf 12550840499)) (lf 14497218720) (lf 918833285130780683)) (node (node (lf 119309428072601) (lf 8855473108646722584676) (lf 119309428072601) (lf 119309428072601)) (node (lf 15235342531) (lf 882787996645490710) (lf 15235342531) (lf 15235342531)) (lf 1062978719843958954) (lf 8043591147639215128600))) (node (node (node (lf 4630585349) (lf 9150422824656682041388) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 134703462727750) (lf 12013854883) (lf 12013854883)) (node (lf 42336164282380) (lf 909828290939273254) (lf 42336164282380) (lf 42336164282380)) (lf 3326217)) (node (node (lf 647199) (lf 116553870278710) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 7674728314962298044424) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 7969903275824812474438) (lf 117112149942421) (lf 117112149942421)) (lf 3244369)) (node (node (lf 99516071190661) (lf 1026932871938015304) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098979476296319124) (lf 828744804740546580) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 15772442819) (lf 112155286896647)) (node (node (lf 120409073868947) (lf 1103500665089097736) (lf 120409073868947) (lf 120409073868947)) (node (lf 125908377247941) (lf 7453223280784909303834) (lf 125908377247941) (lf 125908377247941)) (lf 1974479) (lf 1116976278525247512))) (node (node (node (lf 13221798021) (lf 9150611975841031946284) (lf 13221798021) (lf 13221798021)) (node (lf 12148121765) (lf 6124985639985762959368) (lf 12148121765) (lf 12148121765)) (node (lf 1695823) (lf 792726999885283370) (lf 1695823) (lf 1695823)) (lf 3326229)) (node (node (lf 3288473609) (lf 1053962166686400566) (lf 3288473609) (lf 3288473609)) (node (lf 130303739076749) (lf 74773770780680) (lf 130303739076749) (lf 130303739076749)) (lf 66526426865737) (lf 3285391)) (node (node (lf 10256632915856606773254) (lf 1035953265466703944) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 32439015923739) (lf 972878684514615316) (lf 32439015923739) (lf 32439015923739)) (lf 57731273252903) (lf 1026937269984591883)) (node (node (lf 88521223348365) (lf 1103492969312894996) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736546106405347334) (lf 7305649331493499338784) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 132506990543024) (lf 9150638986443679940632))) (node (node (node (lf 10268844169) (lf 918833285130944564) (lf 10268844169) (lf 10268844169)) (node (lf 126455045701766) (lf 675614717875765256) (lf 126455045701766) (lf 126455045701766)) (node (lf 62127843418185) (lf 891809490222497840) (lf 62127843418185) (lf 62127843418185)) (lf 3195173)) (node (node (lf 1204243) (lf 981886979388538938) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 7453160222693544607756) (lf 11879686289) (lf 11879686289)) (lf 16711884953) (lf 810733703893778460)) (node (node (lf 84122774184073) (lf 9150639015030982262860) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362469408) (lf 828750302432985110) (lf 4362469408) (lf 4362469408)) (lf 62129454227529) (lf 1053968763756265483)) (node (node (lf 10671579287) (lf 134700912672800) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874309) (lf 882793494203629600) (lf 57729796874309) (lf 57729796874309)) (lf 2007269) (lf 954848888547246108)))) (node (node (node (node (lf 1597573) (lf 8043591158634331406380) (lf 1597573) (lf 1597573)) (node (lf 12953329817) (lf 134703463465030) (lf 12953329817) (lf 12953329817)) (node (lf 981897982156300482) (lf 891802892481642532) (lf 981897982156300482) (lf 981897982156300482)) (lf 3227907)) (node (node (lf 774704907479523460) (lf 8855473082258443518004) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90067113590792198824411146) (lf 7305703361494888349704) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1794259) (lf 7674737355146901635140) (lf 1794259) (lf 1794259)) (lf 3227973)) (node (node (lf 46732801155093) (lf 8412670166292385923136) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824083) (lf 909828289194442764) (lf 12550824083) (lf 12550824083)) (lf 1859683) (lf 1053941275965161483)) (node (node (lf 7969822190145161560200) (lf 9150666049822886068324) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 42336097181763) (lf 7969885235038023893014) (lf 42336097181763) (lf 42336097181763)) (lf 15906726061) (lf 1116976278525100056))) (node (node (node (lf 2483200005) (lf 918828887084433452) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 134703731245130) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 101166210678822) (lf 114912724082829) (lf 114912724082829)) (lf 3260685)) (node (node (lf 1302673) (lf 128649974579254) (lf 1302673) (lf 1302673)) (node (lf 26391299309604) (lf 7453376393276635529224) (lf 26391299309604) (lf 26391299309604)) (node (lf 9002984002601856041108) (lf 936857581124190278) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211609)) (node (node (lf 117110136348821) (lf 1117004865827602504) (lf 117110136348821) (lf 117110136348821)) (node (lf 30239992635415) (lf 7231817312605183361044) (lf 30239992635415) (lf 30239992635415)) (lf 57731139018789) (lf 119855827861576)) (node (node (lf 981886983952621714) (lf 1103475376589717516) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1026937276964839618) (lf 7453277323980437848090) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1892559) (lf 8412670144302153367576))) (node (node (node (lf 319495) (lf 98960878780468) (lf 319495) (lf 319495)) (node (lf 15369412773) (lf 7453151213295266594824) (lf 15369412773) (lf 15369412773)) (node (lf 5302214727) (lf 7674737340853250474026) (lf 5302214727) (lf 5302214727)) (lf 3277079)) (node (node (lf 5436219409) (lf 1053967664244621366) (lf 5436219409) (lf 5436219409)) (node (lf 1062944631225090188) (lf 6051198665889813790732) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1549287205720621080) (lf 83571943604235)) (node (node (lf 1253401) (lf 1053968763756265544) (lf 1253401) (lf 1253401)) (node (lf 32438948806682) (lf 7453376399873705295892) (lf 32438948806682) (lf 32438948806682)) (lf 15504007367) (lf 1117009264881107028)) (node (node (lf 86321998758028) (lf 1103492969447112726) (lf 86321998758028) (lf 86321998758028)) (node (lf 1035941177349128326) (lf 7453232291282698944544) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 811091) (lf 9150359765465805717532))) (node (node (node (lf 352267) (lf 1035926877187407924) (lf 352267) (lf 352267)) (node (lf 11879637129) (lf 7305631303900850290696) (lf 11879637129) (lf 11879637129)) (node (lf 12396716465226540187664) (lf 909823888732012592) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3227943)) (node (node (lf 3422740499) (lf 1080966172667084858) (lf 3422740499) (lf 3422740499)) (node (lf 132503030833297) (lf 7231844329804901122060) (lf 132503030833297) (lf 132503030833297)) (lf 50033282596890) (lf 1116978477548142603)) (node (node (lf 101715631349911) (lf 8634103163766457532500) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115288670369) (lf 7969714098252183502870) (lf 106115288670369) (lf 106115288670369)) (lf 13282196226605860028488) (lf 1080992560946429963)) (node (node (lf 35736342732825) (lf 1103492970386636836) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259970569) (lf 891800694129475616) (lf 57729259970569) (lf 57729259970569)) (lf 8121147447) (lf 1116978477548503068))))) (node (node (node (node (node (lf 548869) (lf 8855392004271011168284) (lf 548869) (lf 548869)) (node (lf 10625612834976674545680) (lf 1103492970520854566) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 1663051) (lf 828753601907441700) (lf 1663051) (lf 1663051)) (lf 8121139304)) (node (node (lf 81000833945388945089052676) (lf 8043735278220454035508) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589961) (lf 7453223270889304653832) (lf 12416589961) (lf 12416589961)) (node (lf 14027432081) (lf 909835988728627270) (lf 14027432081) (lf 14027432081)) (lf 3195179)) (node (node (lf 14161191059) (lf 9150620990736868098106) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564863632) (lf 738667311682322444) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 120410617757850) (lf 981879285827190828)) (node (node (lf 101715631349909) (lf 9150621005030519259220) (lf 101715631349909) (lf 101715631349909)) (node (lf 5033746499) (lf 7453277321781414592534) (lf 5033746499) (lf 5033746499)) (lf 58830449360938) (lf 7822122132363240767512))) (node (node (node (lf 1597587) (lf 954857684640120876) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 1103490773510832196) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 909817291662245924) (lf 1679437) (lf 1679437)) (lf 3326211)) (node (node (lf 139275) (lf 1080966172666970166) (lf 139275) (lf 139275)) (node (lf 129205167038635) (lf 909828288926007304) (lf 129205167038635) (lf 129205167038635)) (node (lf 1744981) (lf 7969903274725300846660) (lf 1744981) (lf 1744981)) (lf 3227975)) (node (node (lf 99516071190675) (lf 9150566950839874437184) (lf 99516071190675) (lf 99516071190675)) (node (lf 29140413874196) (lf 7674737324360576057356) (lf 29140413874196) (lf 29140413874196)) (lf 15504023779) (lf 116557292929078)) (node (node (lf 85232590831888008332066826) (lf 1103464381204840456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042086981) (lf 909809594409762838) (lf 55531042086981) (lf 55531042086981)) (lf 15906676909) (lf 9150449835259330035736))) (node (node (node (lf 11074084997) (lf 1080958476085690412) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 5460866824533992112136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306155323533) (lf 891803992664358950) (lf 130306155323533) (lf 130306155323533)) (lf 3244303)) (node (node (lf 113260302041222) (lf 1080976068271767606) (lf 113260302041222) (lf 113260302041222)) (node (lf 97318390292621) (lf 7674755336560062316552) (lf 97318390292621) (lf 97318390292621)) (node (lf 14161600663) (lf 936859780147445834) (lf 14161600663) (lf 14161600663)) (lf 3211615)) (node (node (lf 7822230218758660702340) (lf 1080980466318344264) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 7969714097152671875092) (lf 12416622745) (lf 12416622745)) (lf 130307497435301) (lf 136348502523976)) (node (node (lf 18143888187405) (lf 1103492968776024076) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276964839556) (lf 7453376403172240179226) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7584153648) (lf 8486529178191163850776))) (node (node (node (lf 1630343) (lf 1116991671687888948) (lf 1630343) (lf 1630343)) (node (lf 125906229436549) (lf 5903633718300100444168) (lf 125906229436549) (lf 125906229436549)) (node (lf 1712335) (lf 909820590197129258) (lf 1712335) (lf 1712335)) (lf 3244315)) (node (node (lf 10805715081) (lf 1080992560946430006) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 7231790286609372577804) (lf 1450033) (lf 1450033)) (lf 16711885013) (lf 83571943997464)) (node (node (lf 48930482233367) (lf 1117024657037197384) (lf 48930482233367) (lf 48930482233367)) (node (lf 1581243) (lf 7969903248337021779988) (lf 1581243) (lf 1581243)) (lf 62129454243941) (lf 1117012563415990362)) (node (node (lf 6375612447) (lf 1103492969715548186) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852103) (lf 882806692772347936) (lf 48933703852103) (lf 48933703852103)) (lf 2007251) (lf 9150395794262824747036)))) (node (node (node (node (lf 286739) (lf 8634103132980131954716) (lf 286739) (lf 286739)) (node (lf 12953329823) (lf 134701583761450) (lf 12953329823) (lf 12953329823)) (node (lf 120410416455883) (lf 765702103586127908) (lf 120410416455883) (lf 120410416455883)) (lf 16712106168)) (node (node (lf 86321394720901) (lf 9150539922645040398388) (lf 86321394720901) (lf 86321394720901)) (node (lf 101166211170440) (lf 7305658325498614562824) (lf 101166211170440) (lf 101166211170440)) (node (lf 1728595) (lf 108864000032838) (lf 1728595) (lf 1728595)) (lf 3178801)) (node (node (lf 12013756563) (lf 954868679756546112) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 7305676342096147333132) (lf 3959873587) (lf 3959873587)) (lf 1576312102422429726) (lf 1116987273641295883)) (node (node (lf 119309428007061) (lf 9150621008329054142554) (lf 119309428007061) (lf 119309428007061)) (node (lf 15235326147) (lf 101165136855062) (lf 15235326147) (lf 15235326147)) (lf 15772442827) (lf 8633850929201975492632))) (node (node (node (lf 872488965) (lf 1080958476085542956) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 134703328510020) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 7453277330577507614758) (lf 44535388872717) (lf 44535388872717)) (lf 3227913)) (node (node (lf 253963) (lf 1080969471201902646) (lf 253963) (lf 253963)) (node (lf 1053944578930204834) (lf 101164197412872) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 46734747664404) (lf 936856481612562500) (lf 46734747664404) (lf 46734747664404)) (lf 3195211)) (node (node (lf 117110136283283) (lf 9150666030031676768320) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 909804096851623948) (lf 99517816152213) (lf 99517816152213)) (lf 15772475619) (lf 1116994970222805003)) (node (node (lf 120407060603027) (lf 1103490769484300296) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926681115943860034904068) (lf 7305631313796454940698) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1974507) (lf 1026904284635660312))) (node (node (node (lf 13221601413) (lf 8855392013067104190508) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499043) (lf 7453115184498247565320) (lf 99517413499043) (lf 99517413499043)) (node (lf 1062963875027697804) (lf 909818391173873702) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3178773)) (node (node (lf 3288473613) (lf 1080980466318344246) (lf 3288473613) (lf 3288473613)) (node (lf 130303739125901) (lf 7969930263337716285448) (lf 130303739125901) (lf 130303739125901)) (lf 14497136790) (lf 3342687)) (node (node (lf 30238650343447) (lf 1053962166686400584) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 7453250299084138692628) (lf 16711622809) (lf 16711622809)) (lf 9003074083391570215076) (lf 1035940071326973963)) (node (node (lf 88521223397525) (lf 1103478675661520916) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027628456416746422278) (lf 7969903251635556663322) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 16175177905) (lf 8855473066865280729112))) (node (node (node (lf 9740205138888510980100) (lf 7822284277342989189172) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 7453160220494521352200) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1712209) (lf 7453376415266868084784) (lf 1712209) (lf 1712209)) (lf 3211553)) (node (node (lf 14027071633) (lf 9150449853951027707962) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914795126800) (lf 7969660049559096819724) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 16711884953) (lf 1080947482513244184)) (node (node (lf 48929945329673) (lf 8634103159368411021388) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 81370840547348) (lf 1581121) (lf 1581121)) (lf 62129454243913) (lf 1053967664244621323)) (node (node (lf 10805829787) (lf 1103490771094913056) (lf 10805829787) (lf 10805829787)) (node (lf 48933166964745) (lf 101165807943712) (lf 48933166964745) (lf 48933166964745)) (lf 1728691) (lf 864776895194464284)))) (node (node (node (node (lf 1106053) (lf 9150638988642703196188) (lf 1106053) (lf 1106053)) (node (lf 10805813393) (lf 134701986332720) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439491) (lf 7453367401470543560740) (lf 120410416439491) (lf 120410416439491)) (lf 3162371)) (node (node (lf 95118293049477) (lf 8855464075059188760628) (lf 95118293049477) (lf 95118293049477)) (node (lf 32438747504683) (lf 7305676339897124077576) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698586323) (lf 111063023288394) (lf 14698586323) (lf 14698586323)) (lf 3350935)) (node (node (lf 46732801122323) (lf 1080969471201968192) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170915) (lf 7453277316283856453644) (lf 12148170915) (lf 12148170915)) (lf 1769632) (lf 954862086109429812)) (node (node (lf 119309428007049) (lf 9150621013826612281444) (lf 119309428007049) (lf 119309428007049)) (node (lf 14161633475) (lf 882787997316579350) (lf 14161633475) (lf 14161633475)) (lf 16175177963) (lf 9150395792063801491480))) (node (node (node (lf 1409392645) (lf 864785691287486508) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 134703462809670) (lf 15235080355) (lf 15235080355)) (node (lf 43985633050636) (lf 936849888703545382) (lf 43985633050636) (lf 43985633050636)) (lf 3178765)) (node (node (lf 647215) (lf 119852807815222) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 7969876220142187741192) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 909835983359918150) (lf 119311307415701) (lf 119311307415701)) (lf 3260753)) (node (node (lf 117108257235077) (lf 1035940071326974024) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002839869819446395028) (lf 7453160227091591118868) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15772442787) (lf 112159246352456)) (node (node (lf 837756402579759250) (lf 134699302060040) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 117111747289221) (lf 828753601236353050) (lf 117111747289221) (lf 117111747289221)) (lf 1925351) (lf 7822338305145354944536))) (node (node (node (lf 1105927) (lf 9150620983040286703660) (lf 1105927) (lf 1105927)) (node (lf 11611185285) (lf 828743704423596040) (lf 11611185285) (lf 11611185285)) (node (lf 5436465227) (lf 909828291207708714) (lf 5436465227) (lf 5436465227)) (lf 3162391)) (node (node (lf 5435957257) (lf 1080983764853276726) (lf 5435957257) (lf 5435957257)) (node (lf 792728653582860428) (lf 5534689831825006821388) (lf 792728653582860428) (lf 792728653582860428)) (lf 48933972287513) (lf 3252619)) (node (node (lf 10268893331) (lf 1053967664244621384) (lf 10268893331) (lf 10268893331)) (node (lf 3959832618) (lf 7305793440084505690132) (lf 3959832618) (lf 3959832618)) (lf 56631493189671) (lf 1035944469373550603)) (node (node (lf 720662262378037388) (lf 134700107366420) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736546106338197510) (lf 7453223284083444187168) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 974947) (lf 9150666008041444212760))) (node (node (node (lf 684626317392527492) (lf 954862082686779444) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879637157) (lf 7453178234893030866952) (lf 11879637157) (lf 11879637157)) (node (lf 12396576851988690042896) (lf 7674755358550294872112) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227941)) (node (node (lf 1543675923) (lf 1026922976333332538) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 7231817308207136849932) (lf 16174686381) (lf 16174686381)) (lf 1794139) (lf 85770967253020)) (node (node (lf 101715094462613) (lf 9150666036628746534988) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526449) (lf 7231844335302459260950) (lf 12953526449) (lf 12953526449)) (lf 66527500738633) (lf 1080990361923141643)) (node (node (lf 1302683) (lf 1103475378200330276) (lf 1302683) (lf 1302683)) (node (lf 44535120437257) (lf 882793494874718240) (lf 44535120437257) (lf 44535120437257)) (lf 2007253) (lf 1026906483658915868)))) (node (node (node (node (lf 1204359) (lf 8633886968994110799916) (lf 1204359) (lf 1204359)) (node (lf 12953329809) (lf 134703731900490) (lf 12953329809) (lf 12953329809)) (node (lf 1053955576194228418) (lf 891802893152731172) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 3252619)) (node (node (lf 918820095555379332) (lf 9150620987438333214772) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 90068884478223274941366282) (lf 7453277314084833198088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728707) (lf 7969885260326791331908) (lf 1728707) (lf 1728707)) (lf 3260741)) (node (node (lf 46732801187861) (lf 8486457142587358347328) (lf 46732801187861) (lf 46732801187861)) (node (lf 837768498751226002) (lf 936849886958714892) (lf 837768498751226002) (lf 837768498751226002)) (lf 6913040483) (lf 1080962874132037643)) (node (node (lf 1269787) (lf 9150639029324633423974) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 891795195900248086) (lf 55531042021443) (lf 55531042021443)) (lf 16175177957) (lf 837753098406936600))) (node (node (node (lf 4630683653) (lf 954857684640268332) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 134704133898320) (lf 1351717) (lf 1351717)) (node (lf 130305886871749) (lf 7453367402570055188518) (lf 130305886871749) (lf 130305886871749)) (lf 3293453)) (node (node (lf 1695889) (lf 131948912115766) (lf 1695889) (lf 1695889)) (node (lf 26391299309580) (lf 7674737322161552801800) (lf 26391299309580) (lf 26391299309580)) (node (lf 1098995421161226388) (lf 972886377472131142) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227993)) (node (node (lf 117110136283269) (lf 981901273039798344) (lf 117110136283269) (lf 117110136283269)) (node (lf 64874877435942) (lf 7453178241490100633620) (lf 64874877435942) (lf 64874877435942)) (lf 57181383442500) (lf 125353386082376)) (node (node (lf 1286173) (lf 1103478675124649996) (lf 1286173) (lf 1286173)) (node (lf 954875284410613892) (lf 909828290133966874) (lf 954875284410613892) (lf 954875284410613892)) (lf 131957100691662) (lf 8855392002071987912728))) (node (node (node (lf 581639) (lf 918833285130797108) (lf 581639) (lf 581639)) (node (lf 15369281669) (lf 7674512142180183867400) (lf 15369281669) (lf 15369281669)) (node (lf 6375989323) (lf 891806191687614506) (lf 6375989323) (lf 6375989323)) (lf 3293463)) (node (node (lf 9731940489) (lf 1080989262411497526) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 6124985642184786214924) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12691900403601361141784) (lf 126452897726475)) (node (node (lf 18143619768341) (lf 1080990361923141704) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824107) (lf 7674737328758622568468) (lf 12550824107) (lf 12550824107)) (lf 15504007335) (lf 1117009263874179083)) (node (node (lf 87971467526284) (lf 134700241502230) (lf 87971467526284) (lf 87971467526284)) (node (lf 44535120453701) (lf 7305676353091263610912) (lf 44535120453701) (lf 44535120453701)) (lf 811059) (lf 810733699665920028))) (node (node (node (lf 614411) (lf 1080962874132201524) (lf 614411) (lf 614411)) (node (lf 12416508041) (lf 7453205256490795139080) (lf 12416508041) (lf 12416508041)) (node (lf 12396716465226405969936) (lf 891820490707484740) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3260711)) (node (node (lf 5570224147) (lf 1116994970222919738) (lf 5570224147) (lf 5570224147)) (node (lf 12953460881) (lf 7305631306099873546252) (lf 12953460881) (lf 12953460881)) (lf 120410684874907) (lf 94567060127788)) (node (node (lf 101715094462601) (lf 8855464092651374805076) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115221553312) (lf 7453223278585886048278) (lf 106115221553312) (lf 106115221553312)) (lf 1925227) (lf 1117021358502264843)) (node (node (lf 87045020344130017658339344) (lf 134701181026340) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57730333810761) (lf 7674755349754201849888) (lf 57730333810761) (lf 57730333810761)) (lf 7986798647) (lf 8412634117704157593628))))))
set_option maxRecDepth 524288 in
private def p29058 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x198c33c80151c7e069c6bb8d3f0a4a124c1aa8e478bfe178a722c5a50c29390e0b882009c83018c0f8817d02b537066e0806a8c8b12345ff4643898a2c9205cc4610172350432186450db21b6c315861b00de0f2c00a4d4d94ba0714527417383e2018c0b98d4c9c7f01ec07c81c1034901ce20080729c7b14d40154e3b888a123271cc0d51b1d38de22386149c6b0384719c09f19b60272718c06303e205ec0ad4d6d85661a1e0ec8d6c84e3017434482710d0d38be71781c303822baa717cb01038a2d12716c2b7056a37e61428b048d1b0a7c343868d0db61b34348863f05da02141b78df89c570adc15a8b049c17010c07380611c1538a62d4844a9c4f03ec712c05b1a9d388e0ae80769c43302470fc285186901de021806101be01da70ec2851811195e07d81e90c561b6432b8ddc9c3703ec0f48dcf81aa01746e78d8e9c1b383422d86430db219b4358820505d611ea6dcc59d05b519a66dc86688cfb1b6433142718dae1b6c33b867d0d2209141388e198ace0bba70bc1030055385603281f102b5384e0f880c699c701246714e1180ba09c2707c06100ed383606e845b017138260308e088c93192405c4e0b832201da704c4ed00ed381e0788e0588ca031a6c1cd830111380e23680c69c0303a40634dff81ca077a6fec3871ab937ee351862a9bf306fc1104df781ca028a6fac2e51a7d37ce07880c68d5f1b6c3574ded80b202e432186d90c5601bc0028d4085fb0bf406346a7809e027a323c0b90c86191c36c86d70c561a9c6f683ce9be30fdc23b4def890a1752039c0731b2608126f6c00700dd37ae02680a49bd300bc0444de78c5e1a226bdc0d508ba35ea6f2c45700b20e1c1f583d09bc7035423085551af5378635884789b63016401982271b620a8a326c64d0171377e05c86430db218ac0374ddd80b205940a94dcd817a37326edc62f0d6935ee1f880591af537661aa85e29baf190c05c4d419a8209c26eac4451ba70e2425b83be8d0301643404d4f9a9e1a226e8c62f0d25373e31586d90cae054a6e6c445013d372e0698d4b80b201ca340c03300d505460b280d305c6054232fc059006a0ff4036415180b20544366868104de003c0028d4a82a30164319865f02a137260df82009b8f1b34346469d8dae1a726e2c1011b391ab634b86ac9b07360c05c4dc38c8a02e2677c0b908fa33bc3214dc19b2607fa6dfc059019602140368dbd8c5e18ea14ec07d053936ee6b786709b731b543454db78d721a5c3204db58d1a1b3431f4d8d81c60b446c646258c4a1ae26d9c233056136c634680150d9a188a6aacd55040536be24884d90959192e32580b89a1f0c3419246858d0a343c176435d861a0d726d6c103037936ae2b486069ad703846b54da9888a02826d3c30d06b1369623380c69b470b9c1484da181be35b26cfc0bd046d367603181f902b5366e0c8837901ce08826adc29f0172356c3434d998db21a126cbc36f05e1365636b867c9b2719c4317c6d70c5d363e02e8d8e9b2305940ff415580b6055232dc30d0645187e1c5845282ab02e4323861f0cb605526b9c6871ae60bba686c0451a19363e018806a8c731b6c31c4d399a720bba6c6c04d0139362e03e805d045235dc14f867b1b131b6c3434d8784320dfa6c2c05d1aed360e32186d90c6d360607284451aff013c0504d6d80860272314c043008a0772312c0b90c52193230cc6790d021864312862b0d5635b26bec647017135ee05c86430c8e186430f862b0d4e35b66b6806e9af31b5c3534d77845209c26bac38707ad0546035800302a135ce36d86909ae3118c0634d6f8dae196a34ac6250d2935b600383d09ad7075411b4d698db2195a6a9c05b1aa5359e02d803301a6059469bc06b017234dc3154d658daa19a26a3cd470cf1358e0f481509ac31b6433c46658db619926afc22d05611a8e36c86a29abb02e4323861f0d4e0f3a6adc6db0c89356633682009aaf07fc6aac0b91a6e19b26a9c0fb1aa302e43238d4f8c3e196c0a94d4d8202056a32ec65d0daa19fa6a5c15100d6352632b8d478db218aa328c6db0ca1351631286809a8714842c04d418d0202e4312864a9a7f08a41374d3d821206f269dc2ed1a7302e43478d378db2190a11bc04b013908d611a82370be134d617f837e9a67024c2294d318bf615c43024d2f83460722696c2e706e1183e2f9860e9a57340c0154d298bee12542748133097518462f9834d0c21349e088810f0be118362f9860c9a4b086428d4d239a4217c2182c305018d348601280270a71347e049821703b5347611d82aa9a3716941da844a9a3317d425c4d178032009c1df4d1586ca344e11682aa99db0e446764d1188d20e442124d0f8db21a3a686c06101ce061403b4d0b8d52342636a865c9a0f0c541994d05818600aa681c22f046217c267cc06101de33e2680c0e703e205ec1104cff8bd6132a67ec45708f533ee073806119f3064c03b46c58db21b1267bc5f30c2133d6076830699e711dc678c6a319df1b643584ced88d21072675c5f904ba1542670c38b19c133a62328ce780ce0e241ee4ce580c211941ee4ce380c203ac03b4ce18872337e231841c84a7099c129802a99bb10242c24cdb8b52185266cc40909f9335e2b18ccc99ab17f43044cd38932126c0154cd18c12176c1914ccf861e0d5a666c23304e9) (q (ReplayFast.packedGroup 6 0x111c0504e95943e18523e4c22905c20a7c3448d6f01521f240bd819116a62e2c749c0f902a51f2602180c91c1d1e3e004822900fa1e3c3e48e9196023a3e15b8e529c3b04040ad47c984520b8470e8a4f056e0a7c3448dc71ade18fc3e4817314de3a260f48e7f81f6054a3e4ca4f1a9a1f2452e4e1d9ce60a1458e82b71c3939ce114837300fa0a8430b82b716091f2601b80848f1f0024739804b1d1227c453f80df1d1a1f240508e8b056a3a043c747c984520acc3698d731cfe0b642ce85a70f92159c6024e8d83162faa744c22900fa07cc0708d6b03aa0acc30b836f044206140c38aa69ce700247398e8914fd35ce1708d73053d3a265a280f91d1236840df86231d1739fc5eb4e898086037c73f8bd705b2188c2d481bf013d39fe1428bea8c4708a417082b50da6188c14f4e7b84e23012739c0091ce62a9c52e80f91362038402e82e100fa0de473d82b3056a2a1c02680a11cfe05f453781e91d1238dc5634e899aa23a1e22d8aca9d0b34240a94e838b862b32740c59b0c2939fe4d880e11ced39ee1bc80f904520b8414f86891ade39ec0be8a6f1cfb07a40a94e7b84520b8414f86d3136203840f98221037e188c5438e779c9e1852311c22905c21a2433b86531b8e017403e803d04e2188a739ce731c1639dc72cc2b30326010c07080a103e6396464b8c93143e38dc50f8c9107fe18542cd85a112c539660308e589cf3277471b8ba29cef038473ac0431c1d39ce70e80089cb3396464b4623807a188c12281230a4a0e7c29f4e598b8636946484e1d845201f4729469186a60dbc1b6400980122f7406c8e1d15221a4458582b7038600bc042863b186a18bc72c806b169a0594738c17717051a463488c349cdf18bc6a54e6d8c5e01aa735c1e3038200c46e046919cb22d340bb8691170536a61c483c08d23059402580d90d220acc32b806b1a9600d461f8e69189203946d44e698806313a71dc3890785346e025814b02820274052802501ca346c134469182ca016406c81e305c201f47348005006a0a7c61f86891b1218bc3488dc31a960bbc22a84730b8231240728e3a9cd30364733c1651ccb03ec731c06b1cc318ac6b486d69cbf089c0198e5d853e396e6f3806a9cb303640f181c102d600c472bc06b1cab18c4710c673040138760048bdd01b20b8470e8b0b056e070c7108e1f8072089c6dac0851b6a0a7a70ecbdd00ee30d40ae81e302fe2e0c07d8e1d05c20ad41138c4d9c4a0a7a331cd6f02a50a8603e82b5044e185a004c6631616033c15b82e100fa395460482a1169a071401b80850c7618dc3178d99053e002470f8a9100d605840b78b83189613146268c4103d6118436742a1986a2c2c72a8c09019e0adc0f982e106f205dc0c3828517062a440f4802f1cae03bc1508c489a93352403542a1989e0db41a984030542379c0374e57805e016c06782b705c201f411081bf010a18ec31b863f0c5e1b3c34a806b00de0bbc0b48473189614446244e55819e0adc0fd807d044e394e1b98616871f0e3c1c685f09ca3013416a84490141393e02682d51c9602842cd878f05d61e92725c04d05aa02842d0859b0fa5198e61a8663152203545038e4b0cf22d32725ce4f02fa392c5c14e4f86f207cc7258b831c9b3674085836506d9392e01880f903d20584724c06b1c7f18ac342cd6902a5198e5038685169a198c61a4e158cee1a22331c06101c207cc1708191050a302462782b5044e00f4331829f0d12362433b8691048a0bbc29e80dd187e338c6244e0d88ea10c2703c52b0055358e0b28d629be3375c6334679809619e26f4c0dd1c19353e0f68d4e9bc707ac6a9407380b201ca30bc2e10c2d360e03c8d829a8301746a04ddd808a383a6d8c07d1b6135ee03f8d7a9baf0b8c6f1461980be18626b3c1e51acd36fe06b8df09b17116c23e4d7588be35d236dc0791b7d1b660338e068daf07946ee415183ca054236ac0791bd11b4e1728d8a80df0164037406b80b201aa038c05900e101b602c806c834b01ec0d2426f80ba09ba044c0790111023603c808c853f01f414f41a780f6069a0d4c07b03510f4e02f83d287a3017c1e8408580f20212206c07f08190f3e02f83ce87af017c1eb43d580be0f520a9c05b02a5102e03f840a810f01e4043408b80f2022a151c07d05450a8603e82a08da305f470a461d8dae187235fc6d70d7d19de36b86768ca71b5c32946cf8db2375a34bc6970da51b3634b86ce8d871a5c36146b98d2e1ae2350c6970d411b2e36686d08d831b54365469b8daa1b02339c6d50ce5186e36d861a8ceb1b6c34d46278db619d200ac6270029188e31180148c43188400a461d8c3a005230dc61b0029370606980591b8137d602c81e301aa05ac01881c11b81373602e8df49ac703ec02d8d629b37078c71f4d8f809e37326bbc1f31b35152e2fa854a866f17e419b43398bf20ce266bc06519ad09d60328274897717dc25d43dd80ce0f720adc06302b515262fa85488aa317d42a8454d8bea15322a7c5f50a9d13062fb84c0897b17dc25e44b98bee12e225fc5f7097d0cd62fc8334867717e419d43338bf20cca0bbc1771b89341e2fc8d069a7f012467d4ccd80ca3332342c0430cf3075471a46638b86369462446178d0a0a7a249c0d903c608a403d82e300ba03e40b581c10062363c31586d90c2e) (ReplayFast.packedGroup 6 0x386a725c06b005e2c7271ac1f301aa0b841bc868d0c5601ac6a5802f1656100c598468d84523ac20d0c0b90f1e0354004822905c20684346815d030e386e58e82b7005e3972346c1f301aa08a417085250d1a2c7402e807d02ee2bd40f48169165a14445958b2f08b61924600c6c10a191a3611481f30a4a035458e817715ea07a407d8b311d8219162028403165a144459544b381aa08a417086d3053e35cc344856f1cdd068605c878f001206840ae84b302ba05f40ca8617056e2bac70d8af48c2f08a417086d3053e154c344862f1d59068600482290f1e07cc29280b903422c72292c0d505c201f415b802f0d1912ce11482e1163a2d4c15b8e391bce0a7a0d0c1f306f2077411040b98f1e0354004822905c201f429281a101722d145f584b3017a03945ff817716f607a4114805d05c201f430b82a306a60db41b78e350c961a5475d82f08c2f362471a8dc28967149403e82e1001208a43c780d5034202e45a2815d02ee2dec0f48169180212cc0628c03009627c406a8e4b0c2e02843228e3717fd19164f880d504520174170807d08b6192c6be8dc70c5e0a7c15a8bd70c2a39445f9803507ee01ba30bc22900ba0b8403e82b301360a7c6b98d890b82370c22d8644896705dc5bd804b13e2035472581bf0c2e0acc15a80a117ae0cc430a85a504d200940a384b31a05185e07d81e904520b8403e829f0c2e1a2c1b78d651d260692725c04b13e2035411482e1013a3adc1598bd7053e00cc73d40b980ba03e4018816102de2dec60084c517f2300c0f580b8834314943c7800903422fac7558bd7009a0354170817716f607a407d8e4b031e300475f82b31d8a03947618bfe9d8b05dc5bd80a101f607a47618bff088a2fcc01a8e489d8703ec0f484011d8338fc6a54ebf84523132725c17716f603ec0f48eab17ae035472580e517fe38fc6a584031809392e02689f105aa028472586149d7b0d4c334c1a50cd20a8a725ce4b088e2ffc75dc5c318093ae61a981a49d6f0cc468d82d585aa18520d0c5250f1e3aac5eb804d01aa0024114805d05c201f45a280f91c7200c4315862d1b32194414f82a3056639cc0df81a1013a1b3c0728eb597fe38d622d8c028a4b1e3c0048e350a4a01a41484b599a0609a2292c15d01c207cc06a805d05c201f41bc822103aa14947268eb5009a2d6275ac0e1006205840b789dd174a14445d18ba70c2a07ac22d8e51172635f41fb8e998c5e01ba5acc0e113aa2cdc0b48b670a222d9430a8e99084e27540f48b690c2a116c22486cf16b21ac46df452583e60de411482e10a4a18ac758cd991d530a8c749c35306d914960f980e102ba0de411081d501aa08a402e85250a223aa40b78e9318453aa607080d505c201f45a489d516d20ad471b81eb053e35cc6c485c11b861154246452581aa3aa407c803102c205bc0378eb10a4a0fac15a8b7f1846131460c452584520174170807d0da60a7c6b986890ade365430e826f0a4a0f2c2ff855a9d633a4c6104ea981aa2d245b282b500661b4c037855307ee0fac5ac8b5d1d4b11b46734e3581aa08a41708e351d5201347528eb11ad607540c482b3053e1a243178d4b1d67038450f8c931cb210046484eb19c6a3a94754804d1d56038411482e116a603e471c80310c5618b46cc8651053e0a8c159809d037e39ca752cea9009a038406a822905c2061c0be81951d6219ec6a28d890c660a7c71c8d4b1d4a0acc5b38401014211145b24eb19d56038411482e11b0a154c756862b0c5a3664328829f05460acc04e81bf1d6203e40188e729d6335a47448b369d5b035471c8d4b1d4a2d9c20083ef16ca33a45ae4ea99d563054755818702fa2d2470d8b7e9c6b3aa471a8eac9d5f394430a4ea581aa38e4035803516b138d60268eab04520b8450f86791c6a2d4c0df8ea49d5b3aa460a8eab81aa0b8415a8e5e9d5303840f98379044206fc0ea8e531c9e1854753c5f90be60d42729c22905c2394c15a8b491d4b03e471c80311d4718ac3168d990ca23a0e1518e738cb60482729c0d504520b8472f829f16921a243178e388f1f0024114807d0f1e3a0c7398b01056e033c7294e7382ba39cc06e80cf149e2cac6718b23163a08a417082851c562c1414f80410d1219dc122853d166139ce114807d1ce63a3c5274e7382ba039c7398e9d808e383a745cb2b1c3e3082741c78f02ba3a0c03b8a7e9d071e3c74180dd1d1626c4563867914ba2a9c0f9815d06f2144456481631d393a86664855519693a6e64b8555190d3a0e070878f00123a2c7498a87009a3a6c15980a11d062a9a74fc0c708aa192c0f58aca9d07109c4d881f302ba0de471b8ac71d063a767268a6e9d070174170807d03d22b2c22d86cf0d623a0c23d4e9b809a26c407082291ae63a0c56386151c6e3a6616a80a09d270dcc1504e8b81c21f260ae8e748f1f1e3c06787c91602293c0678b1d13fb35dc68681dc8f931e3c05480c900121f2453f8e8b04520b8415a829f0d122fac6b78e75031605fc5a28e9316f51f2606e80c90f9226c4563828d009a27f473bc2b31c6e02824fec0090f920a3405480c904520b8414f86891ade27f45534e599c6e027a4fec9b106f219e452e80f91cee05f40a98a6e8f93343402180dd01921f2415982b5014227f41428e591ce927f64fe8e3718411f263e480089d2f))) (q (q (ReplayFast.packedGroup 6 0x24c32b806b006a1854652854704d2378601483c08c8f078c064805d05c201f47418de102d605c40b28b67166e13145ae845907d6191a6f0cb6b1b93032405e82e10806170c6a58d978c56365c3194bcf81722ec223fcde102ba3a7c114805d0d0e185c06c847f14ee2f3475e8b3f009605dc0c78b73179e07942008e531a960acc318809d0ce6372223fcde10c2e057474f820308fe012c0268e3688ff057472e8177031e3afc15980a1084e03646638ba317523b042e18d4b1bb611fa663c0d9198e3ab4760c40308023322663c0d9198b331c6628657080a352a75fc1e301b208a402e82e1053e394c3448ba31d6f35bc07d86d69cbb078c06c81fb02ba08a402e8e831cba394a751cb6703062cda741c49316c9185e0ae8e9f04520b8434380b914ee2ec4755818702fa06545da8b3f16e6185c02680311c7203dc159862b0c5a02746cc8651037e3a0a6f0ce9f0d0e2b346f089e714ee3af459f817716e605940f28eab176a3adc0df8ea317a53af611482e102d638e43158d611b3209bc1518eb1861e0d626f0cacd1d3e080c6f08019009601346ce8e3702d6059459b447385c201f415a8033053e35cc3448d890c5e370c239806e9ca70b8403e829f1ae61a246c4862f1b8611cc6a54e379d56394c0e08b489bc3078c06c8e3702ee378451e8ba902ca3aac61383311d6e06fc727806b006a18547288ca89bc305dc0f180d904520174170807d1d6205945d184030b8635cc15980a1084e378475dc45b174d3ac60bb81e301b23aac25982b3013a06fc7518c2116fe100c756c6571a953a8e06c83311c9e352c32f840314723abc6524e4f81b218c433981ff06de0d447278e778be6185271bce3716d7124c5b54e3783c603640fd822905c201f4705816b02e205945b38b371cf613146a0855516b9382e72e84b2959b3a7c11482e10d0e02e44f38a77176207cc1bc82210cf206fc59f8e4d00622dcc0b080f71d563a8c71c46878d0e2b346178c5318fa2ef403b818b16a203e47058be5038205fc5c3819718f205740f1804301be38dc15980a1084e111463583f9007e12a414281231822195429e86a1075d38de1728ebe9c17285402180df00c207cc63e8e371d5a028415986d2959b010c06f8acd1776382c5f081e301b2383c0ae818b02fe2d3c5c281c101f236ee1008dbb02a52b3602180df05c23a7c1148acd1c162ec4707815d031605fc59f8e7716e603dc14f81e51c493a7e0048bb88d0f1a1c6178bbd18a631dc02e82e500f63ac403b815d0322062c5f28b5103c6036c74f4eb188b631ea756c5551c0631ba343c68718562eec630805d05c601ec06e8e8f00ee05740c8818b17c22d3c0f18e9f83823a463678d589d1f116c6324de18d9e3782343cacd17722f3411486869cef0ad41428bb48d0f03741428bd3176a170c3434acd80d2080a3e9c02504d11e3e02180b903f6002473a815d1cba1e3a3d2c4a902451e3e06c81e304520b8414f868b0ce61e3c5a946238f4a0bac3e94203817203640f1800904520174170807d0c462b3405e80df01ca2b1c101815d1d0e192c3678dc70cda0a8c3488204840703640f1822900ba0b8403e8e870c961b3c6e3866d053e0a8c15982b506a62a1c1b6833106de346c0df8202959b002405c86231d1e26c402580d903c608a402e82e100fa2b345638e770c96371c7484e77959a2b1c0bb8a6f01f626c40258e9f150e39dc22a89b104521b4c6b985530b8216fc16a86150b36028274fc45504520174170807d056a1b4c14f85530d122b2c2308abd19d22acc1ee804107021872566c9b1009608a402e82e100fa3a1c32586cf1b8e1ac414f82b3056a028454384270c2a39445598acd0b860fd423c4e919cee0a7a747c04b1c37062c7074687856a35ca311c1e304520b84343815d0c46037c0728a5d158e070407c8ebd1c35188e343815d01b207ec11482e11d1e29740e080f90c462a1c0268e911c43078c710868a9d230a7c72ec2b31cb93a3e0ae81e304520b84021817f032e3a3c14f82b3056a027405081bf050a2d245bf8c2301f23a446108445182e00fc25481230d0a193a748c2b30142109c15a805d05c201f46f48c249d1f03640f186890d1635bc339878f1cfe2cda73dcb651aab116c5b4468781b2078c114805d05c201f434380bd01be039452e8ac7038203e433483531c36057c0b68a6f15920db4262836f157a2b2c2308d549c3702f406c81e300ba0b8403e836d06de07fc3368e870d9d365e34a8d970d191a1e0fd822905c2386c73d829f05660ad43434e7b81b20174170807d1b8e39d452e815f14de018c0fc8e9e9c3708a41708e1b053e0ad415981fb0d0f1a1c543804d1cbb076404e4e358b2a14a429b82688d0f07ec3434e1b81b2078c34586731cea29743c7c1c10401190e0ea81a1830e088205cc009045201f43c780d501723a4405c878f0012068407780d504520b8470d864319222c7415b802f053e35cc3448dc70c5e18fc03784750da9190e32180d504520b8403e837902ee3a3c0f9822900ba2cac57a81e91d2601f41518d891b86116c597464384520b843218b1d056e38d46cc829e8c8707cc06a822905c20de4346862b1c6a2bac595803102c205bc0378af5165a0fac3214e358c5618dc06a82b7005e1b540428d7300de071423a8b649c37035411482e11c6a) (ReplayFast.packedGroup 6 0x5ac0b286cb969e05dc5c2447f805e070c0f180d900d618ac316867d0ca211fc5a78177170a03ec0a88ccf034911fe07c847e8afb0b8c114857d005e14922bec49315d605dc2be818f165a036457a80fb02ca3294598457d89262bac0bb8af502ca3aac582833101b22bd407d857d006a2c8c2498aeb02ca3aac5828051138e2cc432b8d4b080a0fc45968b25096e0e240a383c3098604142a285f08afb059473142a181b20a845888a9903860a142be80391819188e21780868afb0b8c1428c67181a089415d80850c7618fc33b8d950d2a091470c8e108543078c03d80d905c60174114857d0d9600b40018ab30542188a597c17715d52ace365802d02ba08a406c82e302be059c5978a4f14ba2b2415b81c31c3e00ec14f8a871566371c19884b70c7e051c045802718b3109c1df4b2f800600b411481e300f60364171805d05430a8415b81c300760a7c6c48dc301b20adc11482e3053e371c31f808b1ae611c421846cb8452078c03d80d905c601742928a4f0d962bd40bb8aeb02da2cb42628b2f164a11843258dc71c5a0a7a365c2e3045214940af8aeb008a03ec150cdf902ba08a40f180d905c60a841b781fd0cd2383c1a980bd06d9188e5278a6f006e05dc52e457d845203640fd82e30afa00b462c86cb01d6386c1718e2f0c4637e401b82851691316606c8a4f056e070c710829e8d9708a406c82e3050a38ac6b986cb0386387c74585c3184d1b2e5958b05056a35cc2e18b308c470ad470f803d15d515f611480d905c614945278df904520b8c15a829f04e22cc2292c0d9038612ce15b8db488e70024171807308e62eec57d8bb104520adc06781f3053e1a246e3862f0c7e12cc53b802f00d601bc36a8d7302ba11d429280ef179912ce1428d77176a06fc70f447380120b8c02e807300f602e45888be1019e11cc54c857d09662e140bb8b4f02de318c2628c6518b607ac6f844b380f607a40b48c630a222c440178c611d1e1b3c31584b300dd15f62398a99005e0de40678a0d00d618b431986390ca21b2c6cb8b8502fa05dc7208b4f004a006407a810d02160714090808506420acc15d8351181a18041348c670be214ec2a2852918b2188c1fe85c10af9365e0178b6b80d61b4e31586879ad23a22239c0cf05c60a146bb8c0d037e089415d8039010a18ec31f86771b2a1a541228e1105de159c63340099772002461540738d0e01cc6178bbd18a62a7c5b58be5198a11cc63b8cc501a6078c03d82e504521b4c035862b1ac236646e68d8505460c3c2ff8341199303ec72446d381ca0b94114805d005a00d4635844501420acc14f86d30d1236242a9862f1b8633a46a583cd18dd33160b5816516a205dc5c3447381a6078c6628b8703f205dc5a880311cd60dbc2394cc581f61a143158d4b080631f25b5cc53142a0cf433c8b8716a205840188b6a979f054c684862096d72dac1bc8bcf18f9329e71f8070979f07cc1728bcf0c8e01c25e7c4050a2231e25b5c37903e631dc239c0d705ca191c03540738d0e01cc6158a0d17762a6402e82e301aa11cc5a78177170a07a407d867917c205945b58c6118ce05dc5c280d51c7e012c6a5865f080a0fc462c8c631baa316a5e1ce3f0d012dae0bb8b85177607a403d8e8f02ca1b3c3158d4b0967100c6334473977603e4018847317c207040b58e390c5618b433e865108ff366c090830d06ad11ce5dd80f9067a2e140f481611b9d0cf61bc81f3040705f4726407380e6039474f822905c21a1c23980d9040629dc75e8b3f009605dc5b9816502a2079419e8acd056602842228bc3006a01ac3158d9906b20a8a101c07301ca11cc06c8e9f040611fc0bb84b302ca2ea40bb804b01ca11bc5b582b31cf202825b5c22905c20a7c3698d730d12154c2aa856f0c5e2e640378ce9006a2e4a566c0d901ca08a402e82e100fa0a7c6b986891b1217043178d6f1b8601ac22a8003006a123422286d7172512ce0bb804b03c6036407284b30566027405081bf088a111c5668b931752395432f4acd82ee12cc06c8acd1b2e32a25b4c03500d52b3602582b3013a06fc0f18eab01b22b341988b69031e195c6a5865f080a329a5b4c0d91c9e197c5148614959b036460b86570cbd12ce11482e1053e12cc3448eb7175111fe072847f02d6059459b861780c607e46d2447f9c6e01340fd80e51c162daa239c617159901ce23f80e11d3e1a1c5e7807314ee2f3475e8b3f02ee2dcc0b28dc917a501ce23f80e1179e032474f82e10406078c239815d16d205dc0c78cc51b9201ca663c62b0c621a34339836f040901ce06480bd19923b046638072998b33145d14d97806a3992652c4051cc2352a5b4c15d194a078c06480bd05c23a0c5b4814d1d46346e0398401198f0dbc3238d4a96d3057406482e100fa2cdc5b4845b1bc5329605e82e11bea38e41b786478d1a18aa239c1e3019208a402e8647009605dc652817102ca27745d18ba508e62dfc66382b30a8e2e4c01a8ba9019202f417084030b86365c0374547866212dc0a3802504d2151c30a4cc7845235cc2e18ba8994b191c0bb804b01923aac75f8ca51b92346c0498ba9198e195c0358d4b006a0fac6548dd3196d39761c483be9a370acc02581e300ba0b8403e80a5084e37a461283311a3532960bb8ebf05663aac02580c9147230845d183311a36)) (q (ReplayFast.packedGroup 6 0x2c5c6c681d513a9346e34081f306f6038c6358d4b08aa031c0338ce7850230641f88c2699930a7c15c8bb505022efa663c02f07ee10bc0368b259b7a021a591cb0503862f5a0bec1f106fa05f411043cd85ca01f402e86891b1218bc6ca8dc300d6352c6c28455006a00bc1e685531646339c5924cc58b361652652c0310382395a5b4ca1500122da461f4c4188b617445e64b6985ca08a45b480bd01d2038c0768a4f14fe070c0f18c41192f29bc5538177192a29741a980f90cd131060f182e5045203ec334835317cb31045534b6985ca08a45f28b690d1729bc553820383f20ddc0bb8c9514ba0d4c151868b1aca366c1018a7e96d32a9c1728b69149e304453f8c4d8386151c1408a8698230ddc0f98c69037e06846a64b6986ee0b94114807d182229fc5b48e21053e0acc1838acb1bc6116c2e88ac696d30ddc60880fb03d20b941148b6905663132608c1e903e631a40df8c6b03e626c422a8e87018e2b1c00b8e5897cb30445f24c7d9ad23562608cc1105ca0a1c63e81c317d53046172837b050e304468081bf18fb151c1418c14982307cc1bd82e51812151c6348c10981306fc0e28221030a2d4a5f2cc0917ca31f264ac1f918830ddc1b64be598122f946208c8783c607ac6014c4180c207e4172822900ba31040df8c9703b20404746815a98fb2f941438c7b00c20b9403e805d190e31f45bd8c971d222e9c062845b1922174473c848c98fb0a1c63d806105ca08a403e805d17d6325c64a8de318fa116c14f8c91056617441b48306992f0b9403e805d018e1154635836f1aad321e63d82e504522da415982d3053e1a246b78e7f13ba185263ec0fb1a9d31ee0f181e916f530266048c7986f631de0f9836d1c6231be085836498d70b94114807d00ba192c6e38ea8989f07ac64a4c09989e06fc6048c6983e60dec1728c658452314e0f480fb08fd313e0f98d7717160b94114805d03d22c74620c06100fa368406382b308aa356a61fcc2b14ed30be1be8bbe98570a1c5df4c1185062dfa604c28717152f961438b1c97730bcc6d04b6b80c6384a5b4c1bf1b42027453f804b0382297250ac009177201cc5488a1516162da45b58bdd03c6032c0178e5696d700245dc8073152228545858b69019600bc076837b16d602dc035862d0c6a18e435c808505660c1c2e085d1189239a423e4b6b801230ac0398a1516d62c2a2e9c5d30c292dae5dc8b6b15212ef628f8542970f032c017806a96d72da4065854718120a0461a4b69837e070c0e28bdd169a03b41bd81f30442061c61a4a158012038c0398a911772281c50a8bdd16d22dac019803518123abc61f4b6b81a6078c72b4b6981c606fc0e08b4d009602741698a070c29285650a8c34962f0dec071804d05a22ace0508a9f93fa0c1a50aca9f00e62a440048a1503aa2d340188ab30c5601ac03880d7189207cc36c8c4107e2313a566c28118112ace5dc80f906fa19f40f9833d17060db40f48eb8953f06fc61a8a1580122ee40398a911b1a3024019833d170607a407d8b6b01ae312465380e306fa313c20283fd189630fc0ca8d8f044101ce0398c3493fb168430a49c7844e0a7c70a82448f1f050c0a581050665195e1c183ce8c7f16c40634073850e0026039800918d115f62308d408a4b01541df44938402021c239c6390cdd0026039800918ad11c61c783c284e300bc0e18dc0817314a42ca400980e62efc249815d001208a41718271056e0a7c6e3863f019e01f402e80730172078c0e185250c9611cc045803b154e32046718c9108e235ca249c073177e002411482e304e20adc14f868b0ce6033c05c81e30543070c100427180e62efc0398b1d017200240398271154e124c0ae816b02ca0a845a9449383c6124c32b80d905c62e2c0fc857d01ca324468d878f1926352c1f584c5190d15f67558c15009608a4171805d0afa32444e380a1088e3a524e3ca1f05a915f602580d900fa15f472946578cae03946488dc9192d1e3e06c82e3198d195e0a684930096078c06c878f159a0acc05084450cae2da4640478f829a078c03e82e300ba324475f857d856602842138de9192912ce64084451921124e2498b5284e3037c021827102ba383a150cdc5171509c603982a1096602e413881e301f603646dd42a181be01cc3c742718172002403981bf038236841598271054212ce06f8e7502ea2e2a150c1e305c608a4713829e84e32d4c039c07304e230bc5de8c53162e12cc5f281e3019a15f454f8cc5005e0a845a8817719922e1a150ccc5054115f658b8c2f05ca2ef45f281c3019a151c1428c108a8f0ae470f44b398a608a45de807b05ca2c5c50a81f306f227f454f80cb005e12cc5a88177030e2e1c0f480fb199205a463c857d037e11cc15982b9182201442a38c6b18fa0b941fe864700dd15f60f9822905ca01741108511017e31dc63d868d08b618ac6be8d4100de18742a983cb07020f7463744b386f207cc11482e501f2071463d81eb08ff3a4c3344473805e032c6da42a1838a03e401780cb04520b94035862b0c5a3664328829f05460ae4739427180e60024171847301b20a845dd8afb04520adc14f86890c5e11fc59f817716e609c453b802f02ca01aa138c0d9177608a41718afb056e0a7c1428bb5007209c45e9447f81b2071c01b84b285430a842be8b1108fe) (ReplayFast.packedGroup 6 0xb9401e815d001203b45038b0505ca08a45668a7714ba05f40df851115922b2c0b181eb192d05f655380ed02fa29bc2888b0b82c62b22566c15d01da2b3473a81dc940f0024076807305ca00f40ae8a07160b34340f9837b044206fc0ea8a4f0a8e2a1c1408aa695232c742a38c14940f00240398a07154e002401e8b0503ba0024548803c960b0574566c0ed06f607cc1104a9181da1f22503ca07142b0a1c53b4a0786fa09c41728229050e07cc1018a6f03d22b2c22d8c6a84e32b1c1438c9080e700f40398a9104e22f740b58165186a39c45a6468b872a0e4c2f8427180e62a44503803d001209c406b80cb18922c2c3458b4d13cf35ac16986148d1705bc2888c4a84e330d4004803d00e62a441388b4d0d1631240bb8511170605a4625468b80e62a44004803d02ba09c45a6866916160df407681f3044206fc566802f0572021431d862f1cd201ba334c37d01da190a138c15d02c230d45c1819986fa07c4726418781d2377201ec009142a09c406480ab007a28340c38a9901a6035c0658be118c22c440cc804b03aa39620ccc199181a0a0462b4199969e00c411281f30db2316c63383f10aaa01c46a38e10830f0024259803d84e202ac0648a15001200f406980d70196061c4f38bb1179a2bec0cc8b3f00960a8e58b8614833300c41bd81f30db21a345e3862b00e20fc45e9418784e200f406580d30156032450a800903322c041518b1d03e60dec0bb818715ea08840df8c688c8b05cc57a42a395d607cc1bd80310d1a18ac038864516610666138803d01ae034c05580c9142a00240cc82a317fe198e0258b1713e21852151c04b06f607cc6b581d50c861a3411082d1182a18ac0c480331d6601c20ccc271007a285400480d701a602a40558199168a2ffc5f5803101f208a460282a3037e19a41a98c9516f61a14315864f00e2048c1fe83f1094e2fcc5fc804f088a3972151c377180a0a8c0388ca70c562dec0fc868c85470ff41f88bf317f2363c36c419981ae02a405580c905462d4c64881f301560dec07c8069045202a40cc847f837e11fa0ccc1f306f6032411085110332339c2408b0501450a8e1bd81f30d1a18ac19e82810cc603e401880710d161b6459181bf04420a8c0ca8c2307de3062591c1f301f20dec114847e87970e3c1df42a383e61b641bd8221032a07cc1bd822906da0d4c1518db10d1236546c28ea10796101465b468b867a07cc1bd822917462c8c1b6466383e60dec5b28b3716921b64634803316ba06fc038822107de06545b3403d801230fc13880c9142a002401e86630d16293c0668a7f154e05dc6088a6e8d170a1c5e1828701920dec0f98185050608840df8c6918ee1a2a4e3c49509711a2e0558b1d182a2ea40688039057232444e38ce30a7a2e4a331c03d0d162a9c064837702ee29bc3218a7f01b62b1c07d8377045202a4331464383e6190a345c0c90d160a1c5f580db19220a1c0258e95162f0b4c74b468b83aa2c5a01ec229015600f45978d4d149e033453f8c690d152cbe1438b2f17872c740668bea965f0a1c1bd8b2f03ba3402597c1f306f6032458e8c0918d22e2a01ec03d14ba2a9c05580a9165e29fc06d8ac701f208a41bb820314de198e33180ab01921a2414f82b316d317441834b2f954e07cc07c833d14de08a45f28b2386a63894151461d97d6036c648403d81922c8c143803d17d6036c30b8c90807b029c05580c917d6036c6488283182a2e2c11480fb16a600f430e86891ada0a7a30ec22900ba365430e8d850702154c6728e9a96472c5c0df8c6906f60a1c63b8b8a962f0a1c6d08b0585a63a524eaca5d038229fa138c00904e2275462b8bbb160a2c5a0d0c377037e070c5f080ed03e6068258bcb4f02ee2e1407d81e905022f0c6064b05806201ac315867d17762c145c2833d192a2f841a98d9a960b00c4035862b1ad203e473e4a3b80ce031a4eac27100122a64259c28718ad09c650a800916d209c42598afb005e0b94114806b0c56366466444b384e22efc07182e506ee0a045da8681096618ac0f0868c89670b9403e805d1cbe1a04159862b060e1b3c6208bd084e309c40f581e318062754259827103c20b941bd8b0493ab12cc13881eb13aa321c6128a3b162d27560f181e105ca1a04315868d06f62faa259c27103d2078417283770d1a18ac340806b1a9600b401a802f006227545978af484e312cc5918270984318ac1e6c45b0d9d09c61e682e7163a2fac1b88270964712cc1e682e506f607cc582c68d0c56392a1e6c22905ca0f341518353192a3084140822905ca0f3414f8c27160a18c43398bd716460802613c03305722bd47338b00960b1a04035802f160930861bb864783e60db2259c64705ca12cc31582291b320a7c15982a306a618c43398c2117d6309c6528b52984f038c025809d037e07fc1b78307184e0db2673c06303f2031a610c4b30c560b941148d99053e0acc15183530c6219cc02e807d0d9e35a40718377192a0c1c1b68c27184203e4652815316f5309e0258d9f014206fc2d08615040227c2610c5d11cf512ce340806b1a9600b401a803113aa038c60a82d10966028260bc403175112ce2598ca9147a3aba259c403096527561408ce7182e2d246138389080a100c6118c21096e11141df464785ca0dec0f986470d0201ac68d8031182a)))) (q (q (q (ReplayFast.packedGroup 6 0x7dc1b1836c96f70d8c1544437810610da5b9c4e5077d2d9e16980e301412d9604d81de89eb13d467b4b5d843a145a5a9c51f0a812d3627a8516968b04c419a4b3f84aa0cca1a2c139068a0cd20a5c103036d05160a5801902892cde24b84b89663165c30a4b2f87220f72596c07900fa2cae12082c09647177c2a143c780fe01e421a43bd877a00741e34b0b88820f1a582c0e501412c06027844115eb0e2c1df4acd86160c8a565c34f19ed2b2624b84ba958f01fc03c83a708692a9e24b84be950f0ed425f4a7f892a12ea537c2a706c9293e2698512947315cc3034a15882a1402506c1b10a0527c6296802a93bb01ec03f866893ab17d47224765895a176430447578a5a381a396c4970a011bee0d886df893a140a1adc07b00fe0d6c24786df09fa1d9236fc49d06b701ec03f89dd0eae19a43b286df0df601ec03e850303620d6c39647438b6a031c3bb848b0a311b7e3a186df13aa1d9428189f10906122c503c1f7018d27c628c81fb00f601e40e549dd93ba279e272851293bb1d0c2da86df0916031c0fb850313aa1d923bdc4e50a2d1dde10b820b018d1dd626986088e9f04cc25d42bf85d60afa3a1c9d50eca05f43bb87750e9e27742c7858b0e8639dc3bd476d823e07323a1c76d0b8a11d43a1476d80fe01e42b9876d0a920e6c21a49dd88d616fa3bac7750a02105420785be8eeb01fc03e89dd0b0a1dd24eec5e71d01275603d807f0cd213f43ab848f09ca13242898ce9097126c62fa86148f9301fc03e86ca8f1f122c06346cb8a42161a346c13d097519a624884fc801701743558d791a8a35f40058e108cc70384063461f8842187c21246458c721a92321c38707e218761e885cf9bf601ba2becd690c6d151e0e38084896700d41f283d1067b37ec03642a38086027a138c5d10407119c2df41a1821238c20ccc1f5021206da0c3c08508e608020bec49d0a0102e608181ef039e06da039c599017100f60db81bb02221402004c009007a01cc2598a9902fa2f840b581650d96315a0becc5709662a640be8187141a032c4f38b10830f05f40c381731709061e2598a99177605f43348b11005e0df40768a0d02d2318c0d086150b9e0c1c63382b3010a18ec317851100de100c630417d89662a645a78161067a2e12039c03d001205f4064807301a6035c065818717fe2c045f586630a8d061e0c3819902ba080c3c78b1c8407066430b89b083330664334864502d214445964199867a144454341879656324451c833d174605844f38b6480e7002461f818702fa01cc01e80090332080c1388aa702fa0324503803c84e303241438a7f019a293c02582870545080e172822913aa0a1c064815d1c1e010c5e14199830e05f4004861d03320a1c06d8ac6830f061c10189dc830f080c5df8203007a00241388511030e31e4553447f97723402101c009142a002403982e5045211fc143820288ff09c40be80a9019201cc1728229007a0574004837d0afa343453780fb03e611fa2bec68d0a220a1c585857c84e305f4004864301b609c2321c00915921f240be864300111f260048ac902fa01cc01e800915962a9c06487c913e12b2e0f9857d01f20df405480c905ca08a40ae847f88fe0882564c19917d5190e32189dc93e332440688b1c93bb3434553464381920a1c1be8ac701a2190c527468d850e29ba2bec28714b906661438a7e830f324c5a98163171505f601e817d0332061c5d8816b02ca2efc59f817716e5061e0cc817d00e600f40ae80090d1a061c6e2857d018a27c40b289dd15922e2a4f8c57d018a27c45f58ac986ee03c42e8830719b612322becc7b0afa05945c58ba706ee31ac23086d9173115f6172822900fa1b642be4ab38136076a29bc5371c79061e172822900ba01f455980bd03c207e4564816517462e2c0c38ba706ee192c3678dc70d620a7c15983070b822ea42018d8a959301f45ff8eb517d635f4317828117ae3014019840300dd2ace346815d1c3a31ec56481651716061c5594ac99d6a2fac559c37718d52a462ae85f08d1b1a342a3c54702ba36746378c948d1b2d4c0b58bea8a8f151c5bd816b166d151e0b08165168906660be807305ca00f40ae80090d1a066459f8c2f03e62efc0768221037e07541408afb0a8e2ed20ccc15d02c22efc0cc8b728d1b002401e807302fa1a34172822915222acc0b98b8a956703b40ae837b03e608840df8c5295231a340f9837b05ca03b40ae8221037e07540bb8c6515ea151c1408b7e8f1f35ac0ea804b05a60b443c78a778bee1852346c0ed14ee1a340ae837d03e614447268a87950e05840b78ba4950f2cdc0b48b668d1b03b43468a7786f607cc4d88ce708aa313c63549b1971605845a9468d86fa07cc172833d13622e8c59b80310d1a18ac60b806e936307cc0f4816116ca355463541879d762e8a0bec07305ca08a401e800902fa061c53b8a7f13aa2a9c53b8a9105ca2a1c55980f1054726c41514a91954e2b1c1728a9101c62aca548c2e5150e078c5488ab3989a293a548c37713620b94114805d00fa3a1c6e18d89053e0acc5594a87809601445278a91150d275653f81e314ba27540af8c968afb30145fc8c030aaa07ac2be4187801200f40c38072940f05746ee418782ba061c5034a918386151a503cc2b050603a417282870f9238bc548417d80e6) (ReplayFast.packedGroup 6 0x361255cc615155b030c05d84431b9e123207fc0ff05991de600b8b050ea7168c30a41898046005c2fb85f5078503fe3bc806700c2008c00b8189155a2b0c0c78ad507c603fc55c4749896e2e5239bc7370e920e8c3a9418983120f941fe8067198506260c4877897df0fc464c4b958046005c1e185a5077d06260118017172a30741f58bf5031203fe25b83c301fe0efa0c4c18f03122fba5faccad0a222fd260ec0670046005c6508c8d096e0f0c1df818f01ff169407f4b95972a019c031801f002e034c6988ca1191a2e7c25b818f03ca051c0a18331037e330460e4d3187e213946598cb98046005c65c4cc19caa1a025cac023002e2e5425b8cb9878627541df4b9580ce018c5ca83eb19412e566568511172a05945fa4c9b955e0f8c5514b6f87fa33022edc5db06492d8e5b18401080633025b1ccb9080a32f2531c40316c51de63bc8a6296c3125425f4a6380ce2d823bcc77907e22dba3bcc06114c5155e2ab87788ed70f8c55a46f58de234c430586ed0aee1bd22acc5270a95155e2b885770ed503fe00f8017182a051a07ec2e300ae370c6b6861b0ab2155c07e80ff0bc5322e0178d3697cf322c20283ef191d2e265c4816517cd322e64583f1193537a66f483fd07ca323a6f4cc7f07e232126f3c00d07ad2ebe2018c8e95f32be45d781c515fd2be60e381c115f1378e0338b629687019c0318b7902c22d0a543c495150d375630586f09ba708946b64dcf8046005c2d0859f078137361c3840a9aa707a46a94dc9892212aa6e0c5a10b2e107a6ddc06700c22a941f48aae8c3b004c002861c9b6b019c031806114ea0fa45364db18b3e15226d6c62b0d460f3a322c645010d367e2d3861484db1a04315826d0d9d12ce1c184b29b2f019c03184950999363e555816714d1362e1a481469aef06c40ec4d7381ee2e8a5d5c3f117551bd66b986ea8dc71bd43714d7380ce01942938564800f18c435483eb079e001c0364d6d85c6350230cc6191c21356e2f585ef047935661c183e1079d353e23b8e990d69231e23683dc915f1104453c38b08391fae07c81c5034d1cae27c81a88c97016c0f6864a8dcb127c1cc85f08b0317f437288a70bfa17ec37287eb06d61cac47185bd018e22bc2c088c7090e304628c86e983f60dca2c0cd4f0bae1ba42c047eb86ce229a372c5fb0bfa353c37283530bf617f42ed8c0911c61cac46b882f0b7a1ba44638d5903ee07cc6088ab30fd535661b680c71aaf087c24385189aab076c6d681de9aa307f41b94d4f91c616dc4734d4d88d6163c1cc841e984b1394615851702e63182372c49d0bb61b942814717890e1be63bb85188dd3175c61246e5833e0d622c0c8e311ae16dc0be88e7080e1602371c6e30dd2047c37246f58e2e1bd408e86f88e2f046c08c87169a8f17ec3024d1b874a3406290853e99cf12742808b2f09a133262a08ca78bae181a652c34d0c1d325e0ed81d90096028264ac5270a91324e2b58c878a3e14fa57ac54b0a92015457a4c7b863204bc19c4c798a46160263bc5a901360b6a637c4f3159131ae5458c3107ca30ca634c2550675319e2ff85230bc531962ff8c638a3e178a630c4950995315e10e837e98a70e9c29f4c4f874e12aa626c59f0c29312e08e83249893047c1924c418bfa181a61fc30b02320c92617c30b064930ae2728a7e984f14842a04c2588121602565c11d095913be2778aca984711bc2e24c19805e190e22e8642982f0c3c6084c158bf21852608c1a306b13036017806d1b7a1b52604c29b06ad08e611c823b0be12fce36f842497bb01fc22f86ce9493033c06c8a48953f038c16380a0947707dc1b181b68ecf03b45d24763887e18523b0c2c5045a0aa23a5c1f306f60db239fc5770ae6257a393c5fb0c0d1a362b685710ad22562166c06317b905de0f9822117720d44166836d0df605da166c4e5092a1a320bbc1f317720d445f9822106da0b343938743018e11b42dd85bd0e7e0ce40bb812b039e04ec68684d106ca127c666802b051a0a94183473f8bf2185412a825d153e16aa393c7270e761ba43ae84db19a90b360f985f90c2a0b342da85cd0b3e1684063851300c6019c39b84d309a2123c25547298a42150a166c1f30bf218541b682cd0b4e166412e83070e960ce406381cf1a1a16f41b28ccd05190b360f985f90c2a0db454f82cd06ca073c0d683391c82095451d85ab0a2216ec2db80c70e6e1cfc3b187290ece1cf43b085ff0ad6181a54fc1f30bf218542cd85a9153e1d2c063846b08ce16f460483651a2a333419c8d0d051930262fc81cf03a20ce4226805508e11d2e031806500ce030c26885bf0bd6159239fc4910a26134c25547378e7e1cdc1d2874a8e7f0e9c1d0873e980b12442564c03885610a457342cd83e616342d582cd05920ce4686828d00ca33342de80c697ff268c5fcc2eb06e12fce18a8646867b0cf41e74beb95de05a456b4be589c21b0c31a4a3b8a26133c2338a3a97bb019c2674bd781de03845764bd388b20fac2e783d497a30e542ae83dc979b00bc2158086978f01440a34bc38ac609d25dfc4eb09952ee6275860c976b39b431d47a5807e1e925d8c3fb175312a426e4ba781ee03ec56c4ba583e6031a5d1c05b1aa12e666f3829c97270adc5c5c22905392e1604a82da97070b8411382b5053d2cbe2348b2e96ff)) (q (ReplayFast.packedGroup 6 0x18b430d8651073a048c5f884a7077d1d260338aff019604545a187488453019c57f8115168600c40df8af9003e03040db835300ce28ec5ef822905720a045ea422980ca019c5ed822905ca032c72d829c8ef303f403386ed00ca2f6c08a81551686030400f8e3905c618ac6cc8779037e279457f8af9147606dc5ef83531725279607e81550dda019c3bc81bf022a2d0c0328bdb1c7218cc34a82e301aa02ec00b809d05660dcc176477980ce018c5bc80f7022a2d0c0328bdb1c7218b4328863901aa00c409184a70ef22fec4f28bf107fa2ff24f2c0670046005c1df8427088a021c57f477980ce100c5fe46ef9736100c5d046ed8dde0554201877901fa034c01886ed00ce018c5d046ef8dde055407e806300ce2e6c07b816b01a600c473149c581ee39823bcc6ef02aa03f40b580d3018202ec0338065003e005c0df81c703821de46218b27179202740db82b306a627146c682c718363174340822505ca2e624e2c01f018206dc1a9806700ca310c6388a491c7218ac6cc8a3b171631723bcc15500ce018c2018ba102aa100c0338065188e03f40df8155080627140e3806716521bbc0aa80fd0176005c04f809d13ca3634163840307ee019c5268a590882292c60f8c5f00fe1de252cc40307ee296a526c06708b6115c52584411941292e0338cb693cb007c06081b70806019c5248a4d1496279422b8cb6949b02ec00b809f013a16a40338441183a1852525c07d00fe0d8c62d4a4980ce007c17182e5147631424f2c1e502d6034c01880571a6d27160e0806717951de61728d668ddb079437646ef8dde0794031806703ce2e7a3a4c0311cd91cde51383fd146d1bbe0aa80fd02d6034c01886ef1cda19c2377c15501fa05ac069820100ce03f40aa86ef038e1cdc5568b2107fa2ca239bc067138a1852377c1c1037e030405d801f002e027c21e86ef02fa06e2377c06713ca155a0aac06700c203f403189af14da03dc0aa8a7d02be07940a98d6f0ce21bbc55f8749019a1cda3a4c06100ce018c53681e502be26bc10081c70e6d1bbe030806700c629b40f280f702be054c6b78671135e02ec00b80db040206fc0e38e3314991b860e380cd010d055603380610dc22b0428884e502aa2e540308067135e1852370c4d3059913c601b81c5024509ae0e3849282ab019c03081550dc22ac20aac76b15760f7c56840fd89e209ac166806700c203f40aa8ab114fa1444370cabf07ea2b120aac06101ff03fc53d85110ed62aea07fc06107c603fc2888a8281ff0f8c1ef806115a103f6278826b00ce018407e8c9b154903f637784f104d60b3407f806700c2055407e8ab1158a019c03083f5157e1b8439bca4d0aaf155c30a46e180c2019c1fa8abf03ce033401d86150b9a030c05d806700c2015c010848d084e16a42cd843b05562af454b845f05ca360c15b82b9153a0a0454240fd859a139407e4557818602ec2238779091903f60fd826b09e2298c28c80610aae29641f18737088e03f452345578dde09ac166801f002e063c0a383310dc215541a48d310a9a155c03380650ac91b8613584f100c22aec16684f101fe1bbc27581fb14c6146423081e709a602ec0108737090a16a42cd84470dc20aac532874906ee0c1a3a4c1fb00c2015c3a4864d14920334525474985c61d22532c46103ce330239bc0c3017612342cf873694c70b3427881550c291dae1f4876a94bb0f7c55d415580c2007c00b85f90bee26940c7814681fb09ac27880611576033403c80ff04d613c437781e70de211840308057070600ec52e828115420b8c32680fd0d5a055252ec03b07be033423081e7018602ec032806100ae00844db8ad1051a2a242e98615091a109c2d4859b05562a6c17282b91b051d261728a948de3018c0308a6b07c629d2377c4f104d6019c0328061151e2a341f18a928ddb059472b44f189e20ff43a486ef0dda378a377c26b14b91bb6278803507fa0fdc3a482cd01fe019c031801f002e063c5d08cbd03da14445fe80d302ca01ac3188673040206fc272814281130aec04444f18e9209ac03384f10dd732742018ca282ef0de40bb44f180ce09ac3a48c7f059a2d5c0c780631722007c00b851117e2059453186eb0de213c46c546eb8ae215e42bb86ed0dde1bac2cf8c9494c709ac3a48a5b80ce328a3a4c3f107d60f941358caf07e20f941358749059a0f9413583f10a22296c0b28bf694bf05945cb4a5d80ce37a252dc26b00ce37a4166826b07ca0fc452d818f16b5296e1f882cd09a613ac6ea4a558a121b34330474980c62e5a135c2cd04d6008c00b8b7284d72ebc166874904d51b8630586e084d703fc52d818914c609ac52a83f115722db252ac1ed08c20194030805714be295453284390aaa29746ba8c010d5109ae030806314a20fc459d415587ae003c135815494c7296c03083eb07d22992312c62508f5296e033806117de36145af8a6314b537c63268dbb8d9a14226c2cbaf059a1d26011801f002e12dc3a4818f0786051c198854b1a63019c03185eb09a12fbe0c48ab8975f062455c8061175e34c45f78aa89a632ebc1f58dba99831b342864baf80c2019c5528baf191132b62f784d0993f03541718c8d8d9e2e8c315800300d52dbe5b78c9f080a328a5b7c3fb16dd307651983f7144d2fd61148d4095ab09041944ac385ca) (ReplayFast.packedGroup 6 0x2c4624884ae961f147c586c30b1c8d2c0e015831d15ff12842f84afb89a6132254acafb15291c5e38b80c695f7103c04d86fb15fe07740ed8503094a2bec6af82de95f72bec07682b1018e006c104814695ff1bec20781ab0136357c16f8afb05ea031a57dc02105612a5654a86de95f30bcc16f4ac7823e30ba560c11f09592a6640c811f13152a5e0f780c6952b103c54b8a9915292a5e27f840f082206d41528a8d152e00ac24380950a32114c076805505bd2af611f83289573047c1944aad84b2153a553c0570e212a962fd860895430e943944a9d84b2152a37bc0570ded1cee02b873a953715d468d4a99817a0ac401281b6952f06cc0634a95947607dc00f80c6952712b4547c5e106492a36031806709a129c606b8d4e830f03340c3477d8ad21c9a135c0cd04d5001e06b80068ee30e8c649476b81a6390a286c45b0a191d4606b8bd28e9b03ac6ee44f188de29c207ec59d01f9022607c84f0807300e4044474587e21daa395c1eb0e551cfe1098b4c8e2b15a439f462381a2188a389c4ed16b9151e01b85468e17034466346db805e1b6a205c45708151b8601b86e08e13139463046d58ace2d4a2c2c0e5162d147606586d4878f139c6cb42ad8b223472053c0a70b2e1c542cc87710e261674385824100f201f4160870a814f1c543898585084e1c24053851d0b4e1d32053c079014e01f403f83c71622168c03d8afb06c60ab21e3c7130e2a1c242c28427151a0f1c28e4701871612fa157c421083e00a41cb8a0d055d0f1e389858500fe01e41e387450e2616142138701003a02ba380c0a70e261c545468585084e11ac03c807d1626167c389841f00520e2c1c88269161a2c3c58183df0e82090438043c78e261c545468585084e0aac01480af88d6107a053c7130e2a0f1c05380e501c21462053c7090ea2161421380a10096010c05181bf014e0004057807b00fe01f43be8bbb15322d3c0e88be102d6395a3bec4270142006c155476f836214121e3c7130e2a1c242c284270efa02fc0728421083e00a400e838b072e140c3a8876f014a074c25f851d0e26161421380a50b3e09a41e3477d8e1216142138a8d1afe028c050801b003a01343be841f08c60aac1e3851c8e0b06c428185ef06c90f1e2c2807b00fa167c1e3870517661d560e885188e0b1c143a083a10ea91c161208704951b1d44384c07900fa1c22544c07b00fa0d723bec01d00962a9c211476f817e0aac014841e8e131df4384859f16561dba3adc5230b0d147638585ab00fe01e403e82c1086a161c11f839b0a3a15323a8c5a70b461d363e487708e131df42d187088e0b0e9c38247158e26161403f80790e2a144c3a2c46f08651c5638a858509ca1d343a8875b0b322a343a2475b80fe01e454487408ea32b1c2c2474d80f201f43ad859d0b321c1459587548e3f0454194471d84321462381c1b10de9161603f807d0e0616642d285850ea11c0e381874d0b361dbc38ac07f00fa1612381cb2d0e0616742d487148e071c0c2cd87c90e111c563e487508e271c5403f80790e261c74544871e951b01fc03c8a8988ea10ca38cc5730c151c5638a85a50b361c6238ec5970b3e1c6638e87c90e312a1653f83c2950714a42cc854a87a70e0c1e9461d88d6164c2df46198c3a186253ec49d099129d61d387288f0f1e1c3c284d50f1515be2ba856f0af2265a538c3eb0dd529b61b282c51a2929ae43d8941023e1fda532c56714c715d42b9896094b7256c346895494b3060403b42a381be0a8a524c045020205d40a146f5892e140a378c5330055102e1c2842908150eae02083f50a7a0eaa377c1091b3903fe115827481fb0a9c16c405781fa015c07f86ef07e20f940318bef172d1bbe07f806300c203f402b89a70c2a2ab437840ff80c603f403080ff1b6a29c207fc05701fa018c1f58baa81fb015c07f83e507d60fc45248caf059a144407e80ff02c2015c1f883e50062292407b86ef17ed03fe52482cd01fa015c03086f502be03fa526c1d1013d292e269860a949303f44f78cb88deb0b3427589e5059a134c37a426b806e09aa4f7c1151855279627682cc8e6f179c26846ed83ca1bb2377c0d317de35240aa8cb28ddb03645d146dd89e60882114c1e5031303dc0a9415583da054a02bc18902aa019c02b8229191e100c2888c88831305540338be700af08a40aa806703121b7402b8c73080a31d202bc6dd0dda03f40aa86ef02c2035408a806700ca015c5b189e513de10146238cb705c638e43158737198527be0b080d500ce019402b8c45196a0b8c71c862b0e6e32fa4f2c023002e1de621c8ce10e932b241df473783da2f72377c06700c62e742028ba08dbb03f40aa82290a2206540c4806700ca1bbc0b080f70dba1cdc2018c4318e232ec71c81ed1c7d1cde0b0806700ca015c6238cbd18ea330c17180d71c7207b461046ef80ce018c37746ed845205540338b6f0a221baa2abc2eb06e906262ab81890c29155e1be80670aae144437686eb8dd60fdc1fe8cbc8ddb02ec01180171b9e0c1c2d485a70781155e0338b63155a2dba0c4c06703121cda1cec3fd144d08a60aa80fd00ce1bb45f4877917c608a45fe806713de100c2ab8bfa8453019c0318b7901ee01945ed8115168600c402b8023002e2bfc03c80cb04521d2431d8087084e0a045ea8681044a))) (q (q (ReplayFast.packedGroup 6 0x5da65fc3a512791dbe1d3876e98bb262462789748edf0e9449947558a3216f43bb4487855e1d5422642af890e1204063402183622ca41b5876f00420abc68f8c5d018d32ee191824110590c16182837e997315d44404cb78be21bc629886f0905b33544164cb5892a0904630c329064604542ef8c61097d328e125825b0055328624f85310be12b5634584d091bb090456a88dd19a132766db84769053335441448d78ae63252430c81310c1230e46b89fd118531ce1d38c7299370c546384c95984e171c15a85829927096c19c4c8f874e0e9449d4c89919a3722273c11509cd31fe12086d498eb067c0ec44e789ce29fa3e9c0510fa5231620488c498e712c453a8115047e0ce2638c365052a160a630c39b0a85317e58281da8b0714842c14c5d881e141262dc0671c0531462048d42989b0e946e44c47916e1eb4622c11d185d310e1a4860e98430e9c6804b2d822a2cb260fc1d903b6012c0a34c1d893e17c25a2c3471689153612e854c9837194435248d599aa2352600c40918f12ff617585c697f70ae421a4bf199aa233a432ccd510c9203626c880c97df167c2ac4be98b3e15425f3ccd510b92f8e0ec81dd01c202825f0c49119b12f7e00d8029077d2f6e024828c97ab18242ec84aa8dcf015c3734bd3835a3452430ccd510c12f262fe8604977b12542f84ba186360c74015445388a611425cdc5f5189917861c5841e864b123c2f08324957b045455e4b938bbe0c8a2e4c2eb0b912d0e293854c88470e2c2114999933215cc2bc8956933326642bb8962952b134c2ed49f1876a16942a44325952a0c92296c5a1076a1522057c52d0a91008e01180af13e12ca61558364815f1b740574b2389a61812011c36700452a8608a8c2e93cf14b4126854a8bb7176c30447038a5a09442a54701892e12e4564838b00a60f02011c0af0e06125c28181b315f6008c36ec48513cd008e36e841f0052008c00e870109e62e4a36ec0bf08c6146436e8512952b045425f480f8b4629da38bc2e706e902be0578a950b421c5c2d080af1686203c1b585b505f92a5605789f18b6a10824c1c3a71b9125f61d383a51271225659183228fd3118c3f44717890a14642358b43084a187c00e80e1013a082c38b488b80aa0f0a409c24119a1203e5cd8a9518ed203608e87648fd3121421047e584822a823acc241184d0e66070809c815f0e6405742af8e0a11ac15743998c2616842da841f1a9a0e5c28183610be102be4d880af06d60e64207880d0eb2222a1ccc9b117420e6440787e91742101c3f2480f815e0e6444a84071026260c73b880e919b134c306480f823e20ac4078858902739dc6a1811f102630bc4704895881e2ca438d836b1117031c244888986061752441ccd511990ee62a8854b077227c2426c4ff0be11e1608e87849057090455c481f890a1462409c11f101f1d94400c485149d0dd60fd83748fb70c0c06340af873202bc3ed8801101a2134466896f12f920362038d430b66101c63c897a900302bc3ed84071116350c44447e38bfe36aa3edc399105616cc40f87e3101a20043ed8813101e0e9c1208bbc901b101c41587e58b66350c63c880c8fc720ac20387e51a861f8a415c7050b6a0aba40fc399103e22541cc881f080e350c08f88831056020c21a83a1185e22e2415cc2f1055207e203881f1653101c2d98d4318f2224a057cb29015d25be1208acc91bb12a439448c5874e1b2c21a82b914e92256203811f112a23140418c2f086a0e9c46e48c595aa25ba44ac11f185e20b242fccd510bd1fa63f287db101e090456687e8910730bc46242c181060b0240fc81f112a220c1d38b85810610d2590c30b16410e665c2839906d62f225e5c2e705b12f262da841f0046031c17e848b05b6198c28c4bbb8ad2351a5d5c3a717651776237851287332e142ee846b083e0e6457a4b21847e0c8a589c2a305bd2bee25281b50a05260e08f8c2f11b9226e231841e8bbb0a545c28baf1742101c73b85b3113617743658afb13121df44c14afb8d962c842d98afb0d961d943be8b1295f7134c53e45dd8b66226c5d5897d093a2bec2ee4bab97561d6c4bd4bab8eb6203456388da91372eac5dd86cb0efa226a5ddc8950eb6224a5d9c11f0fff2a3c25745dd8ffe17744cd8bb3101d17762c385dd095612b41d08a6a8fff25c43ff8bb3823e1d925d7c39108d2107a5d5c8990d9622825d0c1b10a06179c30a4aad87162ab25cdcb851736031421283971a222e7e0fc84d097372a545cd8365173b17a430a4b9b970a06e401385b508492e661b281f703712e162078a9506d618542f38a8d05fa2e140634b9782e6133a5cac5730aee21fa229c42508c6114a380c02b02821c025c9c4b909760e2c70b4b918ae615d44b24b8b89a62de65b7805719aa1c8a5b7c0570e8d2db608a8d0e96c7009c00e814696bf136c3044b5d833e076a473ccd511cd2d0e0118b4296b7127c0154b57890a144a5a9c11d1b5d082610480c69687030c2124b1781de076a54aca95162e2d0a5a6c11f1a1d2d0e2358b4296530e645944b43856200a42124b219642205a59dc1f5021206e2596c4d309592c8608f8b2096530e2c2a44b2799aa218a58bca9506d611ac2128b170716121c04a8452964330bc4744b17884a008c0634ac189222b02589c11f102514fe28f85670a7d) (ReplayFast.packedGroup 6 0x39e673c85129d37086428b4e998a26145c1b48c729d2f28c402a8e729d2b310445a4e9387f628c2747c4d30a353a3622c8cf31b053a2e22286a68c8b03446c1842b0c89341606b8d049d0f08b46da4e83885629c273fc11f0ff939ee10685169ce3397c2f38e71018d39b6269851309a6145c72f8e6c9cf3145c736ce6d18e539d60248e3a9ce717d42fb8e3a9ce311b42644e658bea17cc2fb8e649cdb179c0f884ca9cd715b43e54e698f2e09043e64e67901204743f34e659302262c2b389869cc708fc32d4e618bea17dc730856d0ae625ea730c5f50bee25fc2b489849cbf179c03180670999396e40a8567103139662f985f90fa2047444f4e578436146a6a7c03f1a9d39566678371052a2f2a729c2e71a39393e108802a9c9b09046644de180363782725c0d50d013926120865a9c8b09642d3854a9c870ed425c4e3f893a0e5a71ec05901aa0b843244e3985da1a025bec04316f921364268364993f169c64f4e378b4a1542719c103020e140a717c4850895384e2aa8e129b1f032c0374bad8a2603bc28b4afd8ae6340257bcaf7038a070457e4af795ee071c5d64b3d967a070c5a04207819a071c3708473040d2e366c7817102ca2e32193c30d064d38b607d81a69ba308e415442ed9ba20bb2715c6150886174c078848c87a30e1c22e83d09c4f00bc0364e25817a03142464e2188c6178270fc0830f21386e332866e8a8b15146f44e1982be2b9269dc07d05c20ad469d4e17888a0a8a350c6a10c81385602281469c27002c1e88e0b801a004c6a04e0787ce11da701c139067537e62698cd49beb115c23c4de980aa09a26f1c8830056049c19a4ddf823612c2298c53107b215926eac5ef09951b1e28481a70cca1b1a20dc41b0a01373e0248e0e9a3b148468e85409b6b01544c14daf83de03bc6b84dab80b2377a6c6c03101f2070406981a7168e01b26c5c1ed031136162308d589b0711741c383ce9aeb03e40f181a69abf079c3b54d4f87060f8425483a89a93164c20f4d4787ca32ba698c34b0335347e0338063093a134219fc30f067d34762c1823f052a0b623f4c4210b421fa430f400788b2001a114c15f045100e606780388a8f03342a347038b4e1c0a136c05d04d9346e0fc8e4c9a2f173c1e74d0587ee00d40364cc78cfe18c403580051c210cf60b2800707d6342436b801100060cf2661c07b1aa5330624285ad083d32fe0238d2a997705e43774cb980a6345c0a14c9f84b2156264dc053077d31ee18c833498e703bc6d24c71843e2d5262ec4f309752fee2da80c697e312445e4c11b09592d561b480c695572d54555816117192df606f80a08a5714ac1d98548968f19943164b398432077a593c18f031a0a42556c0eb05212a760f781bc9537077c0ed8103178d232e029814684cf099c46542bd85360af2540c59f0a9520960de81da835f06bc41246238076188a53ac315066929ce084815a94c307dc0de499185360d724c1c38b0055239e4738b4714c2059459c48e791ce29cc0b58b7c91cf057c0b08a8085f70bec15882d89187230c4104397872e107246ec4a10225235e25285010a06107c0d78d0491ab06ac28148cb84a6220c0958334918b0c3460448c390d60a6c450489d825600aa441c317063200aa430c05d193d217e63d8339062e00aa417c09b089d04c6098833a8423041408385f084130844104482d8a52167454e48298206076a413c777018e02446aa4825894a140a40ec2a70e0a20742ce82a70136096416e481d854e14a42ce859508d62ab420e48138b3a18523f2c4a3083d1c9639280208f1f25bc45a472589a60b341b587248f0315a42b9889c8ebb215c120889e8e4b0abc2894021984a0082383c4830f1d1bfe65c88a28b0f0a4474e828a890f15ac4d04021890e008418a8587061232ec59345878eba008418a85e9090e161c4fe86ff0e0e334412088291b9233541d388248e0f217c1d387071b922072383c8c510c11bfe2f78a0c8043161c24387250eba00844168cd51026218a010c72506d60084383878119aa1bfc3a1478199aa37241d288dd10b91c1e43087070e851d76243875d0b0d1c961b580210bf227f43ae87810e4a23523c0c5f913fa0dac3c087259306335439287428f0317042fc8cd518e6230a3aeccd5177616cc46545878b0e121a3aacca30665161e2c3871911cd161e2c387550eba3354417475d8eba2a6c411475d8ae62f223aac8d70e53160430445879106161c66a88268b0f235c5f84487890e2ee42c387288e630e9c65f45878bd2185418e85ef0b9a0dac289851909da085c2c34729890e2ee42f487290b561852394c31d0bde0dac1b08d1f0b0e1c3627682130a2d161e0ad84d116de380a243c48717721bec2c3870d1322124462e470d890e2ee42c386fb0e1a260c626893c8e1b214c4b68a75048231cc4484587890e2ee4428896b13121bec4bc84090a4225241d1858717f61ca2334c85b0482228a2e4c21302ed121e37d836b06ce1cfc3aa8487132231344b2448786d60d9c39f87550df61724386849106d631c40cf8669080e12ac1cd83a50e8e121a386c85311221f944a945c98bf227f439f836b06ce326c3ae851908de0abc398870d0b921e023aec213042e073c0bb83348eab21443ae89250e860abc4c5875505d629942e3473f89d6183c39f8517042e)) (q (ReplayFast.packedGroup 6 0x3fc56f81e1017a057470c8e9d050e2b746e98ae2835306a4313c07b03ee2b620d4c1f315b60304576850705e203fc56f81e11bda0b8c0d48d4b0c0318c43398efe8af71ae423b450781ae036c78442f18aa60bc2162c22d058a0aaa178c2f115d2030457680c507ba2cbc1c4839315d6113460181f715b2141c57884f912650bc61788f0c867b0f7c32b42f181822bb40f98adb01b6116407f8adf00ba07840fb8ad900f60bc419e8d7d1af23bb41ea433d81fe2b7c1718ae301822bb40f98adb08b2036c19e857a85e303fc7758ade81830bc457180c10af73b7c52342f18182291c1788ae50ea2065c28b42f1817a0bc471280ff15be0b8c57980c1148e338c7078e9d1d5a006c00e802d15ba08942bd8e110cf6189c12282b3056a2b84155859b0b2611422bdc5530aaa1a0a178c0c1148e1d4456d80d901fe2b7c1718af300ba078405e85c11da62b742bd82250c02338c7078ead17d200743a087af05e21a4c3478d950d9e384477385530d07339457442f195b6036407f8adf05c60bc40fe81f703ae1fda300c0ff15be03045238ed315ba0894173828b0ea22b6c06c82e300ba078406280bd02ba05fc56b860103ee2b64578807b1afa3bc4773845f1c222ba45758553165d18066b781f71cf915ee2e082e715e6030452380ff051615ec6718601032e2fbc5778ce907da2ba22bdcaf31d5a15ea300cce30092065c57783ed15d20e24542457b81fe2b7c56e822505ce0a2c0608a470ea22b6c06c82e315e602f4573804107c60fe45748aef032e383c00e8ce50aa6384433d86831b2a189c34b8693048e15ec17883210c020dbc1a841b39a121b5a060caf30182034c78240c181822ba41f881a91e05030606081a983e607e456d816515ad03060d98aeb00fe03fc56f8af11982078406089b91e0e2bbc0d4865f0d0201ac5738add005a00141c48ce90986154c2ae85f11a8235b45d082e515c61d8457041a981fe2b7c02e81e10c5635a433e8bdd05ca07e40fb8d6315ae2b645d384f9199e06a2783c4051e07352c781862a9cfb2b645d38e7c83670e4407f8adf018a26e459785531e0e2b9c01a83fd00de18ac6b08ac315c2164c6888bf3093a06cc11cc23905613c1e5978391018a02f421c848d175e30ac6e0852f15e9330606280bd15e2118422f8ae915d60e4478383fd165e2b9c21c8cc109193c1e0568af108c22ba4787862b08be2bac1c88d4b00de3c1c016803515ce10e45b94f0f9ad207cc0fc81f715b62b5c5d386d681ff03fc782c1f315b503fe78280ff02ca3c360fc8ad69e17036406a8f0995b61d4452340ff81fe3c0e6b481e103f207dc56b8ba702a503fe3158f0515e63c0c06a8d4b0d020fc456e8ae90ac603fa6b1c1f303f207dc56d8d6315ad3c1e5778beb02e207c456d4f059dc6291a781cf0115c5358e6b18ad89e0309ec5724d1787e202dc05583871e02154c07f8add0066345a780c0ab0c8600cc7794eff86e2081277ec0ed16d53b8e13f8ae48ea3039c030875115da3b362338ba48ea32bcc07380611dc62ba42368ba48d2b1a2c1ee463381ce01845d242ef80fa158c574805f15e6032405f80bd05de291c07580e71c022bb456d8ae308b2170c17082b51d9a34e2177c227047e158c5748af30aa6032405f803307e201bc321862b0c5a18cc5758d990ea2189c34a8ae305c20ad45c1824505de15fc75685c307162bb421c841e8ea303c457680330aa6158c3a88ae89db705740b28e3982b62b5a348c2e1056a38e4348829c834307b40f581e715ae2b6456d81a11db6291a77dc6a319ae3334574855307aa3be61f88af29def101406a862b0d62352c0b88adb17ae116c76e4cef88b633ba77ac1711a953bce572827915b93bc6030867f1a12054c5038ba69ddf003c7084e0180c238026f9c2e31be62b8a776c3e915e53bae2aa8af29db73b6c57180dd006601bc31586a308d6360c5754ee981ce2f5c5238edb00663b92773c46115e13b9606b806e9dc7039c0308ee3070e2bac2358ba49dc73b6c22c83cf1af21ad476d84591dba3b865718edf850e2b9276ec0dd0b8611f276dc3eb07ce0f7c5238aef1a7e2b9a76cc18119c52fd603e8bf49daf2b845bf8ad89dab2b9c710c4391c413b4e1428ae49da32b94767c17f0306291c1f78aee9c833b3456d8e4102122b640f58af09d9b079c5784ecb85a23602764c09103bd3a862d182f71d412fb626185f096eb03fc1494a7997da29e40b48b749d8f006c13a4b3382d205bc0b88b329b23034c6c84b8997122a8a762c45907ce11f2761c055078930360658c0c9d83012c0a44b0b809e17d42fb8b0a9d7f014c0a44df5885237d275ec0d7080211f46ed806c88f336dc23c4ebb809e39ca75cc1f706c93ade10685149d6b043c0db4eb389520f843d54a5d87d6297257acaf50779176e08c85da9d5f0a6c2c146eb87e21baa756cadd0a7a2b9a266c49509ca1332755c4b707850ee62d283b89d5300a4013831e881f0954098431d881e1402039c027054e0c74039836508d606d420e4ea3854e03f416e80e3013d3a8612a82d89b7b13b428d4893936e224c51f451d9b7a147274bcea1111d225e1f583f7112d175630985d4912f3a5c51b489387d628da3c0c781112615b444b4ea1874e221273cc6a30d75397e72f8e789bf701c46fd8d829d3f10f407284630919) (ReplayFast.packedGroup 6 0x153c52382c500c6019403380ad15be2ba41f88ae505022b74112803300de18ac3518d611c2202dc1ea450787e21862162c54f148e030403a8aed018e141c236846b15d22bac6f286ab1a8a190c0198add04ee2b7c5618ae10b760b12326c38907222b9c57583f51be9153e770854f15da03ac030858f818236922a7c7610a9e2b5c02e8ae502fe36722a7c2e31e162bcc3a88adb03ca153c574845907d2384a2a7cae5050a19ec56e450f88d63802212c1e715b50686173846b15d62bc4776838700fe017c2838455045608cc56e8ae105c206846ae42fd8c56366413c8add0192030413a8ccd04461a4457042f99e160174060862f1a9605740ad8bea85cb3b7457941b58a52153a0d6ca3b15b102b657881ad15ae3c2c571850715da030436c8ae907e202b40da82f907aa01942aa8ade836b0fc435486ad1a1218d40aa800300e106b60698adb0a0e2bb42888bea82ef079c5ee407581e2369202ec17715d23b9c57881ad15be017456b81ed02ee2ba403a8f0115c62b94785827f04f206d45238add006601bc31a858f1b561ab42a98de6836b09fc57983f1148d06b62128ae300ba2b5c0f682e515b201d407a80c105fa06d45d1850f02ba2b6c1bd80ed06da06b411041b585ca2b64013802500fa01fc57081b515d5143e2128ae305fa017456b81ed00ea03d45d181651c320a1c52342b18b260ac2212cf0b00ba2b5c0f6817715d201d4005ceeb001506d62358593056206d4212400b8016382c1eb42e585ca017456b807b02ee2ba403a801f01820bf428780c71c0203b40788a4715b62bb40b284591aa5143e02e8ad703d201ec0bb8ae900b601d422a846b08ce19345758aed0d5a1caa172c05d15ae07a403d817715d2016c03a8ae31e160b9432686ad0a1e11ac2338aeb15da1cae1c38eed079d143e5718f0b00ba2b5c0f4807500f6016c172864d0d9a2bc402e8ad703d2009c4dc850f09ee13e457584250abf162c30a42e582ee3b9c574417782ee0b9402e8ad70abe19ae0f68af08abf009c00f801900ba01d40bb85530abe0304572866b15c60ddc1b68ba10db22bb42838bf515c22dfc46e466b80ba2b5c572866b148e05dc2a9807501ea3c2c395837915b605947428cc68e5705dc2ae80270032007c01280c113721caa335c761018205dc2af805d15ae1d4456d81e50cd62bb4283855313722b94143828515c62b746e9807b15b2157469347619dc62b7a2afc55f148e115400f80c1018e03ac3a0c2f115d9157e0bb805d15ae009c00c801f004a03044dc855f02ca2b9456d855d06f21cae581836c8abf02b405a81770aa6017456b807501ea054c684855e82ef009c0bb83dc8d27342431880708b1f01d46668ae100fa36aa0bbc05d15ae01d407a8019017e1154234846515e22bac57681ed00fe141c5728ba302ba383c0bb8a4702ca2b6a2afccc705cb158c56f410d9e022b7a02ec01f01821a4c06380c905ca2b7c02e810915b201ec086810b00ea009c4dc85f115e207ac2af8aeb08be13e46f8455f8b1e157a349c6930d8311b457446938d262bb41728adf05fa115402e810915b201ec03a846b15e22bac0f58eed1bf91a5e6bc8d828d2702fc30b455f8a06109217ec01f05f303040648507018e119c57642e593720434085802505f901d601289b905ca09d403a8ad70216043417c4075803e03042af802505ca09d42dc80c715e616b42a9869315d202dc05980f50d2e01d452383f102a605941ea8ae515b61ab413c86351dd22b7203ac75104fe09f4075807515b62b8c5768e190b860fa43d94697803e03042af802505ca09d42dc80c715e6154c3498ae9016e02ac3308d090d5a18c434b83e907a91a5e5768bd701d62b6c523816507e2352a349c2e5004a2f0a335c01f01d638122afc2e5004a09d42de82e5003e009406080c70abe0ac457082e115c619ac1778ef28cd70c0c2df455f803e0b940138019004a26e45d084a105fb09d417cc55f0be10b9605580f5004e006400f802501822b7c17182e515c62b843498aed0cd61d9c7008adb148e0be41a98ba106c62b6434b82ab14da0bf456e85bf00662bc4360810d094a2b5c212816515d61a045a3872a8d83154c05b80ab137217c45488ae915e60fac3218a7115d6109c6a6469795be0b9457082f9004e007c00c80251372164458142f995be0b8c57180c10cd6007c06382e515c2009415482f906d919ae56f846b15d62bc41728ae1016e02cc07a80250b760ac41a9836315b213e43958dbb0cd51a4e06084671be51a3e22d89b90dde367456c810b0942131457485f107d61a3c57584f91b061aa4360850e8d1f367401386ef08d6163c5f9468383ce33ba33fc477084e1424676467b85c61d4456d80d908da079402e867b0aa60f74597838107122bac5788ae717ba300c34c83ab15e519ee17180d903ca0894708867f1a8a1b04578845b0c962fd403f8ae115d6164c688850989ee14220d4c0d302e201b207fcae100fa0ad469c40c195e219ec52381a901822bb405e80ff02ba383c0248ae707ea2bca07fcf0d03ee19ec52380ff15be1a0c1718ee08d072b640608aed08b6141c661467b83520304576862788062bca0d4c0c115da06a4178c45b15e106a60608aed03c20bc40f98adb0352291c0fc81f715ae2e9c578862702a61984366850c8c4f189c0608aed0a0e))))) (q (q (q (ReplayFast.packedGroup 6 0x12c0ec43d58b9e360a1e9c10716b501ce1538073103a2e62131c26310bd0f3608181b886f3040c0f781b886b7038417ec04b013d0be62fc88830be10bc62ca82dd08d622ba177c5970b3a0c1a005c00b0ade0bbc2bb857113290bbe2b7899d0a7615bc24342e580520aa2140c18d0e9904c61a3813084df167415382dc84c304ec05d4233876e12fa112c225046616cc130858084db16a416f42619846292c28942338bf617f446942258bf617f411285810b66234a112c5790bfa22da0d9c027003a05020d6c1ad100a046444341ad823604743f0402d805a2c6458382b51629068655581a1166a05bc53441a182d2058c52b41778b4616a4246414f971a29e2086c4e914fd03fe32981228183105466240b784c204fc19c40ad8b5220ba02ec441084500b60168c550572304a016c2bb056e303a006c0db0799002e52d871514ca259a002c05d15be3c0402e8adf001a2b5c2a78a47005a2b6c0b28005016e02b40648ae301e60b840058ae115d22bcc6668d170aa62bac25985931da901765728005015a0b8c0068ad70a9e291c0168adb02ca02cc064805d15ba1804340405d800a0b8c1408ae2805b001405680ed15c60b8457082e315be02dc2a78a47005a3bec315402d815a03b4571800b15d200141718adf1dd23bca005c00505c22b841718cd715bd0016056800500160bc45eb400b800a153c02e8aeb15b63b9c574800d15ae291c0168adf001618ac6b48d61165e154c77786d680bb117c578400b95b600b456f800d15ae153c5238165001602b407980051dce2ba4064806b021a000c5738ce90aa606cc663402d9de6003456b854f148e05940058ae3015a032406086810c56366402e802d15c101760028ee719ae2ba2005c005015a03c43a04005800a2b7c0068ad7015a03242a78a4700b2002c0b28ae515b609e45eb80ed15ba2b8c0d0805d15d22bcc77485c30c563bec07f40bb862a0ce202ec00515be002c0d080ad001a2b5c2a78a4702ca2b6c0768ae315ca09e456e8bd7019201645798cd70b8603fa005c1a1001500b611386908017001456f800b05ca2b8c05680c90a9e291c02c8d37005a00d4019817715cd002e4dc807d00f62b8456c823306c62dec4098db2800b003456b80ad0192153c523805d0182001456e8225001618ac3188d990ce62b9405d82f915c61a44570814f06de0de456d81e51b22359c0df807b0359053e2a78a470182001456e8225015a0324005862b1ac209bc05d8d9905f22b8c3488ae11c22003456b82ef16fe09b40f48ad88177003456b800515ba0894005862b1ac209bc57280ad0192153c523805902ca053c56d86cf06f20bba005c00515ba153c5238033001a2b5c05680c900d601bc0b28adb0c4e2f5a002c00d15ae02b405d854f148e017417e816515b62f5c1ad862b016a2b9c0028d45001601f403f8ae11d0e2baa005c0ad001a2b5c064864b15e10016056800d15ae153c52382fd02ca2b6c5eb835b0c5602d45738055000a1ac40768ae3019238441378553029e002c5798ae90b86193446340058a9e291c05a8ae7015a02ec02e8223000a00ac162838915d10d6e2a78a47001a2b5c17e8ae502ca2b6c1bc80ad01920164177866b0d9d0bf60068ad7015a03242a78a4700b20d6c1b782fd0c5618c41e9867315b607946c886cf00f6073217ec0ad0192153c523806b0342000417e43d386f22b921adc00d15ae0bbc33582fd85f22b8c0068ad70a9e218452342f995ca0ddc17282ef80fa01ec76b42e5801a2b5c05680ed15b60794064854f148e0164646417795ba08ac05680bb0a9e291c02e82750aa600ac4c1838915d62ba46bd8af2821b153c5238035015a03242a78a4700ba030405a806b17ae0432006c1770d8a02b400680ed15b603c45768af1046b079c28641778c5602b400680ed15b603c457680c90a9e291c0bb8aef098a2ba457883eb03ce352c0ae868e82ef100477a400d815a153c5238ae3001a2ba42628aef15e205dc77b8af282ef003457484c515de153c5238177080a2bca0bbc00d15d22bc4262854f148e2b8c17c86b502ee2bb422d82e482ef1b140068ae915e22b8c11a8adf05c6153c52380ad019201640778adb03ce05dc575850b09ee2cbc2db8d10801b0bbc3158ae3046a2b7c1718eeb001a2bc2177c54f148e02b4064805d0182056c0ae8ed11a95002e05680c9001508d602e80c102b626e41778ae9098e08d45e142ef82ba02b4064854f148e0bbc3158ef91a950bbe0ae8ae3015a03242a78a4700ba1a8c57286d11d9e09e40798d8315ba2bac34082fd0aa60f4c5738e2105de164c570400d88c21a8c05680c90a9e291c02c83d507ae0fac0068bd7084a1b3a0d0c3db15e102b60568ae900ce030406380ad0d8102d601a83f71dc902b605680b506b5053e02e80c102ba053c71c40ad8a9e291c0568f0b03422b7c1718eeb0a0e2bca1adc0ad03422b7c171854f148e3c2c1ad855315e63b9c283435b815a068456f854f148e2bcc2aa835b1bae2bc20d0c1a115da01942c743db8cf62b920d0c065015a030406383db08da2ba40d0827487b72bcc22a83db15d111562a984550a9e291c20180ad08d62bac6f28d790d6a3b7233dce4103da2b5a056c0ad15c5186621c848c858b0fac77240ad815a2bca086cedb15b502b608680ad0182155462d8ae8815b) (q (ReplayFast.packedGroup 6 0x314a1a6c3a70e45044646b83a7069a0444530434d8a7e253424884ab09a6132a004c5b7069a184424780090bfe24c2004c611069a0e5c2f3858d001113ee47b84fb11e518462db800b0e76002c30886f68dc707e41b64611869a002c308848f077a1cc41d38bc50e4614fc255894d12c213640d187b10e1a1fe2308c3bd11ee23cc47a83a70dc60e5e2dd83968bff24d449b851f12761b5411f85db10ea2c3445945db86920cec5968cf68abf3ac445a44fb874e1d5447e4431913a252a1acc9510a7e25321a6c34d06b217cc2af435986b224f449d89350ae610c4256c5fd116510c630284d30b761b021acc5b7069a1c1400586f7080e1cc41d38dc909a610c21a6c5db0b6e1cf43ca8009126624ec498883d126e12441ac890d0c22134c49a8931095a045436a823f04820d3419d887486b3294c49a40098b6e1e5438285b70afe239c4f488f3128e20fc533890f12861b5411f8241069a21dc1998309062e22d413a85ff06b2002427d8c6294cf16dc4a18a538ace2ff24f4c3a71911239e4a0889d8922310c30684ef10f6134c56587ae8f2b17cc40947558a7e23e239ec5b700161cec2db83bd0e0a002c39886f7074e1b8a39dc93d0e4e24da398c00b12b61c9c4aa458d8b1a1852391cc8712bd1c164a5893f12a225343b7853e8def252439389428dcf0e9c29f45db8bb6184c2ce8dd08dc732cc65484f91789176e73b83bd0c2a16dc0058a3d13d2291451884f912961dbc49f45cb92921cc44ad441b802e128c20d802a8a6f17c400b8536894b005c56143b19cfe25221bec1270697005c3aa42cd802e092c65185350949068636f86ef19cd053e46a836c8187005c3828a0d054a128a033ca9d03bd01960f781cf0441018e1d884b880c30d8c0dd4057802e04ec44e4017859a005c1a68b46803f15cc2e5401796f20b3400b8219003e17dc02b80c309a6271c715851a803f0194373801716de0d2c166821900c6018459a814e802f019400f801703420b341a1806702861254546406780ce0cd20d0cb6f0342019437341a1954e06846cb84d30bb61bda0d0c057059a005c00f80650282018c03086e3152a0684391837d0f291c8e166806300c206841be88e680cb13b402b82cd00c601841bd8d3080af0194030829100ae2dbc391834b19aa134c6cb47118b3630521a5c2cd00ae1cec1a583430dce1c445a98d1f0e79019e0338063195927962d08c14934b05940af89a48f2b2ccc3ca8a528e8f11641e743c78c561a8c32b42cd859a2d1c02b83c706922b143a343c7968e27941a88aa7078e1cec02b872313ca31143734a5380c601845998a6702c6294a5b4c11d0ffd09b604d826c96b702a40364b47859a183c5c54b3580ae2b166fc872294df168c60a44f18b3e33aa25dc59d173a29ba09cc4e902710d162788ad11a8e32f209cc139068a17bc25d4a5d92ae302442144f189e229745624b1989da3ada4cdc2a31c5236824ccc99913362e444d14b1588d238fa583c08300092bce53f83c3077e2bc62d28558875b1a9433a83ac894b17c4251c4a5094600aa089c5eb02252bbe1d18e0c95db23745a38ade95d70a9c6dc4ae988d635221b0c1f706c23ad2573c5691a012b9603080451c9d2b8e02483c495c3215c42d856710a929460368a510c552b7e01880d302d601aa56ec07d05c235f256dc46b114d10c62ee8430864b0e6c1924ad98c1a134c6024a519ad208a23ddc6470a2d1e560b38a508d57009c00e814884af068c35542498492095c01541ad835a1eec08f879495af20442ba88189587144c077851695572aac733811b0232223a555c7c10f16047c3cb411382261bc237fcb950dfd2a3e08c8a8f17912a161868c4a94f33534280465d99ce066436f45e98bd229e21abceb106ae3a2432e8ac294f317bc11c4137825204dc01542a183c60a82077c0ef1d99142e0f1850a87b700d41ed4a6d81b63b1252ec3e914b929a603e8e3c94b703546a54887804a221a392c53b0e49008629d802094af11746e6433d88b20cf252ac5a9182929360c68ddc949703c45b4440f868e103a2a2c5a11c5d08c61188544948f39847324a3b89da39ea50ac0cb1c4d26e60178d8e932b058c6c548dd838235d21adc1d506b50de60e7837891af07d469e48d381ca3a2a463c061197d0bee2d182fa91431bbc68d48878032235a2e4c2170b9121c652a818890c72dd4148486181c21a9a42fc4951a5214040dc482f81c22932402c0511a550a8606682a08fc3110403b8b011a520a8a3a7c18b0e9918662318618871b01246718e17088a360412c83c1077a0e343a747618b26344a3a8c6df19d91d062d48e528e5715a44ae471b975e1cb238ac5a914ed1b6608a8c748daf084c28c46d18bea367a275c6d109d6218c6fc86d18e361b4474c88708da31ba428b44eb89d62282360cbad091a144a355c11f03911a8603c80590196322a348c5bb16a91a3e0298eaa8d0335e432b467b97b22e040b28a8a8cd709d4144464d83fa34ba313c51f18a506d62cc81b48c03127450a458f80760ea435080868adf2e4c2a0454f991e251c1d189688a1b0794100450b82d63632283c01b004a050a1dcc02500522f7c1dc83c2896704ec09586f0890f014c238445586622f1a212c2bb056e302a211c0e10145105623083cf1cf213721edc3fb1abe364c0d443d783b6) (ReplayFast.packedGroup 6 0x12ac1cd8d330a32082c5fd435592b621ec1aa880d0e1a1eba1aac48512961fdc0d18a4f092212ac1cd84fd080e151212bc009002a29bc12b835506af20041ab8953044a18221abc49106ae2b043fe8cd10c1614f4255435791022eec2d9887c86ab12142d0809b015a11ac2d7861e84af00540048a6f090a0d3c4a5895b10f620343d786d70fee29ac12b876503f63a3a1a7c8ff001200542428a4f19aa22921a0c4d917910bce43c8e491081005600a8ca5002a17cc00482f31282310c193c87719b61e3c41f42f3802a0024179860d0c1e134c1938c430682254443f8ad9023a0d3627787b28683310c3078341069a21e41a78c46869b17cc30684d30c1e336c1a6886d15b204741a787a2869b372429e865b17f2206a1a0c5f319b60d02193c8f509220d241a7886915961e7a179c01500120c9c1798355069a2564423835910fd0d361ab834d106e21b41acc2410add0d365fc881b069a3114277878c869b17cc1a6435792262ff442143558be6336a179c2f306aa25444888bf910810d561ac8355182e1cfc3ec8bfd0fdd0d562f988ab069b2ff41cb434192262fe442142f386420acc1cf849105e50c9e47a88fd11da0c9c4348341023a13bc3cf4341985e2292193c49105e62fe441942f384aa176a00ac01506810106179826c802b00540048041069a23fc46083551092256c193896f0dfd0d5621888fe864f0c9c42488c1061e30542cd8c0912c90d36005811106ae15cc1d886ff069a211c1208acd117d0d362b98951069a0d5456087fa87630c9c1acc847117e0c3c60a859b1812258a1abc35710f60c3462483b10fed0d5e45c830f064e16dc52e432786860bcc12a84fa822323dc2b988fc80830054004811106b201041ab88810a46212412083b1064d156e36c8da68763005c1b482af0e390c9e1d883268a472304218c953069a305c3fe435792ce17e466d8849192a1c444b2404180120054088835700810d5600b8354808310c4020434d81360d32218cc4110ba2d4c389879a86af0d642fc835712a2124445f86150b36258c290843086af005c29185fd06ad148e52a8823182a166c64a88bc873f210452a8878869b005c1a6439799b6208a1acc8ff06b217f44524359802e0d5e302835589a63a621a6c2191aaa02f40628b548223256c4ac81110bfa22e200ac0150683251c4a0833f929215cc74a4015802a252c4a889530ae6010662088b6802b010400a800906220d044cc833f11820c3c1a68c09047e2124566825511010cfe00585530ae60cfc45f434180120054020831106822594613823f11820d361878ccf1d62302414a81a310921ff416ec5a901360b721a0c041002a0c442488341122a148421888aa86830d042c086068683010400480150622310445e8bfd0b8e1d04411431192b60c4434688b9067f0c3c2fe833f19aa0d0426c83568623256c62088b88083005400488f711fa23fc47688fb0ae601042d48bfd106501062b988ed184e08fc2c18bfd0b8e0a545e58832802b010400a895112a60c442db894c862317ec51c4015802a0c42189c9170ae62462188c04106220c4c1a68c410b6e25821a6c5b711750c4e248851f06260c3c7234313918217ec30284d30f750c4647f83110b6e23e2188c7e31149010602088b8822318142e284d30bb901064ad85fd0c0e00562db800a801300546528009008224cc47889310b5e24e424885b3126e22cc1878c6680830024020893f128216bc1cb4041802a00241ac8041091e0db40fc8bbe80830e9c46684aa802b002408889311266124449a88f1127a00542db83551271005649e8491126a1ce439a89370a3e15a42fd85af1272309c6808c63069a01041cf83130622005427e855b0d5a360a218c30f0bfa178a1cbcc5112890d664a585af12ae30042d9895482230024088894b127e254c3b785af129e34042b485b312990446088800906b20e5c21884b192921df4256c5b3128510c62d98431095a31444b244ad8abe1caa218c3a71842321c4ae43978b5e00221acc111001225044ad84910b5e255c2048cd90b6625542fd85231bb21d6a088c00911ee23d42d78c5111f500260888009126624c4248860d0c1e13bc26987a906922b2c43a400982220d64004893f0ede183430784d309de0d2425887ad023a21e2004c35918a20d640048111128a25f4644435980120e5c4a08957129610242488cd9034631e43fb835912a90e5e47d88f718a223d2088c009022224cc49e88f1127224c449a849106ab0d54256834c86ab3ac4459434d8a42178c1aa858282230024088893f128a31444a04111801204441a68431072e25444b189670abf14842048491074e12ac6808cd90d96180c6ec4397801204441a68431074e0e5c4a98afd129d0e5e0048111069a10c41cb8c5113310e5e1d38d01072e259227dc4fb18d110c6218895689f70a4c686837e8863252c2488cd903461fdc1acc0170b7a1be43bb8e25091a03946aa434d91f623dc47e88ff0ae63082088c111074e0d344b1896715ce257a1a6c3a70a7e257457e89608223252c4ab8c0112a900260888009126216dc49984910bfd00261ac8009069a067c2af43598b6e10c41d3835908620e9c6448110886310c4088434d8b6e13ec47841118b6e044449e8935126e1f8c459411180161bdc004800b0e6204441a64397994e))) (q (q (ReplayFast.packedGroup 6 0x16362b8857702622e6c2c645fd973600222b6ccd5117615b445f458d99aa236a2a6c3b31a3104c66128130886f1bac3a28ab107ea2afa098c58d193e1bec09888b506230c9c66a41318b1a1bec2d985790622097446785fd109e10dc0988b5f0f7d10de2bc825d0ab216944b485270a9a0e6c46785fd100e10dc1ff860886231bec2d98579119e2234590858d0b661bec2bc88cf0ab216941888cd48df71bec2c6825d0b1a2d0c1cd832717a90bfe08d8004835729840d5836c84af0bfc12b471984ba2bc237dc3270e321bec5f347198e3216cc2bc84d510c91c6626a86fb8b1a334411f86fa8e0f051400247059a4a360459c46fb96860e6c5ea45c589fa13ec69a458d801215dc2bc858d09aa16cc4bf458d801215e42bb85b30e09053e37d814e824f0d1c2fc83151a0e29d4125825b024e17142c6470599aa237a37fc5eb14f112fe589828c809b013402881de841308240ef412d8b4a2a1c71b812d097d1be6251850084bf097c126802a8a9315644f3825f005504de0e4813684c7105c1314137826e317225fc52b0bea15242f584be8b6316c445346f79a420842378c2f701f91b6600c80a08d9717dc24b85f0882f04fc20b43b78932072409b83b70981025e04b81de897f177425f441980aa2f6a10dc21b0a9d105e097802a863b140418e871d082e106444d458d87a617c224fc49f0b191b0610f8d348d23040c0a1468d954230aa331c5a11bdd18fe27289c68c3f139474d45b98b72031a308c2f5018d183628c8e2506d9181e05f80c5044118163028607085610a458d4607990210bc58e4605963e32442168c828c0716f4063406780ce07721a0c0c706823b2209ec13d14e9178e14785e3051517fe147828b0092178e0748e0e8013309400444b18b8e0d046ff80c6822303140fb81f30222171c22381da80470d643c2400980120d9c01142158a0e0ce2011c5e309a618340118941096208522f1cbb90bc517ee07180a28bc7008c4a48cd51169005e00b8a968947005c2514113802e044a2eec0171009092600b8248826f005c09b40ef802e03ba2edc017140d176600b86908baf005c3ed4263802e098a1dcc01707710f4e00b83d28b8f005c37c45c5802e1bc22c6c017196d12ce00b84b285f3005c17c4581802e18fa2b7c0171ae1157e00b8db480eb005c03a454f802e2e922a2c0170ead148e00b8b0289fb005c5aa44fb802e31c226cc01718e512be00b8dae895b005c6f144ab802e2fea104c0170411123e00b898284cf005c1334489802e220a157c017055d10c600b87068823005c41343b1802e328a1cfc01717410e5e00b8766869f005c3314341802e1dda129c01704a5031e00b80c68057005c01541c9802e334a011cbb9042a00240e4891312320d5c3f78341002e279424285a10b6a207c1b585af0cc6008c227434186820d743d14341921a0e9c26c8dde839307241cb8214867f1d4c59880208393085419f8341042a0e7c1a783b10ffa22040e48801151d07261cf81c88763203426c8be6873f002410a8357802e0dac3a1434f842a00242fc89fd067e0d3c0e483418f6a16cc3be87b083930cfc1a085cb0ffa046c0fe84af0392123c248819f0a06254a1a0c4d917aa18241d385d906821fca1a7c0170bf21d4c1b583570042134c28b821717f50cfe00b82150012256c19f834f0f5d0e5e004835d802e0d3e2da84ed06d61c1c72b80c6867f13641a74215842a251c4a0890f06ba0cfc1cb84ef0f550e5e6a887f486bb1cfc00b8215128e25044a4857300120e5c43b8e4d199220fc11f835d04da0bd41b58727018e16f44a1435d86ba25221cbc2151292251c4a08573001217e4049835d8c160c462698310842b2ee410a4359823e046c3c943138a6a3072187c315068e2cfa10ac017042a244c48c831311562b0c2fe8b22842b005c10a800906d60abc608421586220854269835912262464189830e86b313b41ac87fd1aa21ed21acc4ed09a60d6438c872886b31fdc6a887ae860b2b34617823f022a09b438b8b64842b005c004836b060a085415786f908d616ec0568724860b002437d82150622134c18285cb1b92254a188c51308ce1b02182c3110a9e37244a84215802e256c45c8df91585024e66d8e810e49005628187e50a090026004801506ba005c1ac8015060a168400485b502fa2d542d98411165e122410a80931a6629f434781de860b0054004835d002e0d6400a80090b5e12742da817d0b6606bc46a8b55175e339c10a8a7d02b6060c1824359802a00241ac835d8b6619721acc009029f12740a743578bf22cc2179c03d0a09044600b80c51c4a1be200acbb9002a002408888c11d62067c36f411185e60444193c4d30949044638c8110862315cc187c6050bae17f462988b2861b259c179c5810eea129212bc0170b7a2d52088c941062200565dc88f7002a23fc2d9877d11f1005647f811118822292004c2570012005417989410b4217cc60a832685e7095c2f98009002a168460a8cdb06ae0d641798491061e392424885b3108a208c1868c64861f16cc43e885d0b5e0c3c63384ea86b321ec18685af14b90d5e47b88f510d216cc24888f90a3e2c3445242578012005412b880112922a942564355833e0a541ae434f99aa22e212bc34f002a002412b89e506aa0d5c1798485149e005c24884850b42) (ReplayFast.packedGroup 6 0xb412a82c501760a9413a811b097e04bc1018518858b04bc01685f9058a0bfe3a9879e858b04bc01684bf02721e52097c2c5005b17e40168315025e127437f85f0825f00b418a83470bf20bfc097827706d610da13bc23b177a141c1e6412f8bf204e43058349068e00b418a82ff066204bc541838f1b8a16bc13b85c90a320024005878d0e9e17143a2877a84ef16bc541800b04ed0bfe01683150bf202ec125825d065a14cc68a82ff037210de3cf85c9086d0cb601680bb04b6092c18a8347027217e418985230bd61644450860685ff1284691402d8272191c1b680bd03ee325c319860b0692309409c836d03ee1b7c32383470bf217ec01685af00120ef42e2808305520cc419685070e060eec13a8539008a1cf42e9828c85532bdc59e80048107202440588110eb63132016c5fb0c160d243198c2502720db40fb86df017a0d1c18386e70106045419885070f1e1dbc32682a917f200b42b3892a81070bfc29b88190106262a319c13906da07e412e8a830f2a2a042f586078e721342131c32d04aa17e42d3826319d6014c1e542398dd608e221bc4310a31046e30383970c660a32041c11b000a1e3c04184368dcf1f5c3dc87d10f821b9c3e642ff90761fc448d82ff124919364088929131a193448245fb9bd617ec6d080a51d8e0a323cfc2030b9214623cdc98d1022241460b88e08f2b16fc062836c84ef09dc29b89291256246c31389248a6f2fe429b83728edf206448587d70ede24ba3c7c83b106a1e443ee864d10a51dbe3268992837707dc0dd45378f1e1e4220bc0450d810b162ce8c14806700cc16243b38766105a1cac3950edd106e0d786090052007420d412f892a17e4196812f027e14da3c9ce550f3908ee37b823b079b2ca41e6853385563ae210ec53304391e3e0fe87dc8ecf30ac1de45758aea1d9a3c6c0f1060d1e1e18a825501fa0a9c17a8eb90b711dee3bd87d70f4e1e44175848118d91d5e4088d5112511cf63ab873c8f0b20643eb898b17e2264a3bec7d717f21e9a3bdc7cd074a1f023b3cd51125d1d0e12e8a810bda0cda37dc04919c62224707466b8a22317a1bfc3170cd5019e18c806706fe2f8c05080bd037919ae13a85e28b8b171433589808d8309d4147466b87420e944b845c587460e944b545618ace1f5a240c4810e8514c61db8862890f26246048902890315e42bb87ca886f24044b6864d1235104e2fc827100ee03a411c437f862a1224172837e876f02f4183437f8bda0b5c244434383da2f02197c5ef173d0b5e2098cc484ef25dc4ce89a10c4e262a10fc3a70f8104e610f83430d8209c409c8c5709da0a0c74d833b066629246ea42719d3a383c022833a84730b5c16f859d0471087e1a182710cd60dfc10f8c570b8a161a138c3010df60d0c1388c5706fe083c3b38277066a17bc18c831709a20d0c1d883d9086d09de13886fb00a20d0c62b837f041e1d9c12583d30ac210da138c32f06860cd436086fb06320ec41bd82770a6214643ba871104e10cbe37d832f04ba0dec3bd848706861bec1bd86c104ba0edc28c848109f90ede00483b70eeb119c246466b866617bc19d837f0cd605cc2b0c56109a11bee37d87748eef21542ba885a8ac317e41498051065e092c24f856105211dd61a187748edf1dbc268477586660a3c18b82748edf05e4264476782e631ec0ad4765896e32e23abcbed06891cf63ab873d080a0fe41ff8ab48eb71e1c26b84db1011127e57f849f00551d5e39e875707f60fcc568475795761004657444b88962cbc1a24755804e0f0a3a2cbf714be2aea39ec73d0e8a0fd41fb8ad28e8b2b3c1fe8cca87d70fac54545c58496171413a47438fae15d43e6469589121a520b4cc3902d22e023a0c59d15f10fae61983eb186d1cfe1a280088e7b32c46558403156d1cee02983c28cd70ccc18b866a8e07009c00e8142886f09d41484345886e0d121dbc3b70e06100c1fa8aa28e072abc1fb8c848d2b105c19a458d847e1b521dbcc9915520ff464141b7804e06da1aec5b50b6613b41ae8e5f06da114c34a858c876b035c036431b86c217c2057c5a5076a390c05783b6854b0c6c15286f786ca3ae41e6460b864e182a2a8c39b16c114ae54884d087771bdc0a143598b7e119c303851880470d6401187de84c7169c29587030aa20eec131473988da2f42119c5ef04650df618a837c8cc7036c331406183ee018239ac027110d1b1e0f586c68773006c1dc400d83ce0032398c403112d1cae2ce8ea28cc71164703426784ce198a229c4ed06da07e46ea42738132014c229423d84e608f21b0c5ef06c2140a1c7c38f00a60f12394c3a507461eda243c5f9090e324c238472789da1292119c317082e08cc244434b868e12241a5460b8262182a256c21910522ce210ec27304390d2e256802506951c8e2de85c68df70d0c2e2c5bd0b890df61a3837d14e90876152823c833b08740ce44bf85ee168c25f8ea08dd70a8c14644bf999a095425f414b86c207dc0a583348c13198c12d824b0c11198e199833b02761222304c05709120cd22c6c1f9099d15c610785188adb01440154215862e085217fc08305fd153e33185b50606153c40f44d587362e12096c3b5025904c6612832709aa04c42b685fd09ab04c42bb85790ae2163426a897b173626122c6c1310b1a15e42b88cd511c5)) (q (ReplayFast.packedGroup 6 0xcae18a892b005a227c195813d827a0dca195c81511ca00b444f8eb1033e068c4c786f5169a261a18dcb6d0dd22d9209ec1fb02790c66407898706320d5c2d1880f120e0c6c3a98c15113e0cac109813c8657261c72c8d0e8637203c4c3881506262d344834319902a00b444f8ac711c90c5e1d1896084e309c461788e4862b1c4c18a881511ca00b444f8c3f0fa10c561898315130e1a34472431591ca0c5462287d0851317d4144431589da3a6a189c02d113d04960278ce3088a234c6c0812502660ef42a28e44861f1d4c712430d896e232a17fc263113106d607c84f90d8d049e137882082230c3417f834c8183169c294881d054e06d409380c102210bfe45f802d10fe311461784e7128d099611f8a8284a30994128802a85e317c4681810f0abd0b5e02f807f08ba35f20efc1df03b6040c70a404d845a2e6c16b804d042e082c2c082aa85af08b401682688413045410442cd819e2b72162c457085236fa156c0310c850aa600c8754854b39a43c841c99866118461d413789e604dc0e4854c8147028c3c842898b32185213bc39b047e06d2051c7b9028a2aac0518b070f1509ce247844e84e3261c08f881484df214408f87dc84c7228c2b3889e84c3376c6a5425d84d208b471a425b84b60d0c5b8425b83d207ac5c7413d8ab6343a09dc13b027a06f204cc2a704de026404a8239073e3ae404140fd847e03f212acde11bd1093e20382950b2903f669680fc849717dc24b86ff063508f628f82410a8108ee075848c847314d416b40638932018a10ec02d16b1085606d8682835b06fc0d641b7836e226a0ddc48f0df1052e29485990b62165209fc1ad0f1104f636c81348277086464b4135843212b4412412f80920efa095c4d50c7d049e15382f0822714745c341118e56013c13740f383da21c205dc091162d02de548873e812f1f1420487b8810716ec0634057816e0ccc1278694805b310c0418315005a17e4650809701e6044412a821d00ae02ea088c5f9005a020c18a8ca1012e03cc304836b022202ec13084b300ae08f42de85c906c6171c0ed82af160904460418315005a0ec42db8bd2812f1b7c04b85f901060c5424e8111005903ce04b81131b8a00b40938c9f0bf2020c18a8ca104aa08743058787012e04e42d985bd0a560dac063861114aa17ac1e98ae5009600240798ad7090215d419640f38dee0a54196812b0b0603cc61189a282570cb4374812a824f020c18a85f9005a025c2db8276822717e40168083062a025c65080bb04aa0ec42db8d1509420446377852a812f00b409380839886020c04b8135005a04e42fc845319420d2a04bc083068e044a041c139027a020c09c802d0b660db40f9813e8107025c08a802d0c1604e42fc85b3184a16dc1b681f3017a07dc0978111010504be12e812e810704ec0414097812e044e634802d027216cc1b681f9076e07dc0898319065e0f642b183b10515044e01685f9066e092c12d8112812f04e404b813d8dbe07dc1b64097805a04e42fc85b3184a16dc1b681f303ee02f404b8331022204f409fca550c1904f609c860b022a1dbc097878f17f2020a088c1110c2904ee29b876e825f00b438c8b43192e32e204bc13906da07e40fb802d0bf2025c125825b0656044e089849e812f04e41b681f903ee07cc01685b7184a16cc30585f9067217bc1978dd507b2158c2698489025e327c52a80970f3608e41738371025504be1db828d083201dc5a181d7010614dc3c2412b9236249c628892c810720ec49488ef1d5e24b2016c02d0bf227f4016813f025e020c18a85f90e221e7c19a813d027604aa09fc12f01060c5401685f9027e095418785a9017637140a581bb042a1c0c1dd85390be2127413941bb8296125467385f1054a14e434584cc8297180415386f6827f020c18a85f9027e0d1c1be833506263074372817d047504fe01685f91d0204e41ac412f93aa00b2095c2030b7e1464004847108da34341a24083805a17e44fe802d027217e4740879480cf1bec146402d810600b40338a750256341c12d824b062a2d1430485f906d6056c1e98ad480cf020c016806718d204ec59f8255081e0dfa033c5f901061854033812f04ba16ac2da85cd0b8d04be0168083027217e419d8333027604ac18b82750356191c30a812f03b5019e04185f9005a106c30a85bb0b3a162403385c70422129409d8a610cd504be5be8b670511019e19a833b04b6019a041c02d0106341c12d824b025e128c12e8a75062a17e409f85f102960eec1ca85388297096c18a85f915f60b3209fc12f005a020c683825b04960c542fc86950dca05f2097c02d0106341c1258a7504b60f4c18a8b3f0dee17e415685f0823717142e54083805a020c59f8c6904aa046c0168083167e0c5c2f78c6904aa1b042098a49031a375208dce03027e0dfa041c02d0272046c2d78083093a052c2828baf0dc61342041c11b184a16bc097802d010604e42fc835d0776141c12d84168107046c3058c43025e309400485c5077a06ec09c835d06da191c04180bd01460aa2097c02d0bf209743a184f10b3e2a0402989e70bda0ecc1e5411b82720db405e802d1c4a2c641388530805b17e4016812f05fe0b141a3802d062a095405d8dc5025e17e408d849d04c613442f8871b0d16085429c432d8eae1f3208dc139068e) (ReplayFast.packedGroup 6 0x4c0118bd905922a2c06b81d1176e05c4619845900be00045018c3b0c2a07ac1708c31009e39442248b67014200cc61682cf0c5e2b7461442e18026008c5ec81d516960b245458161170207c4018817108de0fac619845914e210a41a782cd88d630d2164ce23002505c6009815d00ee004c0118bd9140605c433c8b4a82e32a2c0b0816f001a2e02032c0011b9d004e1668b8100462f640098c3902d2058c5458d0d1695004e0098c3102e20b345c0802317b205740008a03045a2a2c0b08b4b06f61d2c0168065061a1854012810505de0d9416482aa859b008c5ec81f102ba00040ad8e1d00322d2c16684c5187205bc7078a8a859b2c240118bd903e2057470e8b4b006e1bbc5db81c502e2056c00c846f000230cc1668c350c8a383c1f542cd80462f642358396856311ac5b5429f82020c32123c0d108f2021a0b8c15d0002161a009c013008f0fd461e40139612004c545842f0076059c5384013961205c40238045180e2d2c61e853d085e00ec0b382470cee1a741d58013075d091e21780d10d6a11da0b8c15d0002383a0b3c45b1875004e009811d048d008e0118b8102be2d2c0b88a8b0002059c5268c38807300e434c4211885e163a011c15d0dde008a0b6c50f1869008e0b88a8b02ba08445a5816d18722d2c000822d03f63a7403b802d03ae30f46038c310a7a00fc2628c3303920e0c1f1865700460eb2116c0490bc60a0c2c3421182ba05c454580011bb905c60fd806902e219ec61c84c5042108560168144842301a40fd817118720724619816b169619ec08080d302ba00b41868c3118d600d42e78656828f00b40a340e1993a021a06fc50b176d03260b98b4a816b00b40a4408b88ae30d2037cd790679018623b8cf1067900e6351833c800330ec0008c3300c22c2401c8bd901ce01bc1a58c3480df039c545802f064230dc22d833b14e203b461680e7151601e402f8321186e116c19d80c9017e02f4213842f01be30c4614838b05c2107c2bf806f0d1236246e3862f1b86192c50a81eb170205745398bb680df0adc170805f053e2e0c1118c070abe0c6416681eb03da2edc0848b80807301e402f8321186e116c19d80c903ce00e410a8d7d00de2a2c0748c2d0b8630f201cc321186e116c19d80b5151603a461682e118520d1c35a86b31af218e401c8d83186900e61908c370192164c06f8039180e08b468982b105660d8c070808a81bf109c2178ae9071630c205ac1e7064230dc22d833b019202fc03786b50d9211dc213842b085e30d46188509114d01be03481fb067602f43178a1502ba0c5a030c0e301be0a42019ca8b0066301a000c321186e30ec22d800100c230d41c8806f1612037c0718a8b185a0b841a38c290d6a2ba43178441016901be61d8321186e116c108863b0c8218bc35c8347185a03b4074806f1515084661d800100c230d41c88211151603a40738c2d17b20b846148ae90b26109c68880390dc2301c5a58e33045a15b2108c321186e116c1a48c2d01da08421a4c33b068e1ad418cc62f137108460308c3501660c8461b845b06760324037862b0c6a1b1435c867e81c3070c5db406f97b200bc034833b01c101861908c3708b60cec03786b50d6618bc357863900c230b407180ed01d22c245ec8a8b005e038650a81a90691018619d8321186e280c1708c2901c22c242158039180e08b40308c3100aa26e454580e704220c645ec40618816188c27b84f9037e01845db4211817e0e2401583dd0aba0842070c33b01be03845458bd914b62b7c0ae867b1b8a2d2a05ac0b5186101be19d8321186e032423b842b1612038c1a68c2c80030c8461b8c3b08b60cec0378b0901be038c0708c2d069a2a2c5ec8321186e0cec064800102e20d2633d800d898a30e2000c0590d6a1ac4317800d000201b21a3c33b06420d3461b406f864230dc61d845b0676032403c806f1702016c0f6834680df0c8461b8c3b08b60cec06480bf06922f640738efd151630b4017806f0c6a1ae41a6cedd18790d2e545802f064230dc22d833b1d050d1e3678df10d6213dc23b842708560d1a1a4c1fb0642131428a433b864230dc19d8c39068b0ffc61e433b864230dc05f8a03067630f420183f5151630c407480df01ce0e246168b0917b20f7426284c31876170c0f38b8100b60d241708c2915220d7c1a24349864230dc22d8079019218946f88427085613dc1a3cced18690d161708c290b6e17a21a1c1c718fa08a219dc321067330dc619833787d230f2199c3fd18790cbe5458c33065b0fc461e432b880a30f2190c0f115590c663708b4a862f2f64545867b02d638745a5431593ae18520eec35503b90c4e0d884ba8233008c3d587f5023221da138c1610225030e016889f184a030c138427789360922136c7ff04ee2ae2061c313062a24ac195890704da263c0d8831713422fe442b837303f60f5c061431784da263c1958907062a24ac18c8b9b10ae265c120837303f61c7c6bb426d864209b44b9832d132e0cbc4d083190eba0c8c2ef83170a850cbe1368973065a265c19786150bee261c2488e6d189d0cbe18a892b17f2215c2ce8c51133d0cb618a892b0bea2e6c4d08bf91b3e215a136c31512560cb44d08bf910ae0dcc1b881fb05ce2d9455e826c865b0c8418c8b9b13fa1b742428997130e1b5c3ae8e590651)))) (q (q (q (ReplayFast.packedGroup 6 0x30cc0898c3711a62c240298c35015e032208cc0b31871014e0898c37011630cc0928c3902522a2c1f78125022630dc0948a8b071610e4710800311a62c240298013142a18ac3188d690d36051c25383c5150604641298148828f049461c801309b904a61c584391c4233846718c9b0e0204a412f8a828227022c0894133805a1aaa089c12508de2e5c28a408b81162a2c057c0530002383c0ba813300061c24167408b81162c240998053024a000c0098a0300d202bc61b82cf096a051c2138e4302260acc10e828e828f11940298001059102be0458b09005e01a409981251872004c2008a150c6a1ae4057842b186a11a40b38ebd0b8211bc1c48001187a3b7461680c70ae20c1c124828e815f004c0928c390802285431a86b90196059c23b408b824a30e4001801311a630dc0578a8b01ae1004130808a815f000c4698c3700a604cc00082fd024a30e470782cf015e0d140044133824a000c00980f50202040c5c08bb703d204cc58488d302a6198435c808b1516343428a408b8006234c61b800105fa049461c80d70802022a099c1011702040c5db81e901ea049461c801302a635bc68486710c620a845ec8d0d15160cac50a4125824a000c27684c50e120852092c001149a2a2c6198125186e0fac22c80d701f630c425b8133084e11dc18b86b4826703ec61880d70006004c00086a719362c241c58a15186a18d4215857a824b049461884ed0006234c58484b700a630ec2888bd900261d94348814308722edc7198c35038613e43c441258a222f640008a4d1516034c0e48c3300260f9401a83c700d903ee001801305da34146ed8dbe800703ec0018b0903aa146c0098125186203ec61b8003161207545ec81d3176e078c0df80db040219c43178d051516000452640fb824a30c40018b0903aa2f640e98bb703c606fc00980fb1516034c0a340fb80062c240e98bb7009606fc0008a03026611947078175170203ec0508753091903ee07d843d186a30ec27c845f0d8d04ce14080031612012c0008e0f02ea133a092c003161207545ec81d3176e078c02581bf000204cc22282e102c6049454541638026280c06982010ce219cc3178163180e392c61681738b0a18520b1cd811d960b2c6168c29039229a2099c0031612075400081331516063428d413380062c240ea8bd903a62edc0f18013037e30dc06d82010ce218bc0998dca8117109c220808b08ed04ce61b803b880630f2001c1bf007630c40018a8b02662f640b18bb7020605cc61b81cf07d610041c48c390d1e099c276830c839f032c0098a15069218c20b9c13317b2000c545803b1862014c0008a0302e630e425b861508860d2a0b9c1bf002600040e782e118660fbc50a81730c610b8623282c99b522e6c24641cf805e032c21380870c7a05ce61d86731abd058e099808116b904ce001803b1862014c0df81cf176e04cc0b9400d986e2a2c200800d07d504ce00981e9026630ec74486590cca38b427b84f919c230d2099c0fb03d2004c3428c37151600bc06580130c6e18ac5e68087142a30d4213840107162dcc61c40038592000c01d8c31000206340fd8514800700ec6188163170206fc00982e11a1a2f64286866f0c7219c46b781e519c604cc00081530006021c213834b877a2e6c3ba42e181a2033461b8bd90426338a01dc03b0196033454582c99a1a2f6201dc03b187206fc009800118762934545870b186e14445ec81e7028f0804170867080770e6c01d8b8106960b240a38a8a85932edc00983fb142a18c433982a105910d2e01d8b81073606fc0e78bd9028e2a2c1ed8c3a828f18fc0a343498ce60d1e10081e7187500ee01d81bf06921aa431e83470c46021c6198c37084e10b461a8baf08ca00045018b3109190d260df80131a1219cc744850d176e073c5ec43479b0a30ea19dca1501962c9208cc10102060462038ca8b002601c2190c6a31ad20f3c008815282e705cc5c043198afa3a220a3c101008a05d40a343179516004c73742ed8002109c21782fd1611046608c8b8085c318bc32f8c3c85ab072432b42d397ca06a20c6c18d0459008e1968022859f00b475f42c982e62f62110ce891701082e1058e6b0f99082e2b4856082e3360c619416f9cf2137a0b4c2bb0225058e0ba8ce282333a245db40c981522a2a059c3ed187902a61f78023870e11746d68a148027008c5ec80a91516004c61c816902de0322009c02317b2004c2888c368153004c61b802317b214440098c3702ba338c05981190982011401680a8823302cc61c8013186e05743a68b4b005a046426d860f155502ce0118bd918720574000820b01662d2c0b18b811c1e00640ad40b3802630dc0ae874c815305140a08107097100ce2888c3880270b240b88c3308b2004c237802317b205740008a03062e088417782cf07d602a4170815d00020b240118bd9062e088416780a901660dbc501801305de05c461982b30c2a0b541698c2d05da00ca18bc01302ba01dc0118bd903e22e04164801302ba2a2c0b4816116960d6c6b58a5509ca0512167c2c902e230cc22c801308de008c5ec8a0305de2a2c1f580d7059e0b862118399084e013c23b8c310d021ad2167ca0300260b241778a8b01ae0dbc0b88c3308b2017c16a8615180e0b3c16982e085df0a8c66d8da085c330b469d8c288593) (ReplayFast.packedGroup 6 0x440378c3901fe00340688003169600dc070400d87ce003461940ff80de30e461b80d100062d2c01b8013186a10ac043863b0ca6048c1a280110026000c5a58037186e30e461a842b01fe2a2c02484a701021914619838907860efc2d2844e81ff100419d406f986e03440018b4b006e004c0378a8b01fe30d45da8bcc81ff001c008406f802230dc0018b4b000234fc1168bd903022e0409480d1006e051a008cc37002630c43858a8b00220f7c1f98c33028630e2008cc371862004c3858a8b00062d2c0088c3900de050c619406f8c4601bc31d40118c4618ec32980d109521e94008821080cb30dc0688003169600dc009810d1872019461883f30952188c108863b002203fa032c10d1872170461b8003169600dc0328c350856115c1a2824680cb01941c4810d1872170461b8003169600dc009800d1876116c1238ebd084e2a2c67680490e91019661b85c1021a30e4619845900062d2c01b813317b2004c2678ebd151605ec032413381a2004c53683490d6d04362e08c3701a2000c5a58037000204340a18c33026630c469f822d000e2f640c08c351702051e21582290afa021a099c4590265050e0688003169600dc00984c518762e0408380f70cb218e43288623010e048c6188427094e012472e4133885e0f7c123410d986e000c5a5803700262a2c3858c31021a0cec2158129800e30d2086cc3700262a2c3858c3101a20fac0068c3518762f3431d8d6f020f000c5a58013098a015a080c51102022f6202ec107000629fc000804f08820e2c1e286a71afe01742d381af04a215142a5405d905a0172083c441009e0e2c5b940078716000c5a580130002001c00684c518762e040f681890cb2342431c8631142a2a2c0248d3f045a2f642748c590dc1001e0038c37087202bc2888bd8800f00040038a8b021a13a4116400781a2041c6198003169600dc009800700da35943168639187604a45db81eb038a1fac04384f7084e2b6a097c0031696071c0e741299866041c068801300062d2c01b806d08b218ac35183cf002204a45c081f5000211ac06341298026001c092cd090227055461d410d96022c24083838b186611640018b4b0002012470783bf084e043461c84cf02f62f643708db70cc504360018b4b002634fc0c08bd917021b840f283210c6d041e1c5846f1866000c5a5800107ce0fac61c80490fc234fc11684e9077e2c245ec8181084e1b845c0863b01e735bc114400d965e0e2c0018b4b0026000461d800d176e1d440838427087210fc2208049186e2c247078037038a03440868087078618ec2a48d6f02ae0882006c38b165e000c0008a03022633b45d78b1509ee14bc178800d186e18645f78766801b000c5a5801308de116c00680f31701003600184c5001a29fc0974113965e11a41c58003084e10e421f84411612005c5c084c5001a042453f80490a920f0a00bc0031696004c00081ed0312196400b86390dc22f62083ca8b00062d2c0188013176e1d442138439088230dc0068b0901a22e040e28319010d04160f2800316960334009834281f7000c5a5843d01f62c2431e80cd038e19cc08040b584522e02057c4630002280c05781051516123461d80b51612010c3a980a0820b30cc0018b4b00d2034c064862b0c621a8c3398101037e071c58488d3186231ac16a410180260d1a064c00315be2d2a057cc3303f6000c5a58013176e03e40e081e3015e2a2c01880d3020219c4337862f0cca01b40d380c918d504060fd8c33015e2a2c069800316962edc0f181c100260802057cbb70006000461d80af1612010c0ec809e81f7000c5a58427087a1b8458440d9871601243bc40c989ee338205cc6870c9d02d62318001016a005c5ec40b580062d2c009800103ce03340e382010ce215bc6b781f503122e02057c003169600dc03c846100be004c07c81eb038a022c61c851117b2033415081871d2219bc1598665034e366c27b8353052e337c1728c288117000c5a580f908c2004c36384f719c230c4038cd8518361e92031c0011876000c5a5801301de119c5ec85db01b2079c5db81c109f2080470d88dc80af362c5c0405380920efc1e185a514061852025c00118b5009e6828ddb0589000e0458c33004e2e0408080530006280c02b863f098e29240254057811630cc029812500060e4c25c813280971774147402780a630c4009804b02062edc02b8027151600d43698070804f012c013812500a6041c25c8003042a061428a40278096015c0828027003200940458c331406339424f85270011015e0298c31024a30e4028c3f91879012e0298c31024a30e4001804b07f6015a025c14d00a6000c0288bb70172012c02bc0b51515012e5ec80531862049461c80030026000403480af033618c433982a11612012c11b82fd02860504031823300ad02e60288bb7024a30e400180131d12198468486c30c62137425380b91516061410a40b98006004c0008a15161208dc17e8a551d8101460298c31024a000c61d80c906f202e459b8051030a2a2c0898c3708b603ea089c08b1866000423280168193049461c80531862000c0098bd9016a2a2c01a860b05a502d6022863f016901460a2814300a2341a057c0350351022e1e481c9024a30e40298c3107c2004c32b86a90d36182c2704053824a30e400180130116)) (q (ReplayFast.packedGroup 6 0x3c501844500062d2c61d81e7002e00e45458d81061e134c1c6805d80ea0a2a007c0031696005c584800f0a8d00e601881a91b261daa00bc003169606fc0e388d3161100460018b4b038e0032003c007002230ea003c0071612005c5ec80031696071c00680fb015d004600b8bd903ce001c5848003169603340088013098a0d0c5c04007807210f461b801717b230ec0038c330022041c33086cd0469001e01c843d186e001c61883df08b2005c5ec80db084e018201cc01717b2017461b80db000e30c40098c3b03ce018c10081bf05462a2c68280390c55018e01c866c80bb005c5ec8a0308c602bc1c88062802f00442888c37000e30c40088013007218ac6828a8b0326005a01cc007186200443518d69067a30cc0838c3a802f005c012c0771611005e0038c310022005c6198511186e0344217833d08b20f7c6794017802213145c08c3b08d2001c6188003169600940e28511176e30dc2178016804b00342888010803f055433086ad0cad001e008805d000e2c22008c003003e2c2400880430072009461884410219009603281bf00720e442348025176e30ec0f58003169603e400f8b091872004c25487a50c9e195433e86c3034e13dc20e843d186e0fcc26e4065803e2c240088043187600945db8c3900062d2c0098001013e10f42208c3718620fcc25484dd08b60fcc0218001013e109c0018b4b01f2004c35e86bb0d7e19446b486b50f4a265423b81c1170203745ec847f185900e600f8b090022010c61c8003169600046198065013e109c21e8441186e00e46184065987630e46198003169600945db80f9003e2c2400981bf00e201746184011987600945db801f161230e42038a8b002230dc0328c3307de01bc0df808a80df000c5a5801311a6182c61884a902de361201cc0391a9d0096012851280232a2c06b8010804b007c58480011406118c21e8025037e027c6fb801d1026107a012c02509fe007c5848c3b087a30e403788d503de0a8c4698bd915160f6c618406f800215ba012c01f161230ec21e84631872000c5a58013115e33b420e8c3118660e0425483e10829007e0128bd9003e30ea012c407004a01bc61d40259872000c5a58013010e009461884a90a2602145c084af176e02e404440258722000c5a58a0301b20124086800d165e29fc21f81c51c762edc2a48527004a043c24f40878006021c61880d90a25021e6198c390196021c5c040cb9872000c5a58013000205ec70780491862130475940879866000c5a58c3b132a342c6c2408582f630e40018b4b002600045018b2f1c1e3a742638049168612f461884a90f561ef41f98729010a30da00fc40700de000c5a580371872004c0008a03019a079c0e38493001a080421380d90ce230c46bc8d85003e30ca042c43b0c2901be54580cb0021007e1c88469003e1232032ca03072211a4031ce9f003f370430a4011987230d40018b4b151600c40098011186e100403686310d360b3400f8ba91861007e61c8011186e2a2c200845b0026000c5a5803100da18d435c8477084e18ac6b489951702000445384f7018e000c5a581f103ea037c5ec401188de30e40018b4b151600c40098011084e10f421c84c1090a2c2461883fb095201b40888c0d0f5618b4318819d0cea1a6c48783af09c60bac00f40119872000c5a58a8b0062004c03586310d3600445d88c308023118c001838b19c2388456480111b822bd429483bc8023000430c400f801a000c5a58037187a018c54580cb051e003c0088405084e30e404384730201018e0068ce305660034032828300c630b2032c4670566000c5a5801300020a2c06385d114963894106836f084e081c5ec401180aa003c1f88405186630e41c48b72801f003c545800d050630b40678003169600dc0088637010a0acc031c2b718521d8401dc06318690046008800d08ce00042ed401180220964004401180062d2c33e86a3001a003c5458283185a033c671823f006e0044213808700062d2c01b8bb701f2004c31d8653024218f433982a117b205ec32d825b03490046016823108ce338c02a823b04aa167c1268137077e2bd41c481711869003e0068013000201a40658a150db618c415986731b4630b403a85d1060e07841b7820f03fe2f62006c00f151630dc01d800f1516000c5a5800d01ee2e0461b80370026000419d842b186a04bc1588bd8801f003c0018b4b001a03dc5c08065186e30f40008283185a170c74e811103020ffc61c400f80062d2c00680f7170203e45db81f50022019461b8001180e0a3c00782b3057630b4183836f00062d2c00985ff02f62f64103842b02d9003e61e828f180e000c5a5800d01ee2e04007801100ca30dc06880370026021431d86770d7e090c12281170bfe060461c83ff022215cc271400d802230dc0018b4b006e004c0378c3901fe0e2c00680e115160cec50a84270c5a194409184a70a4a0a3a070cc37002201bc61c80ff001a0194001804901c22cbc088810d087e29fc71d8559187a0a0c2e18c2c821b0e2c3a48cec81c330dc008806f187203fc0068003169600dc00980e10246195436184dc81c330dc07f80110716038421384a7187a2b8c08685c3185a11ac20f82831505043661b8c3308b200440378c3901fe0034068801308fa1ad435f813109c1038661b8c3308b2) (ReplayFast.packedGroup 6 0x2d2c0098c31007e0e141f9842909520ea434f869b187a04c426f4017802230dc0078bd9000e004c0c98d3f00ee30c4302844d008e1ea2008c00f17b21444006800f17b2000c501805119d20124671838902f629fc1df8e3b088633fc4f38dd5093d00360078bd9000e30d40018b4b002630cc22e8011002e06fc006801902f6338c61885111872356435286510f4a03d4718401998662a2c1968003169600c40038c351866004c6fd400d9866001c61a80031696004c61b83391b061ab431a800d151600c41da400d802e003c5ec8213037e00340124017803230dc6198007186a280c00b82ef1612034421583371d19005e00c8c37000e30d4619845d15160fac00b4019802230cc0078bd9000e30d40018b4b0026144461c8c3b003205ec54580a907de2c246c188d30d5230c434d8ba88033003c5ec81f1000e30d40018b4b0026056c3778a7f02fa042c5db833509f204fa00bc00f17b2001c61a80031696004c01880d7004e01b461886350d7211dc213842b10c22c22008c0170022000c5a58b8101ee001c61a8c33070e117402f800f17b201fc00f8d8300461964357863914ae103427b857f187613e45db8019037e07445848037011a186c159822305320aac6144019801e2f640f781b9003233ec08c40239702000c5a580f70026044a00fc003169603dc00981250d51005e5c08c33000e30d40018b4b00262a2c018832f0046360a008c00316962e040038c35186611740098427002230dc00b8c31085a2c2400f8a8b18d600fc32b80238d521ab4684863516b6062200fc003169603dc0038c3508ba003c5ec801300860a8c4178cf9037e2edc61c81e907c21e94190864e802f30cc0078bd9002e2c2400f8a8b1a7e133a00fc007186a004c01140179702004461b8007186a30cc22e800f17b2000c5a580131406234c0e88bb703d2005c616801f151600c406a803307de01b4190862a803f34fc1c6828a802f013c0b94011884e001c61a800f17b210ac2148b091862013c430882f037e2edc0f48003169603dc0038c350022196433281a709f230ea008c1e900062d2c0098188801f000c5a58013000230ec0f3800f186e004406d8b09002e30c400f84270d4e06fc10086711ade00ac02e80568057003c0088b09002e30c4000801f084e013c05083890da20f0200fc00f00222c240fd801f00b601645c08a8b00ee060428a401f9876003c61b80db000e30d422f81e700fe000c5a58013003e35f46e18e911b1206fc0e08bb70056017401d402b801e005c6188c3701b6001c61a8c3b08be079c03f80031696004c1c4802b007735cc5c0402b8002003c0088b09002e30c4027809d056604240cc802b06a60d8c111829d1851007e00780111612005c618804f00060004501801f170200ec031805d801e00445848c37186601941f583e700ba01da032c007186a0e1c6bc800f0e8e30da031c3891d4a11b42ae80c7098a131c17c85f102b22bcc1cf822f063d00ee00780111612005c618804f187630dc06d81e7000e30d40018b4b0026000433886b50402081467e81bf03820ba404e8bb7185a0b1c1688109167606ec6ad8500803f003c61d8c3701b6079c009801f007635bc3388efe8077000c1148b4a803f000c5a58c3b001e30dc06d8007186a117c00f847b01e61ad200fc003169603dc61d800f186e036c0f3801305d208143388d6f02a9005e0078011161230ec61b8007186a117c0f380130852009c54580470736036c23b86b70ce608040df899a801f018c0078c311876001c61a80031696005c584842d0dc218ec31c8d6f00de041c619401780c6005c0078c3b03ce001c61a8003169600ec619801f05ae02146b7806518d500ee0318017000e30d40078c31070a000c5a5803f1876117c0f3807f002613140838b810cb2342402d80f70d5e192431086ed01a630b401d8a8a810b005c61d81e7000e30d400f869705ad01d6232861500e3111c0bb8b0480df005c0038c351876117c0f3807f00be007c6e1406594b202d200fc063001e30c40038c351876117c0018b4b002603340698b09151629645c08c3d01ee0f8c00f4063801e01466188003169630e425484c100a2183c030c60b129101760c08c38802f005c5c080398002185a00bc0b1000e30d40078c31070a000c5a5803f1876117c0f3807f002603dc1148bcf0cb21abc00b8a8b020a2c2401d8039185900ee0218223000e30d41418c07044e30a41638a9f0556109c2bf840c8073001c01d40179a1218c4064400f801e2e040018b4b045235bc3388017002600e4055850c807330ec0078b8100062d2c07b8007186a117c0f3807f0026280c5d186ed019a034c6168b091516010c0b9400f801e00e45458c3d080a0fc461c84c5186500e600b8007186a30ec22f8003169600e40da8bb68073338c0248007140607d4084803918660e24015885f098e231c1dc403999c6060461c80b3001f003c61c8039176e01740fa80611db22a2a030c007186a000c5a58013000200c4069806d0c561a8c063846502e101760018b4b00262e0402e8a8b0062034c528405d801e30e400080491c1100e60078c391876001c61a8003169613e428588dd1516199c6718d6f030202d2007c0171876079c0018b4b0026280c26980391516003c10080cd161211141c68d81061e0172007c66f0c72))) (q (q (ReplayFast.packedGroup 6 0x1f5460f8045833e06c44c8804a80830084018803f00561f54013804118f22d0c0614041805600c4013802117361f5c3dc839b1c1a010a010c021003a187c3d34021804204543e680310f721f041d38041003a1e9c018802d00422d8c015817d11361c72020cb110f89008601587d5003a1e9c10c80310f7207640cf80211d92010461287c1008a2f843e24045803a1e9c018803f005612740be871d063a226c246802905f5010600e87a7043207640cf80310f7200ac3ea8d770f8a2f840394021803a1e9c10c81d9033e2ce4040802b0faa1f3401887b9005a00343c88991008a35dc010802709a610d438284c1043d00c601f801d0f4e00ac016800d009a01043c889d50f9a1c94018404d805a00340368064807f00b4031800c805700fc01587cc807f16dc06185af0a760144016800d0fae00743d38c7f0daa1e4411f8741184a17643e080950c4e1ee2015c2650f3a00b4019401d807e01bc00e87d70056005402687b9090a026c05685b50fd1013601587d5009a1f3400a8c510f8901be02687cd005a00343c5806f0f722eac039cc250f8101be00e87d7002a1f145ab84d300da301436e87c080db00b408a8c2b1555013600e8b9b0fad00fe00e87d700561f5400a803f004e2e6c6a187cc807f00743eb85a1007e26c43e6403f80561f543c8802d001a1484120803f0e4a1e2c41583290a861f0408a8550807f1e44016800d00633924025401d80561f54016800d00621f34026803f0f220a94175801d057a1e2c3928044809b00c43e6802b0faa00540138d42807f00fc01685a9009a29dc555404d805a01b4006403f805a019400640318da201d2015c015005a00341b7803100de011401585b7009a2a0c11f8323061201cc01f404d809a030a015c5ad018601bc022802d001a00ac3788063847e018a015c015006200ac026c7b90f9a1dc43da402b8f22165c3dc8529150636c411f839b029600ac026878a80df00b4006806f0cb60a942ce823f0f2500c6018804b00f200543e2878b034600b46d3800c80f300c42d7804b005a00341b7831b007f1df43c84031806216bc3eb4031806200b401f807917f21e4404d8c7705ba0b9c1ba8a9a80f30a9c03acbf90f2100fe018803f025a1f3201fc03f005a14ec1528063001900fe01882a705ba08e411f802d001a09dc6304031805a00343c580310fae16dc061803f0f9a007436a80fd0f2100fe03a803f0f8100c603a87c10bee00b400687530f2200c465a87cc80eb1e2c016800d00ea1f34415879101fa2ae203ac02d001a047c136406f805a00f40064007822a001a036c3050f390196617879c80c72b343ce40618e2a051404d8a9a80bf182c01680a71cee01b4031873300be1bf403d8079039a072c08a81fd0de631bc3af876d00c9017e02f80610e1e018c399807900fa0afc3c18b9b0ee62cac032406180be018403783130efe017c3e486d10ee5018602f806080e30dac041406f80be01b63b489dd0ebe00b40538a7680bf00b42f9805e80c300b4030872080cb00b43904063805a3294390836700c32a24397405f814e185202ec3690275016e240804280b3274430a4057805a003a029ce5b1021014610587cf14c61f1a027cb7714f605845a0404b97720112023c02d06a101163d083110f31010e5dc860b0f6900fe29489f0801f003c451403d9cc62a0a015c2c1049e2e1200ec24105d60b0c19481c70aad0056612860b002a012c5dc802d007e16f424e850303ee0abc28c821b155600ac5dc803f0b7a005428181f7055e146410d80c701ce14040258361007a00b41a889d513a21d8c05b401582fa00fc2de85b7002a012c01581f706da031c021860b16fe092c37f8361007a2ee4016841f0bc22134014801d008a146410d8aab1d4e2742022c5f50c26039408d82db13a6284c4e18269084a049a01ec727009600fc01e8527005a0d843658144807b38cc016803f094a1c9c186804700960d840a08145008a17dc24b803d016d012e015814e808f1c9c719802d00561cb42828145036206aa01ec02d007e16dc252802b0a0607dc1b682af141a00f2021c0ed01e2146201fc727034100f644d81b309e61aaa01dc9b7007328dc1f28a30806f1e44410811d10a100ae01c84fb006e146401c8367007602f46ab803d0b6e00ac00a403d806e0d9c32e403b807213f201bc17d0a2e00e41b484b10a3213f40788d87031e04e46ab86ff06ce00ec53b86cb0b1600da01dc51916c606842db889a807300e42338518807303141b3821908d60bca01bcea9083d00ce566800c806314a4296402b836e00f2013c0970fa900963e2897909ae254a011c7b91c3e1e2a00fc179053d00665558706802f076c1eb80e500e1004e03b81de80230964060400f864e2192006c60b17721e5a003c09b03ba0b72001c78105fd00060038a8b000230c41998c3b00062d2c0038a8b00620034009800f0d26041a007c0011862000c5a580131872130425487ab09ea0182000c007151600340078bd90002280c61e8011186e00e45c080171612006420280328033000c5a580f7000e2a2c0098a150c5635a40894017809e01d2008c00d001e2f640088b8103e2012a008c013000e2a2c61e840300062d2c01880d700da18ac6b4818903da30ea003c00d000e0e240018c2b00a5001e00b8c39002230dc0038c350006) (ReplayFast.packedGroup 6 0x17dc00e8485001228941de8a1b02621712001c0230012009c00f80030bea17dc24283bd00be016a011c5f70bea008c00f8003090a0ef2011c01f004600a40138003005e17dc2fa85f30012121430585c4805f121428889ed00ca13144ed81650906122c00485f50be6179c51880c703ee140c4f18751145213e457689d3031e00342bb87c280530024013801f000617d42fb802f13be00cc52084c5005228d2019c009004e1014522402f948a000450b80090bea17dc20283f107fa290451a8a2f0a223aec1c483bd13e62724445842702ca00ba011c033004e007c00185f50bee00240118485077a286c1f284c51439008e28b801f0a22008a019c009004e00cc1fe8a2480671cdc01380010bea17dc30989d91422286c75d8389077a222c4e0873b084e27ec02c82bb04e100be0b489fe80530f9424283bd145d009e00f80030bea17cc2fb8485077a26b408d8131136d007e001801d80021752001c009003e000414685f50bee007401389ad000626cc4458389135e0fa44db4027800600744d983f5136d0076001801d004e28ac0268a3e804f000c00e802714660fc451f40278bea17dc00f8001083238ea00ec731003a007e00f80270052333402580011432280415a8a0e8053007c66680270002000c00f861305b201442fa85f30c162b82013c22b04ea007e2b18003003e224c004401f803e000c00483f10806158c519401f800626cc00483e90ac626ba001c0030002007c2f985f5051a002c01385e70ac61322013c01f00060004149828d004e17d42f9800b0ac61cda013c0090bea17dc2628183009e0aa46ce4021800200844df89bb056a26f200fc01f1cda290a00fc9b70a22134c0018467001200042fa85f714322804146802700720ef4222801f084e05a44e540278ac62f0c01483dc803b0004146400380da007413c85e500aa39cc2b2860b0bf217d4019806f0c2609742ca8003136e0b2c4e5802f1412000450c82e301aa28dc51e845d01de29144fa81e7004e1a841f7801e80070b2c233839b148e17e42fa85f30006030c5b48bb30ffe082c1048052806701b400e82790bca0154739856504050076004803b00da0024038801d136e017c02d823f04f2282401a8001143217e426289e1008a14444fa816500660542022c00114320354309815d164e06540358315138a27d200ec07108ca00241fe83f9136a1314276800900da17d42f985f70bf21204288804508aa00740a28061020602ec246407180da26b400485f50be628c402f800b145a09e42a984c513b601c4240851102ca27b2038c00114262814171800900be28b406a815d164e065466389d313da3424114406f8bea17dc1c58439078901b603680010bea184c2fc89ab14360154037822b144a37a47398a1d07e201c42a984670b7e01cc585861d05b501ce4d58001142203542f28613143e165416589c1005e0f52038ca1b00aa39cc50e83f10002284406a85f50bee184c2fc80711d860e2c50f82ad07a201643568b630c6a057452d40718002284406a8a1b0872018c60c8a1e80df0004148406d935628941fe800880cb00e40044063943611144e0403980d2013c01c405f880a3a4a02dca2d07fa290a01dc03b009f013c1ce89ae809f0f8c1f889ac809b0ff41fa89b2808300242fa85f70c2628fc4db83df14620ef415483b9009209ca00fc6130bf226dc4fa8a4302d6059418a801f13c1000600082570081011602683fd0089013602789ad02d6274a020c0010b66010418380e919ea1e34004804d1b7a3a9a026ca251442100c4d54041800217d42f985f70c2617e402f81f303ee07e40318047008227ac4ec851900b638940af8ab30099018e0008a3b00bf16f4308404d828a0162000c0010bea17cc005804d06ee2892026c0010bea17cc393800b0081012e2fa85f30015000603180010bae11b439b400180c60134074804b0be60a1c02f8a25143a00042aa81310185018e18080c505ee292c1cb851880bf13147384051947e26dc0288008809b1744026405191263a941fb8a30809b0c0c2fb860b0c2617d42f985e709562e7c75280090896046c4d68a31080628aa025c27d04f600244d58a2507fa100c1f88a1b144233a450e4045934e26944d440099772182c2fe8111008a246400486d117f22122022c04505120022022c96506ce23fc00480150da227544a98849127a0a6c66e404380862bac17a8070808702440384041808e289201fcb050a3100c60188923121e2ee44928579188222b2018c5b3123e00c45cd891c806316bc490802d10de243c2b587591072168c17b8d1c805700c4492802d111e2fe4015898a806300b44478031131600fc2db80c318fe0a244c0403f805a223c468830b06ce121a018c02d111e00ae5cd85af0b6625244c08989018615ac3ac402780be36aa011ce6d1445008601082b90576282a010c9f7056e27e200ec45506621f4a006c02b005a00fc018801d002a009c00687910046008455581450146006405f80a501c6108400d8b5116920aac15a8b4e804300343c8802b00620054013801d0f1604ac3dc400d805600c400a80270f72003436887cd14ee168c3eb8aef0085003600e878b005a00343e08ac70f3900760158031003a1e9c10c802100821b4439a87910096125c281802d001a1e4401580450fa9012e016800d0056)) (q (ReplayFast.packedGroup 6 0x2a14029801100a9005e010802480272d340344001801600240168001001e309401d87270031000600b8035002e004c00080270da200cc628806d001600b4037813d005a01bc0058d0f184a016a00bc0130016000400e802300e2343c6128115004e1024016802f006e020c66c8213033e075c04080168047007400088c500150076016800b06a60224049401b801200b40224013803a004a00cca850019004e009800b005a002402282890065004e009803d0015004e01680330b6e022c532801b011d002e00580050025005e00c84328027002c02a800900a60054008cbf900ed002e00e800b00b20004013840918f2022c64f8094801730940138013005a0044000801f0b4e00cc628805b012100160118043003e001400585a5184a00ac016801700dd00ae011801f00161694020870d001a00c4612802b007201ca018cc2500460104386800d188a00aa011c0090046012c612804700fe30ba011c04706ce008c0268bf900bd008e612802317f20142011cc2500621c9c011405b80ea047c0354051810630ba023c02d06ce02640334045808a00540334045808a003c7578bfd000216dc043401780021024030849119b2067c63c808b003e12942de87230a22005a021c289001700b400f803f004e00cc612800b00c201f41938dc8801701040198241159a002c02e404180260134009802d008a3094386802300b500fe009859b0049006e00d853e801709040058894805f1244014c02b00b5004e0018012800b00140174013984a00b4008802706d600a4386800d0026085c301808b180201cc622807480270d9c3868047001a00b4252801f0da21464233807b077a004c00b804119762e22014c0430001005600a8ca500a10056652802d007e0da438e801f0432119c00b80290206005201ac02d194a014401a808c80a3027404d83671a1e014201cc03916d10056013836700290276617809b994a00b404d89ef0e2601e204dc1151672086428c80e50012007c2238774807f02640338063004e00fc1b38c1700c902660468097808a00245fc800e811b025c017801100ca00fc0d1808c812f0044032819f011b3ac4031401589ee06f2002c1b100090046001806f0022000400a80050812023404acd4300650236046806f0022000400a8c010009004604a85b70b3a00440458009001e00cc29f8a7700f90256004800f0b6e022c36880990b1a00ca049cccf00c502466178072811f01bc11e80708047311400640098b5e2ee40008b9b006616cc0048023011615ac6134023800200b400a80050046153c628806f048201c2027cd0f009d023664f808a8067182c019402b8c1600aa006c60b001900de30580368117182c06140898c16230a043c60b04c5021630586688107182c137407f8c162a6203ec60b1d2d01ee305811a80f3182c55540778c1623ba03ac60b12d501ce30588c880e3182c425406f8c162212036c60b123501ae305880280d3182c40c40678c1621ca032c60b10d5018e305886680c3182c447405f8c1622c202ec60b11a1016e305885080b3182c48040558c1620d2029c60b1215014630588a8809f182c481404d8c1620c2025c60b11d5012630587ec808b182c410403f8c161f9a01dc60b13150096305872513aa00ca000c60b005a13ac000881711d2309456389888003182c022803b125a27540128015000201743058015008a00ec49689d50092009400080bd026a023c01f403b8c1600ec02240498c1601145cd89a3004a21640fd82190aae24b2022c60b0002242401684eb004a21647248032804b182c01684eb0002242401a813d1259000600080230da20092000c60b06ce24b442c80450066009400084d306d610c428940458c162e6c5ff40258c1600b427589a311d200cc00f802512ea16ac6178115008216f453280c30c4e14fc5878325131101061b5834080771b445cd8bff10b100e61d08008806b0d9c00a871d08ce0da42084033805a3094393889913021f3462288e0805f1b7c002402989fa039459c40078cb6343c11f8006804f0054002400180020cfa012c0010125008e000875280430004740401f8002185200ec001102500165dc860b0009006e1d18008800b30940168891000a00344bc811d004a2a4a002c70d0c162ee4405800511b20c2c6248c2512f1006623a8008800b00b4002860b09de2242002c0050c162ee4006400b874a0022002c009184a2ee4016800b000a2242005c15d001600b40d68bb90c160094549897880172ee44058005844a2d7a001ccdb0003000400e800302fe065c2f384ca8003002c004860b003a000c00085f50be617dc30985f9050a01dc00982df1556007c00c89cd139e0aec13f8005062a019c3bb400b8012182c00e800300d200042fa85f30bee184c2fc80e703220a146868e0f00ee006c02482df000a00dc55580210c520aac2c981ef18b611442c085b909b217140058041144d0016309800105be17d42f98315139a273c4e980050a7a0aec42a401f800617dc2fc818b0289007600185f50bee00745108009144a0fd41f48a1b1cea287200ec613000603ac233801d091a109c0048a25003e286c031804919c639cc0ae8a1d07da288c06382810a22078402c826b13d5007e2f9801d0bea2894005800301d6002400083e307f22874511856309da161a00ec5f50be6) (ReplayFast.packedGroup 3 0x177230940018011000e1704016800100120014032400993aa0114019400380060002003c00900160d9c02b80530076004c0298001001a001c02b400d801a00cc029802d001e021432d400d93aa0002005c00b005a0004008808d001a011c032400d80362754019400b80161c34006400b802a002c01680648017005400f803f00150056016806700c63ac40cf8ccf052a00540008ab30e2e31da00ac09700cd0046393800d802a0004006800300090036016801100f200340278a850092354403b4011801a000400180150052000400180170012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29058 : (runProg 6 (evenMask 217) (s29058,get4 s29058 0) p29058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h94 h100 h107 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u111 := (R u127 (R u112 (R u107 Z2433 107) 112) 127)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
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
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s29058 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5008,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z780 u48 48),(R Z6394 u116 116),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1836,Z7475,Z1836,Z1836⟩,Z3071⟩,⟨⟨Z247,(R Z5361 u100 100),Z247,Z247⟩,⟨(R u84 Z1007 84),Z6789,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u112 Z2058 112),(R Z7742 u28 28),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3505⟩,⟨⟨(R u65 Z415 65),Z5540,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1226 84),Z6940,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z4207 u100 100)⟩,⟨⟨Z581,Z5777,Z581,Z581⟩,⟨Z1659,(R Z7217 u28 28),Z1659,Z1659⟩,(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),Z4722⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5206,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z805,(R Z6550 u28 28),Z805,Z805⟩,⟨(R Z1921 u69 69),Z7552,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z3323⟩,⟨⟨(R Z296 u69 69),Z5413,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1047,(R Z6837 u116 116),Z1047,Z1047⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7800 u111 111),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3641⟩,⟨⟨Z461,Z5613,Z461,Z461⟩,⟨Z1288,Z7009,Z1288,Z1288⟩,(R u57 Z2512 57),Z4307⟩,⟨⟨Z602,Z5866,Z602,Z602⟩,⟨Z1723,(R Z7276 u116 116),Z1723,Z1723⟩,(R u126 Z2812 126),Z4824⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5250 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z882,(R Z6690 u111 111),Z882,Z882⟩,⟨Z1957,Z7612,Z1957,Z1957⟩,Z3380⟩,⟨⟨(R u71 Z327 71),(R (R Z5452 u91 91) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6865,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z2188 u110 110),(R Z7828 u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3729⟩,⟨⟨Z487,(R Z5666 u100 100),Z487,Z487⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),Z7074,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4491 u100 100)⟩,⟨⟨Z653,(R Z6062 u28 28),Z653,Z653⟩,⟨(R Z1761 u100 100),(R (R Z7359 u28 28) u111 111),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2878,Z4866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5319 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z6744,Z907,Z907⟩,⟨(R u7 Z1995 7),Z7673,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3430⟩,⟨⟨(R u71 Z362 71),(R Z5497 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),Z6889,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2267 u43 43) u48 48),Z3967⟩,⟨⟨Z548,(R Z5700 u100 100),Z548,Z548⟩,⟨(R u95 Z1485 95),(R Z7155 u111 111),(R u95 Z1485 95),(R u95 Z1485 95)⟩,Z2655,Z4626⟩,⟨⟨Z705,(R Z6226 u116 116),Z705,Z705⟩,⟨Z1820,Z7428,Z1820,Z1820⟩,(R u57 Z2947 57),Z4944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5019,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z785,(R Z6442 u116 116),Z785,Z785⟩,⟨Z1879,Z7495,Z1879,Z1879⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z270,Z5376,Z270,Z270⟩,⟨(R u84 Z1017 84),(R Z6804 u116 116),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2072,(R Z7749 u28 28),Z2072,Z2072⟩,Z3521⟩,⟨⟨(R u65 Z424 65),Z5582,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R Z6961 u28 28),Z1235,Z1235⟩,(R (R Z2423 u43 43) u48 48),Z4239⟩,⟨⟨Z585,Z5784,Z585,Z585⟩,⟨(R u65 Z1689 65),(R Z7249 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u119 Z2746 119),Z4743⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5214 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),Z6606,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R Z7568 u28 28),Z1925,Z1925⟩,Z3328⟩,⟨⟨(R u7 Z304 7),(R Z5429 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z6843 u28 28),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2151,(R Z7806 u116 116),Z2151,Z2151⟩,Z3647⟩,⟨⟨Z470,Z5641,Z470,Z470⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7020 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u121 Z2538 121),(R Z4338 u91 91)⟩,⟨⟨Z625,Z5970,Z625,Z625⟩,⟨Z1734,(R Z7281 u116 116),Z1734,Z1734⟩,(R u126 Z2818 126),(R Z4838 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5256 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z891 84),Z6716,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1969,Z7618,Z1969,Z1969⟩,Z3386⟩,⟨⟨Z334,(R Z5462 u91 91),Z334,Z334⟩,⟨Z1106,Z6870,Z1106,Z1106⟩,⟨(R (R (R u107 Z2236 107) u111 111) u123 123),(R Z7838 u116 116),(R (R (R u107 Z2236 107) u111 111) u123 123),(R (R (R u107 Z2236 107) u111 111) u123 123)⟩,Z3753⟩,⟨⟨Z491,(R Z5670 u100 100),Z491,Z491⟩,⟨(R u84 Z1435 84),Z7089,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2607 u116 116),Z4514⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z6090 u111 111),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1765,Z7378,Z1765,Z1765⟩,(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184),Z4890⟩⟩,⟨⟨⟨Z141,(R Z5328 u100 100),Z141,Z141⟩,⟨Z915,(R Z6754 u28 28),Z915,Z915⟩,⟨(R u71 Z2016 71),(R Z7691 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3446⟩,⟨⟨(R u71 Z366 71),(R Z5504 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1191,Z6894,Z1191,Z1191⟩,(R u107 Z2272 107),Z4010⟩,⟨⟨Z555,Z5714,Z555,Z555⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z7160 u111 111),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,Z2668,Z4643⟩,⟨⟨(R u7 Z716 7),(R Z6286 u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1824,(R Z7446 u28 28),Z1824,Z1824⟩,(R u121 Z2953 121),(R Z4962 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5045,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z795,(R Z6494 u28 28),Z795,Z795⟩,⟨Z1902,Z7516,Z1902,Z1902⟩,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z287,Z5395,Z287,Z287⟩,⟨(R (R u84 Z1021 84) u116 116),Z6812,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u57 Z2089 57),(R Z7754 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3546⟩,⟨⟨(R u65 Z431 65),(R Z5590 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),Z6976,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u112 Z2498 112),(R Z4266 u100 100)⟩,⟨⟨Z589,Z5833,Z589,Z589⟩,⟨(R u65 Z1698 65),Z7265,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u119 Z2758 119),Z4782⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5220 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R Z6622 u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7589 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3355⟩,⟨⟨(R u7 Z312 7),(R Z5441 u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1075 u69 69) u87 87),Z6856,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7813 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3689⟩,⟨⟨Z478,(R Z5653 u100 100),Z478,Z478⟩,⟨Z1328,(R Z7025 u116 116),Z1328,Z1328⟩,(R u121 Z2547 121),Z4462⟩,⟨⟨Z635,Z6006,Z635,Z635⟩,⟨Z1743,Z7301,Z1743,Z1743⟩,(R u119 Z2854 119),(R Z4844 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5275,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,Z6731,Z897,Z897⟩,⟨(R Z1975 u110 110),Z7636,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3413⟩,⟨⟨(R u7 Z338 7),(R Z5471 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1114,(R Z6876 u116 116),Z1114,Z1114⟩,(R (R (R u107 Z2241 107) u111 111) u123 123),Z3799⟩,⟨⟨Z514,(R Z5684 u100 100),Z514,Z514⟩,⟨(R Z1443 u91 91),Z7122,(R Z1443 u91 91),(R Z1443 u91 91)⟩,(R Z2612 u116 116),Z4539⟩,⟨⟨Z680,(R Z6130 u28 28),Z680,Z680⟩,⟨Z1788,(R Z7385 u111 111),Z1788,Z1788⟩,(R u119 Z2914 119),Z4896⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5348,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z940 u20 20),Z6759,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2033,Z7713,Z2033,Z2033⟩,Z3471⟩,⟨⟨(R u71 Z370 71),(R Z5521 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1207 u20 20),(R Z6898 u111 111),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u112 Z2280 112),Z4042⟩,⟨⟨Z564,Z5741,Z564,Z564⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z7178 u28 28),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,Z2674,Z4683⟩,⟨⟨(R u71 Z736 71),Z6326,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1828,Z7461,Z1828,Z1828⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5054,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u112 Z800 112),(R Z6526 u116 116),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1911,Z7546,Z1911,Z1911⟩,Z3318⟩,⟨⟨Z292,Z5406,Z292,Z292⟩,⟨Z1030,Z6823,Z1030,Z1030⟩,⟨(R u121 Z2117 121),(R (R Z7761 u28 28) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3632⟩,⟨⟨Z452,(R Z5596 u100 100),Z452,Z452⟩,⟨(R u121 Z1271 121),(R Z6990 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),Z4291⟩,⟨⟨Z596,Z5857,Z596,Z596⟩,⟨(R u65 Z1704 65),Z7272,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2803 126),(R Z4799 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5237,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),Z6654,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1951,(R Z7593 u28 28),Z1951,Z1951⟩,Z3373⟩,⟨⟨(R u7 Z317 7),(R (R Z5448 u91 91) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R Z6860 u111 111),Z1082,Z1082⟩,⟨(R Z2183 u110 110),Z7823,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3696⟩,⟨⟨Z482,(R Z5659 u100 100),Z482,Z482⟩,⟨(R Z1339 u94 94),Z7049,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2556,(R Z4471 u100 100)⟩,⟨⟨(R Z647 u69 69),Z6030,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1757,Z7326,Z1757,Z1757⟩,(R u119 Z2863 119),Z4857⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5308,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),Z6740,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1984 7),Z7661,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3424⟩,⟨⟨(R u7 Z342 7),(R Z5486 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1124 u94 94),Z6885,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2258,Z3866⟩,⟨⟨(R u107 Z532 107),(R Z5695 u100 100),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z7146,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,Z2633,Z4574⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z6194 u28 28),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u107 Z1805 107),(R Z7413 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u57 Z2940 57),(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5355 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),(R Z6783 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2053,Z7719,Z2053,Z2053⟩,Z3498⟩,⟨⟨(R u1 Z392 1),(R Z5527 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,Z6925,Z1222,Z1222⟩,Z2310,Z4082⟩,⟨⟨Z576,Z5766,Z576,Z576⟩,⟨(R u95 Z1638 95),Z7195,(R u95 Z1638 95),(R u95 Z1638 95)⟩,Z2683,Z4702⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z6358,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1832,Z7468,Z1832,Z1832⟩,(R u126 (R u121 Z2998 121) 126),(R Z4997 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5010,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z782 u48 48),(R Z6410 u28 28),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1837,(R Z7476 u111 111),Z1837,Z1837⟩,Z3079⟩,⟨⟨Z267,Z5369,Z267,Z267⟩,⟨(R u84 Z1008 84),(R Z6791 u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u112 Z2064 112),(R Z7743 u28 28),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3506⟩,⟨⟨(R u65 Z418 65),Z5549,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1227 84),Z6947,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R (R Z2344 u110 110) u111 111) u125 125),Z4211⟩,⟨⟨Z582,Z5779,Z582,Z582⟩,⟨(R u1 Z1663 1),Z7221,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),Z4723⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5210 u91 91) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,(R Z6554 u28 28),Z811,Z811⟩,⟨(R Z1922 u69 69),Z7553,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3325⟩,⟨⟨(R Z297 u69 69),Z5415,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1049,(R Z6840 u28 28),Z1049,Z1049⟩,⟨(R u121 Z2126 121),(R Z7801 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3642⟩,⟨⟨Z462,Z5614,Z462,Z462⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7010,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u57 Z2518 57),(R (R Z4322 u91 91) u100 100)⟩,⟨⟨Z609,Z5869,Z609,Z609⟩,⟨Z1724,Z7278,Z1724,Z1724⟩,(R u126 Z2813 126),(R Z4826 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5252 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z885 u20 20),(R Z6694 u116 116),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1962,Z7613,Z1962,Z1962⟩,Z3382⟩,⟨⟨(R u71 Z329 71),(R Z5456 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6866 u111 111),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2217 107),(R (R Z7830 u111 111) u116 116),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3732⟩,⟨⟨Z488,(R Z5667 u100 100),Z488,Z488⟩,⟨(R u84 Z1431 84),Z7075,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4495 u100 100)⟩,⟨⟨Z654,Z6070,Z654,Z654⟩,⟨(R Z1762 u100 100),Z7371,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2897,Z4877⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5323 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,(R Z6745 u111 111),Z908,Z908⟩,⟨(R u71 Z2007 71),Z7674,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3441⟩,⟨⟨(R u71 Z363 71),(R Z5500 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),Z6890,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2268 u48 48),Z3974⟩,⟨⟨Z550,(R Z5702 u100 100),Z550,Z550⟩,⟨(R u95 Z1487 95),(R Z7156 u116 116),(R u95 Z1487 95),(R u95 Z1487 95)⟩,(R u119 Z2658 119),Z4630⟩,⟨⟨(R u7 Z707 7),Z6262,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1821,Z7437,Z1821,Z1821⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z4946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5034,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u112 Z788 112),Z6450,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1893,Z7504,Z1893,Z1893⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z271,Z5378,Z271,Z271⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z6808 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u112 Z2076 112),(R Z7750 u28 28),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3522⟩,⟨⟨(R u65 Z427 65),Z5584,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z6965,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2424 u43 43) u48 48) u63 63),Z4243⟩,⟨⟨Z586,Z5786,Z586,Z586⟩,⟨(R u65 Z1692 65),(R Z7251 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u119 Z2748 119),Z4749⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5216 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z840 65),Z6610,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z7572,Z1928,Z1928⟩,Z3351⟩,⟨⟨(R u7 Z305 7),(R (R Z5431 u91 91) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z6844 u28 28),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7808,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3649⟩,⟨⟨Z472,Z5645,Z472,Z472⟩,⟨Z1316,Z7022,Z1316,Z1316⟩,(R u121 Z2541 121),(R Z4358 u91 91)⟩,⟨⟨Z629,(R Z5990 u28 28),Z629,Z629⟩,⟨Z1735,(R Z7285 u116 116),Z1735,Z1735⟩,Z2821,(R Z4839 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5266,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z892 84),Z6720,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1971 u110 110),Z7619,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3388⟩,⟨⟨(R u7 Z335 7),(R Z5468 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,(R Z6871 u111 111),Z1108,Z1108⟩,⟨(R (R (R u107 Z2238 107) u111 111) u123 123),(R Z7844 u116 116),(R (R (R u107 Z2238 107) u111 111) u123 123),(R (R (R u107 Z2238 107) u111 111) u123 123)⟩,Z3754⟩,⟨⟨Z492,(R Z5681 u100 100),Z492,Z492⟩,⟨(R u84 Z1437 84),(R Z7097 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R Z2608 u116 116),Z4530⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z6094 u116 116),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1768,(R Z7381 u116 116),Z1768,Z1768⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),Z4891⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5338,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z932,Z6756,Z932,Z932⟩,⟨(R u119 (R u71 Z2019 71) 119),Z7706,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,Z3449⟩,⟨⟨(R u71 Z367 71),(R Z5506 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1197,Z6895,Z1197,Z1197⟩,(R u112 (R u107 Z2274 107) 112),Z4026⟩,⟨⟨Z557,Z5715,Z557,Z557⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z7161 u116 116),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,Z2669,Z4674⟩,⟨⟨(R u7 Z720 7),(R Z6310 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,(R Z7447 u28 28),Z1825,Z1825⟩,(R u121 Z2961 121),(R Z4963 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5047,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u112 Z797 112),Z6502,(R u112 Z797 112),(R u112 Z797 112)⟩,⟨Z1903,(R Z7520 u116 116),Z1903,Z1903⟩,(R u126 Z3204 126)⟩,⟨⟨Z288,Z5403,Z288,Z288⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6816 u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u57 Z2100 57),(R Z7755 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3547⟩,⟨⟨Z436,(R Z5592 u100 100),Z436,Z436⟩,⟨(R u57 Z1254 57),Z6977,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),(R Z4267 u100 100)⟩,⟨⟨Z590,Z5835,Z590,Z590⟩,⟨(R u65 Z1700 65),Z7266,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u119 Z2761 119),(R Z4787 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5223 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),Z6634,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7590 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3357⟩,⟨⟨(R u7 Z314 7),(R (R Z5443 u91 91) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,Z6857,Z1076,Z1076⟩,⟨Z2166,(R (R Z7815 u111 111) u116 116),Z2166,Z2166⟩,Z3690⟩,⟨⟨Z479,(R Z5655 u100 100),Z479,Z479⟩,⟨(R Z1336 u94 94),Z7038,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u121 Z2548 121),Z4463⟩,⟨⟨Z641,Z6010,Z641,Z641⟩,⟨Z1746,Z7308,Z1746,Z1746⟩,(R u127 (R u119 Z2856 119) 127),(R Z4846 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5290,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z899,Z6733,Z899,Z899⟩,⟨(R Z1976 u110 110),Z7637,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3415⟩,⟨⟨(R u7 Z339 7),(R Z5483 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1118,(R Z6879 u116 116),Z1118,Z1118⟩,Z2242,Z3800⟩,⟨⟨(R Z515 u43 43),(R Z5685 u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1447,(R Z7131 u28 28),Z1447,Z1447⟩,Z2613,Z4566⟩,⟨⟨Z683,Z6138,Z683,Z683⟩,⟨(R Z1789 u43 43),(R Z7386 u116 116),(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2920,Z4898⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5350,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z947 84),Z6760,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2036,Z7714,Z2036,Z2036⟩,Z3472⟩,⟨⟨Z386,(R Z5522 u100 100),Z386,Z386⟩,⟨(R u84 Z1219 84),(R Z6899 u116 116),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u112 Z2281 112),Z4043⟩,⟨⟨Z573,Z5745,Z573,Z573⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z7182,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,Z2677,Z4687⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z6338 u111 111),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1829,Z7462,Z1829,Z1829⟩,(R u126 (R u121 Z2992 121) 126),(R Z4991 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5196 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u112 Z802 112),(R Z6538 u28 28),(R u112 Z802 112),(R u112 Z802 112)⟩,⟨Z1914,Z7547,Z1914,Z1914⟩,Z3319⟩,⟨⟨Z293,Z5408,Z293,Z293⟩,⟨Z1032,(R Z6827 u116 116),Z1032,Z1032⟩,⟨(R u121 Z2119 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3633⟩,⟨⟨Z453,Z5606,Z453,Z453⟩,⟨(R u121 Z1279 121),(R Z6993 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R u112 (R Z2506 u110 110) 112) u128 128),Z4298⟩,⟨⟨Z597,Z5858,Z597,Z597⟩,⟨Z1712,Z7273,Z1712,Z1712⟩,(R u126 Z2806 126),(R (R Z4801 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5245,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R Z6662 u111 111),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1953,(R (R Z7594 u28 28) u111 111),Z1953,Z1953⟩,Z3375⟩,⟨⟨(R u71 Z319 71),(R (R Z5449 u91 91) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R Z6861 u116 116),Z1088,Z1088⟩,⟨(R Z2185 u110 110),(R Z7824 u111 111),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3725⟩,⟨⟨Z483,(R Z5660 u100 100),Z483,Z483⟩,⟨(R Z1340 u94 94),(R Z7051 u116 116),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2560,(R Z4474 u100 100)⟩,⟨⟨(R Z649 u69 69),Z6046,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1758,Z7337,Z1758,Z1758⟩,(R u127 (R u119 Z2865 119) 127),Z4860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5310,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),Z6741,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1986 7),Z7667,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3425⟩,⟨⟨(R u7 Z343 7),(R Z5494 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1126 u94 94),Z6886,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2262,Z3868⟩,⟨⟨(R Z540 u91 91),(R Z5696 u100 100),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z7150 u116 116),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,(R (R Z2634 u55 55) u179 179),Z4575⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6202,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u107 Z1808 107),Z7416,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u57 Z2941 57),Z4933⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5357 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),Z6785,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z2054 u48 48),(R Z7720 u111 111),(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3500⟩,⟨⟨(R u1 Z398 1),(R Z5528 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1223,Z6926,Z1223,Z1223⟩,Z2313,Z4103⟩,⟨⟨Z577,Z5774,Z577,Z577⟩,⟨(R u95 Z1640 95),Z7196,(R u95 Z1640 95),(R u95 Z1640 95)⟩,(R Z2688 u20 20),Z4703⟩,⟨⟨Z758,(R Z6362 u28 28),Z758,Z758⟩,⟨Z1833,Z7469,Z1833,Z1833⟩,(R u57 Z3020 57),(R Z4999 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5013,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z783 u48 48),Z6418,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1838,(R Z7477 u116 116),Z1838,Z1838⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z268,Z5371,Z268,Z268⟩,⟨(R u84 Z1010 84),Z6799,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u112 Z2070 112),(R (R Z7746 u28 28) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3517⟩,⟨⟨(R u65 Z421 65),Z5575,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1228,Z6953,Z1228,Z1228⟩,(R (R (R Z2345 u110 110) u111 111) u125 125),Z4215⟩,⟨⟨Z583,Z5780,Z583,Z583⟩,⟨(R u1 Z1666 1),Z7232,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181),(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5211 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R (R Z6562 u28 28) u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1923 u69 69),(R Z7554 u111 111),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z3326⟩,⟨⟨(R Z298 u69 69),(R (R Z5419 u91 91) u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1054,(R Z6841 u28 28),Z1054,Z1054⟩,⟨(R u121 Z2128 121),Z7803,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3644⟩,⟨⟨Z467,Z5615,Z467,Z467⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z7016,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u57 Z2521 57),(R Z4326 u91 91)⟩,⟨⟨Z620,Z5958,Z620,Z620⟩,⟨Z1726,Z7279,Z1726,Z1726⟩,(R u126 Z2815 126),Z4834⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5253 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z887 u20 20),(R (R Z6702 u111 111) u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1963,Z7614,Z1963,Z1963⟩,Z3384⟩,⟨⟨(R u71 Z331 71),(R Z5458 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1103,(R Z6867 u116 116),Z1103,Z1103⟩,⟨(R u107 Z2224 107),Z7833,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3750⟩,⟨⟨Z489,(R Z5668 u100 100),Z489,Z489⟩,⟨Z1432,Z7076,Z1432,Z1432⟩,Z2596,(R Z4499 u100 100)⟩,⟨⟨Z657,Z6074,Z657,Z657⟩,⟨Z1763,(R Z7375 u116 116),Z1763,Z1763⟩,(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184),Z4881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5324 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R Z6746 u116 116),Z909,Z909⟩,⟨(R u71 Z2010 71),(R Z7675 u111 111),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3443⟩,⟨⟨(R u71 Z364 71),(R Z5501 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R Z6891 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u112 (R u107 Z2269 107) 112),Z3986⟩,⟨⟨Z551,(R Z5703 u100 100),Z551,Z551⟩,⟨(R (R Z1498 u94 94) u125 125),Z7158,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2663 u116 116) u123 123),Z4631⟩,⟨⟨(R u7 Z710 7),Z6266,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,Z7438,Z1822,Z1822⟩,(R u121 Z2951 121),Z4948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5042,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u112 Z791 112),Z6470,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1894,Z7506,Z1894,Z1894⟩,(R (R (R Z3118 u116 116) u123 123) u128 128)⟩,⟨⟨Z272,Z5379,Z272,Z272⟩,⟨(R (R u84 Z1019 84) u116 116),Z6810,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z2079 u100 100),(R (R Z7751 u28 28) u111 111),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3524⟩,⟨⟨(R u65 Z428 65),(R Z5587 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z6974,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2426 u43 43) u48 48) u63 63),Z4246⟩,⟨⟨Z587,Z5826,Z587,Z587⟩,⟨(R u65 Z1694 65),(R Z7253 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u119 Z2749 119),(R Z4772 u100 100)⟩⟩,⟨⟨⟨Z35,(R Z5218 u91 91),Z35,Z35⟩,⟨(R u65 Z843 65),Z6614,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,(R Z7578 u28 28),Z1931,Z1931⟩,Z3352⟩,⟨⟨(R u7 Z306 7),(R Z5433 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z6845 u28 28) u111 111),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7809 u111 111),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3651⟩,⟨⟨Z473,Z5648,Z473,Z473⟩,⟨Z1317,Z7023,Z1317,Z1317⟩,(R u121 Z2542 121),Z4403⟩,⟨⟨Z631,Z5998,Z631,Z631⟩,⟨Z1736,Z7299,Z1736,Z1736⟩,(R u119 Z2852 119),(R Z4841 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5273,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z894 84),Z6724,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1972 u110 110),(R Z7620 u111 111),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3390⟩,⟨⟨(R u7 Z336 7),(R Z5469 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1109,(R Z6872 u116 116),Z1109,Z1109⟩,(R (R u107 Z2239 107) u123 123),Z3756⟩,⟨⟨Z493,(R Z5682 u100 100),Z493,Z493⟩,⟨(R u84 Z1438 84),Z7101,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2610 u116 116),Z4531⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6114,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1771,Z7383,Z1771,Z1771⟩,(R u119 Z2907 119),Z4892⟩⟩,⟨⟨⟨Z163,(R Z5340 u100 100),Z163,Z163⟩,⟨Z935,Z6757,Z935,Z935⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z7710 u116 116),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,Z3469⟩,⟨⟨(R u71 Z368 71),(R Z5509 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),Z6896,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u112 (R u107 Z2275 107) 112),Z4030⟩,⟨⟨Z559,Z5730,Z559,Z559⟩,⟨(R u95 (R (R Z1600 u87 87) u91 91) 95),(R Z7165 u116 116),(R u95 (R (R Z1600 u87 87) u91 91) 95),(R u95 (R (R Z1600 u87 87) u91 91) 95)⟩,Z2671,Z4675⟩,⟨⟨(R u7 Z723 7),Z6318,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1826,(R Z7449 u28 28),Z1826,Z1826⟩,(R u121 Z2962 121),Z4977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5049,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z798,Z6510,Z798,Z798⟩,⟨Z1905,(R Z7525 u28 28),Z1905,Z1905⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z289,Z5404,Z289,Z289⟩,⟨Z1023,Z6818,Z1023,Z1023⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z7756 u28 28) u111 111),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3550⟩,⟨⟨Z440,(R Z5594 u100 100),Z440,Z440⟩,⟨(R u121 Z1268 121),(R Z6980 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u112 (R (R Z2502 u110 110) u111 111) 112),Z4271⟩,⟨⟨Z591,Z5854,Z591,Z591⟩,⟨(R u65 Z1701 65),(R Z7269 u111 111),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2770 u125 125),Z4791⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5233,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R Z6642 u111 111),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7591 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3359⟩,⟨⟨(R u7 Z315 7),(R (R Z5444 u91 91) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,Z6858,Z1077,Z1077⟩,⟨Z2171,Z7819,Z2171,Z2171⟩,Z3691⟩,⟨⟨Z480,(R Z5657 u100 100),Z480,Z480⟩,⟨(R Z1337 u94 94),(R Z7043 u28 28),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u121 Z2550 121),(R Z4469 u100 100)⟩,⟨⟨Z644,Z6014,Z644,Z644⟩,⟨Z1755,Z7314,Z1755,Z1755⟩,(R u127 (R u119 Z2859 119) 127),(R Z4847 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5301,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),Z6735,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1977,(R Z7641 u116 116),Z1977,Z1977⟩,Z3420⟩,⟨⟨(R u7 Z340 7),(R Z5484 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1121,(R (R Z6881 u111 111) u116 116),Z1121,Z1121⟩,Z2256,Z3823⟩,⟨⟨(R Z519 u43 43),(R Z5693 u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1464,(R Z7133 u28 28),Z1464,Z1464⟩,Z2623,Z4567⟩,⟨⟨Z689,Z6146,Z689,Z689⟩,⟨(R Z1790 u43 43),Z7404,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R Z2930 u116 116) u128 128),Z4899⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5352 u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z6762 u116 116),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2042,(R Z7716 u116 116),Z2042,Z2042⟩,Z3489⟩,⟨⟨Z387,(R Z5524 u100 100),Z387,Z387⟩,⟨(R u84 Z1220 84),Z6911,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u112 Z2287 112),Z4058⟩,⟨⟨Z574,Z5748,Z574,Z574⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7192 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2678,Z4695⟩,⟨⟨(R u71 Z742 71),(R Z6342 u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1830,(R Z7465 u111 111),Z1830,Z1830⟩,(R u126 (R u121 Z2996 121) 126),(R Z4992 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5200,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u112 Z803 112),(R Z6542 u28 28),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨(R Z1919 u69 69),(R Z7549 u111 111),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3321⟩,⟨⟨(R Z294 u69 69),Z5409,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1044,Z6832,Z1044,Z1044⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7798,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3635⟩,⟨⟨Z456,Z5611,Z456,Z456⟩,⟨(R u121 Z1280 121),(R Z6995 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2507,Z4299⟩,⟨⟨Z598,Z5860,Z598,Z598⟩,⟨Z1713,Z7274,Z1713,Z1713⟩,(R u126 Z2807 126),(R Z4811 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5247 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,(R Z6666 u116 116),Z859,Z859⟩,⟨Z1954,(R (R Z7595 u28 28) u116 116),Z1954,Z1954⟩,Z3376⟩,⟨⟨(R u71 Z320 71),(R (R Z5450 u91 91) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6863,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2186,(R Z7825 u116 116),Z2186,Z2186⟩,Z3726⟩,⟨⟨Z485,(R Z5661 u100 100),Z485,Z485⟩,⟨Z1355,Z7060,Z1355,Z1355⟩,Z2576,(R Z4482 u100 100)⟩,⟨⟨(R Z651 u69 69),Z6054,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1759 u100 100),Z7347,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u127 (R u119 Z2868 119) 127),Z4862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5315 u91 91) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z905 84),Z6742,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1990 7),Z7668,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3427⟩,⟨⟨(R u7 Z344 7),(R Z5495 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1127 u94 94),Z6887,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R Z2264 u43 43) u48 48),Z3895⟩,⟨⟨Z546,(R Z5698 u100 100),Z546,Z546⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7152,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u119 Z2651 119),Z4582⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6210,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1814 u100 100),Z7417,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2945 57),Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5358 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),Z6786,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2055 u48 48),(R Z7721 u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3501⟩,⟨⟨(R u1 Z401 1),(R Z5529 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1224,Z6938,Z1224,Z1224⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4115⟩,⟨⟨Z578,Z5775,Z578,Z578⟩,⟨Z1649,Z7198,Z1649,Z1649⟩,(R Z2692 u20 20),Z4711⟩,⟨⟨Z770,Z6378,Z770,Z770⟩,⟨Z1834,(R Z7472 u116 116),Z1834,Z1834⟩,(R u57 Z3022 57),(R Z5000 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5018,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z784 u48 48),Z6426,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1871,(R Z7491 u28 28),Z1871,Z1871⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z269,Z5374,Z269,Z269⟩,⟨(R u84 Z1013 84),Z6800,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u112 Z2071 112),(R Z7748 u28 28),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3519⟩,⟨⟨(R u65 Z422 65),Z5579,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u87 87),(R Z6957 u116 116),(R Z1232 u87 87),(R Z1232 u87 87)⟩,(R (R Z2347 u111 111) u125 125),Z4222⟩,⟨⟨Z584,Z5781,Z584,Z584⟩,⟨(R u1 Z1672 1),Z7242,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4741⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5212 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),Z6602,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,(R Z7555 u116 116),Z1924,Z1924⟩,Z3327⟩,⟨⟨(R u7 Z302 7),(R Z5428 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1058,(R Z6842 u28 28),Z1058,Z1058⟩,⟨Z2136,Z7804,Z2136,Z2136⟩,Z3645⟩,⟨⟨Z469,Z5630,Z469,Z469⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z7017,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u121 Z2535 121),(R Z4330 u91 91)⟩,⟨⟨Z621,Z5962,Z621,Z621⟩,⟨Z1729,(R Z7280 u111 111),Z1729,Z1729⟩,(R u126 Z2816 126),Z4836⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5255 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z888 u20 20),Z6713,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1966,(R Z7616 u116 116),Z1966,Z1966⟩,Z3385⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z5461 u91 91),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1105,Z6869,Z1105,Z1105⟩,⟨(R u107 Z2230 107),(R Z7835 u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3752⟩,⟨⟨Z490,(R Z5669 u100 100),Z490,Z490⟩,⟨(R u84 Z1434 84),Z7078,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2605,(R Z4506 u100 100)⟩,⟨⟨Z663,Z6078,Z663,Z663⟩,⟨(R Z1764 u100 100),Z7377,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184),Z4889⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5325 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z910,Z6749,Z910,Z910⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z7676 u116 116),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,Z3445⟩,⟨⟨(R u71 Z365 71),(R Z5503 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,Z6893,Z1182,Z1182⟩,(R u107 Z2271 107),(R Z4002 u100 100)⟩,⟨⟨Z553,(R Z5705 u100 100),Z553,Z553⟩,⟨(R u127 (R u95 Z1583 95) 127),Z7159,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,Z2667,Z4642⟩,⟨⟨(R u7 Z714 7),Z6270,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1823,(R Z7445 u28 28),Z1823,Z1823⟩,(R u121 Z2952 121),Z4950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5043,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 Z794 112),(R Z6486 u116 116),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1899,(R Z7510 u116 116),Z1899,Z1899⟩,(R (R (R Z3119 u116 116) u123 123) u128 128)⟩,⟨⟨Z284,Z5380,Z284,Z284⟩,⟨(R (R u84 Z1020 84) u116 116),Z6811,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2083,(R (R Z7752 u28 28) u116 116),Z2083,Z2083⟩,Z3545⟩,⟨⟨(R u65 Z430 65),(R Z5588 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z6975,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2427 u43 43) u63 63),Z4247⟩,⟨⟨Z588,Z5830,Z588,Z588⟩,⟨(R u65 Z1695 65),(R (R Z7254 u28 28) u111 111),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u119 Z2757 119),Z4780⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5219 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R Z6618 u111 111),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,Z7582,Z1937,Z1937⟩,Z3353⟩,⟨⟨(R u7 Z308 7),(R Z5440 u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1074 u69 69),(R (R Z6846 u28 28) u116 116),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7810 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3663⟩,⟨⟨Z476,Z5650,Z476,Z476⟩,⟨Z1322,(R Z7024 u111 111),Z1322,Z1322⟩,(R u121 Z2544 121),Z4415⟩,⟨⟨Z632,Z6002,Z632,Z632⟩,⟨Z1738,Z7300,Z1738,Z1738⟩,(R u127 (R u119 Z2853 119) 127),(R Z4843 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5274,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z895,Z6725,Z895,Z895⟩,⟨(R Z1974 u110 110),(R Z7621 u116 116),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3412⟩,⟨⟨(R u7 Z337 7),(R Z5470 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1112,Z6874,Z1112,Z1112⟩,(R (R (R u107 Z2240 107) u111 111) u123 123),Z3757⟩,⟨⟨Z499,(R Z5683 u100 100),Z499,Z499⟩,⟨(R u84 Z1440 84),Z7112,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2611,Z4535⟩,⟨⟨Z679,Z6126,Z679,Z679⟩,⟨(R Z1787 u43 43),Z7384,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u119 Z2908 119),Z4895⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5342,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),Z6758,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2030,Z7712,Z2030,Z2030⟩,Z3470⟩,⟨⟨(R u71 Z369 71),Z5519,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1205 u20 20),Z6897,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u107 Z2278 107),Z4038⟩,⟨⟨Z561,Z5739,Z561,Z561⟩,⟨Z1606,(R (R Z7170 u111 111) u116 116),Z1606,Z1606⟩,Z2672,Z4679⟩,⟨⟨(R u71 Z733 71),Z6322,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1827,(R (R Z7450 u28 28) u111 111),Z1827,Z1827⟩,(R u121 Z2963 121),(R Z4979 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5052,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u112 Z799 112),(R Z6522 u111 111),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1908,Z7540,Z1908,Z1908⟩,Z3317⟩,⟨⟨Z290,Z5405,Z290,Z290⟩,⟨Z1025,Z6822,Z1025,Z1025⟩,⟨(R u121 Z2115 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3613⟩,⟨⟨Z450,(R Z5595 u100 100),Z450,Z450⟩,⟨(R u121 Z1270 121),Z6986,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),Z4274⟩,⟨⟨Z592,Z5855,Z592,Z592⟩,⟨(R u65 Z1703 65),(R Z7270 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2800 126),Z4797⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5235 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R Z6646 u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7592 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z3372⟩,⟨⟨(R u7 Z316 7),(R (R Z5446 u91 91) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,Z6859,Z1079,Z1079⟩,⟨Z2177,(R Z7821 u116 116),Z2177,Z2177⟩,Z3692⟩,⟨⟨Z481,(R Z5658 u100 100),Z481,Z481⟩,⟨Z1338,Z7047,Z1338,Z1338⟩,(R u121 Z2551 121),(R Z4470 u100 100)⟩,⟨⟨(R Z646 u69 69),(R Z6022 u116 116),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1756,(R Z7322 u28 28),Z1756,Z1756⟩,(R u127 (R u119 Z2862 119) 127),Z4849⟩⟩,⟨⟨⟨Z88,Z5305,Z88,Z88⟩,⟨(R u84 Z902 84),(R Z6738 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1981 7),(R Z7646 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3422⟩,⟨⟨(R u7 Z341 7),(R Z5485 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1123 u94 94),Z6884,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2257,Z3854⟩,⟨⟨(R u107 Z523 107),(R Z5694 u100 100),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z7145,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,Z2629,Z4571⟩,⟨⟨(R Z699 u94 94),(R Z6162 u116 116),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1791 u43 43),Z7405,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z2939 57),Z4901⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5353 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z997 84),Z6773,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2052 u48 48),Z7718,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3491⟩,⟨⟨(R u1 Z389 1),(R Z5526 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1221 84),Z6924,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2295,(R Z4074 u100 100)⟩,⟨⟨Z575,Z5750,Z575,Z575⟩,⟨(R u95 Z1637 95),Z7194,(R u95 Z1637 95),(R u95 Z1637 95)⟩,Z2680,Z4699⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z6354,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1831,(R Z7466 u116 116),Z1831,Z1831⟩,(R u126 (R u121 Z2997 121) 126),(R Z4996 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5204,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 Z804 112),(R Z6546 u28 28),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R Z1920 u69 69),(R Z7550 u116 116),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3322⟩,⟨⟨(R Z295 u69 69),Z5410,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1046,Z6833,Z1046,Z1046⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7799,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3637⟩,⟨⟨Z459,Z5612,Z459,Z459⟩,⟨(R Z1282 u91 91),(R Z6996 u28 28),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u57 Z2509 57),Z4303⟩,⟨⟨Z599,Z5864,Z599,Z599⟩,⟨Z1720,(R Z7275 u111 111),Z1720,Z1720⟩,(R u126 Z2809 126),(R Z4814 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5248 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,(R Z6682 u116 116),Z864,Z864⟩,⟨Z1956,Z7606,Z1956,Z1956⟩,Z3378⟩,⟨⟨(R u71 Z322 71),(R (R Z5451 u91 91) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6864,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z2187 u110 110),(R Z7827 u111 111),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3727⟩,⟨⟨Z486,(R Z5664 u100 100),Z486,Z486⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),Z7062,(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4490 u100 100)⟩,⟨⟨Z652,Z6058,Z652,Z652⟩,⟨(R Z1760 u100 100),(R Z7356 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u119 (R Z2874 u87 87) 119),Z4865⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5316 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z906 84),Z6743,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1992 7),(R Z7671 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3428⟩,⟨⟨(R u71 Z361 71),(R Z5496 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),Z6888,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2266 u43 43),Z3955⟩,⟨⟨Z547,(R Z5699 u100 100),Z547,Z547⟩,⟨(R u95 Z1484 95),Z7153,(R u95 Z1484 95),(R u95 Z1484 95)⟩,(R u119 Z2652 119),Z4583⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z6222 u111 111),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1819,Z7427,Z1819,Z1819⟩,(R u57 Z2946 57),(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5360 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1004 84),Z6787,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2056 u48 48),(R Z7741 u28 28),(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3503⟩,⟨⟨(R u1 Z402 1),(R Z5530 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1225 84),Z6939,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2339,(R Z4194 u91 91)⟩,⟨⟨Z580,Z5776,Z580,Z580⟩,⟨(R (R Z1658 u94 94) u128 128),Z7209,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2719,Z4715⟩,⟨⟨Z779,(R Z6390 u111 111),Z779,Z779⟩,⟨Z1835,Z7474,Z1835,Z1835⟩,(R u57 Z3033 57),Z5006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29058 ok29058)
