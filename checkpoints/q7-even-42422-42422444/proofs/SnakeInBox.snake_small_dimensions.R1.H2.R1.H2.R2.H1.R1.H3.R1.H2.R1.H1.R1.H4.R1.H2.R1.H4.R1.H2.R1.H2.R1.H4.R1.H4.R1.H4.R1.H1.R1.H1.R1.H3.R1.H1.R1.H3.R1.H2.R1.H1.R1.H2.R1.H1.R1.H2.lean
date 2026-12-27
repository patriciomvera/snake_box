import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s31686 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1105944) (lf 118758262505508) (lf 90117)) (node (lf 10773348927598900822020) (lf 8633850931400998748188) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1468213065706651654) (lf 8855419040162426601526) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 974965) (lf 7453160220494521352200) (lf 974965) (lf 974965))) (node (node (lf 900799099506311300) (lf 918836587893719098) (lf 122060287705182) (lf 900799099506311300)) (node (lf 11879686315) (lf 8412724189696705167388) (lf 11879686315) (lf 11879686315)) (node (lf 14966972619) (lf 1117002666804314176) (lf 14966972619) (lf 14966972619)) (node (lf 3547567) (lf 8781559980984648679432) (lf 3547567) (lf 3547567))) (node (node (lf 5570256915) (lf 16107044875) (lf 5570256915) (lf 5570256915)) (node (lf 12416622757) (lf 8412697176895033917484) (lf 12416622757) (lf 12416622757)) (node (lf 1108007568621060294) (lf 128656283091016) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3506485) (lf 972862191839690772) (lf 3506485) (lf 3506485))) (node (node (lf 8043618172539944263818) (lf 954865381221548056) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96111964126363120197550110) (lf 9371900851529957670964) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1053967672365564066) (lf 136354475212896) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3457381) (lf 118759605059606) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335431) (lf 85771235622940) (lf 909818391173873702) (lf 1335431)) (node (lf 10846928735012479320070) (lf 6863008536317934354460) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502125705) (lf 9150639002936354357302) (lf 119310502125705) (lf 119310502125705)) (node (lf 991349) (lf 6493992579054663139336) (lf 991349) (lf 991349))) (node (node (lf 81000834017453136398098442) (lf 1138752) (lf 1071961172301643838) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 9372062967922403770396) (lf 7449600047) (lf 7449600047)) (node (lf 16174915729) (lf 14630469696) (lf 16174915729) (lf 16174915729)) (node (lf 3293455) (lf 8191020978444014092300) (lf 3293455) (lf 3293455))) (node (node (lf 46731190542357) (lf 900805692213133336) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957911) (lf 9150666019036560490540) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454554312) (lf 125358016593996) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3350935) (lf 828759098391920660) (lf 3350935) (lf 3350935))) (node (node (lf 516127) (lf 136347495432216) (lf 516127) (lf 516127)) (node (lf 9371806279240076607646) (lf 9371972909123995729972) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 66527500738633) (lf 136355548954736) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359091) (lf 8191264178321450680342) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630618117) (lf 94567328645164) (lf 8191264189316566958122) (lf 4630618117)) (node (lf 828759099600830600) (lf 954848888547180572) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410282221763) (lf 109963645616186) (lf 120410282221763) (lf 120410282221763)) (node (lf 1693419988264583272) (lf 7305676339897124077576) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187975) (lf 1144024265575612488) (lf 1187975) (lf 1187975)) (node (lf 62126769446929) (lf 837764092986343468) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794259) (lf 17046683712) (lf 1794259) (lf 1794259)) (node (lf 3522845) (lf 972862191302819852) (lf 3522845) (lf 3522845))) (node (node (lf 1237015) (lf 1080958476085461016) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 102266661453876) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332690034767) (lf 128657088397396) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260747) (lf 7453367392674450538516) (lf 3260747) (lf 3260747))) (node (node (lf 4362330141) (lf 1144030862041055256) (lf 4362330141) (lf 4362330141)) (node (lf 8338874188302428700867) (lf 8855274924974350483510) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130857655943338) (lf 111063023394890) (lf 130857655943338) (lf 130857655943338)) (node (lf 3473789) (lf 855785094605422618) (lf 3473789) (lf 3473789)))) (node (node (node (lf 188423) (lf 1008905281906409524) (lf 909831590682116158) (lf 188423)) (node (lf 129205167022243) (lf 112160655638556) (lf 129205167022243) (lf 129205167022243)) (node (lf 13758980293) (lf 9150611983537613340730) (lf 13758980293) (lf 13758980293)) (node (lf 140204310388927) (lf 7305766411889671651336) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 139277) (lf 1053962168901124186) (lf 139277) (lf 139277)) (node (lf 12148170899) (lf 8043681230626878980140) (lf 12148170899) (lf 12148170899)) (node (lf 117112082825364) (lf 8412697192288196706376) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260715) (lf 8191264172823892541452) (lf 3260715) (lf 3260715))) (node (node (lf 32437673631771) (lf 1144013269854748696) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550758555) (lf 109963242962996) (lf 12550758555) (lf 12550758555)) (node (lf 140202699612319) (lf 125358956118106) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440987) (lf 7453178242589612261398) (lf 3440987) (lf 3440987))) (node (node (lf 2886000675) (lf 16643981336) (lf 2886000675) (lf 2886000675)) (node (lf 125908377215173) (lf 8412616117599299239990) (lf 125908377215173) (lf 125908377215173)) (node (lf 140203773485263) (lf 828743704423596040) (lf 140203773485263) (lf 140203773485263)) (node (lf 98965375057944) (lf 8781559990880253329434) (lf 98965375057944) (lf 98965375057944))))) (node (node (node (node (lf 155659) (lf 128652189450264) (lf 909828290939273254) (lf 155659)) (node (lf 125906229436579) (lf 810733699129049116) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893165251) (lf 123157516910646) (lf 13893165251) (lf 13893165251)) (node (lf 974899) (lf 8781325793804024987656) (lf 974899) (lf 974899))) (node (node (lf 352267) (lf 12483387450) (lf 7453367415764194721854) (lf 352267)) (node (lf 11611185293) (lf 9371954881531346681884) (lf 11611185293) (lf 11611185293)) (node (lf 16040845519) (lf 13690830912) (lf 16040845519) (lf 16040845519)) (node (lf 3227913) (lf 5534689831825006821388) (lf 3227913) (lf 3227913))) (node (node (lf 14161191059) (lf 16644137080) (lf 14161191059) (lf 14161191059)) (node (lf 828761849185206420) (lf 9150566939844758159404) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1108007568620961942) (lf 8855491107652069310536) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3424567) (lf 7231862348601457147924) (lf 3424567) (lf 3424567))) (node (node (lf 1946378261) (lf 1053944574500093976) (lf 1946378261) (lf 1946378261)) (node (lf 105015911309487) (lf 8634058110177997701172) (lf 105015911309487) (lf 105015911309487)) (node (lf 13134604255219359170628) (lf 9150666047623862812768) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3309929) (lf 7453340372176197894166) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597579) (lf 954848892238331932) (lf 909828291207708714) (lf 1597579)) (node (lf 12282290339) (lf 8264961085922410414108) (lf 12282290339) (lf 12282290339)) (node (lf 14564270217) (lf 900822184887844922) (lf 14564270217) (lf 14564270217)) (node (lf 2023543) (lf 6494001586253917896712) (lf 2023543) (lf 2023543))) (node (node (lf 7526974222789667537028) (lf 139647305891904) (lf 909834883848290372) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 8412526040109193527340) (lf 16040468655) (lf 16040468655)) (node (lf 16175079569) (lf 1144034160575987776) (lf 16175079569) (lf 16175079569)) (node (lf 3211543) (lf 6272568601973985820684) (lf 3211543) (lf 3211543))) (node (node (lf 83418980732527781374738436) (lf 1008892084880637976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669463) (lf 7822239241346715402292) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558297154224275530) (lf 136353133035596) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522881) (lf 972874286467776532) (lf 3522881) (lf 3522881))) (node (node (lf 6375596059) (lf 1026930672914726936) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 139650057355316) (lf 5033730115) (lf 5033730115)) (node (lf 1925227) (lf 9372063010803357253738) (lf 1925227) (lf 1925227)) (node (lf 3408249) (lf 999881587628425238) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9463472261) (lf 11543863340) (lf 909828291610361904) (lf 9463472261)) (node (lf 101166882275464) (lf 10469507100) (lf 101166882275464) (lf 101166882275464)) (node (lf 129207314768067) (lf 8412670162993851039802) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712122584) (lf 7305703361494888349704) (lf 16712122584) (lf 16712122584))) (node (node (lf 1302667) (lf 1117004867103031372) (lf 1302667) (lf 1302667)) (node (lf 16174686383) (lf 9371783753541599313964) (lf 16174686383) (lf 16174686383)) (node (lf 14698569875) (lf 1144050653250650176) (lf 14698569875) (lf 14698569875)) (node (lf 3277089) (lf 7010528436916257636364) (lf 3277089) (lf 3277089))) (node (node (lf 10256632915856673923078) (lf 837768490630152216) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1531963) (lf 981883680853590068) (lf 1531963) (lf 1531963)) (node (lf 12913288357932668928030) (lf 8855491114249139077204) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3391821) (lf 972886381095862292) (lf 3391821) (lf 3391821))) (node (node (lf 6509797401) (lf 1053962166686400536) (lf 6509797401) (lf 6509797401)) (node (lf 55530505183301) (lf 954863182198341686) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826572574799) (lf 6051162634893771505672) (lf 69826572574799) (lf 69826572574799)) (node (lf 3383707) (lf 7453340374375221149722) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 1053941278180196404) (lf 1071961177267748926) (lf 1237127)) (node (lf 8633913990596238000266) (lf 8265096193911231774748) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 139650460008506) (lf 1695823) (lf 1695823)) (node (lf 140204243140798) (lf 8781505937789120135176) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 401425) (lf 15033171979) (lf 401425) (lf 401425)) (node (lf 12550824099) (lf 8855337969871575646252) (lf 12550824099) (lf 12550824099)) (node (lf 14564352151) (lf 9150566955237920948296) (lf 14564352151) (lf 14564352151)) (node (lf 3457325) (lf 6272568606372032331796) (lf 3457325) (lf 3457325))) (node (node (lf 85232590831888008332066826) (lf 918834384642424856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1532085) (lf 9371846808334429126708) (lf 1532085) (lf 1532085)) (node (lf 1843297) (lf 131956025983066) (lf 1843297) (lf 1843297)) (node (lf 3162463) (lf 7453223278585886048278) (lf 3162463) (lf 3162463))) (node (node (lf 15235063971) (lf 1144042956669141016) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 9371846809433940754486) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080995317913600174) (lf 7453151213295266594824) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 9328656408) (lf 7453232293481722200100) (lf 9328656408) (lf 9328656408))))) (node (node (node (node (lf 548899) (lf 139647305891864) (lf 7453367402570055188518) (lf 548899)) (node (lf 15369412773) (lf 8043591149838238384156) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 9371954895824997842998) (lf 40136939708425) (lf 40136939708425)) (node (lf 13651122103079349665842) (lf 828747002958528520) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1400971) (lf 109955995140103) (lf 7453376422963449479230) (lf 1400971)) (node (lf 3288719399) (lf 9371972895929856196636) (lf 3288719399) (lf 3288719399)) (node (lf 15101190345) (lf 1008922871206674496) (lf 15101190345) (lf 15101190345)) (node (lf 3195149) (lf 6272559594774731063308) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 1117021359777448042) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 9150593961442522431532) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 9372026963314640552008) (lf 16711885013) (lf 16711885013)) (node (lf 3440955) (lf 7453232284685629177876) (lf 3440955) (lf 3440955))) (node (node (lf 1279038238836817932) (lf 112155286831128) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866527) (lf 8412724202890844700724) (lf 140200551866527) (lf 140200551866527)) (node (lf 125909316706469) (lf 139653278580836) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539307) (lf 972885281718435862) (lf 3539307) (lf 3539307)))) (node (node (node (lf 7158066364012550996100) (lf 1026906486276390940) (lf 8781505956480817807402) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 8855256896282189807644) (lf 12416508069) (lf 12416508069)) (node (lf 58829979623499) (lf 1026922976333267002) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114800375) (lf 7305658325498614562824) (lf 17114800375) (lf 17114800375))) (node (node (lf 139275) (lf 13422878792) (lf 909835983359918150) (lf 139275)) (node (lf 12819226791) (lf 819749694476828716) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069697294480) (lf 1144037459110920256) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3326231) (lf 7453160222693544607756) (lf 3326231) (lf 3326231))) (node (node (lf 117110136348821) (lf 1144000075715018776) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322663) (lf 8633895980591412068404) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066955) (lf 9371927890719907987540) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162439) (lf 909828289731313684) (lf 3162439) (lf 3162439))) (node (node (lf 10671579287) (lf 1144024264971190296) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 9372026952319524274228) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545428901930) (lf 765688910319009804) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506553) (lf 7305658335394219212826) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 837768496066019380) (lf 7453376415266868084784) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 7822320292945868685340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058123378647646346) (lf 8265123232001670463546) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3113076) (lf 855785093397463048) (lf 3113076) (lf 3113076))) (node (node (lf 1433735) (lf 14227767307) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 981879282807078956) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 8043735289215570313288) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211559) (lf 891813890684928012) (lf 3211559) (lf 3211559))) (node (node (lf 12282159251) (lf 954862082686615576) (lf 12282159251) (lf 12282159251)) (node (lf 1414164371814629402) (lf 1053941275965259828) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195679) (lf 9372026969911710318676) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375445) (lf 8191264177221939052564) (lf 3375445) (lf 3375445))) (node (node (lf 6510092313) (lf 1026943867054456856) (lf 6510092313) (lf 6510092313)) (node (lf 97926681115943860034904068) (lf 12214337590) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 110621361578709332567638062) (lf 828739306377019400) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3539327) (lf 972885281986871322) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9739988966106397196292) (lf 100064886784054) (lf 107764488405060) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 9150539909450900865052) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 918844280247222336) (lf 6375989319) (lf 6375989319)) (node (lf 3195139) (lf 8191237149027105013768) (lf 3195139) (lf 3195139))) (node (node (lf 11879456905) (lf 15301927012) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461703204) (lf 8633995055385167888428) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16577667271) (lf 8634085142770878251080) (lf 16577667271) (lf 16577667271)) (node (lf 3211569) (lf 7453160227091591118868) (lf 3211569) (lf 3211569))) (node (node (lf 120407194837147) (lf 1026920777309929496) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482909) (lf 8633995059783214399540) (lf 1482909) (lf 1482909)) (node (lf 1859683) (lf 9150666044325327929434) (lf 1859683) (lf 1859683)) (node (lf 3375457) (lf 7305676347593705472022) (lf 3375457) (lf 3375457))) (node (node (lf 12013887651) (lf 774704902110019612) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 8043735279319965663286) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1974385) (lf 5682272789415183171592) (lf 1974385) (lf 1974385)) (node (lf 112159514787864) (lf 7231979450987862016036) (lf 112159514787864) (lf 112159514787864))))) (node (node (node (node (lf 1204357) (lf 810733698323546123) (lf 891803992664358950) (lf 1204357)) (node (lf 125906229436549) (lf 8633886960198017777692) (lf 125906229436549) (lf 125906229436549)) (node (lf 119310502125765) (lf 128655075131446) (lf 119310502125765) (lf 119310502125765)) (node (lf 1859795) (lf 7453178234893030866952) (lf 1859795) (lf 1859795))) (node (node (lf 42334217805837) (lf 119856096297024) (lf 972888582937722942) (lf 42334217805837)) (node (lf 4228243499) (lf 139648446742556) (lf 4228243499) (lf 4228243499)) (node (lf 16174915785) (lf 1117009263874179136) (lf 16174915785) (lf 16174915785)) (node (lf 3162383) (lf 7231790286609372577804) (lf 3162383) (lf 3162383))) (node (node (lf 15944596496403) (lf 810733698323546136) (lf 15944596496403) (lf 15944596496403)) (node (lf 11437512784544503578662) (lf 131952938975276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709622493385) (lf 9150539935839179931724) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211583) (lf 7305676346494193844244) (lf 3211583) (lf 3211583))) (node (node (lf 86321998758028) (lf 125351036977176) (lf 86321998758028) (lf 86321998758028)) (node (lf 1144019321196298414) (lf 9150593965840568942644) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 125909249589412) (lf 9150666049822886068324) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342703) (lf 8191246163922941165590) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483101701) (lf 1053928084040663068) (lf 972886382572257322) (lf 2483101701)) (node (lf 12416589989) (lf 8043618171436002656284) (lf 12416589989) (lf 12416589989)) (node (lf 99740291233317385855918090) (lf 1144016568389730362) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17114783927) (lf 8781397851398063046664) (lf 17114783927) (lf 17114783927))) (node (node (lf 647199) (lf 1117002666804314119) (lf 999907975907491910) (lf 647199)) (node (lf 35737416622125) (lf 8264961094718503436332) (lf 35737416622125) (lf 35737416622125)) (node (lf 1745107) (lf 1144039658134208576) (lf 1745107) (lf 1745107)) (node (lf 3277083) (lf 7010456379322219577356) (lf 3277083) (lf 3277083))) (node (node (lf 954862087519248530) (lf 954857684640038936) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076626847213796245654) (lf 7379535397975390371892) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489179290) (lf 9371954912317672259668) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293511) (lf 7453340371076686266388) (lf 3293511) (lf 3293511))) (node (node (lf 14966579351) (lf 1008922871206674456) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 8043618185729653817398) (lf 14161600707) (lf 14161600707)) (node (lf 131407411765419) (lf 909818392046288934) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375485) (lf 7453250302382673575962) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221666949) (lf 954862086109429812) (lf 8191264192615101841456) (lf 13221666949)) (node (lf 129205167038635) (lf 109961632350236) (lf 129205167038635) (lf 129205167038635)) (node (lf 182524098199620) (lf 123157785346106) (lf 182524098199620) (lf 182524098199620)) (node (lf 1720444884563640382) (lf 118759604944904) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1695919) (lf 1026940571136852058) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 1116987273641459756) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 8634031099575349706824) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326247) (lf 7453340366678639755276) (lf 3326247) (lf 3326247))) (node (node (lf 13745439023113) (lf 12080021528) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325099) (lf 7822320306140008218676) (lf 12819325099) (lf 12819325099)) (node (lf 140202833862815) (lf 8634085152666482901082) (lf 140202833862815) (lf 140202833862815)) (node (lf 3490133) (lf 999880488116797460) (lf 3490133) (lf 3490133))) (node (node (lf 10625756967207314849808) (lf 15301640216) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 125907840311491) (lf 7527172402059630149686) (lf 125907840311491) (lf 125907840311491)) (node (lf 132507192090831) (lf 7453115184498247565320) (lf 132507192090831) (lf 132507192090831)) (node (lf 85771235328024) (lf 891797395594592282) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 9740205143287027277830) (lf 12214951990) (lf 118760813297738) (lf 9740205143287027277830)) (node (lf 1351106279510458380) (lf 119857237147676) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695943) (lf 1026930672914726976) (lf 1695943) (lf 1695943)) (node (lf 3416479) (lf 8191246156226359771144) (lf 3416479) (lf 3416479))) (node (node (lf 1543675923) (lf 15704580202) (lf 1543675923) (lf 1543675923)) (node (lf 12416622771) (lf 116559775957036) (lf 12416622771) (lf 12416622771)) (node (lf 14967005335) (lf 125357748158536) (lf 14967005335) (lf 14967005335)) (node (lf 3375413) (lf 7010456383720266088468) (lf 3375413) (lf 3375413))) (node (node (lf 120409073901723) (lf 1116992771199516696) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244535) (lf 8265096207105371308084) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 9150612004428334268512) (lf 15369789635) (lf 15369789635)) (node (lf 3490145) (lf 972874286601994262) (lf 3490145) (lf 3490145))) (node (node (lf 29140078338083) (lf 8043555121041219354652) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412670172896167501956) (lf 9371900852629469298742) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 202317723713584) (lf 6493929528659879837704) (lf 202317723713584) (lf 202317723713584)) (node (lf 119856096296984) (lf 972886382169604132) (lf 119856096296984) (lf 119856096296984)))))) (node (node (node (node (node (lf 155653) (lf 196619) (lf 7305676356389798494246) (lf 155653)) (node (lf 12148056227) (lf 9150359765465805717532) (lf 12148056227) (lf 12148056227)) (node (lf 1468216364308684806) (lf 9150566945342316298294) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 958563) (lf 972859992011096072) (lf 958563) (lf 958563))) (node (node (lf 1138699) (lf 981886982677020730) (lf 14497022056) (lf 1138699)) (node (lf 11611234445) (lf 123155772080156) (lf 11611234445) (lf 11611234445)) (node (lf 16040714443) (lf 1144024264971190336) (lf 16040714443) (lf 16040714443)) (node (lf 3383707) (lf 118756383457288) (lf 3383707) (lf 3383707))) (node (node (lf 10134659219) (lf 16107266160) (lf 10134659219) (lf 10134659219)) (node (lf 12416622741) (lf 119858310889516) (lf 12416622741) (lf 12416622741)) (node (lf 999917878626533526) (lf 131954818023496) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3522869) (lf 693635713455046676) (lf 3522869) (lf 3522869))) (node (node (lf 8043618171440365453450) (lf 981886979388424216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96114251527134608856825886) (lf 8265123228703135580212) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1876069) (lf 139653010145376) (lf 1876069) (lf 1876069)) (node (lf 3506533) (lf 999900282413105174) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597575) (lf 900805696709787676) (lf 8781559997477323096102) (lf 1597575)) (node (lf 1324083581831888902) (lf 819740898383806492) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 14564270277) (lf 9150666024534118629430) (lf 14564270277) (lf 14564270277)) (node (lf 958565) (lf 7453223270889304653832) (lf 958565) (lf 958565))) (node (node (lf 112710479126669) (lf 128652189450304) (lf 7453376426261984362564) (lf 112710479126669)) (node (lf 11879702699) (lf 7379508371979579588652) (lf 11879702699) (lf 11879702699)) (node (lf 16175079625) (lf 1053962166686400576) (lf 16175079625) (lf 16175079625)) (node (lf 3326223) (lf 666609717644263436) (lf 3326223) (lf 3326223))) (node (node (lf 46732801155093) (lf 918820090991050776) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 9372062976718496792620) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 8634103159368411021388) (lf 1794139) (lf 1794139)) (node (lf 3375425) (lf 7231916391796985692180) (lf 3375425) (lf 3375425))) (node (node (lf 778271) (lf 139646432968728) (lf 778271) (lf 778271)) (node (lf 4362592305) (lf 128654940913716) (lf 4362592305) (lf 4362592305)) (node (lf 66528037642313) (lf 139654083887216) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424627) (lf 909809595080851478) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483200005) (lf 981879286095626284) (lf 909820590197129258) (lf 2483200005)) (node (lf 101166882275492) (lf 981870486714056732) (lf 101166882275492) (lf 101166882275492)) (node (lf 129206375243971) (lf 8855337977568157040698) (lf 129206375243971) (lf 129206375243971)) (node (lf 206716307161204) (lf 7453250292487068925960) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302673) (lf 13691314252) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 7379535393577343860780) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728707) (lf 1117021358502264896) (lf 1728707) (lf 1728707)) (node (lf 3178785) (lf 7453223273088327909388) (lf 3178785) (lf 3178785))) (node (node (lf 30238650343447) (lf 1116987273641295896) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622839) (lf 900818886352961588) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701915) (lf 131955623329876) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293515) (lf 972885281584218132) (lf 3293515) (lf 3293515))) (node (node (lf 4362330137) (lf 1008926169741606936) (lf 4362330137) (lf 4362330137)) (node (lf 1613893) (lf 9150422830154240180278) (lf 1613893) (lf 1613893)) (node (lf 129207784521898) (lf 5460866824533992112136) (lf 129207784521898) (lf 129207784521898)) (node (lf 3506557) (lf 891813891624452122) (lf 3506557) (lf 3506557)))) (node (node (node (lf 319495) (lf 12080701492) (lf 118760007991358) (lf 319495)) (node (lf 6862972516324592599178) (lf 8633995046589074866204) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980237) (lf 9371972912422530613306) (lf 13758980237) (lf 13758980237)) (node (lf 140203773386943) (lf 7453340364479616499720) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3288473613) (lf 1080983766665396314) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 8265042159511796252716) (lf 12550856883) (lf 12550856883)) (node (lf 118761551593620) (lf 119860189937736) (lf 118761551593620) (lf 118761551593620)) (node (lf 3309867) (lf 909804097522712588) (lf 3309867) (lf 3309867))) (node (node (lf 32437539397651) (lf 837769590141796376) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911276699) (lf 8633977045384704884788) (lf 105015911276699) (lf 105015911276699)) (node (lf 17114587343) (lf 8855464095949909688410) (lf 17114587343) (lf 17114587343)) (node (lf 3473755) (lf 972862191973908502) (lf 3473755) (lf 3473755))) (node (node (lf 11208532131) (lf 17046683672) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 109963377180726) (lf 117111478853765) (lf 117111478853765)) (node (lf 140203773485231) (lf 7010429355525432049672) (lf 140203773485231) (lf 140203773485231)) (node (lf 100064886702104) (lf 118757591416858) (lf 100064886702104) (lf 100064886702104))))) (node (node (node (node (lf 286731) (lf 131950724382744) (lf 118759605190694) (lf 286731)) (node (lf 12148121765) (lf 7379508363183486566428) (lf 12148121765) (lf 12148121765)) (node (lf 927851487757353094) (lf 8634085132875273601078) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 811091) (lf 6125012661583527231496) (lf 811091) (lf 811091))) (node (node (lf 614411) (lf 1053944576715079738) (lf 972885284402790462) (lf 614411)) (node (lf 792728653582860428) (lf 125354795368476) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893214409) (lf 1117004865827602496) (lf 13893214409) (lf 13893214409)) (node (lf 3260681) (lf 5682263784414951669772) (lf 3260681) (lf 3260681))) (node (node (lf 10403111059) (lf 17046757502) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 9371927868729675431980) (lf 1499191) (lf 1499191)) (node (lf 1108007568218308758) (lf 9150639012831959007304) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3522871) (lf 7453223277486374420500) (lf 3522871) (lf 3522871))) (node (node (lf 1946378253) (lf 1116994970222805016) (lf 1946378253) (lf 1946378253)) (node (lf 105015911309471) (lf 8855419039062914973748) (lf 105015911309471) (lf 105015911309471)) (node (lf 13134604255219359170596) (lf 9372063005305799114848) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3359083) (lf 972881983183503382) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1335443) (lf 981870490002604060) (lf 118759605223466) (lf 1335443)) (node (lf 12282355879) (lf 8412535038512355262492) (lf 12282355879) (lf 12282355879)) (node (lf 972888033719779464) (lf 954865381221597242) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8523817079) (lf 828753600028393480) (lf 8523817079) (lf 8523817079))) (node (node (lf 7527046280383705464964) (lf 954873081225707592) (lf 118760409989188) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 98967589650476) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069697327304) (lf 1026943867054456896) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 3227927) (lf 6493929530858903093260) (lf 3227927) (lf 3227927))) (node (node (lf 117108525670547) (lf 1026906483658555416) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841239) (lf 8043600170231632674868) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275482) (lf 139651667968076) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 792714905257377812) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 13422362648) (lf 4228112407) (lf 4228112407)) (node (lf 5570601027) (lf 9150639001836842729524) (lf 5570601027) (lf 5570601027)) (node (lf 61030076604459) (lf 9372063014101892137072) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424633) (lf 7305649328194964455450) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000343173) (lf 1053936880133685292) (lf 7453340386469849055280) (lf 10000343173)) (node (lf 101166882259080) (lf 1053928081825726492) (lf 101166882259080) (lf 101166882259080)) (node (lf 8043708269824413548682) (lf 8855392020763685584954) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712122552) (lf 7453277314084833198088) (lf 16712122552) (lf 16712122552))) (node (node (lf 1433739) (lf 981901276059746388) (lf 1433739) (lf 1433739)) (node (lf 16174686381) (lf 900814488306450476) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 112163608428616) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195173) (lf 7305676342096147333132) (lf 3195173) (lf 3195173))) (node (node (lf 10256632915856606773254) (lf 98960341893144) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 1008905279020466228) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357382577569822) (lf 9150639019429028773972) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3440973) (lf 8191246162823429537812) (lf 3440973) (lf 3440973))) (node (node (lf 4362313745) (lf 1080983764853276696) (lf 4362313745) (lf 4362313745)) (node (lf 55531042054213) (lf 981884780365217846) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438324303) (lf 6124949611188743929864) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408255) (lf 972881983451938842) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1368199) (lf 1116991672963498036) (lf 891820490707484740) (lf 1368199)) (node (lf 8633913991695749628042) (lf 8412670146501176623132) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 9150639005135377612858) (lf 5302214727) (lf 5302214727)) (node (lf 140203706269886) (lf 7305793433487435923464) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 9731940489) (lf 15033524320) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 9150485875051465343020) (lf 12550824083) (lf 12550824083)) (node (lf 14967054535) (lf 9371927884122838220872) (lf 14967054535) (lf 14967054535)) (node (lf 3506477) (lf 828744804740546580) (lf 3506477) (lf 3506477))) (node (node (lf 85232590957989897477251082) (lf 954863182198259736) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1532077) (lf 7822338320538517733428) (lf 1532077) (lf 1532077)) (node (lf 23623114846) (lf 136354072559706) (lf 23623114846) (lf 23623114846)) (node (lf 3277151) (lf 7305658333195195957270) (lf 3277151) (lf 3277151))) (node (node (lf 11476983971) (lf 1117024657037197336) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 8265060179407863906358) (lf 125907840311429) (lf 125907840311429)) (node (lf 9372026984762365821102) (lf 972858892499451912) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 109960223064088) (lf 7453250307880231714852) (lf 109960223064088) (lf 109960223064088))))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704907143184412) (lf 972885282792177702) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 8264952078723155656732) (lf 15369281669) (lf 15369281669)) (node (lf 57729259986953) (lf 125356540198966) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023651) (lf 7010456377123196321800) (lf 2023651) (lf 2023651))) (node (node (lf 1663115) (lf 109960223064128) (lf 972886383914434622) (lf 1663115)) (node (lf 4228259887) (lf 128653330300956) (lf 4228259887) (lf 4228259887)) (node (lf 16174932169) (lf 1026937269984591936) (lf 16174932169) (lf 16174932169)) (node (lf 3244301) (lf 6493920523659648335884) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 1117024658312331376) (lf 14161240211) (lf 14161240211)) (node (lf 65425170161703) (lf 9371954890327439704108) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272265) (lf 9372062992111659581512) (lf 15101272265) (lf 15101272265)) (node (lf 3473723) (lf 972868788909555732) (lf 3473723) (lf 3473723))) (node (node (lf 10537361557) (lf 116553870213144) (lf 10537361557) (lf 10537361557)) (node (lf 140200551833775) (lf 123157382692916) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369781444) (lf 8855491123045232099428) (lf 15369781444) (lf 15369781444)) (node (lf 3244399) (lf 882787997316579350) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1089541) (lf 10470088732) (lf 7453367404769078444074) (lf 1089541)) (node (lf 11208532105) (lf 9371765730346996776988) (lf 11208532105) (lf 11208532105)) (node (lf 58829979639883) (lf 12482773050) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040055) (lf 7453232278088559411208) (lf 2040055) (lf 2040055))) (node (node (lf 253969) (lf 13422362635) (lf 999917877820375110) (lf 253969)) (node (lf 16040452263) (lf 7379517379178834346028) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069563076752) (lf 15301640256) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 3162395) (lf 675616916899020812) (lf 3162395) (lf 3162395))) (node (node (lf 117110136283269) (lf 819749693805658136) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 8855256909476329340980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 8412724220483030745172) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211591) (lf 118759605043220) (lf 3211591) (lf 3211591))) (node (node (lf 12819095707) (lf 1053954470104891416) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 9372062981116543303732) (lf 14161584323) (lf 14161584323)) (node (lf 1630361895557480490) (lf 909811794976522266) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539321) (lf 7453232287984164061210) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 98965375156276) (lf 972886382974910512) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 8043681221830785957916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 8855419042361449857082) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2089087) (lf 882806691161735176) (lf 2089087) (lf 2089087))) (node (node (lf 1695879) (lf 1053958870366240852) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 1008900880973955116) (lf 3691421747) (lf 3691421747)) (node (lf 1531287650685190164) (lf 8265096218100487585864) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3227943) (lf 909828289194442764) (lf 3227943) (lf 3227943))) (node (node (lf 12282224791) (lf 981883680853491736) (lf 12282224791) (lf 12282224791)) (node (lf 1414164371814563866) (lf 1080962874132135988) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321423) (lf 9372062998708729348180) (lf 15101321423) (lf 15101321423)) (node (lf 3391829) (lf 909808495569223700) (lf 3391829) (lf 3391829))) (node (node (lf 10625612833327407104016) (lf 15033171992) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 117111478853827) (lf 1053942375476887606) (lf 117111478853827) (lf 117111478853827)) (node (lf 13503584177088541343790) (lf 7010393326728413020168) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 9059893259) (lf 882790196339834906) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 79791760533807327459983364) (lf 900819990092513334) (lf 909835988728627270) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 9371900838335818137628) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 954873077803057216) (lf 7449731143) (lf 7449731143)) (node (lf 3227907) (lf 8781532959386884407304) (lf 3227907) (lf 3227907))) (node (node (lf 1187977) (lf 15301640203) (lf 1187977) (lf 1187977)) (node (lf 1387172460461703188) (lf 9150503889449974857772) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14564253847) (lf 8855446071655795523656) (lf 14564253847) (lf 14564253847)) (node (lf 3244337) (lf 972859992816402452) (lf 3244337) (lf 3244337))) (node (node (lf 120407060603027) (lf 12214255640) (lf 120407060603027) (lf 120407060603027)) (node (lf 1417373) (lf 9150503893848021368884) (lf 1417373) (lf 1417373)) (node (lf 7181475939) (lf 9372063002007264231514) (lf 7181475939) (lf 7181475939)) (node (lf 3408225) (lf 7453250300183650320406) (lf 3408225) (lf 3408225))) (node (node (lf 15235113123) (lf 7379472334386467536924) (lf 15235113123) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 8265096208204882935862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856913457) (lf 6051207670890045292552) (lf 62129856913457) (lf 62129856913457)) (node (lf 116557292929048) (lf 7453340379872779288612) (lf 116557292929048) (lf 116557292929048))))) (node (node (node (node (lf 1335429) (lf 810733704162213916) (lf 8781541983078813581350) (lf 1335429)) (node (lf 8412526040113556504708) (lf 8855247889082935050268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 131953610063926) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859763) (lf 972862191034384392) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 125353654517824) (lf 8191264200311683235902) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 9150638988642703196188) (lf 7449468971) (lf 7449468971)) (node (lf 13758963857) (lf 1144030862041055296) (lf 13758963857) (lf 13758963857)) (node (lf 3211535) (lf 7305577262904345001996) (lf 3211535) (lf 3211535))) (node (node (lf 29139004465171) (lf 819740897712504856) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503578646) (lf 136350985551916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930389) (lf 8265123241897275113548) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244351) (lf 7453250299084138692628) (lf 3244351) (lf 3244351))) (node (node (lf 1302559) (lf 524312) (lf 1302559) (lf 1302559)) (node (lf 1144019321196298398) (lf 9371954894725486215220) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15369535652) (lf 9372063007504822370404) (lf 15369535652) (lf 15369535652)) (node (lf 3408241) (lf 891795196571336726) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630585349) (lf 1080949681804935196) (lf 891806191687614506) (lf 4630585349)) (node (lf 11879620745) (lf 8264979100320919928860) (lf 11879620745) (lf 11879620745)) (node (lf 99740291233317385788735498) (lf 7822320309438543102010) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023607) (lf 6494019600652427411464) (lf 2023607) (lf 2023607))) (node (node (lf 647215) (lf 1117002667811340360) (lf 1071965570348154950) (lf 647215)) (node (lf 35737416605713) (lf 100067101294636) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698586323) (lf 15704342592) (lf 14698586323) (lf 14698586323)) (node (lf 3293467) (lf 7231817308207136849932) (lf 3293467) (lf 3293467))) (node (node (lf 954862087049461892) (lf 981879282806915096) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 7822257255745224917044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410617757850) (lf 125358553464916) (lf 120410617757850) (lf 120410617757850)) (node (lf 3342663) (lf 972881983049285652) (lf 3342663) (lf 3342663))) (node (node (lf 14966841503) (lf 1026937269984591896) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 8264979114614571089974) (lf 15235342531) (lf 15235342531)) (node (lf 129207851638955) (lf 855777395541000234) (lf 129207851638955) (lf 129207851638955)) (node (lf 3391869) (lf 972870988335497242) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221798021) (lf 954862086377865268) (lf 909823888732012592) (lf 13221798021)) (node (lf 102816082649251) (lf 8633977032190565351452) (lf 102816082649251) (lf 102816082649251)) (node (lf 182524098199564) (lf 9150593969139103825978) (lf 182524098199564) (lf 182524098199564)) (node (lf 1720444884563509310) (lf 999900281473581064) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7600842271574581133446) (lf 14630838362) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282405043) (lf 1144008871808335916) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 8855392028460266979400) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162411) (lf 7453367388276404027404) (lf 3162411) (lf 3162411))) (node (node (lf 1677910025) (lf 1053941275965161496) (lf 1677910025) (lf 1677910025)) (node (lf 12819325083) (lf 8043681235024925491252) (lf 12819325083) (lf 12819325083)) (node (lf 14967070927) (lf 8855446081551400173658) (lf 14967070927) (lf 14967070927)) (node (lf 3539285) (lf 828747003898052630) (lf 3539285) (lf 3539285))) (node (node (lf 1335331) (lf 1117018059967332376) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 7822320307239519846454) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507192090799) (lf 972854494452875272) (lf 132507192090799) (lf 132507192090799)) (node (lf 94567060045848) (lf 972888580521803802) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 9731907717) (lf 1144014370239397942) (lf 999910180299456586) (lf 9731907717)) (node (lf 1351104630041640972) (lf 8634058096983858167836) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1827023) (lf 13422362688) (lf 1827023) (lf 1827023)) (node (lf 3449251) (lf 972888579313844232) (lf 3449251) (lf 3449251))) (node (node (lf 1812111379) (lf 15704342539) (lf 1812111379) (lf 1812111379)) (node (lf 12148170917) (lf 8855392013067104190508) (lf 12148170917) (lf 12148170917)) (node (lf 14966907031) (lf 8634103157169387765832) (lf 14966907031) (lf 14966907031)) (node (lf 3391797) (lf 7231817312605183361044) (lf 3391797) (lf 3391797))) (node (node (lf 120409073868947) (lf 1144014369366392856) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956091) (lf 8412670159695316156468) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 9371972933313251541088) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 855785094336987158) (lf 3514795) (lf 3514795))) (node (node (lf 55528894341157) (lf 8264916049926136627228) (lf 55528894341157) (lf 55528894341157)) (node (lf 43435608825923) (lf 8265123229802647207990) (lf 43435608825923) (lf 43435608825923)) (node (lf 202317723664432) (lf 828744803935240200) (lf 202317723664432) (lf 202317723664432)) (node (lf 123154362794008) (lf 972888581192892452) (lf 123154362794008) (lf 123154362794008)))))) (node (node (node (node (node (lf 286725) (lf 1138712) (lf 7453250308979743342630) (lf 286725)) (node (lf 15369281699) (lf 6715425576528734748700) (lf 15369281699) (lf 15369281699)) (node (lf 1468216364241534982) (lf 9371927874227233570870) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 974947) (lf 8191029983444245594120) (lf 974947) (lf 974947))) (node (node (lf 106507) (lf 1008908580441292858) (lf 130856380727406) (lf 106507)) (node (lf 97318390243469) (lf 8634085118581622439964) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 981896874993221696) (lf 14966972615) (lf 14966972615)) (node (lf 3178761) (lf 1071975467697684488) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 16644104312) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 8634058105779951190060) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568621060246) (lf 136352864600136) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3359031) (lf 6272631656766815633428) (lf 3359031) (lf 3359031))) (node (node (lf 8043618172539877081226) (lf 1008908577555300376) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96114251527134608588390430) (lf 8412697181293080428596) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 55531981545509) (lf 9150639026026098540640) (lf 55531981545509) (lf 55531981545509)) (node (lf 3539301) (lf 101165136936982) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1204363) (lf 918820095219302428) (lf 118758396723238) (lf 1204363)) (node (lf 1324087980348203014) (lf 7527091322972686172188) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 13490495625) (lf 9372026953419035902006) (lf 13490495625) (lf 13490495625)) (node (lf 958549) (lf 972867688592605192) (lf 958549) (lf 958549))) (node (node (lf 112710479093893) (lf 131950724382784) (lf 8191246189211708604484) (lf 112710479093893)) (node (lf 11879702695) (lf 7822230229749414133804) (lf 11879702695) (lf 11879702695)) (node (lf 15101141137) (lf 1080983764853276736) (lf 15101141137) (lf 15101141137)) (node (lf 3195157) (lf 8781316788803793485836) (lf 3195157) (lf 3195157))) (node (node (lf 46732801187861) (lf 954848888546885656) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 819754092523339828) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 9150611993433217990732) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408193) (lf 7305703368091958116372) (lf 3408193) (lf 3408193))) (node (node (lf 2080595991) (lf 954873077803057176) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 131953475846196) (lf 175926223028272) (lf 175926223028272)) (node (lf 1621361844068098148) (lf 139654620758136) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3252619) (lf 8781559988681230073878) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 11543830572) (lf 118758665158698) (lf 4630683653)) (node (lf 96768164659336) (lf 1008892084880932892) (lf 96768164659336) (lf 96768164659336)) (node (lf 129207314784459) (lf 9150485882748046737466) (lf 129207314784459) (lf 129207314784459)) (node (lf 206716307144808) (lf 972870987127537672) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1433745) (lf 13690830859) (lf 1433745) (lf 1433745)) (node (lf 11216124826914795126800) (lf 8043618180232095678508) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728659) (lf 1144042956669141056) (lf 1728659) (lf 1728659)) (node (lf 3211553) (lf 7305658327697637818380) (lf 3211553) (lf 3211553))) (node (node (lf 84022336846697872777953286) (lf 1144008871808172056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622837) (lf 918833285130879028) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701903) (lf 136353669906516) (lf 69825498701903) (lf 69825498701903)) (node (lf 3342667) (lf 882786897804951572) (lf 3342667) (lf 3342667))) (node (node (lf 1946361873) (lf 1026940568519524376) (lf 1946361873) (lf 1946361873)) (node (lf 42336097181763) (lf 900819985864589366) (lf 42336097181763) (lf 42336097181763)) (node (lf 1957999) (lf 5534653800828964536328) (lf 1957999) (lf 1957999)) (node (lf 3539325) (lf 909828290133966874) (lf 3539325) (lf 3539325)))) (node (node (node (lf 581639) (lf 12080021515) (lf 999903583229689918) (lf 581639)) (node (lf 8633859947400709554314) (lf 9150503880653881835548) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758931085) (lf 131953878499386) (lf 13758931085) (lf 13758931085)) (node (lf 140204243271902) (lf 972881982243979272) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 139273) (lf 1117012563684425818) (lf 139273) (lf 139273)) (node (lf 12282388643) (lf 8412616112101741101100) (lf 12282388643) (lf 12282388643)) (node (lf 14967054547) (lf 8634058121173113978952) (lf 14967054547) (lf 14967054547)) (node (lf 3391789) (lf 118756651892748) (lf 3391789) (lf 3391789))) (node (node (lf 50031738724379) (lf 100059853537304) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 8855337974269622157364) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114587295) (lf 9150612001129799385178) (lf 17114587295) (lf 17114587295)) (node (lf 3490139) (lf 6272631657866327261206) (lf 3490139) (lf 3490139))) (node (node (lf 11476967587) (lf 1080992560946429976) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 8855337975369133785142) (lf 125907571875973) (lf 125907571875973)) (node (lf 1144046262788374734) (lf 7231790284410349322248) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 102263909990424) (lf 1071975468905644058) (lf 102263909990424) (lf 102263909990424))))) (node (node (node (node (lf 548875) (lf 136348770959384) (lf 7453340380972290916390) (lf 548875)) (node (lf 15369347237) (lf 7527082315773431414812) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 8855446061760190873654) (lf 1646665) (lf 1646665)) (node (lf 811059) (lf 6272586614173472079880) (lf 811059) (lf 811059))) (node (node (lf 1155211) (lf 1116994971498381370) (lf 882809987549134910) (lf 1155211)) (node (lf 1433647) (lf 8634103132980131954716) (lf 1433647) (lf 1433647)) (node (lf 15101190349) (lf 1144026463994478656) (lf 15101190349) (lf 15101190349)) (node (lf 3293449) (lf 6051198665889813790732) (lf 3293449) (lf 3293449))) (node (node (lf 12013723795) (lf 17046683659) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 123156845821996) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 9371999941716876279880) (lf 15101272277) (lf 15101272277)) (node (lf 3359035) (lf 972867689397911572) (lf 3359035) (lf 3359035))) (node (node (lf 15944730714125) (lf 1144016568389681176) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866551) (lf 9150566944242804670516) (lf 140200551866551) (lf 140200551866551)) (node (lf 13134604253569890156580) (lf 131956697071716) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457387) (lf 7305793441184017317910) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597587) (lf 1008892087766876188) (lf 7305766430581369323562) (lf 1597587)) (node (lf 819750800901554310) (lf 100066027552796) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 981886979388473402) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 7010510420318724866056) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046286980976582794) (lf 1026930672914726923) (lf 1071975471724216388) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 8633886968994110799916) (lf 12819226795) (lf 12819226795)) (node (lf 1008919579920498832) (lf 15033172032) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3277079) (lf 828744804203675660) (lf 3277079) (lf 3277079))) (node (node (lf 117110136283283) (lf 10469212184) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 8264961099116549947444) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224209946) (lf 9372062994310682837068) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195205) (lf 855785094202769428) (lf 3195205) (lf 3195205))) (node (node (lf 6375596055) (lf 1080973869248479256) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 9371999930721760002100) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098570) (lf 909801899371872264) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3449251) (lf 7453223280784909303834) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 1116987274916986924) (lf 7453367408067613327408) (lf 11074084997)) (node (lf 1400875) (lf 1116978477548437532) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 9150539925943575281722) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905708208312) (lf 972874285662470152) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1695883) (lf 1026937272601968724) (lf 1695883) (lf 1695883)) (node (lf 16174686353) (lf 918828887084367916) (lf 16174686353) (lf 16174686353)) (node (lf 1531287650685304900) (lf 8855355999663247949896) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3227941) (lf 7453250294686092181516) (lf 3227941) (lf 3227941))) (node (node (lf 100615985488019) (lf 900818886352863256) (lf 100615985488019) (lf 100615985488019)) (node (lf 32439015923739) (lf 1026919677798383668) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321435) (lf 9371999948313946046548) (lf 15101321435) (lf 15101321435)) (node (lf 3457357) (lf 891794097059708948) (lf 3457357) (lf 3457357))) (node (node (lf 6510092317) (lf 1117012562409111576) (lf 6510092317) (lf 6510092317)) (node (lf 55531042086981) (lf 1008906378532094006) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826438324271) (lf 6272523563778688778248) (lf 69826438324271) (lf 69826438324271)) (node (lf 3441023) (lf 7305793443383040573466) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1630343) (lf 1144013270727770164) (lf 909834889216999492) (lf 1630343)) (node (lf 1417261) (lf 116558702215196) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 9150666026733141884986) (lf 6375989323) (lf 6375989323)) (node (lf 1148553160883421374) (lf 7453367386077380771848) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 11879456909) (lf 1117015862219309152) (lf 11879456909) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 9371846803936382615596) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16577716441) (lf 8412724213885960978504) (lf 16577716441) (lf 16577716441)) (node (lf 3522861) (lf 7010438369321756573716) (lf 3522861) (lf 3522861))) (node (node (lf 85232590957989897410068490) (lf 981884780365135896) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532061) (lf 8412634130898297126964) (lf 1532061) (lf 1532061)) (node (lf 15101321433) (lf 139652607492186) (lf 15101321433) (lf 15101321433)) (node (lf 3318163) (lf 7453232285785140805654) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 1144046255204073496) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 112162400469046) (lf 125908377182341) (lf 125908377182341)) (node (lf 1144046262788145326) (lf 8191020976244990836744) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 109960491499544) (lf 7453277329477995986980) (lf 109960491499544) (lf 109960491499544))))) (node (node (node (node (lf 1106053) (lf 810733698323546119) (lf 7453376409769309945894) (lf 1106053)) (node (lf 125906229502117) (lf 8412526031313100505116) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 9150611981338590085174) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023635) (lf 7231817306008113594376) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 109960491499584) (lf 891817186803892286) (lf 1155085)) (node (lf 7449485359) (lf 131951865233436) (lf 7449485359) (lf 7449485359)) (node (lf 16175079631) (lf 14227767360) (lf 16175079631) (lf 16175079631)) (node (lf 3260685) (lf 828743704692031500) (lf 3260685) (lf 3260685))) (node (node (lf 7748434236364146507923) (lf 1144050654123114616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 8634103141776224976940) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950553) (lf 116561923440716) (lf 16711950553) (lf 16711950553)) (node (lf 3506491) (lf 747678908983590932) (lf 3506491) (lf 3506491))) (node (node (lf 10537361549) (lf 119852807749656) (lf 10537361549) (lf 10537361549)) (node (lf 140200551833759) (lf 8634085131775761973300) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369781412) (lf 9150639028225121796196) (lf 15369781412) (lf 15369781412)) (node (lf 3285391) (lf 7453376400973216923670) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 10469212171) (lf 972885283060613162) (lf 872488965)) (node (lf 12416589991) (lf 837755296893321244) (lf 12416589991) (lf 12416589991)) (node (lf 99739700883462732043010058) (lf 1053944574500143162) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130743) (lf 972868788104249352) (lf 16712130743) (lf 16712130743))) (node (node (lf 385041) (lf 13422911560) (lf 118760544206918) (lf 385041)) (node (lf 16040583343) (lf 7822239236948668891180) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1053967664244621376) (lf 1728595) (lf 1728595)) (node (lf 3195163) (lf 6272586616372495335436) (lf 3195163) (lf 3195163))) (node (node (lf 810733704834072708) (lf 94562295316504) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 9371765743541136310324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489244874) (lf 123159530176596) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227975) (lf 101165002719252) (lf 3227975) (lf 3227975))) (node (node (lf 14966579355) (lf 1117004865827602456) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 837769590544482358) (lf 15235326147) (lf 15235326147)) (node (lf 131407411962059) (lf 118757591523354) (lf 131407411962059) (lf 131407411962059)) (node (lf 3187075) (lf 972868789312208922) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 900818890580885556) (lf 891809490222497840) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 8265042150715703230492) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 9150566947541339553850) (lf 1679437) (lf 1679437)) (node (lf 69826438225983) (lf 891813890416492552) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433759) (lf 1080980468130512980) (lf 1433759) (lf 1433759)) (node (lf 3959857203) (lf 11543248940) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 8412670170690432434248) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260711) (lf 118759604977676) (lf 3260711) (lf 3260711))) (node (node (lf 819742003734659206) (lf 1008905279020367896) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414162721943142426) (lf 1116991671687970868) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17114603743) (lf 8412724223781565628506) (lf 17114603743) (lf 17114603743)) (node (lf 3424597) (lf 118757188763668) (lf 3424597) (lf 3424597))) (node (node (lf 10625756948515482959888) (lf 1117015860944044056) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 125907571876035) (lf 1080963973643763766) (lf 125907571876035) (lf 125907571876035)) (node (lf 13503584176538449985582) (lf 7231754255613330292744) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 1105931) (lf 7453376403172240179226) (lf 1105931) (lf 1105931)))) (node (node (node (lf 9740205138888510980100) (lf 12214919222) (lf 118760544862278) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 8265123215508996046876) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 981894675969933376) (lf 7449862223) (lf 7449862223)) (node (lf 3252619) (lf 7453376393276635529224) (lf 3252619) (lf 3252619))) (node (node (lf 1450129) (lf 15301959780) (lf 1450129) (lf 1450129)) (node (lf 11363716796102272647188) (lf 8265096202707324796972) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16577667223) (lf 9150593976835685220424) (lf 16577667223) (lf 16577667223)) (node (lf 3260721) (lf 675621314945531924) (lf 3260721) (lf 3260721))) (node (node (lf 120409073885339) (lf 1053942375476805656) (lf 120409073885339) (lf 120409073885339)) (node (lf 102266662387868) (lf 9371864822732938641460) (lf 102266662387868) (lf 102266662387868)) (node (lf 6778806339) (lf 125359358771296) (lf 6778806339) (lf 6778806339)) (node (lf 3440993) (lf 765694407004733462) (lf 3440993) (lf 3440993))) (node (node (lf 8338730055520019054755) (lf 7527046286976412385308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 116560447045686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 202317723713640) (lf 6124994647185017716744) (lf 202317723713640) (lf 202317723713640)) (node (lf 116557561364504) (lf 7453367401470543560740) (lf 116557561364504) (lf 116557561364504))))) (node (node (node (node (lf 1597573) (lf 819740903416971292) (lf 972888581327110182) (lf 1597573)) (node (lf 1368103) (lf 9150395794262824747036) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 136351656640566) (lf 14564270279) (lf 14564270279)) (node (lf 1728691) (lf 693629116385280008) (lf 1728691) (lf 1728691))) (node (node (lf 81000833945388945089052676) (lf 1105984) (lf 118760007335998) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 9371999917527620468764) (lf 4228243495) (lf 4228243495)) (node (lf 16175079629) (lf 1008926169741606976) (lf 16175079629) (lf 16175079629)) (node (lf 3244303) (lf 7453151215494289850380) (lf 3244303) (lf 3244303))) (node (node (lf 46731190509587) (lf 837755296490422296) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512784544503480342) (lf 9150638997438796218412) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136903762026697) (lf 9150566957436944203852) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277119) (lf 972870987932844052) (lf 3277119) (lf 3277119))) (node (node (lf 253979) (lf 128649974513688) (lf 253979) (lf 253979)) (node (lf 1144019321196232862) (lf 125356405981236) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66528037642341) (lf 131957099724906) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457393) (lf 8781541974282720559126) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409392645) (lf 1116978478823964700) (lf 8781541985277836836906) (lf 1409392645)) (node (lf 12416491657) (lf 9150422815860589019164) (lf 12416491657) (lf 12416491657)) (node (lf 120410416455883) (lf 8043681238323460374586) (lf 120410416455883) (lf 120410416455883)) (node (lf 2039929) (lf 7010528434717234380808) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 1117002666804314123) (lf 118760812642378) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 9150404810258172526636) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 16107044928) (lf 14295916739) (lf 14295916739)) (node (lf 3326235) (lf 7305604284502109274124) (lf 3326235) (lf 3326235))) (node (node (lf 7822230220957683957892) (lf 1008900880973791256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 8264979113515059462196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999919527894007962) (lf 8634103163766457532500) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162443) (lf 855765300040679444) (lf 3162443) (lf 3162443))) (node (node (lf 999903581552459926) (lf 14227767320) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161633475) (lf 8412553067204515938358) (lf 14161633475) (lf 14161633475)) (node (lf 130857656139978) (lf 909820591069544490) (lf 130857656139978) (lf 130857656139978)) (node (lf 3416479) (lf 7453277323980437848090) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 981883683873701940) (lf 118759067811888) (lf 1105927)) (node (lf 129204361715875) (lf 8855337961075482624028) (lf 129204361715875) (lf 129204361715875)) (node (lf 1495237412451287052) (lf 9371954898024021098554) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1720444884026638398) (lf 101164197412872) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1187857) (lf 14630469643) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 7527172396562072010796) (lf 12550840499) (lf 12550840499)) (node (lf 118761551708356) (lf 9150539933640156676168) (lf 118761551708356) (lf 118761551708356)) (node (lf 3195179) (lf 7453376395475658784780) (lf 3195179) (lf 3195179))) (node (node (lf 1677893641) (lf 1080962874132037656) (lf 1677893641) (lf 1677893641)) (node (lf 12550824107) (lf 8265042163909842763828) (lf 12550824107) (lf 12550824107)) (node (lf 17114587355) (lf 9150593986731289870426) (lf 17114587355) (lf 17114587355)) (node (lf 3359067) (lf 7010456384819777716246) (lf 3359067) (lf 3359067))) (node (node (lf 2617548835) (lf 1144039658134208536) (lf 2617548835) (lf 2617548835)) (node (lf 117111747322053) (lf 8043681236124437119030) (lf 117111747322053) (lf 117111747322053)) (node (lf 140203907735759) (lf 5534689829625983565832) (lf 140203907735759) (lf 140203907735759)) (node (lf 94567328481304) (lf 8191264180520473935898) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 13490004101) (lf 102263910039610) (lf 111063023288394) (lf 13490004101)) (node (lf 1351106279510409228) (lf 9150566931048665137180) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1958095) (lf 1053952271081603136) (lf 1958095) (lf 1958095)) (node (lf 3482023) (lf 8191264170624869285896) (lf 3482023) (lf 3482023))) (node (node (lf 1812127763) (lf 15704612970) (lf 1812127763) (lf 1812127763)) (node (lf 12148170901) (lf 9150539918246993887276) (lf 12148170901) (lf 12148170901)) (node (lf 16577716375) (lf 8855464086054305038408) (lf 16577716375) (lf 16577716375)) (node (lf 3424565) (lf 7305604288900155785236) (lf 3424565) (lf 3424565))) (node (node (lf 6862900449933387776138) (lf 102258876825624) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823350956087) (lf 116560312827956) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442819) (lf 128657893703776) (lf 15772442819) (lf 15772442819)) (node (lf 3391845) (lf 891813891356016662) (lf 3391845) (lf 3391845))) (node (node (lf 10773132750418740527108) (lf 8412490002516081475612) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027628456416746422278) (lf 8412697182392592056374) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16175194289) (lf 7231799291609604079624) (lf 16175194289) (lf 16175194289)) (node (lf 123154631229464) (lf 8191264186018032074788) (lf 123154631229464) (lf 123154631229464)))))) (node (node (node (node (node (lf 548869) (lf 128651921014808) (lf 7453277330577507614758) (lf 548869)) (node (lf 125905692565667) (lf 6862999529118679597084) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512067) (lf 8412724203990356328502) (lf 13490512067) (lf 13490512067)) (node (lf 974931) (lf 675614717875765256) (lf 974931) (lf 974931))) (node (node (lf 221195) (lf 12482723851) (lf 7305793463174249873470) (lf 221195)) (node (lf 11879686285) (lf 9150593952646429409308) (lf 11879686285) (lf 11879686285)) (node (lf 16040714439) (lf 1008918473160097856) (lf 16040714439) (lf 16040714439)) (node (lf 3211529) (lf 999873891047030792) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 16643981323) (lf 12013707411) (lf 12013707411)) (node (lf 12148056213) (lf 8855419034664868462636) (lf 12148056213) (lf 12148056213)) (node (lf 1108004269683425430) (lf 139651399532616) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3408183) (lf 6493992585651732906004) (lf 3408183) (lf 3408183))) (node (node (lf 1286173) (lf 12482723864) (lf 1286173) (lf 1286173)) (node (lf 96114251522628260181950494) (lf 119858847760436) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 57731139018789) (lf 9371999954911015813216) (lf 57731139018789) (lf 57731139018789)) (node (lf 3228009) (lf 7305766419586253045782) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1335435) (lf 954848891969896476) (lf 7453277332776530870314) (lf 1335435)) (node (lf 10846928735012479320070) (lf 8043600157037493141532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502109321) (lf 9372062982216054931510) (lf 119310502109321) (lf 119310502109321)) (node (lf 958517) (lf 6272640657369000624136) (lf 958517) (lf 958517))) (node (node (lf 6346382602072256233604) (lf 136348770959424) (lf 8781541999571487998020) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 8043591158634331406380) (lf 12819243183) (lf 12819243183)) (node (lf 16174882961) (lf 1117012562409111616) (lf 16174882961) (lf 16174882961)) (node (lf 3162391) (lf 6051207673089068548108) (lf 3162391) (lf 3162391))) (node (node (lf 83417800140907063963435012) (lf 981870486713761816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 7379517383576880857140) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 131955086458956) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440961) (lf 7453277320681902964756) (lf 3440961) (lf 3440961))) (node (node (lf 4228112411) (lf 981894675969933336) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 136351522422836) (lf 4765294659) (lf 4765294659)) (node (lf 1621357445551784008) (lf 9150666053121420951658) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3375481) (lf 118757322981398) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630814725) (lf 11543085067) (lf 1071950177185366058) (lf 4630814725)) (node (lf 101166211170440) (lf 1026906483658850332) (lf 101166211170440) (lf 101166211170440)) (node (lf 129207314800843) (lf 9150503897146556252218) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905775325369) (lf 765686710423339016) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695889) (lf 1053954472319729740) (lf 1695889) (lf 1695889)) (node (lf 11216124835161333678096) (lf 9150422824656682041388) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698569923) (lf 1117024657037197376) (lf 14698569923) (lf 14698569923)) (node (lf 3244321) (lf 7453232280287582666764) (lf 3244321) (lf 3244321))) (node (node (lf 10256524826167014998022) (lf 819754091852234776) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136351858475188) (lf 954862082686713908) (lf 136351858475188) (lf 136351858475188)) (node (lf 12913153249393756454942) (lf 139652204838996) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375437) (lf 7453376399873705295892) (lf 3375437) (lf 3375437))) (node (node (lf 4362313753) (lf 14630469656) (lf 4362313753) (lf 4362313753)) (node (lf 46734412161093) (lf 918834384642506806) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826572574827) (lf 5682227753418909384712) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359103) (lf 118759605092378) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1122439) (lf 12080734260) (lf 104465953521726) (lf 1122439)) (node (lf 8633913991695816810634) (lf 8043735265026314502172) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 112713499443340) (lf 136351925076026) (lf 112713499443340) (lf 112713499443340)) (node (lf 140204243271870) (lf 855758702970912776) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 3288473609) (lf 15033491552) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 109962706092076) (lf 12282388627) (lf 12282388627)) (node (lf 14564352199) (lf 8855419050058031251528) (lf 14564352199) (lf 14564352199)) (node (lf 3440941) (lf 5682272796012252938260) (lf 3440941) (lf 3440941))) (node (node (lf 85231410240267290920763402) (lf 900819985864507416) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 9150485879449511854132) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9371954918371161129118) (lf 9371972930014716657754) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3539291) (lf 6493992586751244533782) (lf 3539291) (lf 3539291))) (node (node (lf 12013838499) (lf 1117021358502264856) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 9150485880549023481910) (lf 125908377247941) (lf 125908377247941)) (node (lf 1144046262788374702) (lf 7305577260705321746440) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 9060220952) (lf 7305658340891777351716) (lf 9060220952) (lf 9060220952))))) (node (node (node (node (lf 286739) (lf 139647037456408) (lf 972881984257245222) (lf 286739)) (node (lf 12148056197) (lf 7822230220953321111580) (lf 12148056197) (lf 12148056197)) (node (lf 57729259987013) (lf 9150593966940080570422) (lf 57729259987013) (lf 57729259987013)) (node (lf 679987) (lf 6493947543058389352456) (lf 679987) (lf 679987))) (node (node (lf 1269899) (lf 1144016569262653498) (lf 8781532989073698357310) (lf 1269899)) (node (lf 3288719403) (lf 9150611967044938924060) (lf 3288719403) (lf 3288719403)) (node (lf 16174932173) (lf 981901273039798336) (lf 16174932173) (lf 16174932173)) (node (lf 3178765) (lf 6124985642184786214924) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 17046790270) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 8634085127377715462188) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368585) (lf 9150666034429723279432) (lf 14564368585) (lf 14564368585)) (node (lf 3391803) (lf 7305658332095684329492) (lf 3391803) (lf 3391803))) (node (node (lf 1946329101) (lf 109955995140120) (lf 1946329101) (lf 1946329101)) (node (lf 140200551866543) (lf 9371927873127721943092) (lf 140200551866543) (lf 140200551866543)) (node (lf 13134604255219358924836) (lf 136354743648356) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3506539) (lf 7453367393773962166294) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597603) (lf 1026906483658555403) (lf 7453340383171314171946) (lf 1597603)) (node (lf 11879637157) (lf 8633895967397272535068) (lf 11879637157) (lf 11879637157)) (node (lf 50032947060803) (lf 1008908577555349562) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523800631) (lf 7231871349203642138632) (lf 8523800631) (lf 8523800631))) (node (node (lf 7527046286980775231620) (lf 1026930675532202056) (lf 999906876395864132) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 6863008545114027376684) (lf 16040452267) (lf 16040452267)) (node (lf 1080977173958426768) (lf 1117015860944044096) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3293463) (lf 7305586270103599759372) (lf 3293463) (lf 3293463))) (node (node (lf 117108525670533) (lf 1116978477548142616) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 100067638165556) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 8265123246295321624660) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342661) (lf 891813891221798932) (lf 3342661) (lf 3342661))) (node (node (lf 6375858207) (lf 1117002666804314136) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 9150666023434607001652) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098538) (lf 666609718516678668) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473785) (lf 972867689800564762) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221568645) (lf 819754097556504628) (lf 972885283463266352) (lf 13221568645)) (node (lf 58827831877675) (lf 1144000075715313692) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 9371900854828492554298) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16711876792) (lf 792708308187611144) (lf 16711876792) (lf 16711876792))) (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (node (lf 1080961229026328720) (lf 954857684640202796) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531287650685304852) (lf 9150503904843137646664) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3162407) (lf 7453277316283856453644) (lf 3162407) (lf 3162407))) (node (node (lf 10671546515) (lf 918833285130780696) (lf 10671546515) (lf 10671546515)) (node (lf 1414164371814629418) (lf 12080119860) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202833862875) (lf 9150666041026793046100) (lf 140202833862875) (lf 140202833862875)) (node (lf 3490125) (lf 972888580119150612) (lf 3490125) (lf 3490125))) (node (node (lf 4362280977) (lf 1144034160575987736) (lf 4362280977) (lf 4362280977)) (node (lf 97926681079912863791333380) (lf 1026920777310011446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13503521126143666798638) (lf 6493884492663606050824) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3506559) (lf 7453367395972985421850) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122313) (lf 837769595577647158) (lf 118760410644548) (lf 1122313)) (node (lf 26941055131685) (lf 8634031075386093895708) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 9372062984415078187066) (lf 7449731147) (lf 7449731147)) (node (lf 3187075) (lf 972885280778911752) (lf 3187075) (lf 3187075))) (node (node (lf 1187981) (lf 15301640199) (lf 1187981) (lf 1187981)) (node (lf 1482805) (lf 112161729380396) (lf 1482805) (lf 1482805)) (node (lf 14967054487) (lf 123158724870216) (lf 14967054487) (lf 14967054487)) (node (lf 3178801) (lf 7305586274501646270484) (lf 3178801) (lf 3178801))) (node (node (lf 87421711769747) (lf 1008906378532012056) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482925) (lf 112162266251316) (lf 1482925) (lf 1482925)) (node (lf 15101313240) (lf 9150639022727563657306) (lf 15101313240) (lf 15101313240)) (node (lf 3342687) (lf 6494019608349008805910) (lf 3342687) (lf 3342687))) (node (node (lf 15235080355) (lf 1144050653250650136) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167502018) (lf 9371864823832450269238) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1144045712696787118) (lf 666607518621007880) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 112159246352408) (lf 909828290805055524) (lf 112159246352408) (lf 112159246352408))))) (node (node (node (node (lf 1138821) (lf 810733703893778460) (lf 972886382303821862) (lf 1138821)) (node (lf 125905692565637) (lf 98966515908636) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 9371972910223507357750) (lf 13490512069) (lf 13490512069)) (node (lf 2023603) (lf 7305604282303086018568) (lf 2023603) (lf 2023603))) (node (node (lf 42333143932933) (lf 112159514787904) (lf 8781541996272953114686) (lf 42333143932933)) (node (lf 3154468903) (lf 136349911810076) (lf 3154468903) (lf 3154468903)) (node (lf 15101173961) (lf 1053958868151468096) (lf 15101173961) (lf 15101173961)) (node (lf 3293453) (lf 7010429357724455305228) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 774704900767711256) (lf 1220629) (lf 1220629)) (node (lf 11437260579116744491030) (lf 9150611975841031946284) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711885001) (lf 8855392030659290234956) (lf 16711885001) (lf 16711885001)) (node (lf 3522875) (lf 6494019607249497178132) (lf 3522875) (lf 3522875))) (node (node (lf 10537312397) (lf 123151745286168) (lf 10537312397) (lf 10537312397)) (node (lf 860289795624386718) (lf 8855446060660679245876) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 125909249589412) (lf 9371999957110039068772) (lf 125909249589412) (lf 125909249589412)) (node (lf 3309935) (lf 972886381230080022) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1409359877) (lf 10470121500) (lf 7453376411968333201450) (lf 1409359877)) (node (lf 12416508041) (lf 7822257242551085383708) (lf 12416508041) (lf 12416508041)) (node (lf 99740291179273090748661770) (lf 1116994970222854202) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2089207) (lf 747672311913824264) (lf 2089207) (lf 2089207))) (node (node (lf 647185) (lf 1080973871060746312) (lf 1071975471858434118) (lf 647185)) (node (lf 1450033) (lf 8043600165833586163756) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1117018059967332416) (lf 6107603027) (lf 6107603027)) (node (lf 3244315) (lf 828747003226963980) (lf 3244315) (lf 3244315))) (node (node (lf 954848892909928580) (lf 900814488306286616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 837768491032854580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489244826) (lf 9150593983432754987092) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260743) (lf 7305766418486741418004) (lf 3260743) (lf 3260743))) (node (node (lf 12819095703) (lf 981901273039798296) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 7822257256844736544822) (lf 13624729795) (lf 13624729795)) (node (lf 131407411962027) (lf 909817292534661156) (lf 131407411962027) (lf 131407411962027)) (node (lf 3219847) (lf 7305676349792728727578) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 918833289358835764) (lf 972888581998198832) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 8412616103305648078876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 9371927876426256826426) (lf 42336231399437) (lf 42336231399437)) (node (lf 1720444884563640414) (lf 909828288926007304) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1695903) (lf 1008926169741606919) (lf 1695903) (lf 1695903)) (node (lf 3557187619) (lf 1053936877918748716) (lf 3557187619) (lf 3557187619)) (node (lf 119311307530389) (lf 116561655005256) (lf 119311307530389) (lf 119311307530389)) (node (lf 3309863) (lf 7305766414088694906892) (lf 3309863) (lf 3309863))) (node (node (lf 1677910037) (lf 1026919677798285336) (lf 1677910037) (lf 1677910037)) (node (lf 12819325107) (lf 1144013269854847028) (lf 12819325107) (lf 12819325107)) (node (lf 15101321375) (lf 123159932829786) (lf 15101321375) (lf 15101321375)) (node (lf 3473749) (lf 1071975468502990868) (lf 3473749) (lf 3473749))) (node (node (lf 10625756967207314882576) (lf 1144037459110920216) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 117111747289283) (lf 1116992771199598646) (lf 117111747289283) (lf 117111747289283)) (node (lf 140203907735787) (lf 7305541231908302716936) (lf 140203907735787) (lf 140203907735787)) (node (lf 85770966892568) (lf 972886381498515482) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 9740205143286557491204) (lf 12214255627) (lf 108864000032838) (lf 9740205143286557491204)) (node (lf 1351106279510458404) (lf 8412697168098940895260) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695947) (lf 1008916274136809536) (lf 1695947) (lf 1695947)) (node (lf 3318163) (lf 972886380290555912) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 1117018061242564708) (lf 1204243) (lf 1204243)) (node (lf 1387172460461588500) (lf 8412670155297269645356) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967005383) (lf 9371954905720602493000) (lf 14967005383) (lf 14967005383)) (node (lf 3309873) (lf 6272586620770541846548) (lf 3309873) (lf 3309873))) (node (node (lf 120407194820755) (lf 1080963973643681816) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564735) (lf 8043735278220454035508) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 8634103170363527299168) (lf 15772459235) (lf 15772459235)) (node (lf 3473761) (lf 7453277321781414592534) (lf 3473761) (lf 3473761))) (node (node (lf 1351717) (lf 7822194192156302082076) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 8855392018564662329398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1657386792662138928) (lf 6272568599774962565128) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 119855827861528) (lf 7453376408669798318116) (lf 119855827861528) (lf 119855827861528))))) (node (node (node (node (lf 1204359) (lf 837755301926486044) (lf 8191264187117543702566) (lf 1204359)) (node (lf 30239724199971) (lf 9371756723147742019612) (lf 30239724199971) (lf 30239724199971)) (node (lf 13490512009) (lf 139650191573046) (lf 13490512009) (lf 13490512009)) (node (lf 135255098540210) (lf 6272631650169745866760) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 81000834017446539126980612) (lf 524299) (lf 1071975471321563198) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 9150666010240467468316) (lf 7449468967) (lf 7449468967)) (node (lf 15101173905) (lf 1026940568519524416) (lf 15101173905) (lf 15101173905)) (node (lf 3260687) (lf 972858892767887372) (lf 3260687) (lf 3260687))) (node (node (lf 29139004497941) (lf 85766202163224) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 9371999926323713490988) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930377) (lf 9150593979034708475980) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309887) (lf 765693307493105684) (lf 3309887) (lf 3309887))) (node (node (lf 253975) (lf 131948912050200) (lf 253975) (lf 253975)) (node (lf 1144019320927797406) (lf 8634103146174271488052) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 62129454227529) (lf 136355146301546) (lf 62129454227529) (lf 62129454227529)) (node (lf 3482023) (lf 972888580253368342) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 1144000076588236828) (lf 972888581595545642) (lf 2483134469)) (node (lf 12416589961) (lf 900805692213428252) (lf 12416589961) (lf 12416589961)) (node (lf 129206509478091) (lf 8265042167208377647162) (lf 129206509478091) (lf 129206509478091)) (node (lf 1693419988264583272) (lf 7231889363602151653384) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187979) (lf 1117002668079775816) (lf 130856380121192) (lf 1187979)) (node (lf 62125695672337) (lf 9371765739143089799212) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916691) (lf 16643981376) (lf 14295916691) (lf 14295916691)) (node (lf 3490077) (lf 7453178237092054122508) (lf 3490077) (lf 3490077))) (node (node (lf 954862087519248516) (lf 11543085080) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416639157) (lf 8412553066105004310580) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 9150611997831264501844) (lf 1826911) (lf 1826911)) (node (lf 3195211) (lf 7305793440084505690132) (lf 3195211) (lf 3195211))) (node (node (lf 2080612377) (lf 1117009263874179096) (lf 2080612377) (lf 2080612377)) (node (lf 15235375299) (lf 102266795671606) (lf 15235375299) (lf 15235375299)) (node (lf 130857656139946) (lf 1071950177655177258) (lf 130857656139946) (lf 130857656139946)) (node (lf 3441021) (lf 972874286870429722) (lf 3441021) (lf 3441021)))) (node (node (node (lf 73735) (lf 981883684142137396) (lf 882809992917844030) (lf 73735)) (node (lf 129205167055019) (lf 9150485866255372320796) (lf 129205167055019) (lf 129205167055019)) (node (lf 182524098150412) (lf 125356808634426) (lf 182524098150412) (lf 182524098150412)) (node (lf 140204310388959) (lf 7231979435594699227144) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1140957193) (lf 14630871130) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 7822320301741961707564) (lf 12148170915) (lf 12148170915)) (node (lf 118761551708308) (lf 8265123239698251857992) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244331) (lf 972888579582279692) (lf 3244331) (lf 3244331))) (node (node (lf 1269787) (lf 1116991671687872536) (lf 1269787) (lf 1269787)) (node (lf 12550824091) (lf 8412616116499787612212) (lf 12550824091) (lf 12550824091)) (node (lf 14967070879) (lf 9371954915616207143002) (lf 14967070879) (lf 14967070879)) (node (lf 3391835) (lf 7305604289999667413014) (lf 3391835) (lf 3391835))) (node (node (lf 2885984291) (lf 16107044888) (lf 2885984291) (lf 2885984291)) (node (lf 125907840344261) (lf 8265042165009354391606) (lf 125907840344261) (lf 125907840344261)) (node (lf 140203907735727) (lf 5682263782215928414216) (lf 140203907735727) (lf 140203907735727)) (node (lf 98965106622488) (lf 909811794104107034) (lf 98965106622488) (lf 98965106622488)))) (node (node (node (lf 13490069641) (lf 900822189115768890) (lf 1071967774337515594) (lf 13490069641)) (node (lf 97318390292645) (lf 9371927859933582409756) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1080973869248479296) (lf 13893198023) (lf 13893198023)) (node (lf 3514795) (lf 909801898499457032) (lf 3514795) (lf 3514795))) (node (node (lf 5570224147) (lf 16107233392) (lf 5570224147) (lf 5570224147)) (node (lf 99517816152213) (lf 9371900847131911159852) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577519767) (lf 9150611991234194735176) (lf 16577519767) (lf 16577519767)) (node (lf 3473717) (lf 7453178241490100633620) (lf 3473717) (lf 3473717))) (node (node (lf 8043492070650799079562) (lf 900822184887795736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216705591) (lf 9150539922645040398388) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772442787) (lf 131956428636256) (lf 15772442787) (lf 15772442787)) (node (lf 3424613) (lf 909828289865531414) (lf 3424613) (lf 3424613))) (node (node (lf 10773348923200854310916) (lf 94568469331996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027628456416746422278) (lf 119858981978166) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16175186096) (lf 7305586267904576503816) (lf 16175186096) (lf 16175186096)) (node (lf 125353654517784) (lf 909817291662245924) (lf 125353654517784) (lf 125353654517784)))))))
set_option maxRecDepth 524288 in
private def p31686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ce8b68732a4270eb4909517ba2f602f2918c297229d48be07a869ca45b1ccc39fc7b70e7d1a7604882a301b5113e049844e87ff02f434c869d0f6a1e94342873507fe01ca229c09308a548ae03582a501b5489e0d38087244d48a6188915aa44f03f4912c3112351488e12b800f02cd488601a809ea43f46d436f521d81ce11ac8c9521b81ce11c48c946a38d4602f2355c6df0f4a1aac90a52198caa152a90bc0bd0d321ed43428074a42b017c0ad8146a42716ac21d521186f2074a8c9c41300be464a8eec15b23b9483e34c80bca2a7454c11146d78dae1db4357814aa41b11941d784db07e1482e02b83050269480e02f9202a2bf457c36f5209a36a1bca903c6850f6a1a9c0a3520580be01e2901c03900e148060ad80e50522456a8ffc05f0076105403951fd87460b1a8adc05f230e1db436b8221001e00148ad518780be1a343579186a2f745ec112414980be056c0a4471d8f2a1c728f4c0fd034a02241a5831102ce47a48fdd17d0d6d459e00980bd22ce19c28fcc76d0dc547de0db8334a3eb036425851f1834e021c8f851f38206471239dc7210e7547c61c0816723df1c7c3b686baa3db1a6c05e5169869602f48b48166a3d746dc0e951e981fa0512128c34b04a1479e153839ca3cb022412851d58c4247528f1c37b0749478605e854103ad477e3e5870f8f7a1c3a8eec05f01ca067c0e9814522fa1b1a8edc7950dc14766371876d0d2d475e04680ed050a467a320c6410f7719443d487bd0f75190e31084b70c8546be31391aea3ab18ac320475f8f7a1d7a3d5c7ad0f551a8635080bc8ea71ef43a951d38c4e055c17951d185aa0bca887c6db221e0b0a8cdc1e10e47466c8a7470d874a1c8c38651cf85aa0bc631382f0a18f431c32851cd85b20dfc1a851cb88fa036a8e4c4890acd471e07589fea38b01a40db832502a946be16a91aea38702f48b386dca3831ed436d51bf8ada141a8dec15b00e146ee05e917b229d46e63d286d2a36f1b1c8dac7a50d11469603191a4a36715a40eb51b182b6074a8d4c061235146be17891ada2560d428d5c7c90e1946a605e869d0ceb19d4355814aa34f1b748c082c4a34b00dc03846918f6e1a42870c6110ca243843d047c78f8e196a8a2c6212289468e882858aa34303bc8cfc053014d4676044806303c2462c8cdc2530da246663db86dca2f745ec369519780c6462a8c8c19d031602f404e86990f6a1a3a4ffc08d0092029a33bc9ff142e07ec545466f8d9e1b5c33786770d0a1ce48c851958d3a02f28c9c0bd0d321a7433786750d0a1cd48c8c3ff00e9463e3d28734a31b159c280518b83c2088a8c4c3ad0809461e03880030289461604d82c323071a448c0c7b70de145fe049847701b545f63d286aaa2f71e9434e46f78cee1bda1ffc00707fd45e63da86a6a2c701848b1517780c200e4072815b229701c405e914b0d0945d63ca86b8a2e706940a2517185620ce28b7c7b50d9d45b63db86b48e631ed4398516b817a45a635a91678f6e1a6a3a0c6b90f2a1d028b2c6c303a906060478180a2c703f48b0c0bd0d3a457e33a86ab028d457608181548d5b1ab43ca86d4a2b7051403891598d4e1ed434246a58f6e1a928a8c09122a143fe04990fea2af19dc36b51558ae616b4341c6830f15454e36b80bd0cee1a828a8c2ad04cd453e0f08220a29b0b0c05e86ef22971ed434c479d8bee19f633e879c87371f1c32c4185811e06121ccc39b01aa0e62385c3dd09b91a06340870aa25744ac38651498a22193289ec1ed03de187a33fd13d0ad5190e26787590c8619fc3d8514786a2183c29551458f8e439a8a1c2cd0bfd439e315865a8cf319e43dd90e6a23f447c38646fb8f7a1bea33dc7ab0cf61c9c1d247bf8f7e439a8a0c2b7074944fe31a86488f8f1f1c341c6830f731ee4328513da2521dca89dd10100611c8e3418722a27312dc29551378c5e196a89ac13109bd1c163e487048eab1d5433d91338f7e1942898c56b225f1d4c3de8772a25b1f1c895c7c90df1440e17986fd8ca2440c37e51298cf21eec32851278c42190a3d1c7a30c2144963d68754a24718c433351218226044430f475d8f921d7288fc7c90f4d447633d87090635446e3d686fca23300ac0168580a22f07cc157826489670ab413144ab8956031c25943198c5e0df418c5115803200b41f8511389f613dc08a42ff85fe041c09a5111820604d2887c7b50ddd102e036840aa21b1cdc885c7950d59442606680d30061441e311858f220b19443bf91038f5a1efa880c1e703d2187a87fc48108a543f63198648a1f7122406d50f98c26186428247698f6a1da287bc103026d43d656c836b186d142615485ec8a07142430a8502a1e708442cd50f1a1de140a874c093076243a2877c47900da105c1d7840aa1db019c23c841f081543ae03380f3084a0202874c46108ee112a10cc651074a1eec3de8724841308641048030a18f1efc33d86fd0f7619e43d490c6a1cf188432850e58a52438e328875d21c31f243dc50df855e099a86ec1eb04c5436e31086410b1643663d4877d8f7a1df286bc6510dd21e7c3e044a58922129406d50d58cb2434e3d390d18f921f1a867c11302fd4336310862d0c85432e25e84bf0061432631090c78c86182417850c585b20de41a750c383d60aac11650c1857a09da31fc6210c7d) (ReplayFast.packedGroup 6 0x11c47ea846509e6137236dc69b017a11c47ea84f31fb51a2602883030269074e1d181a101ce07840448293011a05748d286850d121ed43d286db0d8e094c0e9826d04de061c8d08fac8d6b022414980691c663ecc07381a706960e8c9248f110206055406181b9203e493c3db86b50dba095c7d1800f2481493e02f869b017a11c480a84f3203949260ae8189229e074a8d9c0e72349443e8878fbd200e409c39ac29d010e078439a510f80f20a4c88791b31f72021c0d380e90746493c766818b24d64924814526b806601347f58275230949267668fb9010e018c034926b0206055406181b9010208f48208feb24ce4922935cecd1e3600f47dc818b01d2021c8c2827524d308f47f5524f87460a4c9279028a4cf11c420f903693ff012407589ff06de04d2927c04900d208f47f581dd01d60204074924f04da27fc1b8834724cb145c87e524f80c60b0c92786f2a3c3018c92786dea3670a4c04481e123c246cc75f8271240d46ce0f0829323663b4c931c0e304e2062c928526181ee040c8c0925f8316062474e51b383c246cc138826f24bb08f476151b3852602241a591b304ad4946044834b04ae1b8c3b686972302000c04d51e1a3c2488e7e281e101120a4c11e8fad04de481e8d98252a3c3078404480630526069c1a582570dba1b8c3db876d0d361b1435d9207230205ac07b91e1052601a407483a303ae055405e81b90a8241ea8f0c6dd0f6e1b1434d808900c60a4c03491b302aa09bc11e81b91ffa03a41d191e0a40f03ac0c389ff04da46ca8dec1891e6146ce36e87b70de20e0e07482930705467e138826f1d85460604481a7069649740b3510fa00a3ecc1d180e906960a4c8879008a29f022436486c50f2a1edc37086b52445443e044823d1fd2077c137910f04ad08868c086dc80f301e4110900d2113412c81790610daf1ae4148919c8d7309bc11e8ff2844308847de9007204e3ddc04381a7069603f4031829d03c20c44931422185260aec35c8221052602240f086d71ec21cd61a582570e471b7c369c7a50da6465a36bc31103c2022403182930dae3afc13887228daf0c440f0808900c60a4c1a592608d730a4c8028fb31eda3b1c04481a7069603f413882550dc61db435d818b02cd0fee20f901485770a4c15d83fb04433ee47b981a7062240a407e80630dae018c11e82211fd50fee14982231ec20c440f0808900c6453c36987a50dbe094c1378fad047a3f12111c1e101120a4c1a582570dbe1e9436981e100c60a4c11142bb809203ac03390051f663db403083fb016e0aec36f87a50e6a0204875840d083e404480a83a707f90aee7b680fd06960224075829304ae09547d181df0576061c7f491f1047a4942355c06122bd0fee7b680fd034e40141a5808905260fec0c381670d721e54370825703be17267f4823d20110fee075829313fe3e8c13686dd0f6e1bc41c1c3a3058501e61fd8383201a412c7e4902f1cc63e240ad82910b921aac79c8051034a0784043829100c6061c35380ef00f11a9e07e81a50d0a1ed4353921480f3039c03c840d2112094c36e87b70d361b1437880bd03aa0b1423485690be212c2844c0e700e200ec844808d04da119405546ab81fa06940738063240e46922e4d19d011a09b413791a11fe50e0e1fd8383200e40147198fb31eda02241a581a701fa17240b381870d560a4c8cdc0ef1f470224046825704aa077c136919f1fd11726073805f0696022414986b70d721e943ca86890dc2095c00291bc87070fec0468063053a466c92883111ec23ddc7008f73010e069c073834b03c2095c36f86dd0dc61e943db876d0d121b3434d86c50de21c6435d80bd08d2497c2918fa31f420e8c8fe8383058617c42e4865304da09bc7d28f690bda014c06280d5014e159c0c391b29f47039c05e84711f2a43bc7c7803b00ea10547d1525f810e05b40b580f7000603ec0c38ef100a204d417783051ed209bc0fe519ba4be38647de8f610356480233ac6130b850fee1fd86752336401c8028e331f663b1c149808924ab0d2c073803504e20954371876d0d2e062c04d519b862249547b0467587f6466c1fd8087034e497c80390051c663db476382930696017c07e82710cea095292fc1a7010e018c14e925f204e3ddc1a581e101fa498e12b86758cea1b7a92fc29d00c6021c92f834b03c2498612b86df0f4a1b4c8a7525f834e3dcc9008e4287f740348258fc9205e398c7c48ed900c60a4404381e101ce069407e803504e2094c36f86dd0dc61e943db876d0ce61a2434d8697002601d405e809f078a0fec84490ef2121466e7d98fbd1d7e3ee4031829d010a09c48cd525da3b6095a92dc56724b3130429d52578bae19aa8edd1db0d7149560438063053a0c447bb8e011ee63ac4073834b03c200d413882570dbe1b7437187a50f6e1db434486f10d2e01c416181c70135494e8c3871f8eda1c7a928d00906223dfa3a2c7210e891ace3da86b2a49f1e943698222a49b03e40ab8144a49700b41fb51c3a386095a86fc09121bd43ae02790eaa49309d4071914ca48f15a4075804900ce075c0c380a9092e0202922c0630445490e03392428d3f1a7c05e52438a260202920c18702cd47a603191e8a47f03d423c80daa47b03d491dc47b01b508860ee8220a4730b2406d5237811246a291ac7310d09)) (q (ReplayFast.packedGroup 6 0xbfe36f91b920ad0aee0f082910676095c129834b04e23b620e9c25500f20c2c0e9917a83af056c77041d38576095403c81d31f7240bc7218087034e0e8c82c8f1b06161e647b98051205e039c148808d00c640fc81484ef2082075c11381dd1fd60bfc81b87c92085075e1d186d522ae45bc364871d0d421bbc1c283830a8a09b40eb80ef030e029a0e9c25505220aec0318079061602240f081d31cc63f240738799033a1ae482b8f891e721b448ab91990d42094c1378ff300a2023484c84ef213611c4848906105ff040c034832906420c1409d84d70c3e44041dd803083a70784044829100c60c2c82b86d10daa455c8cc86c90e3a095c129834b04de38647d680e703a60e8c3cc81a11dfe0e147b086a105fe061c0eb85451fb613bc7ee42ff8206014c17f8135060a1ad631d83348577095403c830b22f6095403c830b05761ad4817902901d601240408fb9010e03a40ce83a30522018c11e8feb03ba089c36a91570d921c74350838508d2499c32990410372452492d46b58d6a488c7e446d781f61f0a35ac1e10522415c368919904ae094c1a586b48577095403c82bb06661b5c817517ba0963ef4813917785320d2c0f0871984ae0cee36f91b9044d0cce19986170675095603c830b1f664034802900706960a6438c8ec704e20954370871d074642228b9c0fd02951c667d9900d034e401414c834b200e01e418583a307021c648cc8257001e47c40c3919aa2bf06b48af515d8352458a8a9c085230945260469246a22f018c8a9510f80c645ea86ec0e12321433e045921c8f930a4490d466f80ca19ba3e2c19f22ed1f0e14c918084a3022412847c1852647f23dec08b24251ede23a92188f6b0a7491347ad88da46223d2c19f24991e8e036923e8f3f067c90a4799833e48023cbc08524411e5614b919c80eb017c03a407180be01c203bc05f00ed01ce02f80728b1b188c2c64167810e059a04fc085013d094e044825282d3021c0b4416d810e05b2200c0650801026e042809a886f022c21b43fd80ca0ff2202c0650809100e032840282d7021c0b5422780c6089a112c0630449052e030814a828f01840a3414580c2051221ac08b086910e60458438813b021404e40a1810a028217ac62705e90bce31382f285ef189c17b44d38c4a134a268c62509a1133e31284ce84af022412b443b811610ea322c6210c89133631284cc84ab022412a458f8c46163a2c4c6230b11162e311858a8f0f1eb43d147098f5a1c223bfc7ad0efd1d263de87488dcb1ef437240138f4a004a3bdc7a50f0d1b363d286cc8e7b1ed4907472b8f6a1cf2394c72b0e511c5e39587168e071cac38146ed8e561bb2360c72b0d811de63bd87788ecb1dec3b247598ef61d623a7c77b0e9d1afe3bd86be8f1b1e7c3c6474d8f3e1d323c0c79f0f0118463e486108f171f243c547218e421e623b7c7210edd1cbe390872e8edb1db43cb47898eda1e223b5c7950ed51b263ca86c88ce31edc338472d8f6e1cb2365c7b70d9519463e286508f431f0c32846738f821942308c7a10c21004e33980128ce319c400950c381ca017c8ae50898696069c14c8380a0b3017c0ce80e702ba00dc0c4915ca0af018c9184ee181fa01848b94699833a1a62371c62723a11b7631991488d9f024488b44b3812212ca17fc05705fd112e049844a815f023405740ab811a02aa226c093089911460498450845b01ac116426b812209aa131c09104c50996048826484cf0244133469b81224372134c09104d1055603481548103019c04040a9811a02a2053c08d014d02b604680ac87f7023c867417f811e05fa0bec08f02f9060e0478182878301ac8614223856a472a05ec06708d2036c15a902308e60fea03cc079044640348258fc9033a40bc04390891cc61ae479c810301d201a40aa81b9213602f4136826f1fe641848d09098817b0784148806304a61b743db869b017a11c41e046b981d20a44031815d234a1a143da86cf23151ad635c9060878342642799090844701e488782230d6a3ef47259007204e3b3c04381a7053a0d2c0f080df04ae1b8c3b686bb2092062c34c92511e4e09b41398fed060a0f0482b46b585261ad47d98ebf1f72021413881e1240d1ad61498087034e41647708e431d9a039c01a83a303161ad48c28f1b04da09d47f59029207e468618283c180ae040c0348155019213cc27484f50276440426d821b006215e41e0515da3d601c2770c063034e021c149806906960784930825702aa1b740dc87b70d36468407380bd24824574770524183163b8677084711dbe13cc76e51a18526498c6ec515d84e2494282cc0870526401471992551d8d3e8e034915c8447443c03c82231f7a392c8039027010e069c1a5805f053a078412b86dd0dc61edc3b6869b0d76039405e86991e4e040c034815503724164238905109e6415a34cc08701f606240b34223a21e01e41118fb90d32390a374c57d00611b6e23284ae8d6b039c0ae818923d6469234cc1a7010e0a4c81f84f309de40dc820921b20851a263cf86e88447443c03c80690d6a018c0f082231c32074c77f810302aa3f140dc8fdd01ae030c08180510746068407380890526023434481870db61edc36e825304da09bc0558fad060a04ec7d180bd0d321ed436186ef03ae47f42b485f11fb6143c2584fa38972) (ReplayFast.packedGroup 6 0x2847668e43031608f46db803f1fd536de148823d1fd6077413a809b24d61a4a050d04d206602846db905a814340cc01981e101d20a440ab8db71bb237a473d82710316454c02082531c4639b48fc830509b61a5c09d80a1005a115421183f09b6f3e3c0c5804101d209c40f0829104a647e434b80a122a611643a68673047a36da826d04d2066414482dcdd91c0200f48f98de8a09b07841488063209a414611e919ea09b03f40ce808701d23764138818b04a6476c1a48806a06707841488db31bb23e3e938925c9eef47841294db381d2062c1389020817b3ecc05e9004825301e48288129200e409c6d98e4a9e4f0bc437d8ee18e4a0e926d9c34d01ca0a5c6d98ed9a42a01c26d9c0ef006600ec8268465015627961368794869b05740ad8f2723e63dda094d05100f20d348028fb91c8604a478d91f31ee6069407e815b208647cc7b980e71db2014490291ff081a104c819903f241a40da38aced9240504a60738fb9010e0a44031837701f600dc0ce818902ba46cc34286870d161acc39e86a50d921a640b481270252075416a834f096e150438a87650a51201e36f924122fa0c2c770434d81de49bc0f0828f20a201e41bb80e9069a36cc70c86b91dfe01448f98f6102b61e640cf830f1f1e09b405584651f9e00ec0388685238249e412b434da4de01e41a689e5100d3e3e07480ef03c2018c147808904a6469c36f91990be246d48be91ed00e2481423480030076103425784650f3e3e3a4f2c05101de416a403c19d01d207841478089100e05740ad8f4f1de213bc2798f511e8e11c488b4807a426014c07781e1051e02343ca826d014e02ac232921b06da0dc4342924722de089c1858399051e1a1407480630112067439e8469100e27942ff85df01b61a9c35c81b71de149e61a89277a3561ee293ac02f07e549a607e879ea4c305740ad8ef0a0b749843ca5051a4d2401c8138297009203ac04090eb047a103420f904d20b63fb48288587008e0e9c3ca919704da1b44055872d08aa0f3a934c04901d649a4802829124e949b614885f324d949d604090eb047a103420f90331fd640dc0ee83a7248a49ce36c873b080149a69379269047a3eb4938c26f0f2949be05e8fb2a4db0b14379926ba3724912934c06f0699499e15a85eca4c700ac10d5223809202044ffc42920f127964ce82bd13c90d3603c80bd069a065c03c80bd069a27fc9118244a4c309b492ac197014d49462a0924f828e47ec0b45241833a1b7c370919922fa45d436491ed02d207542a08e7d0732198c7408473028e39d427d8e00869b06740f0828f069a031406180eb1bd2062407d91db069249040ab8e0124930c941cb5241818603141cb895b86160c948cd8e00869b0784147834d2482094c12b826d04de0d244ad8de902ae380473d8325036e13bc27a8399240f481c1cb495b809202048e3823d1e16055c1b88f691ff60c9428b8346869b0784147924104a6095c136826f069a49246d68e2300a6029c1b8924712b6493637e82f0a4930124040823d08523fea923c5c30aee15fc10d5241851e1c8a91fc1e122de4704918c22704ae0c2c36d52278db6095a8ced1572339476e0b391db04ad488e144918aa443440410d521f890e48761d7840aa437039c8d9807100763d0290cc0e7051e09bc6dc5213851e484c1378f0b23664856342916f232d184630886f8a427039c0f0828f1b72094c78586df236a46ca907c399072e18dc903c2b50cc948061d383fca3fb174474051f18c6e19928cfd19f0f2927fe4ff91eb832e471a4ffc19706de03ac02880a9010227fc09f810908521c2a8d3c28f234e094a8e8c1a5028d469633182b5073d4686882858ca33b11c4350519ba0ae1ab477046db86920e5a2e4c75d0a8214a205ec0e900f202f471986db1d8e09c40c5803501361a4c80491b50b9201c4788815b23e63db236dc6db201140468da80708db7172478891f31eda056c02880e90db609b43538071007640448c8c0ef08ca02aa8c5c0510de303bc05346db82b6017c074819d051e02248c580050076094c80886df233246d437891ed240a0b14234840d0be203bc36d518b81d246260ad80fd230b01c48c0c68522f21e7a8bdd1290e0d36e60ef803904a6487c03845c980be03a40ce8db9051e02240c4815d01f600dc03886850d0e1a2c359873d0d4a1b240b4812903aa12dc2a090e4817b03a41478079017a3b1c138818b0b92454e01f81df2043026c8ec82528d571aac12941d3a2fa051a05ec04901d603a40ce808103a63c4480480eb011a0a3c044823d23e63fa47b6826f03be0184129919923da02f40dd901f083e11c480a41d3a0120a3c11e8fe9204209bc0ef804304a61b7c36681ff0b0e074a8a4c3b50766187a82cc39707320ad4825c6370aaa199276cc68522f2051a194c1fd04ab1b3436f41d3a1d6404203cc07904aa074c7de90272096078414c834b06161c6215dc18d0dad074e0e9825500f20aec81790291d9a0e8c7dc818b22923fac0718291061645ec72180350f3241648a98f731e3609b403483290642040c02b8305207e04ec26b91010c3e3b6410d517b9d9a0e8c7dc818b24d2452614880e3007e09d48a9510b8e9e1e8276cc5790aee228c01846d58daa442c0a5433b8206482a15dc25503c20a440e9807906160aec75f827104a6))) (q (q (ReplayFast.packedGroup 6 0x15d481446118bba19922bacfb90d563c6c8f98f7301fa069411c87151fd507f60c380a704da07f40ff82f30aea1842355c03700e21a143598fb90d563dcc8a783490d311aae01b80710d0a45e407d91d087a3040481481011d8e0a1401f902f053a08e47f581dd24061a148b79244869b184c3254285820200fc7218201847e40a2080cec7007e04041008285069a3afc01a829703c201c434291c107a10d361428fc501da0a9c14b82391f5a480c1a68685033648fa1a6c2a7052e02240318db9240609b434282cf0e7a48fc8c281bb1fb90a160ce82850d560ddc15b8ed3069a370410c46ab83c20a5c391825706920a9c8a7823903c20a5c39182531e8202240318ec30d0a1a2c39e923f0d9206ec8cf8f690d563ff27a0c03904e646247584ec3a40601c401a8ec29e1701a40db80da850b0a14342916f0e5b0a5c8cb46ab83aa03f49284285a40601c49028033007600dc35580ed1fde475c14280ab032e11947a046ab881a08e43558ff51e160ebc7fd84db08ca0fc2355c2391fee104c7ff420182021aac01f8ec704023afc14b81e10e460f4612982731f5a08e47e242019f9206847e48fc5052e078410083d10d0a1a2c8b791c10d92415c908825687a3480c11c8fac840303b414b81e1030e475c7d68db9240609b434380ad014e1b2c396845500a2015477f8fcf1fbe00e42c38415040204941e851b78c6e155433451b3a4be46cc0c58eb0a367061c8cf833b03163b4a8cfc18b1d853fce0dc81548e470a5c39146ab807e3b1c080873520c21cd43558297242a480a355c2391fe50406763803f02021aac2e4519d8bc219928c2c4750bfa3f82355c0f50d55416e7008e5723e6453c6f4834901f6476a355c29703c2416c3558e011cae41b68f9914f1bd20d2412b86e122ea1a62355ce57052e1aac403cdd903161a9411c8e228d5703f40d282a7052e078404480630d56476c1a4880704a609b4167895b072e06ec73e915d08ea17f474046ab81fa069414b81e1204209b4355505ba0da416a8b2d17922c941b614b823f031641b28afc5770b2541b6352823b1fdd416e836905aa29f06dc1539248a0db453c83651538bae17028a7c19d00ce06dc153808d229d416e836808d033a019c153829703c20224031905b229e454c8ca86a1237247e43b6905704ae094c185834904da0e6416786530be217f42e88fa4a2a706ec7d082a708ea3e9487dc5fd050e0b3a82dc23f011a067403382a7052e07840448063229e06ec83d915d21f611d4129905b20fd453e06d8469209143ee07e915ea0930a5c0f0808900c6465435091b923f248c2080c03f01ea00fc08085c982d638622a0c0630f4a0956357915720ad05ae11f8fc482033b1c14b81e10112018c01f8255033a062c2a08dad1cc60d2c3e1914f04ae04040ea86e1233245d48f687b90b9205aa2a0c2970d4a08ec11f8fee84ab3b1c14b81e10112018c01f8255033a41247318dd9069647a4046914f04ae38040ea86e1233201a48ba91ed02d611a42a08e7d037213ec06d8e75055211cc74050499d8e00fc39a9048a1870d2c3918256a04746e476c4255807e3b1c811825520db08fc7695049847e418212ac187238e09b402480a923ae119414b823f1fde41f48368587008e0952811cdd9050e40860c391c7014e0144803c1891bd13b1e01f8fb3200a01e471990071d8e4084153818b209203d414d902301be00d403886870d22026c82dc26d20a317f41675049807e401403c90071d8e3ecc719818b01be1a947f482392011408603c8e33200e3b1c06f90051f6640348249020a09b036425650499f66401c0c58ec6a04f148c0b65007807e03b404680791c663ecc80280e5200e408480682a7204e00e401b8fe91e22065c8eb502781ca067402f808700e21a148da9179204e49a47b6503383760e5a813c069036e036c23491950536088c8115021a0421a140388003000a1f0a810c34b05321acc8e08fbd001e095a803c0ed030e062478880511fdb0a1c0534fbd8696069c0b3407980f240227c7c2a7037648f205ec1bb017909560ef825304aa07fa7bbc50f09721c2a76ec5d901b501e611f803f807e01e48244edb80b60fc2111c1b700d2088a76cc30b20ad3b3e0ea809d1b7b1a443624079807e01e48144db3a2920fd21a6c0350316430a094c4890251049e14885f30b9d02f615a90fa814315dc2e14079807e3f1405e81e1052201e4138803f031636cc09380411cae43ac8364079807e3f1401f8ed3033a03a404480bd0522018c01f80790142395c1a6815d02b641e47988f7f036e040c0aa84ef061613cc83d8db7a0ae4674839434d869a03bc90c8fef00a20a2492a46b9a36e07521a6c6b91e6104a63319266814303ac911803f80f204a401f9007204e3b3c6db8e4b069a02826dbcecf200e0a5c7de818b01c21a9411e8fec8d4b09cc8a94127806a037c81040a1806a037c14b8ed8807f04a403c80bd007e3ee40f082911d7e09c47bb403f807e0284766812702ba056c78d91f31ee5049e01a818b1b7a06740748377218601c434286870d661a943288717024e3c6c8f98f7301fa1e648628166824f03ec34c81270d4f0b541a740a18522078405080351b65028635c8e9d23e603a475880fd014200ec76d815b1dc61a9c902840d08263b7423c921c8143056c8c2403f81d2) (ReplayFast.packedGroup 6 0x27fc474854f0c2a19a433282b50faa020c29c8db108fa17a26d8c6150cd206cc33282b50bc2127c06d48b393fe23a42a78901097614d429b8db10c5218c448388b30c7e1ea438787491d02256c46248b38b46167445988f30a320f8426e495b8c4227fc474854f088a23ec341808b011216c42d985c50c1a19ac4ad835b110d3a06045808508b536c64ff88e90a9e12ec29b8535010e021404486690cca0ddc0d982b5090617a42da85b90c3e0d8c088888702fa0d4c0ca87171b62194273ec9ff11d2021c04587230a5a14bc468853f096a18dc286850121de13726d6c2590b7d27fe44f89ff1b5a221a73dc5770b2927fe73d862710ca0dc44ff4e7b810e02243dc91ab06aa073416a883506e22192711c55d0cd1370644388651b7b0b541aa4db983ca09926dbc7bb224d36b61b689ff839a20d24f2c7ab224d256e043808906a9201e23d87c38952036a39ac08b011217142eb85b111f51c8e25b852e8e33018c39c918f22ae465400592448e2b022c237873c8dbf0154054438786960e1a36bc3ad08261b4e1fe923500e91b3603087ad221a052a355c18f01350e0614983a307011a9601d80e7082a01d234bc29307461a8438f838080e748d403945d18822413a2e4c55b0aeb130429a45098362042c0be43d18c6e199a1d5c09b1b7a0752142c61f220200c42bc821a840306ac188814482d713042a68534816305f40c081130a6901e613781df234d00fe01f80b100f240141008e4302ba056c8148f1b207e3dcc277904123e640bc14e80e51f720674043806309e640dc238873d0d0a0a1403a803902d50a16209904282d708e47f5407982d6039403c41bd86da029a03cc03f0b9205ac03c80b1007e06f41428e5702d61b4c36b803e850b037411f80e11bb201440cb8fec837b0a5c0f08285047e27fc06e808100921b4a0b5c079052e07840318089016200fc0b581bd02ba056c7e28eff1fb63d848f984ef1f923f740d083ab09e63f5423886a122ae47e43b6825720ae0dfc27a85090baa3f821d5c4ef1fba0a5c031808909e63f5423886a122ae040c76c8154837b05ac03c829700c60224058803f075606f42ba83d1020647cc0db815520f641e418584f3034636da1e8c29703c202240ce85d101ae056c7cf8fa1222e11d42388fa51f2a107407a85fd095e0f4487784668ba3067415380f5052e056c7cf8fa1247e4124347846908ea11c47d28f950bfa1e8c20e82cf095e023413684550f2e3ac22bac6cd03760a9c0ce815b1f3e412436f86631f4a11cc2e841bd807e02c403c816b07560a5c0318089033a15d434b81bd0e6a426484d86a50d5514262fe866901ae142234bc19d052e018c04486970206055418591bb22ee426484d86a589e611c48484697833a03d414b81e100c61a941a5810104ae11a48fc869702b63e7c7d0847508e23e947ca82a90bfa1e8c20e808d095e3ac422a8035031602722bac19d007e02c403c816b07560784031847b0aea03540dc86a50202056c7cf856509d63e542398fa50bfa17b2374c57f0dd115d614b81e10e2a040c0aa84ef061615d484c4715833a03d40f080630d4a04040ad8f9f09d63e542398fa5055217f44f282ce8dbf15b423d925a8d9b47cc27790788d571a848ab91968d4b056c7c445d189d63e521d5d26100d2174407a83ab054e06dc19291c5073e009431b8f8f044619921d5c1e100c605749308f4f09de13cc1d545d182ba3cc22bac34b0e3115062c0861e87573ce47a88f47034e11c4080416b80f20a5c0f080b1007e05ac70c82851cae386414b819d0756398c73d8807052e0784044911707a23a0423a84731cfa13ac73a43d1854e03d487d43ab852e06740f08063069604041d582571c021b7c8dc880703c20a5c08183d100d211a407a808d01b606e473e847521f63a021e8c0d502aa0c2c11343ab83c20a5c1a582570dc21c7407e83110f86071c8444285833a37a4803815720b60a120b5c03f047e3f1401f807902d608fc11d86d7052e3b4c7f7818b0d4905ae0b5823b01e20a5c11f922324be3b4c3528fee80f302c401f8fb300f238cc02f80e502ba056c8048f11203a3db48f984ef201a407c1d5847109e640521dcc3bb0772187a1d5c19d0202003c0ef83ab1fd2061c8eb91b28757022414c91688203022414c834b238502c608080b10756039472143ab807e0804058c10101ca02c218ac31101f2415c3568144861f45241f8425388f2102a058c03f016217220fec3110a8102c60808ec7007e0f440588574816b12e426e40b18ba21b5c72b8051022e47cc70080fd054e08e471181e1016202cc05a80dd00c6256c8cd8315061e07f48ed83490d5507f66d68187204202a4136846504a639b436f80470d9a004c1d581fc8daf0a1c8f545d18ba215d62ba823f0da7038476945d18ba237a48038e57016a02cc07d81e123b60d24153906d1c02150418586ab8732194c0e980b7016a037436f879304a609b416785f10bfa47f22e8c0dd047e023415385d11e16279402482a70156123c16745d1816e02cc05a80dd237a3dfc15381e101fa466c8ed830b06921b4c36f879304a609b41cc82cf0ca617c42fe85d120fd15d60708dd887a33b1c08080b5007e0f440f090c31cc50f4611f906103c202d41a582570dbe46e405a9196850b398c36b8de8820300fc080828507a2)) (q (ReplayFast.packedGroup 6 0x1fce3f988591256048c5354859823e04944dd47f392ae28540908b7a8fbf1f5c3f981250fbd205e42c88170246209a42cc121023e21623bec7a90efa1622952c6310c914a8e25c92a18c76187a326c3430c991c2e28e870a9fc30f2c7f084d10c16183c2c6925105e53f863ab875b0f021c0c7f0529f879615cc2c451fd8c0e18248fe529d898214d4423850aa5370f242d085888997182c265858ca53311142334fdd8b2a164c02d8fdca52f19cc3a6845ea52b18ec28052938a8614a2885d10b08b14a461ea83e50061492e00c924aa45b189c916528fa2360bc233ac093012219d2946c3770ccd4a2e31282d906fe4432944c6330c954a1e30c850aa50b145c32752838126023c29c5281875a459a93fc3c7233549f628a864ea4d3024c04880a1011a00a400b9268a4f70f342c45279a24e44d43d452718c4236da937c12324cd49ae1bb91b6a4d3119c24b83f4a4cf0bcc930c7030f66449a92ec51909b949463c086fea4930834145524785a60bca920c50d1ec1174e23785d30eda1a8291fc6210ca148c688d91ce9fdb3fb4328522d8dfa473a911c7a90df6473a90dc5730b154866127887aa42b024c047854f0a7121ee43d818b10f6023404881891d2121de3d091330eb221da909c4310a51484625b84cea3d3024c04791e890b7484442d87e1024a1fd242dc121023e216a908c7d91036048c41445b38ae6093c21885b2a41b12dc09191fd899e47ce17991eb8e061d6a8f4c4bb0a753bde064802502a917d6339867d0be91c4e3c687128f3b1e74339487b811a02440478eb5031e3bda438d1e910f60dec43851e986f20dfc45446d788d61b5a341c6830b5d4786049808f23b713042ae853ca3b3024c0489152a3af02340478eb9a1c23ae28e1c62d2385447688e87cca3a3438c29551778e0645da8e1c31b224e1a043d951c185aa49e28dec3e7043546ee16a9102a367024c0479258a34f0dec8a2519f896e27fe4ff9132a3371d5426651978bf244a43cd51898aaa15ba8c2c18b1da9460e3108640a2ef1ecc31f4eb99df2063c75c50e18312062c74b45278a4e15c487051698a86220a8b0c055015544d63139128a21b093c3dc91ab069d07c60f881f30c3d43ee044828f0d4143667ef83730151430e23583ad080a48b421d509b88de0eb4202509986a6114a848c08b08da1cf283fc29d035e465283dc1b306ca05f2836c53721d109fe151827f20b70794131504f809a0202824c5a10b3a340a2c7c59d0b1e436431f5041880e00c2804c069201140de28684b9226940c62b9858ca043188480fc7bb2199407615e8218a01b19f43d74ff78c663fda039c07307f940260368502863b121c3324317862e182418e50078776102a7ffc2711ffd401602b813a9fff026c8ec91e49ffb069407e81669fef14543244fefa0221a4a7f5c091055a036a483c0f901fa3a2a480c06122c1074e0d281d30d6e059a479c05b006123a60ef827323c9088614782c304424792468c47307f9219604f91830589211e23f8fee906b06cc1b282ad072d200e1b284b28f1f143428983f08e4f446c39346eb849e171c81843558c6a192a13cc62b0c8504fe082817c827304fc00c8138842b08543c782791fd508567f5821504f31afc0428355106a021c0c8827911d20724401427986aa20d413c89070a36234409088028c070f7c2c942158f421bac04580890c06240404280890c46189c47988650aee16540fb821504f6211a7fac6270f7123ee30c8592910f12ec26e4355810e022c042808906e60dc41b6884710ca221c16a83550e261a243c6827b03ee07ec4798e7b0b2a23ec2b885b29fdf0edc2054fed8d8206427f5c279120e18cc13c8649120d3fa63aa84d29fc30bd4306858c87f3189c33943ef87de00741fc4fdf81de02aa7eec3b107e13f3e32486130b293f26169870305e13f1625d84de921b442c22e427984f224347dcc6790f5223727d9c60b09993eb625d84e09f4b0f9c2704fa18c76142a7cfc63b066d138e1f084e29f130b4c1be831a9edb19cc3c685b29ed318642ca859300b60ecc1f84f618972137a7a8c2db06113d061f385989e7344943884f318aee16f2788c4450a693b662bc85929da71dcc2b54ec787c2164a761c57b00613ac625b8dc18ec227fe89284ce920316cc47d48dd8c56449a44fc2ad073921de3d584cf0c0e449a3eac6050b1104be09784e08ecf15ec2bc80308e6b182489345b1897614d2297c17506a7130429b427986a6240429787670e2e1d8c3448085011216c44238279057a227a2d8c08701120dac1b78dc086a716c439a852f06a618c4483862121c50d4e333837713fe23a42ac852f0ece1c5c3ea8083010e02241a98887071e201a39ac5b10a5e1d843d588770cc916c629787630f1a1cd2297c087011616c425a8eb10a5e2372758c4c10b6139f62ef85dd0f8516c62d889ff11d215543ea80831cfa237429b8495095218dc3348665036636c62ef80da90ef18e43188877219a241a462c50d0add22ce15a85e88b6339f446e85b1118a22cc46886251b613a0609281909b63022c042895b8f421d3c22d47918c6e19a22d8c9ff11d2153c8f889ff11d2153c6d88535088a23ec21e8537011602242e285e90b620ad43c886690e2e18c44ad89069b6327fc474854f0c2a19a433282b51b62111421e85e89b63) (ReplayFast.packedGroup 6 0x6b47a98ea3075a101406f808b00d63c54068805d00421ccc8c7873f0d22465421b8797052e16a413682651e3d232e033845508e201742308de9075a1eb4399873f086a148c29292c11bbd151e351876f0a8d1fde3ed85948fdf093c86247db80da01a430c86130a150afe42e828103f210343fb930700da019c2b480cf018201a4011801f002a379c77781ad02b60afc86c83f11d36146c97f87ef11961f5c0be809906d61f6a465c06700da379c0348eef02b603940358f0f01a200840c3836d06e60dc40ea8263068e1b1c8118f18901f0db40bf42bf80ce01b46f380691dde056c07281ad0ad214fc067845508c2119424e8f471d36022c2368035057e3bf440780b1030e3b3a407c06700da379c07280691dde01ac78780d1018201741a4836b06b60b3c79b8f2506221a5a15fc15b057d1fde206885d050207e429f80d3018212b423093071196135429a806d00d23bbc0338de70a7e142c0ad86370fee1fec2a1880e9197019c03680d3018212b49838de708ca01a477785210c8e4a74960815b25fd217620683c303f201b4011801511ce0fc41fa84611c223cbc977806700da41cc29f806b1f8614e429288cb048e07dc10884d310ba38d63ad870305ed384620688e700ce07e471a8de100ce008c00a83f108c2395c22a83ad00ce11c402e87ad0e661cfc21a852525de384271ac281260e41da473c067050201b426d92f11bc1174630e86170a150afe07292ec850307e429f900880071cf44808685000601c20fcd2bd11ce4c240fc8281057e104c03685d120e1389600f801506de4c422e8c0d1019e03040358069047240048128fa7007203940ad819f00e21a14345916f0d9207542e882cf0bfa4acc85f45d186d60a1c93f8ee503163f8a15fd2bf261207e4140841101a2033c03580690ade0afc7c890130ba203940ad819f0f320a44914830b21164b741cb866306b60d648568fd1206a11cc0438ddb83c2445a15fd2bf261207e4140856f08260344067806b00d240947d3905d01ca056c0cf8799052248a4185909d25ba0e5c2a7866306b243a485f9045217a11cc15f4281a61207e46ed80cf00da01ac03490751f2e405c072815b033e42d4140905305221e64914830b212646942ff90b70be623fa140c06d04723fe401c806d00d6405c06880c100e21a148b78281059e17f495990b685030a0439690389bb701b485941f9a612019c72c88e7261239bc0fc48639c2e21161b5817c906701ac97c41f980ce030420680d3095e46f46ed8303003e0054988806b00ce38d40368e7701c202140348e03033e20cc98785fd1d0a08e44228863053e11cc71281f9222d20ce03380d1004221141388e4504c60d841b68e1b031620ca8dec0c1002a4362737d30900da019c8de8e6f1ced4956060801524a946f64738303261a007c00a8021259a46f409a530d91ce4afc9848303093a0344060801f002a4c3498782cf26230dcc09a530f80ce3932986c06b00ce4b12985c0d100ce007c00a802106064b3409a84db06e60db41318e3ea613239c98292bea4c34984371530789b64b32982c50d2599394e72e840f1ca539be737840f1d054c0e30482f29bdb1ea437d924691cf37b495e88e6a5ff01b477e819925fe3a6a7a5c4b909c1239e0368f4b11ce3d226f6d2bd1bda104c7aa8f5911cf15b447352ed83164bb2980d18124054bfe0c587d69bdb37b497ecff7257d37b60338ded00ce37ac2b680671bd6103406980c1095a14847d280671bde4bf448251bd86e646f297ec5a111e14bee30c86130a0d4be60338244a5ef0a7491452f59f1a056c40052f38df60bda978cf2f20ef104c79a5071a0ea104c841506ba0d610542089076a0d741ac2099070a5df033c00f8015032649fc1b4813ca5db00d47f7809c9d7b063c0c48ebc8efb15cc3be86449f4b12e47d252eb8c56195a974c5710b114b9e0ee92b6a5cb136c29052e38c5636da970c6250f754b7e1d68434a2c706948b152c1819e007c960817ea5bb0344067839ea5b70c0c1a352d98c421eee3dd8644a5af1ea437d82f0a5ab4b546e1818b1bbd4b560c781891b8d0d561a18354a25f44bc26946d38022001436952d180d2019c96852d38246134a793c2d31e4d4b467758de100d2019c967c1571bf54b3600f801525913bae0ad815d1dd54b2e0e888e68dab1b5411352c9826e0dc409d52c786fa44dc3e8c3a50e521f423bac2d302461dd2962c2b704894b0e0cc92c186da061295fc8e7257b20040e8889c8eeb0bcc88d87748fbf205c3ef52bba3d61b8a95cc6310c950e060d08380a56f0a4488b466f8cde491295ac26b06d60992959c1dd01d70a7c9224049809203ac04052b1a212102a7ffc48708151d0e1d8844a8d7703ec0c681688d2b18e43334251886e173c3b6874281370d2c138809b02ce000c0078ffe81371aec8ba91f90d2a0944002809aa55f14940b64fff851e3ffa8b9c1a522e54ab626183bf0c3d4aae0d5814aa49f10f42e44795834a03f40c48157249d0afe04585ab03c2445c92287950db20afc39085cea4ff064c09f44a58a2640242524d27a36e412c15a85550c5a181c31092ab18360e5448188ff1b3a178406d92a70ade350c289849f1a0649fc69352aba09611f48db85a9116722cc82552a9890616d41df844ca54f14348c447638f1a1d8a42cc78b0df1)))) (q (q (q (ReplayFast.packedGroup 6 0x1204299856683f3042c8e241d58afa110c2de41bd82060c840aa4195836e0e7a04ec1e3045902162f280d90bcd01768fd816c8043021c07e81a522cd004e03481bd03aa004c01084131f4d008603480671c05004e0ea81bd00d2019c00984110fed004e009806900ce07540de81f9081a034c06880c100d6017401081951bea02146fe84ad062a11542308dc51c0200f40c7846b075a027434786b30e5610d421b85230b524b046f880fb033a43740b38297069209ac6fb4195882621742068069062a034c06084ad08aa104c01b80e502ba0804759401383aa06f40fc8013082615b4034819503463ea20cac413082201a40ca8f9300d20c54759419582ba039401b8569031e1ae2009c56d00d2019c0ea81bd03f238140d181950f4a004c6e2419588e201a403380c1002a0c5486c81951bfa11542318df1074e380407d81890a4a10d43a08168802701a403381d5037a15b470281a30ad207e4067801f007a03840c78e07081e37f4009826d06e60dac1b786ab0756205c0be868f09aa37c4359906d0d761494700401380ce0754034806b1bea06f423880d10182004c6f981dd25ce445c6fc829f059e17f4704401380ce0754034806b1bea06f4238801304720a046fc408581a201a40338021011202140438df71b8a37c4141836104c51f9e25b84cc8faf195c86991268fa7045c920421f833e087a3e2c0e91c9d1e960438085011203440678067003e00843d28dc71b9a0d84131837302f91e96043808b0182019c00a819521b2118c70c46c5a3ca47e487d469989ca187a349c18f03123b020eac1d51001087e074890083ab055c0fc401383f2045c968806703aa06f472981f900ce01a40ea8dfb00d638ac0de805d062a374434c845508c2395c23583ad007a021407c819f013a0384349868f22fa004c39e821f02891a660fc8117081a034c0608023002a12b492083f0862b030400a846521b1075607281f9006e01c4036906b0d0a45e434381f9006e06f408b840d00d601a402e87d303aa3e0480586990f4a067c07c907908d60eb4362867083ab07e4034840d0d0e1a4401b80d301820754256845508ca0c5404e8eac83ab1a2c36481f900d215a42b683151f06068c0ea818f03123ab40ca8f5a862b0c540fc46c5843e1cf234cc023002a11848748fc507e1135e11c8594862b03e48c04195819e030400f8015032a211405341bd81a2033c0368069003e00840de819f033a06840d18f5f1f0e3e64960835b0a660e740be8f950cc60dcc7ce82630b823dc42d588f884033fbc04e41bd837a103406980c1062a12b422a820103f20574072803700da01a403886850d0e45e4348809d0d8a3aba0dec0d30182103418a84b1095a08040fc815d01ca00dc03680d100d20054010846508c601c4342868722f21a6414481bd04c6135c7c686c581f21e7a26bc03700da01ac034805d082a40647cd90b1207603e426b469981ca01b406880c100ba00540108833059617f40de82630d321b143e287152146105485847c5a14e105485d46c5853e0a5c81e469980da01ac0348f6b202a400c7f3901b01160a6c23787c4862b08040fc815d01ca00dc18a90110d8d0c562b4820103f2057407280cf00da01ac034801f03aa061c0c786991d8a3af4757817d06b60d8476b83151d951a660c380c1002a02a423284630182061c00a80a7031205740728037019e01b4035806900ba007c141828906d605f47ea8fab1f6e3f347d88f5f0752480c07c83c50d0d0806036806703f203440608015257e080407080e91bae392414390d9093a0b3a100c56900ce01b40348dff02ae080226bc3a9078902760c7809c878b02240f08670813b038404e420180ce01b40348dff033e03e40358e3101a2033c02e83c503aa1b1c362917d22da1e94100830b1cc20e5c1a4835b0d32385a1e2c06d00ce063c6eb80cf018201b4033801f002a061c0c48863014d0afe30c84e083f307e495f4281852203a438c8405001a004495b41f989ae0afc036806703f2394c72a41f98fae135c15f828100da019c0fc8e6b1bce01b403383c51bae389492a43c580ce01b40348dff01a20174010808501c2010418192cd1c4a1fec28d818706da064c96d82631c2e0c2c72080fd052e078411386d10d2219c41e2809c83f307e414082bf09ae1f9c3eb47f7881e381a3f3c47103461f9c033840f1bca0c0c3fd92cd2616065c28d8089052e37541a380e10fed1f9e03393051bdd1f5e26b82bf00da01ac0338e311c5e103c71b44d791ce00ec20a88cb03f2033c036806909ae15a407281a30fce3cbc7be87d70ff60da41b7927f24aa38447e1818b1da11fee00f801502691f5e034806d1efa03943eb47e781ca15a40368069003e00547a68f9b060604d43ebc1871c21135e20688e7082a232c15f828103f201b4835806d1e9a14fc03680691f36056c26b85112599135e3fd806d00d2148426b87e70a16073431d87d702620d1a722c3110f3138460ad86b98d7201c26eec68500e1239e03682bf119601a497a48cb9002104c20882bf00d2056c7c9485d80d23e4a3fbc30b221d0afe14082bf081a008c00a80d301821e3c25642bf881a217414082bf09b6007c00a813b060a008c1fa81f90a7e1fda3cbc75309a11cce6ee84131de90afe0fc82bf1196104c465845508e201a477a846108ca) (ReplayFast.packedGroup 6 0x14bc4faca19140207ec4fa83cb0932296a417c36d15190c6e5a88a2f012e0dac18d836d0b9617362e681fb0c4a194433987030f0240c41e5849905ee048c49045cd8c4a1e843ac8b9f0796134c09189168b973844509431b8a5e189450a8a81151e2a4441786510f721ca4381868121a20d5451582d30c5e0df47e1831b05e60e940e885cd0b963ece07c821e9a4707ec5d5d02321992e7e24c89f296a32d445178d2296a328bc5a8809696c7189486c4b5196a20db450f8fb30932282a5a8c36d142928be04b91bb145d2be60928499248e2be45594b3186aa12645758af98796134a360c6250ca21b04899911b024a0bdc179860d1eda0934139826f1d0208640af837706cd28be3128af9175a44a43e58b6316622d4451790e31f852d8e5cf8b6306aa2eaa5b1cfb309322d8a7d9c62520d52be62168af91f66470c3129133224a12645a183cb20da134a8e1c42d169a3ece7d9862522aa12746f250dd8c3a0d9a6f2c6250b8a17fc15b8219039a37927d9c49d1f91379e16692389bcb2cb41be8b9a95f32be45a68a610c4a44cc3bf849916862dae2d0929e95f31274552c1cd038e2552531c1cd173129861aa8ba692b718c4332451f8c6210de28f8648812f0db404b8a6d2302025c1b5843688b7014c0574437885a10dc313842d15f21e843a7845b1a2910de5528b6b16f60264311895a812f0db41b58097142e10dc5318a0114c246045464a6183f60f344fac62508bb1e8489987590efe3ecc2c64437a3020dac1b68097086e10b4530845d151510de312842d13ea10dc8854d2386da4372578c1fb0e830b4c178445d879a18943d091331bce1d3c3bf845d04e61d0204bd18106d6025c8e181250c4a2bc46f28d23162b07ec7354af1824a18945788b15079a3fa28e1c42d23022ab204bd1bb012d46f60af8536a3770494859c6251be31e843ac86510e0637c26f2c099216637928d7c1fb05ed025e04b91819f22429a8b2c74f08b13f265a681cd17210ca611a85fe812f0dac216916506923f245b783cd0c4a1e8489991550e9e1dfc14d845d0e82026404b81df065223a27e4c625085a3f228b2c6251bce3f263d08b6d15521d3c22dc09908b529be2978a6e9c133f243284b719c12099213dc09904f52ab63128aad173e2dc41e6890d8132243285dc2d3217543ee0e68b78a1c708643c2c5c5056e17fa3c1c7830f0a1c0c3ac90e305e943de2e291f08dfb1e8437e82f30eb2438e30784d0a1bb189432887a1225236dc38187590f52181c3158645219213342c38a90a1b3407c59a50d3877e160285dc1f705e142de7c8844ca167057c1a950ad899205ec29b50a788ee113283fc38d20ef18e43345073824a41c68fe9278a0db04844a5506b8b4239ba517ca2f1759414e1db847f089940f652383cb147d40e60e68a1ca06b15cc8d1502385a64b5a80dcb571cde2d5280cc6370c3d405e37182f305a62ef24e8c1cd038e274278fcf1f224d405604990cb09ba137c1d89013825600c2808c59d0b422d92804c47708a5232e0498031026a232a71ace35148d400e2ce859f1a1504be1f4812e9ff31c4431589e49fdf18ac93c48c18026230245dc0131175224e00988929fdb06cc1ce4ed38ebe3b4a7f3c02d003a04ea24dc49b01b53f5631586429f6f008c7db4fd1898600c2321c1230c853f0e317837d0cb13ede06984529f6318cc2804fab824a3e727d4d12b0d4d3e7631391ba9f33114c7c8c3bf1f2138261518e089f2f0df4923912d0cb13e560d8810b02fd28be1be8b3083a72a6c53d834906ee0e3451782d3219a470c3d486fb0ebe1c8c179812303a53e4e96b86449f230ec42c947bb8b3a1eea7c6c7a90c893e1e89491330f52446c981863e9efb18b48c14f718206142a758ceb11e313dae8718f189ebf3c646724f5b8c66187a797c5c71a053c96092812312613c7e97987a89e3312dc9494f1580620bac787c4c50c3d3b5e31886109da314842804ecf898a05447d04ecb824a048c48f4ec587221e426decdbd2256473a35cc6b91a113ace06880309d5f04944ff4ded9bda43323adc75b0e06491a756d11b05e53a16310862516fd24a60918125125139de1bd91ae9cdf44a43d491d490ab004c42a4e6b8dfa0bda72ac20d0b35394e10685949c6f0dfc8d74e3583922662715c1251c3338d426948ab802622aa708c1d11231382615785fe9c0b07ac155826a9bf718c43344df5839a331a6f9d1df0cb137c6267860f05e5379e2b98f6c9bcb18940928fec84a311bc128409b8526026a080c1a702010c5607283149bab018c83f46cd835a1b321c3c299070d217630d885c878b018c1e24dd183524aba0e9c0fd03a51f0607487c08f7b11ac3de47b7835e1eda3d6c0650f5908060da82009a030acc1164c5f86fa44da4fec1bb234923e607790d88d9f16dc367469b85561a6a13dd0d704f5239e029821a91970ec427048638a1e02d20bac17508690ffe313865080e70ffc000800d00e521761b3836b0d9d21160ad92f69067039c33746d384de0e0a337c6d30cdd205e24481bb0cc6159a3fdc6370982157428047f78aba0d4a3d2c59d18bd1d061e690308e57167c2d18d8e8d77341c35cc5c71a011aae6a283cd1a51179e2cf859d1a09179602590f6886f27d44fe83cd13ed10d625d8536875706d409f4315834a056c8b281d68403)) (q (ReplayFast.packedGroup 6 0x2cc604b835f166212f45b5c48f08a52cc623084e108ee2c3c2294b1f9af232dc0e68a8e962b02041254b0f805a007409a4a639726298c5a74b0d9f922852582c11715db18845824677822e491a1afc6772302025c1af8175197e2a1654b849d1509296e2bd82050b290d7e33b809714b62bb4049843d097614dc24c817909423ee4660835f0bbe224c06d4aed812e12ec1f384e1022e18845768b05a4f244cc3048eac95db025c0ba849d14df2e4c531c1cd142d296e8c086768fb715ec10385948cef025c0ba836b097642b433b8a6314de296c24e8b05093a2bb424e81cd162207ec31384bb2266446c3bf87da960b2a1c5268af983a224ba576ccaf153b07244d04a85839a29ee0e389d494df025c0ba84bb215a19dc011849d196e05d454781cd1af1298e011849d143a298c5aa4a01940240c23edd0310fb60bda455c6091f2519de1b588ab14b629bc04b81750ced29be24c8a6f1966188421691550b8a0d7c3108a7b16a216849718c8294f7188456d906b159529be310842d2266446c3d58a6f22aa17141af8fef219219140fd85a115d929be24e862122661eac8668a6f20fe304a537cfef039a35ea33bc62122661eac88d86772191296e04b84bb02ea42b401148ab812e05d450b809702ea12ec856842d004622ac24c8b43169a168431091550b8a0d7c80d48ab8c4210b489987ab039a22ac8aa85c506be127446e8b9a915712745c8402388ee11340178023003a232a3edc3c3022e138218dc4bb00b6074e02b84e0827b0df410c4097812e296c0e9836b14de0c6c09e836d093a32543ed8a6c8f07189c320431b863604f404b878314f6120c2ef8ec5115529ee23b8a848cf719ec31f4a0f9f22114218dc13d03a60c6c6a2473985c60d9a1abc37d1e4d0c6e7f78d4683a72df409ec13d012e074c3188dfb1dae114c1de83bf06ae187a0e9c31b1b3e025c09e831b174610b41b686370cd241c409281d286370c6c04b8a5a863704f483f842d0e7218c41b686650b8a0c6c31291550c4a2a2c09286510e06491c609431b8c6219942e28625085a0c6a39cca0f012e04f453d87390c4a10b454285c506da455454590731b1d2a167db80930cd60e3c1c884a101b5283e09e8625085a283c5ce4a7b827a025c3c1c44f0e7318dc30845cd8eda1ce209ec0970f06025c2e6813d085a2a741b68625150a3dac53d4a9d86da2a72546c123099d29de1e6882e8b9b04f404b836b14b61e0c2168a8d06da29dc2e685cb8b96282253bc62515022a447b58a7695eb016c1fa4acf896e20ba556c1fb218d28be0919070827b025c52d813c8f0711dc24e844e827b061c3c1842d012e0dac3128a2f024a2ab423b8453089e00bc016801d0762086c09e849d09322bd456781fb0f723c243ae83cb1ebe33c2567c125159d2bd665a81cd1aed2b3e5828eb1161d2ab63128d97162a2c7a517c625085a2e245d68aad0f721d7478c849d17291e0e04b8a5b14de0dac51780970f0612740928625159e44cc88d91af085a2c347588b02959f10b46b08eb11ae91e0e5678a6f06d628bc092809715ea1894899911b224a126457c81fb0f060f2c6834af9824a2cc457c4b5183f640d257ac625233e359a567d073145d29be04b8a8c94c304844b04a2f812e29bc5468625085a44cc8928a5b145e455424e8a611bca2d3a537c625012e29bc54691330efe2dac567849916852b3e0e68499093a2d72546c477089d29be3128097226644945178a5b9f224022517c187170a12dc3f984ce94330b4c313924c941f43dc8aa49f7a3e6134a3c4c7890e711e0e092878320611bf631286fc9157024c24c84a11156036a413c179072214dc360c6150cd1025e04b86370fee0d6c334435f8cd6199430a835b0a6d0c6e8aa8b9c812f025c856836b06361b041af836d104e11040498a1886bf025c1af831b0d8229bc1b5831b0d82025c50789f70a5e29cc5358a7103f615cc31590db0b42126452849f78a5e27da507c52f141d1b06360831b01260dac04b90ad093222ac2208a198dda11842c986190c36184c10982848ddb166c2ca83eb1d851b0604b849d06360dac21686c114322d1c64b8c93159e189c0fd865122aa1bb438185c50bfe0adc13e818f05ed286687d87db8c4e1f6c3288703143207ec3a081cd06aa2fca50cc1cd1a651f6e0e68af48d830dac04b831b0d821f6c50c8acf1932325c3138c9303f640d42d0849918e5286618d86c1168e1f6e3ed90fa9403494417b477b8ef646523edcfef039a34da360cd39039a326a18dc31b012e0d7e856849914310c6e1af836d06362a647f78a9686bf0c6c1b68a168637025c24e80970636280451786c1197e049431290ad0882024c260863306a60d7c30f857b0fb600c41f5859b13eb07dc73546c1945e04941b5809714021264312842d14b6073454689f516a20d4c1af86c106aa302a5a8c62f06fa491c7cb86fb0b8a1c948a085fe93eb1944381924713ea303a546c1c71279296e0928625039a361c58986510e06491c60882e30d8128be5528b4b0392252a50cc3550c660d4c0bc8155253927d629089f4940341cc7dc8ba893eb130442392948637025c24e831a905f18948cd431b945e025c1b5831b105e28041b689f494030db44178625141227c40fd86730f02126481e9030905f0db4523431b945e025c1b5831b105e) (ReplayFast.packedGroup 6 0x473c126815f0df216fc29b90d10b8a14fc32e4ffba66e4d2498381e52699311e99b8e7a95e73a149718c47268a49541bd8af29dbf3b7c7fd8273207d4d3e049934e96d73da48c0853488a33e445b58450955f0df41bd8aaea6db0dec1a8536ba6364a825dac70f0df62ed48e691cf16492ed659b8bab17694b5e0b992d6a6d30a8c13352a189824a829b3c52125294d9615182a90b7d4d8e1b69353a6a639ea9b0c2a304c54d66127834ea5e74bcc9ac50c9818643229afd31f26bb4c842ff4c47989a311c5678c54a6b7016c2c953599aa62b3c6b9535783ca09a29aac1b1021605529a9c5771fba4cda9a8c1b303094d2e4c589e712be250c6dec24f1b791fae9a587eaa69f0ec40184b119622354a9a6c0d904c54d2e7018deb02b63bca9a4c5770b7e170c2ec93079f22112a979d3071a59380e0ab815d1c05406e60287e717f12c466d48d131a5a3b0c6b94af395e6150c97987c70c1244346cf4af395e62c2457e8b112035495669b8d1f173233d46ae8c5b078e49548e75347877a112a9a2cb8d161231549898d6ea037406c5755343a26e3072742c6271d094d0624e8fdea67f211c7af8500a67b0ad42f751ef81f63ef48f78386890b12142054e839d0641747d3879920494cb69968b22a67718bc7c4533998de0de46134ed18c26186476853378aee3cc42e181e526514cd616d92a0a31b035406c840b2319421626281148cab420432a9084a66713240b993331ebe14ea999c5350a6e11340b99108a66305c429b4fb3811611bc7d9531fa63e17fa989c24f1f512f0e5e1931284a34214815907520f20eb42d58250a65f2e043f38b8ea65b36a41278c6ea657139427691009e1f18ec78753298b86176c1315315a62a12240da81730acd4c9e16f82e1006136de3108d851b6d4c6e172931aa5b701ac06892daa32301548c853258642187a991c4f509d2187a990c0c5018e17ba588cb110a862c2298fc47d09594c7631d83f1075e3b4298dc2e700614c6623d84aca1ab18ac86a5317a08a42741a58fe2a62b122492d80d50bdd1f5e31587d6899b181c2665313986e0dfc5eb530d866a4c3419c531182e614ea987cb4f05aa30ca986c1b707394c2e31d84c505ce187a984d0cb006204ac26f52e3a5c632ba623cc4d188e0f1c62253079a260f1c6a9530598de36f45d952e3a5e24b8a981c379131901ce0328072a5ff01641f8813b05b6452297ccc2b06fe2f225e1c37d06f62f0a97ac1531f414bce6268c55188e316c80d8c44a5e3329c2a18caea5df041c084861ea5db06140cc4fa9a39e0dec7d45223a4464752896d12d0cad4b8e6458ca71932406c64052dd83c2040296dc069019e0e7419952d7899214da968c55702a6142a966c5071fe61402612c62b0c5a3092960c59d17494af606280c3073d4ace58d81fb174d4abe5d7859f16cd4a7e124904f04854a4e0fd88aa8f171e2c899528f86fa0e9293fc6230f75498e2e2904a8ec70f343b152518aaa494292ad1eb0fcd14be2a6852ea4a314542b74e7d86fa40723b1c3cb199d16b61c785df0ccd127e73e8664891b127c24680da8a5b16b43b1852c9977143c65d8f60a49b0f5c2704aad8c462ab280fc623203d48e631192e2a283188c0fd91330efe446c17b82f1022e18348a084e0a453143c7b0520d8406083c018503585a618bc3c349e58c46431c8948acf0b0e3e323c5c77f13ca18142c545f78c4644a43dc90350f361e2c2fb826f225d1b1614786c4999b0f341e58ccc8fa30af43e851f98c4640728f9c1172385477e169812305e5470e2888f60a377015c93151af8c661444324519b824637c28cbc1231cd545061e1858ca273317c8968740a263188c894512f8ae616ba598c2bd203a44a41bb879b1662448a24dd1052061122e245849aa013402489c5103886211627f0c12303f63f8287dc1231d892d463118b50a1ef0d1495c50e38a0a141c2428566a1b70b4c90650d5a1aa449a864c0d7095941b62e2853f12b540f615e903d043217141bb91229da73b4c294444f8902113a835c4c30c3d39be3108e6e8f3b0af43ce503d857a465a811d12f0ad5406e1e391310fcd40263b091250fcd3f2629f83771bf53ede94885929f63171c7e1464d8c6a145c3264f97857a17da7b5c1f70786166a7afc48108993c6609192109e131d3422c4ec585a62e7a761c4b708620f1c26684590e9a1d5a758c01b005e0fc2756c04f0489321663a83c7190938463d0843122c93796109859a9b2f15742974d938c5a2fd26c3c0bf019a12c26c2c62b0c5a307a6bec4810906256a6bcc5a316c10bae28892a485d30ba417580309aef40242334d3388ce03bc2584cbb822e2e7a65bc3b1089932d63159266992f0ba42bd861e9907183494748ab9156460a607c62d24f12cc62e285f68e1712e4598435f86be16742d18cfa86bf364c2d08d0882eb07ec79340a780a2029a04bc5430f8d008e04b870b012e0d7c25d90ad02ea1274011435f812e05d41af8a9298172a6c66181cd1b092a4e6be8a93039a32ea5d6c3e70b25232e2bd859286bf0d7c04b870b9f6e0db423b8453005e00b400e83bd11950d7e04b84bb06be1c2c8298b30973f189c881470b812e0d7c25d870b108e2cc62888fb086bf0db41af8b31012e114401783bd003a00b47db88ca972b40e45aa4b3186da2cc25c4c1fb1431))) (q (q (ReplayFast.packedGroup 6 0x33c068839d08a221ca0b9c08d0126119a051c015050a1484051801f00ce01a409d80130fd5028e00a836d050a115452d81870b0605cc2c985790aee09a4129825101450f3e04780930a75094629091b325f600c40818151021603dc1a3839920de420c81590751f8e3ccc83183a7081e3ef402283ce814700540b985930af215dc1428d77014609421e7c3cf0e5e1af2128ca5b0b2615e42bb8d77011a00c412986130c32166c290918d1da22c4497d809d141e053c91e41738a4200541428a5b07b22bcc0b9859104a227a496b84851623054497d49e98c261864579852113d109461a38251018a0b2458a49e9a31a094432ac1510a0e12142824251868e08b44f482cd048505ce128801514b60a141ec8af3099205cc230853a88a30cdc118833c84a30db452d8b1104d2195400a828507b22bcc07b852108aa061c262825102a204342308347073241e47e3902b20c6187c7de84fd09fe1af484090750e8a11b429292de84a303dc012886b14b609a42f8834707323f1c8158f8120c60a647de86b722fa4aac188900b045a114412982b304a12c462ca801506da118499b486ba6363c3a32ac36d14b62c441348015050a0f64579859503ee0f0c22a85f10226042c0b7815f0a42438c314863b068e0e6492a902b20c621ac14c8655090a4c5412846558a063ffc32a4b1194b60054142836d07b22bcc08585950a42495499b4af380624d14460c08f011a066245dc08f0126032492d928290ff185430b811490d7406c5da428587d6379200ac373002905c62bc83db0b25026e071809a8157166c2ca857907e1005600a80d30156296c0b885ff092a0a142c986190af215dc27085ef0256032c759428582e202ac24a85ff002a034c52d83db10d60a142f780cb01a24c22142c171015612542ff801506da296c2bb9329050a12ec983486b82e2143400a4285802a0f6c069817101564d0424a85ff06da296c2bb93290b2a4c1c14281f710fd05c600a80d301560db452d935f0bfe15dc99488f9259e164c87481712029034e1f68de481570db446093690156034c32dc57b040a08a417281f481a70b341b682c9015622ec8b0801501a60fb41ed88c126d22bcc08b812b09b6136488492b1216e064c2b7853b0a7e196c01880690c76141a32dc65b122a213444688a710d6244458881f72625196e32d890e9623213446488e5122210c476f465b8c5623743d390d10cb62c441bd8888962318ac429930f24cd2bce1b682c9015622ec0699241002922ee2cd8593045e08e49a640d381560db44609369059a005425683ed07b60b2406680d301ae4c6c1ce88bb01a60f6c1f680cd2636442431d81511f3e08d419e48bb8af6081411481f48157005445d80ab0b26186428684dc91772bcc1028213059a005405585930c3215e4270812b221212b2055caf303ee08e4117823b040a084c1b688c126d20b3415b801507b621cc05588bb0256136c958934f1cb122ee05588ba95e70b2416680150b3616541f6857b045a27a61a38081048d2306166801506da15dc2c9859507b60fb48b081f7040a3fec99b84bb050a21fe42a88930026230473b887e850b47a49848171a69e136c0b98198802b0db47b49353002a232c6f2859b0b26186c309857913d205c457985ff092a17bc99e80cb01a208ac19e815105092bce1b6935313d24d7a0b8c1f702e217fc99084950bde0acc507c347253d27a600a85930c26186c2cd836d059208bc11c930d002a164c1b68f6926a6232c6f2859b03ee15e415b8171059a02ac11c822f0476184c13488bb0276040c9998a0f13d2094c72c49e984a615b42854687a2da1a1a45dc19926aa27a20b8c8732672311c45d8d8515e5005688a9345002a0db49a98b11092a17fc2f7919101aa44540b88198976b4cb49824b6b8a7e15ba0b8c1850a9a2daa00ac36d16220b348b08bb5059244549a2801525b636f40cc808f02e136f61b68bb5222a4d1458882cd22c23da40cc81850c7643bc9684015a22a4d141b68b11059a45845da82c9047208d42ca861b0c260c3c00b80151b7a05c60b88198a1b30dec10c4dbd83323fb40c2815306792ed6166911506da4d4c7b4932f03ee084c2c88205047608bc11c83f11fba0bb41d7861f22c24da415b8e59222a13d49a289e9833237840af934b176a26344f489451b7a25825dac8dd0f521ecc5da8729074a4a3c4b1c37b12c505c60b8849501b5311e74292f3218e4362588c36d26a64d7c623836d059a45841668f691622084c98c931c9dab06ec1ce4e59a10641d48158ed51cb241e4805846b0826037c14b866e96230b3488a8f690b2a186c309830f00b212b458892ec988f4d8c1b6936f0b223f74623935ea6df16542bb935ea6c744547b4836d059a4d8c164932f03ee084c2c8820507e23f741768029229218a443988bb0a6a14ec2e481b501b522ee45d927115e54cbe16485950c36184c2bd830f045a013c1a3824696234c6429a8477095922ee9388b1090e7215445d8013175621ca80dd1270f521d4c9978bab20354d3630d861326194bb606b92eca68b016409d5339a3664ccc01852e3a6723322967c0c101a612b2835c63b20d52e0e5bc87e71705495642382010a0509de12782769dd715341a94de19dd64b3c6f0485990b216ba81fc26f07493ea61ed84bd09c139de1bd8fa91cee) (ReplayFast.packedGroup 6 0x69495b4433a69a024c048808f1cea390470b8e311bfe0a5c0f08271034a03f442591e50d8a1b84219917502d922d670f88b51b9209bc6e748b584e209cc71046999212228434c88b51bf64a942b6888911d60db40e68836916b00fc45a9387019a032c2f785ff1207032c06685ef1206243c43c88fd0b8e0df47344699807e22d41a48699007e4e1c70088fc8d3337ec95286310692033405f8025004e0d341768e0b0ada1a642c8817324ca12b2705c0cb004e37f611682449ba702fc00b823d01023f3c213859a91eb02340489248807f00fc45ac8b5121123b606580c9072d22d600b80bf24ca02023c9ce8d0b0e3a622e6c8a711da203214dc091011e0e3439c403f807e059e1aa8908807f059c14d85cd11ea21e401f879311fa22d41b4886706d62e2442448b5819603241d08e008f27024c04885c0807f243c43c80cb004e08b406680c9012602340418091011e17bc2d4803f08d60e7c450837d1ba6384c71e819d01c20a5c6ed45cd8196009c11680cd019202440478e271c1617342f78e630c360e7c7168367069621f4437837d111d17360658027045a024c71980912726170447e429b8196009c11680930122194c6fe85cd1c4e38cc9c98e3908d60eb414d85d511ea23f43c99153231e240c2cf83fc8b9b242495288f5012600a400b809124ca144445a83f5081e167c71f8e6d1ce60a5c23583ad0b5617326fec0c90126020c0148025002e02440478e2f11ea242495292650a2222d41fa8155081e167c71f8e6d1c2a37f4481829703c211ac2fe81a5271a445a717c0cb004e08b448492a50052005c9328511116a0fd42078e2e9cc7024c04885c29c033bdc06580cd012216a42f78e011cc621e4487837f11114e4e71385ab1c71398e71e85ab1cd138060658027045a024c7318e011c660c4443c539189721434283538f819a03247fb856691db07444765233a3563aca3d6c7ad246637429c6c08d01c203a46e74e1f9b9a387c13a8e3a82cf24240478e170122390406580c9004a009c1aa822d10f238c439686d122da20140aa8dff062203f40d28e61072e3fdc1a488eb0392059a9c5c02f005a0bb215fc3e7057e3d029c4c02d098e3b9e29d8ee70a694e1e04880930141081e2bd82071e814e162ae91f0a7074b045ce51778c5a45dc3a0460d8c1a0bc291accd3024a295203bd23500ed1b7e23286dea70308b4120537f824a297a9bec0230a694dee128904a8c23158c308537994e2048c50e53778bbe17fa9bac59d1a7514b6218852ca6e7142c282850f1ffd4dc6317837f07354dbe2eb92eba5d617fa7c6d1311f1919063118640877b0ef42988452875714ec1d58534a51b17149465275803649d29b1c3e709b921ae4358030a6bf18dc2b28668a6a70d1c121534d80be4d3216bc2d705e52d065558b41049e2e8a9a6c06100ca37fa161c2c324054d2e2ce8a8aa5d7256c7c791229fbf150c975498980a63f7a080c34b08de16ac0808c35039e2622888c4b91ec2137402c9110a6834904286933980b21372997c37f05b20d3a98ec6250c4e25426dec18f1b7930ce6608c3306fe2f4298cc5b904c94c56239866ea62702142f484890cd14c3e157826a8e1b43141bc870ca61b0f242c44ebb8312063c75d4eb79d6e3a6a0c5ce9f03163c0277dc18b1df53ade0c58efc9b7b062475b45fb9b7a17ea984c37f1d713de614491909c9b3de40ad8e4ca60b00a41f952ed8aee4bb2979d2ef02694bb69b2923c83e307c413140b183660d9405852098a4605fa79ec1f109650b0e90482c29e6f386c0ad8f629bc7378c79b84131e7912be06180d7095d32de23b8cb6a5bf02644a1529f80324a7a96dc2d906a13b9e0da817c9bbf3b9c0ad8ddea59f164489b422183be09bc110529f805a0fca8a6c02f005a0bb48a44a8982ae3a52541c089051e09bc8a64a49950624b40e88a48828328a45098a89028228ea947c04b0275495638c83fd242f00348c6c011222d05060a083ff8e060ffa0a0c2ef05b218bc18582f3125229a452283471fea43443828c5f1f1214fc0a085110c6612e42824ad795a232c44d181c9149d2b465688a89038e275a568c1d1039a24c22e6c4050b9a173a566cad1159a2b5c8b0c4450a7545762a78536a26f016c10d511d868a4a221a6c34504220d342ca50818b3a1e2e311878a877f186429b853b077e3d7a83cc24d0b8141d631b86650aba41be240844aa05744c43d4501b8b264ca42309352887f12c421f8466a02b11dc2ec85bca01b016c9a745758aba15d2419c2911065402e317911d226d099e02f921682d303cc03381bb247503ee07d819d02d107ce133826303e616f27fdc1ad02953fa621480f30ada4c62054c0ef08ee118c054801d08953f1e2bb85be9f07175c2ff4f818bae16fa799c0e700e93c3e16a8cb49dbf0de47594e5b9f06056c72d4ed1824a491a07fc0ff01f2133a759c2d506a139de0928b9e9cb304942694dbda01a18fa6d8c5d71e610e1e0d383868ba7022c2e9469783421a5a623c08722b92ed63128fe8962b04844ff4af38c62199415a8dfa93d3012c04048738b26296c94847eb824a1b8a397c05907e11af608f926684a317746d840a38a8644da02ac05500b2066200ac37106e6005424e8015050a296c1b680a307ce05c42cd859303ee186430d861309c204ac0b9803100d2)) (q (ReplayFast.packedGroup 6 0x3f741f7423b840a39ea0b3d2a523b2175c9b7895b0ada4afa098c6210431020e7318619079d00fe33a8867007e04c404188de8263059c1b7823b270e04c211dc2b90cea21441b6881b0b66214a01fc23b007e0ae61b48888807f08ec01f8167270e0dbc0984191857a1c32098c08d011e066441b88fd2432212201fc03f0cea009400b92c910ce04c441b403f822e0d240b3803f0c42009400b818702ca04d409b836f0dc21e8435f819105721fc404c87dc85731b842919387038e0ae41b7884082cf059c01f86d70b3a1f8441d845f10151b5e0b388050dae08ec01f8621011a023c3ff88310332045c098919f0fd91ffe0b387ff08bf071c22f4809896e0484267480582ce00fc046808f0106066422f88090b3a20144184809811a023c04181991016071c41d47ed807e23542ce88cc82cf059c3f0c371047516ce0e387e082cf46cc0b342b99146226444b877b10f9059e3f6816704760ae4404836f06d200fc31086730f1a21044518899112e226c2d9887c90131fb40b3823b05720da401f862106de204c339878d1012071c3ee4809903e2024402481f838e1fc2404c823103e071c4044823838e1fe240fc5b3038e1f92409c82b103e20c44128839102615cc218824f1ed920160e387fe8ef7093c40242b986d200fc31080930122454c2e0890f0b8a18ac1cd888906f6228211dc67510cd059e3f68675004a005c9c38167026a20b20b3c23b270e1fb41b782b910521f6441288390862059c048809306de204c9c3883906d2207c127803f0c4202fc00b877b0102208c72187a1082a4592414c8290fba071c420482986d220a441f87e5038e21f241fc24f1012071c451482986d220143f881c7112d2016049808d0122023c04c8ecd1d6a10c40b2888a85731fe441581c7113108ee9c387ed0cea009400b8137105a0da41b7823b1056210c15c887a847719d43f68017004a04dc41683690192024c048823b0fb2207c4128839102610c41278f1b02ae3dcc814833f02a908ee1b4808d011e21ec41488050476234c463888b1096048404c81651d1508ee1b4823b08622bba416c85f1036215c434843110511fb624e849911d620b43f681c9104520b601f849d093223ac31e85a1105a20c40e487fe905b12740468025002e023c37081370a4220dc0c5c693031519d6402882d023e19d2414c093011a023c92f8829031e3afa416c08d011e20b40cc8836905b045c33a482981260234047925f1dfd207608f8aec8ef70f8447d925c8dc30f9c0b946d7807e238c2ce88d88ceb2bb401f45cd8c0e49c222fc03f113616744524083a3d2009400b92c8807f00fc04185cc886f0f84431420b819a22ea01fc03f0052009400b802724ca4ac20b3c82103a220b206fc27304e23c1a041cff7121101be3119154807f059c04183691112020c01f911d114d00fe06580c901060da41cb8027045a00fc037890910f20d141bc824701be082c424824f11fa19d432540df811a0244764803501be024c048902f0dae40b2041c03f0106242218bc09908bd0bae0ad8f7a834305647964083862e0d5440e81a106da032401281550196023400b808f026a020c1cf863105d61f6421984130fda10dc0e687fc85d701bc0ae8dde8107005c012813501920554041885b05d61b840ae881106fa1f8a370c08f0dc1068640e80c9004a0d540aa83170196005c04783970ef604d4041885b05d6068441486e19eba475c0ac87d8834320440e3883e8107024c0468083011e1b847458eff1df23bf406f803505320684209846b04cd1dee012808d002e023c3bd481d819200941aa8155062e01bc0468017011e21bc0cc881d027521be3f48853004a005c04781351042047c6ef482986f60df44374317811a009400b808f062e1dee0cc813b23d20bac3bd481d85d622a48f486530ef74e3c3854317802e009409a80c9062e216c3bd81550a2244fa3bdc51100de380c4144317802e009409a80cb01920c5c9528881107e208489f8155103a0e7c1be877a91030234047818a90534a9406580c9011a023c3ec8811227e1f8c1cf87e90e670df475c4317802e009409a808d011e0c5c21984130e66145c3f647338826071c28b8894862f005c01281351036220440f83550fb203240128091011e055440e86e105a60bcc37c87010e0a1d6418b837706ce18741e7851110564844414431780de024c072815b062e3bc47778733052e11ac33748818692032c064802506aa05541cb86e106961dea370c09110f61b84774477b811a438477686e182b61f620b1c46b250105860b0816322cd1a666c383df02e50ae6441824f11c108ee12788830862220201fc167057200fc9c3823b0d321b844768091111221e445088fd1092093c1bc8e3c8dc30db44508837038e201234cc03f057208ec9c380cd0196032472982cb0c2617a41b583970cce240c450423b847608fc2ca86130c9624222d2c62704310ae601f86990572032c064839f1212374c95c44339d7a3ada15cc03f11ea1a6447688a10692032c013822d0192024c04180250122023c0aa938d10921b8415c8e491c9638ec7078e291bf211ac14b81e1034a445a15cd34d007e4e1c2c180930106024404782b904e20af42198e0d1c8637dc2d281a508d61dea370c093011a020c048808f1b9a37646eb8dc71b9e372c6e281e108d6) (q (ReplayFast.packedGroup 6 0x3a5419387211d4523560db81b311aa3a22473c8791d2d238e0dc81bb0e431c8474447378ed61cda470c47308ea3a6c2758ea091bf231c6e148d991a23a4a390c8d10e4123560eb8e8a8e4323547528dc301ca3a5c0cd80d701aa3a4c14983a305860c2c39091870ca61bdc16385f10bd90b0e6e18e9707460a4c07288491d1a0b0c13783c11d2123566e180e51d2e234474985f30f821bcc42491b511a7480c74648d1846a3a52390c0e50746494c1c2447f8be60b1a002c05f053e445c39e80051bb9049e036803f01b63fac14682b1054e3a447478e9303c2491407386d90e42049c2d5847f1d390a8614982a11d263a9407a847d2455233624385e88b4f3a641d385a6918f08dc74a48bb881a105420583af1d3122a61a5816c8dab06ac03083110daa46548d491b9001e089a36ac00900161b52356c28d054a0a9c7478e9703c20c4411386ad22e522960ad81551d11228e20e8e9e914313ac74f489b8b5209aa44cc23d1d19225e2b68e9e912b0d240c3817c9117022414c919491070a4414b8e93245e3a42440d14911e505a623881691d4121f6749887b847e3a52162c26f05891e261938e948b4f3a643c9840f11a21e242d343bd89020ef243cc3231d2921be0448dda90d33a4441a8e8a90af118465b4851807e3a8a0b4c46b1d3a024c0b445cf88c23a6223fc47f00da17cc1488feb1d220784396926d0db245bc13787210d0a3a342e785a920a6118474c86a51b8608f611e8e9490973a2427d8ea0909308c474a484389de3a7a420c663073d20fe0ce93551d1520ee2798e9e90730e9c2398404906f45cc8fd8ffc9057184406d4829859a03cc125482589724dca278c4f1186631a41bc8c1e9047305c65c837918c5206e40d8bcf06fe30c240dc37d06f62ef2278cc3306fa206a273c4f109ce187a40fc81f15622b041bf8ada903f2abc55f83791591204e19493031345201604e824a86530ca44bd47ff97864b8a3e7cbcd06fe30ba139c0e5236109c6138827304de3aaa138cea704e23d9a3bccc99149a04945aa477582ea27023b8c4ff0c3d1d8698d8f9e8e67054c33ac63b0a0919761d18dbd1e4116163558d8e8a5306cc08a44cf925a29b40918a168653258c4b241759e4a298450f4141a35e14fc0b386330c92192c2b68355068a0ca40a081750a52133c4dd81d1192514a64dc8c9116f22fcc1be8c5f05a6402c3e586fb23a5133e64a81d1039a25ac4a8892522720dcc0fd893882eb326c4e081d11a71050619486330c9215b4325834506aa14fc0b3814102e90ca63198649235e192c27292fd270e39ec2bb915f0426296c10682390c3e17fc80d8f1506ba0ec42e1417582ea0ca4267856b0ee61bec2948b5703a22582294c1231e4a25ec1b98af11289133e4eb812317350ca619487730ad6360a194c6fb0ea6133c269860f07960bcc5b441759af6277460b8ba10eea15aa0a0c6330c9215b48d7864b09ca0d141aa81750a7e4bf40b3814121d603cc7f4823f009208f48af817308aa17fc94c8467017a171421682010b72066414583290b0a1fcc2948d5503a22712294c4b71b8214a22c2c585096e14a476987610eca44943e787e71f860f2c5ef4585833216145088733165516162c2913103f61dcc2b587788b0b27e40e3893a865316a432e83290b0a2b340fd8b488b0b189425b85290ec244943f383cb0b0a2f1481a8b4286532f3c64f87ff1699050631286330c9215b4325834506aa14fc0b38141056e08e41658e7b0cea0ca433f87708fff436c4cc477195a6265c5a58fe119550ca69638c0903a215ac4b891310ee5050631986490ada192c275834506aa0ca40ba853f02ce17fc12285c513fa07dc995814106da19743ff856b0ee61dc437d90d11f86195c30482f1165d1ffe3bc8a1312aa2d74596812106fa378a3bcc92905ee47f4896465d8cba265c5a58a4518ee048470c83c30796457c655465d8ad61dcc3b886fb21a2195c30482f1169d05060fb880502be204c1b9828902821ffc5e68c2f261229120a0c65d0f9e1de440f8eb90ad6050240fc56b1015204e1ba81991ef2457c4734805900a204c2b5877121a2197632e8fc310370dec5df4813901619743e5870f102647347598b2c9027261461f8b3d0246378a405c37b06fa2eea402c7ff179a2d2c71b8c2e8fff15ac3b890d118661972194c6330c960ca432485db09ca44f41aa822c8fe304440be417586aa18cc3258193060646bc09c836d02ea01649a2914d25de15dc1fa419381e627a20bad15f0c66192432591af060604e40c9836d06e615b4272811708f6059c3f8801b0032015c17681750c3d1fc68af86330c92192c8d783030272064c1b683730ada139408b847b02ce04ec01592ef043605d60ba856724b645842da9143095905d629f80d50abe08b412282b70cea1fc40ba8399195632445a58cb1179a2b4c61783cb03f60dfc7f841758ffe35ec6088c5d16262e6c1bc81748fff4b1c5f98bbb0c4a43623f8c7f10ffe20144e092c712d520162b587730df61d4c267860f096e0bcc4a947ff83a21fc62b587730df644c480b8b4c8ceb19d43f8856b03a21dcc8988c788fe333dc63b92c717bd1fb65fc8c4f06f2326a3f0d3650fbb176c2ff46d799de26ac0e88c7a8b67334c2d989a48ceb26c44c792c712cd16ce0e88c7288bf03c402780808573) (ReplayFast.packedGroup 6 0xc347528025003e00140e280db01ba0edc747810b1d16021c14e8473033a1c643594011802210121c2c30d1d4a009400f8005038a036c06e83b71d1e018c0858e8b010e0a7407b802b08de0e9c329819d0d3e1a84421886f22ea1db47508e911ba20e142ea43a7861a3a942378025003e00140e280db01ba0b1c74b83b71d1e018c0858e8b010e043414e80f7074e3a6c0a8911307423a841a481a922d63742186c005058e3a5c1868151073d0e9e012801f000a071406d80dd058e3a5c1db8e8f02163a2c14e80f708d60e1c03180870352443c34f830b22ea0e841a48dd0861b009400f8005038a036c06e82c71d2e0edc747806302163a2c043810f021a0a7401686530cc2198c30f8ea103520c3474e846d0a4a1a7c3b5854a861b16d43c741c5838a0c347488469076e3a3c0858e8b053a11ec75081a910dd0716085810f08f611dc29e81c4862703946e141c59d1611dc74e847b1d4214940cc8a79038a271a186c2c71d2e0c3474a8325107d0c3623b810b1d16021c14e8469076e3a3c031869f22ea1a8c3a2830d01ee00ac74e831304d60d246e8838790863a82189ce9d08d2021c14e80630d461d142d48f310626149423d8ea0862711a40168019087610e41d683a908aa3a6c74c83f308323a7a186c46901ee00ac243848909063a6c7508e9d0a4a37441d683a6858f0edc747806302163a2c043829d01ee00ac0d386cb0e1a0b1c8ba830d08d2121c24484830d463a6c7508e9d0e8a14946e883ad06961c6c21d430d804a007c00280db058e45d4365870d02163a2c0d383b71d1e043c08680f7005a00ac37a84ff061a3a7439b92b521fe3a4429188a8861b00b436584ff0e1a042c74581a7076e3a3c086810f004a007c00280db0dea0b1c38e917501ee00ac6d784fd256a17bc74886530cbe0d2c1c3861f02da0c4c186852689fb018c2d484fd0c3e16dc39044ff8d961c340858e8b010e0a740d383b71d1e018c016810d021e009400f800501b61bd43518745058e45d407b802b1d421e4c74e85251ba20d2c74892b50b6e16a430f843b075a13fc74d47939d161cdc3c7c53708a51cde03185a90b721c8696e8e908deb1bd4750847108da3a6c74e826584ca1dc237ac4fb1d361bd42358e9c8deb1e3c25092a909fa187a163c02d021a043c365810b1d16069c043829d076e3a3c031870d0d3e009400f800508d21cdc75086f5247a3a4c1d182c70be21c8474d846b1d3a1e3e2f485ed0b6a197c30f473788e23a6c390c8a31ffd1c3600f8025000a03748e546cb82163a2c00f8025000a3a9436580dd01b611e423d84771d363a8474e85250e191c6e2d492b51d211c3684d87370f6d1b2e752810b1d16069c1db8e8f00c6021c14e84af0d9346548c7883b1d361ace8c68404895f0434085847508e63a848898e9a876f1e24015822c874f10ec1c2c34911350a76015828d053a08b414e88d11d260a4c47343599ba23a7214ece8f053a0a5c74b8e9106b23a3c002828d053a3a5c14b8e91053e3a94015826b0b6e4c2c1cb4383853e3a94002847d11050a8633286130b79099624185b5213108960d7883f064a3a5a0ffc653033e0c2c06e80bf1d2600140ad8e9506463a5c15083a3070a1c6c8da823111a5066e15491ca81cf228474d400581ce3a4c002887b1b85039e0028dc301ce3a3c0cd829101d207fc206841f084a3a6c74c83a724aa49cc11241ff81860e0c25780e71d1e0a4475180051b8603548758081209e1e4c2cd801b00663a340ee92450da21b2c0ff826d04de3a4413284670b723a942f98d8c870700146e180e901ce3a3c1488ea300c6066c06185f1047a0e0c87580810f26166c00e88ad13520edc37986ef23721cf411290ed1d350ede07480e71d1e0a443e082c71d2e071c0d9819914ad0e0e0028dc321d600146e18ea301863a642078e9b0102007487640059d46039400241478bfa12c2002c38301ce3a3c0cd80051d36104c92a829d1d2e0edc0a39159240900160738e8f0e423a841c1819b03623a7404580051d3e0edc74b8dd523721acc2798e888d670a741888227001e46a21dbc1b702b63a22002c8a303623a7404580e71d1e1c8475083830336001475283b723fe1a2e8778e98876f022c0738e8f00c6066c06b80c30d0a1a2c8da91790d6642443648dd5052e0a4474b8e93036e06cc46a85fd1d123a2c25889070a4a15a40b6870d03b10e0e05b87211d4211c42368e9b1d3a0e0c2068846870702dc3908ea108e23a6c1c1868508da3a741db80751d3e00cc01d841d1d3211843c790c88e43039c747819b037206ec74488451d2d089605d80e71d1e11c41128ea1037206ec74483111d2d1a3613584530692409a1c1d179016e039c747819b0d1a3a5c1c18ea103722114744468d836e06cc74489070f3d0e0e2368e9d0363228c42340e791be039c0cd815b1d3e03947448e95036e06c40dc8231046a3a5c7458ea11d463a347498293010e00e42798e9b082611c413340e791b203a4390819b01aa3a5411b82311b863a8c746805f01ce238c3468ea10dee23ac74b829321223a741d186d3070611fc748826d1d4a07ac98c48eb8e4245e40a3c19b036e06cc7448907028d1c8634280e711bd11fe14a847e81cf236439080d501ce480c04e8e8c8e43212474688d9118e370c01c830b01ce01c4342917911aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4615982b51d1e391474b400d805a089c74d80111d160444089800d08d211cc238846b1d4a3a8474e853308a616d430f865f112e0802006c01f034a3a3c1138e9b00c63a2414e8073001a06a475286d51d2e0ab4748872d0db21cec84d88391d3a43a474c400d81b20694747800d1d42018c74480f7016603a474982570546052c12a8e908353069474780631d120a7407b82b5055e3a5c74881ab062248da039c1a51d1e003475080111d16018c744829d01ee14cc74e808b00e606a475282b51d2e06ac91241a980e60044745800d1d4214cc74e8523034a3a3c1138e9b00c63a2414e86d521863a5c2d582ad1d2101ce06c800d1d42018c74480f7016603a4749825705520a8c0a58ea51d221aa439f8072834b007c1558e9101120a741528e9301d2018c744806105623a5c0d5919522fa03dc480879f151208dc6e1407380223a2c1138e9b0a4614cc3de8e9c803f003475081a500c63a2400f8025000a11ec06d819f01e6370c0ad800d1d42004474582271d36018c744829d01ee2404039808b08223a7474c853321d1069600f8025000a037491d400d801a06a4185802b034a3a3c118c2b1045906a60d28e8f001a0ac40318e89035a0044745811302220a7407b802b074e46a4044808b1d223a741b28e05045a16ec198861e801b06947478231001a03a474982a5074d003674b800d01ee018c74482311ff645f40d28e8f035a0044745811100c200ac4458e9105563e7c116400d8462089c74d80f700c63a247fd86b10e76069474781ad053a08d40d48e9307fa03a400691a88463069474780631d1206b41138e9b061623447498e9501d208dc11881a91b863a3401c8232835308dc75184131b8506960d28e93044e3a6c0318e89053a3a5411f80e5035108fe0d68168835308fc6e141a581d2018c74481ad044e3a6c14e81698e32485c202401182d20044752801f004a001415481a501ea036a0d2c01108fa3a920b4c0111d4a11f474980e900c63a240d2829d010e018413386a30ede47b48cc83851d1e05a41888e97061606a40088ea5000a4694750830d1d220e7c1c28e8f03c2018c74481a5053a00b400286530a96148c2928e9d08a616a4913430d80c63a2400280111d4a3a4c0d4816906160e1474783111d2e46947508025003e036c07481a5053a021c03082670d461dbc8f6916d01ee00b418686530a96148c2928e9d0b72114a186c00526420e842dc834906b1099e0318e89070a3a3c0b483111d2e0c2c74981a900223a941138e9b000a11c44208ea082d33a4c0d483851d1e089c74d80631d12099c74b830d02d21e646e1430d9d2603a41864267835203a41c28e8f00c63a243da80631d12007c012800508d2036c0798e451b8506a607480111d4a0e14747806302be21fc74481a5044e3a6c14e80f7005a001406c82b5055e3a5c7488311069606a4186816d08e211ac2918ea11d3a114c2f191c9098a46fa008c3851d1e018c74481a5044e3a6c14e847300220edc74980e908720c441338e96876f00440318e8905461ab47484011844e3a6c1c28e8f00c63a2407b801f004a00141db801101ba0e9c06d831108f611dc74b8ea11d3a1b6c3d64011844e3a6c23983851d1e018c74481a5010e018414e86a10d46455c39d80108873089c74d847306190ede1138e9b08e60e1474780631d120694043829d0616443c1d3c2271d36018c74480f7003e009400280dd01b611ec23b83a71d410e161138e9b00c63a2407b801f004a00ac002838501ba03a474982a5245648f411684771d420c2c1d3c6cd1d390e160af838500c63a240d28087044e3a6c14e8e95046e3a8c8c98dc2870b089c74d8063005611cc75282b3045a0b9c842430d80c63a2404381a501ee0a748d44267854e0ab47498e9101d221ba132c8c71d1d095e0318e89003e00940028f8f01ea3a5c91583111d1d08ce14e83c11d220224133422788f200b4451840a838b234474741a98d6e46e40f080eb8622089a031c29d01ee00b4085810d021e3a2c04381c5035203ac75282a9056a0abc1598e931d2e3a4474780e90696018c1198e9b09f63a841328e9d1ba211b48b54233838a03ac75282b31d1e0abc74881e1053a49140e280eb1d4a0acc747806302163a2c15a8e97055e3a441a581e105523a4c07481a901b2021c14e80f7005a1b448dc919922da465412b816d08d616a418640eb870a1b440e282331d260a9474782a31d220784075438582163a2c0e282331d260a9c74b82a31d220d2c1528e8f03c206a406c829d01ee00b48cc916d04ae05b42d485ab061b148c2298e9c846708cc163c83b1d3508ce1638e8f0466370c02f810b1d1607141588e9701d206a4043829d08e61a8437b83a301d211fc751423382163a2c0e282c71d1e0ac474b82ab1d220d2c74b83a301d208841198e8c858f03a44218ea108ea06a4031810b1d16021c14e86c88023004407541a982163a2c0d48386838b0c3475284af02163a2c0ce83851d3a0c347528025003e00140e280db01ba0edc7478063010e0a7407b802d00561a7c35091750eda0b1c43785d51d2216a434642c782163a2c0ce8653076e3a3c031810b1d16021c14e8025003e00140e280db01ba1a7c8ba83a71d360e1474e82c71d2e043c08680f7005a443c437830b1d220e841a4816d0a46114c2dd8770874f) (ReplayFast.packedGroup 6 0x3dba113c01b005604da112c02b005e3ac437683f4844301646d94201860a40120ffc4cf03fe0484092895883ff26f408f8b7c83db133489341eba40e19a20f1c0e907460d2c11041dd88ee112a0b1c08b02c5075e0848fd083ab16bc389834e838b164c8af85791aed06c6082817e835f13242638208835b4c9c30f41a98bae0f42002c0050e5606a42d08d8c8357154499841a98e5636820d2c02f04c609a415781d483371d9c2cb417d9cf6016c8af416d8bae199a0b4c2c926ed052e4398a5b0ece4a446f241498bb63b720a2c3e909c104a60608d56824f168496c40eb8c0e27fa060c0eb0182412a075c62b1ad9030631580c11ad9039e08f8b9e8183030496c40dda36e0e542aa84a4818318b401f80dd0182177c2ee8bff1aae236c8db83950f85037631685a3007e2ffc6ab8ce30aaa46dc15a8395094903066938d5a817704840918a12817302dc533811f16ed02de09081231421022625c936280f3049403ad2bb09a5017e2e28fc680bb0984948915e8073093c997401f84b2170a008c4450b85003e3788466801b0ca4409837d06fe25f2005c1b3033100261549050800f13a427a913c800b33e482485e71a1d000e04285ed0906170a000c0011d1e23440018e928003000400380c10705000e00082931d2e0a3c74882911d1e21e41e040018002000c74e800500f1000e0088e89025211bc2368002800b0044744812908e611c4001c01f1d4900060088e890252370c0ad8001000a3a3c001800d0112021c7488e8b03d641ec1b98802800b004474481291b86056c00080111d12001c06e81291b86067c8ad830b000602240438868800700447448007033e03740948dc300be000a000c00701ba04a46e1805f00223a2474b81ab000246548dc917d000a3a3c18880eb001e4aaa002c05d0252370c00280391d1a078c00380c50459001602e80111d123a5c0d581291b86017c00380dd0002003400288a52295000602e8e9700223a24000800b00123a3403a868522de03ac4248e8e80eb001c06e81291b86003400288a500e100260948dc300120044744800701ba056c980405d9d2e001c02e80f51d25017602e80871d16002418580111d1206ac0948dc3001a00140ad83a3028a477435781870e3e02da02ec30b00223a240d5800701ba04a46e1805f0e7a4654361917d00223a240d5800701ba04a46e1805f001a001407a8e9303ae0e8c34b8e8b112a09ca008c00701ea0b1c74980111d1e0e1c14884710346001c06e816880230034002878902a9001e00880071d3601b402e80751d1e0a440948dc301d2017c002847901723a8c01f80db055e3a4404480bb232a46d4352868a817702e40038e9b00da11e40028ea3007e036c15a80ba81733a8c05c8e9d01163a940038e9b08f2004402e80751d1e0a440948dc301d2017c00285f3024e3a5c05d85d30e2a443c1be86ef08fd02ee74b81ab035e212a05cc00700f306c474d40119d3e01e474480071d3601b402e81291b8600144708ea501723a842368e9d002245fa05cc00701cd01e6163800780f202e400340798252370c02e80e900ea3a3c148814b1d45001e03c8069017611ac2388e9d000e3a8205dc05d00ea0a04747400788f604a46e1800522fe001c2068411112e173c256400780ba01d474782910252370c07493151d4a0abc748872d0db245bc39d86850802001c799407980ba01d4747829101d201e4752847302d101e6744805d00ea3a3c0948dc31d46104c10a88330f92007e00f8ea080eb01d41558e9105663a9402e80e90252370c75185f310923a3403c80bb0b5216ac3798e9d236a215c3528e9880eb01ac002917f1d3a052403a8e9a829301ac0028479029101d6035800500ea3a8423d814990a2036a03ac06b1d4601740948dc3000a00fc06d847d1d4a0a5486780751d2902ee14782c480eb08940d68e8880bb3a4c75181291b860174035806d01ca3a3c74d84131d2a08e474681dd007201d4342873122de491405d840280bb071402e8ea50252370c002829f02921a7474883130e5a45bc342816d1d3611cc0a5416d8252370c45d81291b8601d401d8e991d3e0ebc20c840a82930a7c01f81291b86001406c84690292052c3d18e9a8297104c337414982520c4a02ec03f000a0172094c87d047a3a8c0a48ea5007e019c0798005025211e406d8e8d04ca3a8c2f9828d01d20774922926d237209bc3798e910f820ab474b41499d4600fc03380f3000a052205bc0b702f904a60798ea3007e019c00281291d4a052623e80db05660abc15a8e8f1d223a5c39691b90de61b4c44c41299d363a8c2f9823d21d6169a073c4eb1d3502de1a48380816707b4196822c80e715dc2cc406382aa13a427a932480bb03d40cd401f9b86056c05b80b90176007c0358e8f00ba3a5c4fe830b22b5017605b80b900d64bdc747401f90a2001400f82a92479007e6e18e93002211a400280db00ba3a3c00f8e9700c607fc44b830b0746370c00880b908d200142b380730c76148c26089071d16052489e86a90d5e45b438f816d21120d24748826b0b6e4a8418f8e9480c7370c0ad82c2803f370c02e8e8f0022198c031801f00e7080474e846b01cd007e00286630022241c745801f069221e41d04063800a201c094405d802200143cc8e450616210474b401f8172205c291805d0f3d)) (q (ReplayFast.packedGroup 6 0xddc0e389cd131648440b282648d2f071c4f744af895e0ddc8db81c7138112be0e389b7130205947598711223607fc371417582ea071c4a84175895e1f7c36181750242216c31b85550cca19a44a98949129a0ad41bb8165159e1a941ca89470d2e4b6a352c3c7091a253a257c4af038e2522257c5d30c6e15543348377095e071c4af45d3838e2582257c4af038e254a257d21102ca1d443ac91ab0f621cd41a840b786e60dbc50b836f0a2a0dcc28680e106d602dc53641cf8b464b6205bc569039e29f44938a39025202dc93041cf839e174c51e41cf8502073c3614281a57648420e7c1ff20e1070e286851501c20dcc1b7836b04da070c0e78a41149a2824517891e839f143414081cf20e6323c4c98c9b1856047c31b85550cd20b540b286e306ee46b2140c50d16922d1c4a58279896e0d620e7c50d0a2a329c64c86c3199243d490886370aaa19a40b2875106ee48ca0e1c36f06e6070c1b581cf16922d1c5aa894b024209e20e7ce85039e329c64c86c3233d073e0e18e850c56073c4ca8993096e3aba0e7c11f24c241c461541c3948629045268a091faa247a070c37306de0dac13682810b2e038435081c3039e293c5268a351412247c16a82571969073e3508597039e3a14899911b1f721a920e7cc9b134619bc5ab41c381c20dac3508eeb02be15a41b985970a460dbc25781cf03861ab435b87750c1a173a356c121023e3ee45c041c38d92070c2e781230c1a29ca0e7c4af01c20a041b7836b0d423a141b985970d59070e50f8a071032205446e837b234e1ecc86a84750386073c3948547052a478a364c9311232183448e46b79f722582356c6a115da3ee443b8b80895f0dcc140836b01c21a84257836f0a263bac284854d0b2e1ab435b863b25391b0e36193790242047c5bf46b782720e641a38bc31e5a1adc361c9bf125e04944af46b78a121542257c4af01c11a8628684ae81cf047c3ba40e181ce0382346c5a10ef9039e350828106e63ee435884c10a6e14fc140836b06e60dbc136868d06f6039c31386b681cf1f1c30486c317322a1c07389d48d87073457c46b1995e2a7452646a58d6243d2350c6a506e60dac14085970d3e0dac1b9815f05020dbc13686a08d670dec3dc87c7235618249b646a18d1a1acc5aa82d50d411ace35986b7a0722e62359c37b0c4e4702346c68d18b51ac63bc86e316a91ab65508bb318de3eac6a946a586e60dac2cb86a39f722b5a350c6270f7246ac3508a4d08fe28f2350c6270f7246ac5cf811f134211fc4c5469f9542362c0e68cc881c30dcc1b5859715ad027e070809e8d3b49dc8e64697a23e4332346d0f5039a28f2345c37925b5198680892ae8b2f15743fb86370b2d0a061b9836b0c660a042ae87f70b2f19a427a85968bab321c1e38c76831f18941e38bb5031e4a5a140c63306e60dbc1b591af0c963fdc2ea866114c60b5473b8b9f02463c94494891f05020d0c48d4685839a252a33ac1d1141119863308951168e07445bc46619f3a19845208a6903a22492330c11f0cc2264a2eac6751302175461546758cea25242ea8b368ceb18942e78df08cdf047c1ac860f173d19860e689b88cbf186c1738fb680f30f2c03c460d9ff211fa27ac63b098215749c287f70cd213d41c985350906142495485b51f42401c24c85e88bcf073453945dd824a247a2eac1d1038e28ea2e9d0710b9f173c51b81231239173e092811f130116ee260855d0fee18dc28485048b7315743fb86370b4f19a42cbc1b303d5154679681571ef5152e31991110a0d14f66c48df5153d149e49084ff947e074452a44fd878601e217ad1eb05e913d6260855d0fee18dc334901903661fc2271d29d099f13bc2848352890f121c5c844cd9036208a257c54d0add12962eb9384890f2d340e8895688ff0dec759431d8ac60c721fec4412711069e01583fc8137069c04d414781ea051a060c5690181002607a800883d307a496740fb831203ea23cc50f09c511ce214819288d318dc308443b89724d0221cc0ef0dbd103688a92fe880b11c48b14403a1ce4d0a200c627218d0086030802087fb006499943e9834e47ba1dcc63b25a10ede2b08826874f201412443a18c42189c5c6438780ae44ea1c2c53321fd0e0e310913323061dfc302929a870315743fd90530b6107e6319855d0fee37ec0fc929c825f0f9c0b885930c3215ec270812f20250d960b291d086b3189458a434b856609221a4cda10b8e367a175c2eb1ca1051e23e81468663157c998427d8132435c13e432d8c46189466a4329821a0bb218fc28b06d64c3a189c5770c060052188c4450756132409b805900a24a62138c5c30b7a0abc2f64233846609c4754430d818e03142f642e5a7160ee2163c50702064b32162c05909b6445409d42c3845e17fa0dec4b91ec2137402c83f3005a0ed41d785010a0e06e40aa81bd25450aae1bb866c854715742608f10853b189c33986510f021c0c306858a8527004430c9160850318bc1be82d30c4e44a432887c7173e1c1c38b85431f121e549b642738c4e465a135c6272335099e6668cdb0792345a132cf391d65096630d82e705ca3eda12bc11f0246290212acb0f0b02446400d8134847f0f7c2cd423d8cea4a540a89040846f1f2c387875f228d08d679d8f291de637ac7228f12846702541388f6504ea) (ReplayFast.packedGroup 6 0x29320ecc3730226189c3aa8f190bba48420e1d1eb242103de1b9820d1caa1f6c07b41bfa48e44ac345418b839246bc4c94183934e074466f4163948629d40e8892682c3048c140411da35e290208dc637075e0c7420541198c423e1a05dc11301762bb2089c113006a0dbc08c868512a90466089803506de04640e38b4a82330724089c36f06e600d42e541058306044c01681628177046c1b78373006a046408280bb168e07444a8411b86de0dcc01a8119020a02ec08d894b039a246208dc11906de0dcc01a81050176048433a40bb96f202ec4aa4105806a0dbc1b98119204204741b5836f06e6038401a81172042041408c8161245212e4270818b07ae058c5b084b909c248a442a83c302362e8c3468b0c823712e40a284e107ae48a408d931b033e02a4951411b8122024c6c3885f22a62184429811b10d9067e98d80310afe4a8a0c5c36b06de0dcc0708035022e408408c81612452067c0e1818b141a071c4a7418b831606fa0e1c36f16c106fe4ab81d11721067e5a18b45169a062e2d0838282eb005c9824161a452215425c84e11f523e941f6811d02ea4e1c416411d965a28140e68b248233408408b80e106e60dac08c811d02c212e427084371f520fb40c5889302ea288c0cec11f12c9062e410811f0fd105d625c931b25461d9c05481638302035c0da840b25e905861b9811904ae264c1b981191d95047608c83731d9604641b9811d02c2266408f8a4682c30dcc08c81172452049c51f811f131d04761b9811904ae264a08dc543234d038e0718864823304640e88373125a073408cc03513a600d41b9811f1491041601a837306de0dac0828119023628ec08f898482370dac1b9836f020a07440e6891c82330dac1b78373006a2cf40e68a06820b28d459b811f12f904060b2869c81ef10e418f40e78aae1cca05cc1651e0502de8eb883c80c301842c940a98c361864045c1510229019624292fa80c31d9c10b859a808f499463a404381964c6c31d91710ec100d62b480e106e60dbc1b5826d016e039c021843b248202d409a811701ee040c08280471b6a3d8c03084af21d243ac21c853f1fb6386c760808b02b6039401a879f033e1aa48be86910d8e027c0ec86b30ca225244c18703085e0b5c338404786e60dbc05b8175008602d487780b50872490421d8135020612e42a593910c760d1c8c2404382ea02dc070837306de0dac13681390d5a155c2a98181020201a427d80431e023d240438065031602a41418289050e10e40ce8f4f1e3a3c347948f4308d60eb414781df008e03a40b086c480870dac1b9818106de070c05c81651fae01941b5836f06e6070c05c816510b6060409c818b01520a0c144828701de036c1468fdb1f7e3eec7d780e90086077c08d81bf0232058a08dc0650236252c4a881c1023a058a08dc065024a046c4c981c102c502e605c89b7024a254a080c36b01c20dcc356855703020dbc09c80e70ca605d405b810107320e74153830b051a0ad40c580a903fa3c047798f291eae3d3c043819d01fa03a423791a882031ab42ab855302ea02dc08041c38386173c4a4410186d603841b9818106de04e40c5808d01520a0c144828701de08d406d828d03c60acc2e081fd1e023cec7798f571e1a3d3c78e806103be04020fec1891ec63f6c7df8fe502ae3eca0f1c1e303123d8c7e58fbb03fa3ed20f1cf011e763c3478e81e31e5108d609c806700d61f7c11a41c3823e048459d40e7816e15bc0e18175016e03841b9836f06d6155c2aa818104ca0b5414589cf02ca0c5405a813901ce3c0218ac4390d262e7a145c1c7023e32a40b28f01027212e426e843b21d604d40818f3684cb0dac2aa81751872071c4c641c382ea0dbc35685550ba62d5a0bac0b706e60dbc1b581c302ea462450f4175940e28240ba8ff71439070e05b837306d6183432986ad0a7e0c541bb83990386451489f8a3c838702dc356837306d60dbc070860d0ca60c541cc853f0386469c1459241227e0992145c0b70d5a155c1b9836b06de18343298315073a0ac415a82a701a2032c1cc863b0616227c09c8b0f0972137421d931b21d610e409a861f0516040c5888591082e44fc2ff8e8314be2a3c2cf8a9e838702dc356855706e60dac1b780e10c1a194c18a839d056a0a9c1cc889f03861a9425c84dd087649041e190e90872045c09a85c105164c2c52581f70b222804523431586d603841b986ad0aae14fc1b780b70c1a070c2b486970972137421d924121d6045c7128135004a040c08383a30dc61be438190d123561ecc46e83151fee293218ac37b18be11fc73283151f150e8e51a83a30d6f39940ad8f8a87470e8c1be8e4d144248f431d82a506791a5e7f786968d5b02dc2b746a59486290412b82808d2f3fdc132460d8ade155454c44af897243c426e41c3923a070c8c489308387247c0e186270ade14fc89487cb18be44fc48d41c3923e24bc0bacb6b234d02de070837306de0dac28a850d016e05d40e18fef04cb29f43618a71050228f20e1cfb9143905d605b81c30a2a0dbc28680e106e60dac0ba81c712be194c35b4175838e05d436181250b9e18340b289b682eb05d44df8f0f130105d683889cd1316484416a81650ea246ac9b640b783861434289851501c20dcc1b7836b016e05d4257812520e21a5c31b85550cd2))) (q (q (ReplayFast.packedGroup 6 0x20ba257c161065a062c66785cf221610b42ba442f9a4e49c2140c6390cd20e4c0dfc3950919062e19687ba82c3162c0b0818b19a230ec66a8c73085e294487b8b59050205940df811f134910be1b8837316b22b7c1408af10df246ac862824f02ce33620c5c58b06aa062c21784af188216b463d8a5902ca1774345871122363b445b045dd839a2f7a257d0f70b15062e2c58161065a0dc41b98c41095e2d840c58ae6895f31e45af84af06aa2f82257c2d506f2059c25742f5896e048c17a8a8c8b17335c21785dd0b1616b663a8cdf039a294a2c5c32d0bf631ec343919f0b5a162c5b3468799de07344f2858b141517ee63c8ced039a295a2eec03506e217746708ce916b62ab457045dd988200d467c83710bba2d9c0c58aea8bbb27942ee45f9855a199a2faca5f039a33d22c5cc7b06e229640e68cee885f17e424e816086cb05944048f3925b50a76277833682c31a1c196816119a230ec66d8cd518e643dc5ac829d14a20dcc56f82bd03f617ec140429d82ca1ee48d58edf05030d545ed41618d0e0cb414e92b90b1643dc1408ce702c22d92140c32d21ee4ae42fa828118ea2d6c16a8e770686294c5ee89a706e60de48ef8ae10df60af47704281a5720d941b9842f16860a04091898e885f2b3c2c3922d154640741a18379164d0d9625b92b9159e161c916842f06ca0d0c59345f599c22d7c14081231351162e61e84b70f421d641a28b39151a25fa14ec687065a1a2434985f5053a33846738c7516b6162c57045fb86f23c9a2c5c1fb0f3a19cc5a885c50b16339214ec5fb19fa2ba414e8b648bf712dc2fd869115962d0c14ec1fb05391a4659887a10eb212dc5518a8d126d17ee63c8ae516be17ec3ce82d50f7210b42e291ab22460ddc25790790d4d17d6196869306e617d45ad8fab14a517d61b985f518fe29740e389ac8beb0cb434985f486cb05943dc836523561a422fac4b7065a1a5c25b85f48d2f0dcc50587a10eb22a34490469386de1a4c63a837114a6071c4d346939a0612dc34985f586ca14fc4ad85c50be91a4e1b889f3207a28fa348cfc925b51a2661e8c43185212dc3448b3913fe048c4bf468986de2cc456141d585b2498c0ea416182c226b22c5c6890f0243042c5824d0ae216fa343c0050d0d1a3e5f2859d17cd1a3663f859d19011a1e96c8d048d0b2d9c0fd837315d5183615681f30c1a3cf21cfd153073e3e0233ac03515b90a8600985d71f06476415085bd1f1e184c0b6467185963e0a155c2ab06a1183630a9347074646722fdc79d20da43922fccccb19c6335c67c83cd159d17761b88b608bab42bc85485251fa5174e0098577088a170c13085d305120fac8af45d3888a15dc2e1836122c102c62228011016214e22e7ccdd0ec633fa2e5c54f0c32184c29a85b50b1d16c600986e88b5b4dfc66e458f8a9e19922a5c013040648342be828a89fb0e3c2f18666873f15f4837405f849a017a068c35326aa4a72067c631266207aa036c59d252501a60af868a8027200444e84fd00d2004a035c61d09c101a628992ca80cf084473d40138a96004c0368067116223fc21583c30b5a242c0348905257e237424b87a911861d243a9806b11e20f8446787e708b2236c216816a80d3019c2d6890b01a2200444e80cf00d20d541cf887506fa1ada035c06b00ce18ac2c7859d03ee4b142fd45ada3124afa2a5c013257e128c458454986f240fc862453191f2066227ec013116113261f0915e898f01dc85044af99f6443457241f18b7a170c15781f0890b4bbc26c838688df18dc08d850688d70e549af44578c6e16b41e885ff0cca0e4491e44399fa606247a2435f86be36548018da6885f282c50d859f142910166ab87e71a690e8e2988481268d0e0e064836907390d2631186251a7d0c7e86584e0862b41ac4354087810e101216bc18102290a2e30f82898992131c01842878bf217144ad853f0ad50a0e00f84831b5903ee63f8a5d039a33ca01bc0fb0d0e00da132c3c10b7d06860d08e5084af203c1b342358d36454419a421783660d8c3f841fd999634541e58d2083c7030c06b84b083bf008c2d8406580ca43e20ecc1770abe0d4a0c5c1fb2459044e02783f681bf1304282407181be000201bc03701ca0574038403b882200ea03cc0f5096101de1a48da48077480401d807680c301843ed9290808f120c3a14041a6c618647a0403586e600d405d8047008201e4089411d8bae1992089caf9150d01e601a80bb0082011c03c8a7a81c30b5465d4041808e01040e6804106e6011c0e8892c813f3b0c4914095820a02a203cc1cd008d0106070803506e60dac8d78047022609b40208a751a5e31449328cdf00f2062c6aa4041a35e010451d81c7130901060208a6912520a02020c041038e26e2020c165096e04943f581c10df21c043ae91ab0d7e1d64391852b08fe3a04268846d08ae010404f85490ed21a3a023c113017600d4070837306d6011c6178c9d148a32bc0b291af192249943f58125096e1be4380875d0d7e1d643918e8109a210b404a83c308ce1752023c0e106e6044c05d836b023a329c5218c2d235e323c0ec8c9f00f2011a0ecc11d01c20dac1b980bb194e46bc6478c2d1486044c0c5c4fd1ca903de165820d1cf603dc2ff411d817607640c58373153a04720c5c373017607640c5811d823a) (ReplayFast.packedGroup 6 0x7ec1b98b188a5f16744ef86210a5e1a1454a452f8a2616748c489df1b4618ac29786608d0f08dc2ce8d7f197a07444ef4685a4e20484075466186e24b02321cb9716a607444ae452f8246449c78f92670f52161c3078796846f08dc6c640dda36e0e4c06e423793b208dc0e38cb2846f198431e80050a2646246c886610c7a001454589d9196608dc6b0862b0a5e34ec81b9229173a045c5cf82d506da1e92297c64306e22e7211bc513231214bc6c882370f4919de09680308cdb473c39391e2846f0dec11b46618a8635d22f9c31b2441150e65981d113b10a560fb8400846f23743d9872921aa17cc1d24219948e2a040e8892a839708a4101824683833ee45d041bf9f7236420b2c2bd21b101be33681650cc218b4037416586d201a2051c6772481025e1bf80a30a86059411b40698cde06fc67a801119fe188c6898c81188a2f9c1bf862f012e1ee43e38ce9235614fc0348352837f19bc64081bf0cde07045f38cff16ce1a1450c41c18cde33fc0088d13190231145f388b9117a0dc452f85690c460dfc317810104324dc43e381c103960a5423a85468ceb143405a466fa04200447dc8be88cdb00445f48be10d1e39ba330cc0f16bd18360029066873f175c1cf816c8a4f18c40b484a10b99004600889aa82c3071c64040118022058429381c918ed149e0e3801089ff18dc7114485849e44ba008c161090a13fc008852706e612e43068acb22822d0a306c3730c1a45040e88b5c8c1b0744571455985561992293cc7903a233b2242c16106e2149a1cfc60d073d117e98986668697158c06d432d8ab219a2143d35126be0612140d0df22a219b2133c1b70a1503c612380f10485062e123845f048503c6078808082c34a9c00840fb85520d2a008c011031503b607680ac8023099c00880fb16860d545e290fb131d03ee87b8266802303ec143816100220a042ae84a509824df2140c011065a0db48999125090a0734140448596ba337c91a921081f743dc07d40138026121218fc013063d0a2e009828a8513004c14444578026115a18ac0130629067e009819e870f004c1c3406180260182021c0130085197e009865e825f004c09745fb8026379a02ec01300b9066e009819a84b3004c12c41af802606ba112c0130449075e00981d6847b004c11e41ad802606b20a4c013029117d6009917e8bd3004c44045dd802640322e6c013105516ce00987668b5b004c78a458f80264baa2b9c01325d9138e009937a84a3004c128414b8026052a265c013269d12d6009936a895f004c993448d8026123224fc0132635122e009848a885f004c90642e980260ba21a8c0130dd90d3e00992908683004c40340bd802602f2155c0131f1d0826009820881b7004c06d4031802600c214ec01321950a1e928826798f603ee07d8267050e26bc4a6907312410a1e07d8267050e297c3378b66850f28bc0e38a0a82c305840c5cc7301f626940e38a5082c305840c58c7701f628fc0e4898e82c303ec1338161065a44cc88d863100220a040e3894d024a491c4b382e3071a41fc89f834305390a06505826b1241099e1b4801083173fdc0b0c32d04ce058463f87bb1901058607d81610bea03ec008818b14ba41cc1b48b648317062c133cc7901f6295c0b081cd19d90586008855520fe058463c8c810d1a3df45e241618026058400891b707220e3c2aa904b04ce22fc246426780261714008907f065a099c14088b709190a062ce879d1efa0dac5594267802622bc246416181f600442aa907f065a058463c8c810d1a16b20b0c161037f297c0e389ae82c30cb40b087bb085d058652b81c7135103ee1b68010819f153c788406fa4f219848c1401180de00440b084c10aba0d54067401182c207540b0801101f6130431b855d0aea4cc442381be83ab157431b84e30b7506fe9b381ea8357004c31c8669072a127a07dc013242a153c26086370356127a037c59702c10046008806f02c21574151924f270a2bcc2f4406f80220584196806f037e336c133925122661dfc07d89ad04d62ed44178b65022e132c1a081f71ea103ee2ae84c1019e03ea0dfc1610aba004492885b3065a3104008806f24a21ee48d59133224a1dfc894879b0ee637ec1bb81bf18e2224463b83cd050e15ac41784d3221603a40d1860f099611b4541834e837f0584620801100de0cb46fd8377203a19d43dc91ab1bf60ddc1e6882f096a183c8de835080df004463c925119da07444d44011988205841968cf9095e01bc64080110aba33d43dc91ab037e2f9c31c86650cd217141bb81d516ce07341b88a5e83ab1a9c759824d02be0a4c29c85cd1a1506fe3dc91ab0d16057c3fb401199ba153c0088a5f0f7206fc8d586290c1219a41bb8351031203aa008c0130a9e22fc1408c8117ce0de41b98aeb0022075468540118a9e11142e58f110a72004430a88350cd107562b9824f03a906fe009854f190222fc89987b923560aac5f386390b1e19a415a81be85570b6434590c502be09348ae8293096a342c2b9878680df05842ae8c410bba05842578cf9065a407c5f286390bf6182426082a30fee14d4684815f085a01bc3dc85c523560aaa2fdc0052305177693f8cf88b9b10b403745ada266460c3bf86050c5a49ec5ec44af99f20cb42578cdb0f763372257ccf9095e343c133858b8b9a)) (q (ReplayFast.packedGroup 6 0x3dac2c543818b4201046098c0f17390c860e68a3083e340847dc8c1683db1be4382831882df0f0c2c54135a29a0fc2073c62d05a649ba06ec5910d7d02d67e380a10bc2112a032d2ef026d010609a80b50c42019406e81f100820f842878f771caa43cc2e683810b262e8c1c684790ae207b2020c0e7016a0374032804081cf02d409a863901ba12e401f846b08d21a4406985fb02e2296c06d849f006217fc25381510caa1a54195882509b614fc08a815f075d037603280b5007e039c06e8211040a05bc190859126160d3a190c405026a02d407381f100ca0374108816f0b9a0e3410685930ae20c84216857508f32e8c5b78431170d101609a80b501ce00fc03280dd042205bc2e683950726122a190cba30c4207b65a08f6c81bb02d409a8621007e0c8406e859b07860f940f6859506d20dc427a85b302a21e8432f87590a7e10120f6c065016a166c1e186210f4244a43ac87a903da2df2190c0e7016a07c403281350c7a05bc19f86c50b2a19dc2cd83eb07b20c8430c80430a42155436540e7816a019409a863d0c4200fc23584690d221acc07380db094e1a543628f690786046c9b3853f0aba44cc33f912517050cbe27c833c80cb02d4310806508f2019405a803f0d8e0f941ea849f09c60a542958151065e1824368452b816a0194363852b0cbf00fc2ca814b21f21064767452b826a0194271803f072a0e4c1bb856301b601fc36682b70b4a266c5178c9489c700fc05a80650cbe00fc05a8065026a14ac0f886c707ca0f5424f84e28da30bbc0ff8aec880b19fc20246cd84960c8c12246cb8c7219944668fa08b9b00fc2e6865f82a2052a2e6c639007e166c102865f08a114ae03285cd0269138e31c833d0456117a032c065097202d436383ed007e04d41ed849f254616cc0a8865509b604540af86390656046c347853f075f188493887a10cfe181c3b2852b02510cae2ae929c80cb02d409a8639007e1b1c03291b70aaa046c76783af040a1a8c2f484c306563e821d7cecf09c60ebc7b48fa0875f0c94197818a81cf00fc07340658d8e0f0c05a81350c7a00fc03285210d9a084c1028591062a127c1d786ca8d9b18f429083c3016a0c842ca85790d991b2e3fd86ca8d9b18f429080b503e204d431c8f69267e15d4365432187b2138c059c4c50ca9019636381350c7202d431e803f08d611a434886b314b617ec06d911501e6148403286cd0bd202cc19082488d9b20a419382448d8f02d414a859a8d2b18e401f846b08d2166c2c98de50bf6186c2bc85b30bfe094c0a88ecf0cc61142348c3930bbe1a52020c16f067e08447a890f30d8a136c020416f9af22e9209ac1350b4605bc05a84370d2111e61f084790b36045c4fa4135826a1b1a0b7c0b50d9a08440fb816e8d9b1b4405a41f18c7600fc2bb8e7b22be1b647298a5b0d4617742f483b305c607c2365c6cb0b46338c5678cd68d97350c5678d688d8f3ee46d146a394b6084c018469d82124d12304c3e51cf600fc1a785b30fb607d41b69150887715e42bd866082df49c47dc86cc826b05bc2518134870f00641f682090d3904d605a860902de18f400a8134841305c401f85930c32184c1c3413582e200fc25c850d248210ec32a8209026918260b780b50c7a005424e86c51f721b1a12cc12b09c105be05a86cb093200fc0a5802d0d461b640d38a5b003218ec1b686d3067e13140a882590daa438c11e850702de444c08b86088db315dc98546d5805a069c21186d48c13188489487a9224e23743048b9f17511b560a8863b0b361144249841d1d9e06ec2b346d3807e09640a581511f3e00b400c8043098a296c1ce8ed525ea107411e46d18b360f0c7dc92710c0e20bc6a346cda47e182438182f1175117662ec87428d9702d431e80150d451b1652d803f067e0b6c10890f30b2a0c242bc86610e5d01967b480650a0e164c1d786c48cab18ec32a46c99492071c0e689d28d8f2ea46a3907315311b162c98edb0b291afe26a861e8413082434ec03f0b3616541f685b28d2700fc2a1467789c6040c7a84543806216cc280c3d90b25138e01f83518b360f641a840658af20192196c4a1091e036a0dfd11925dd067e31c8395065902d605a81bf033e00fc0dec46b01cf12a427140b58a861a4c0df819f0946143424e84b901ce02d421d863b06e206f41f983af0a020dcc24e9275226e03c411586768d2706fc2a1819f094612e4286843b248202d424e929f07e604d41da93348a87067c0df84a30a861a4c69d8371173a28bc4ec45438d2632cc54581c713b106fe34e8543033e17340df4543837e00442d085428d6f171434a469d8d3a35d2359c169007e1ab623584690d4b128406d469d833e06fc2d080110b9b18e4235803f02d2129c2e64697a2324c2a23dc47b0acd06fe0df86972472360a34bcfb913c6074466046938b421a467dc8d068d1f12e4285468d886a1204344425584aa4bca198c4c106611a2e2bf85be83e707cc2e0468989760eaa343c0c3018e159a1c5c493094e036a1c4c3890716036a33bc03f0681198609986768be710ec2f9462ba672137a2f9c3f301690e1e1c384e08a5f016c7564237897617ca0cfc63d046e16740028687197a16744ef85130a5e350c05a83d3033e071c54a419f807e10ec2ce80b50786490408b903702564b040cf8d9d1402) (q (ReplayFast.packedGroup 6 0x367c6d2928b18391b1e6a586c7189914ae1e58d4a8833350489486510f961c5c64a84190a563ec45fa479983ee1cda039c21100e51dd66308d9b182a2c5c3ba8d3e888715f40d2c1a508851e5e62e8cb106f230422e4c27101b21c722dbc0850b6216dc06585c88bdb15f439a40fb85520b3a063c0fb018e17b2295c52b17f11b4e31186d28f0f168469d44c7800a131a3abc4cd0ffe1e4c2d083cb09a61d5c3ac87810f621f5431f477d8efa1e1c69f42d982561ffc16c47159efa304a080c6230d561c5438f8a9518ca35a40808c1a8d57441c39b860523061aaa3cac2df05491e4e3f692f906f60df45db46d38c4a36ec3698d3c854b092c15282468ee704ac03b8da5197e3f0c60e42d998c230546ca82d90ee51e3e8188d9e8f13420461291828f0f0f1c1e58d248efb0f241e58d188ef32134127888c8eeb4a2c6ca477398c2443458b4771927e277c80e899a8ebb04ac042875c8e3f1c7c6d2476f8b3a277a3b6c62304311dae2c382188d0f1da42b3868701b21c9a3b4c0d501861c9a3b3c6191cc60a7204bc39923d2025a397c0d50e5e0e9a3b1d08b1cca105484e4761810a1d7e09587ff0ebb01dc834475184fe092204bcef7019a03242b3809705d6396c438888522d2223a04bc7e30ffa20443f287d9012e1fe23a2cef7011a023c6f0800d1d721f6239fc12b131625e416c812b001a250c4c589db13ce188c886473d82561cee49789d5039a2682390d2890a410b7616e84af034a1c82063c0c7059e0e9a39bc623234507ce2058fff108e03640f94735a65216f2399c02d0e631124773472f81aa030c167472d8d92266a395ce650822424a393c2cf27011c8e34d82408e43186c22184ae8e3f368c2ce8d908e3b098c001471b9cc60c522e4c57d0dbe44242f644438886170a223c4470b9109e654b89e11a8a09e46b547199cba056c7c247158b3a2a5c6d28c1d1ad6040463346f78dee366a389cb211b4e31b46118d4f251636aa0d0c1a11ef517ce2868675229217ca386cd870b611bde5478d6518c2040460a46bb8d76308237acfa30a1516ae85e85ab20891bce0ae815b1de9123e2ff84a1091e0ad4111852901b510ce21992d508221bbe75d8efb00011bb63a182708dd300b41fa415782ae381a35dcda91b2a2a6c6358d6f0c46040235cc6bb0d71000e00185be8dbf16fc2e080930b611b6e02c80648dab01641fa45ab8b5642fa365c02d003a04da35dc6bb0d951b4e624824f15ed1b4653889bf039234da365cf2f1a211b1e1278afc8d8b1894339882f0f02182c2c446b98d72343215fc5b3093e4a8a103c2bf0dc20f9c7d48d7700a60c7c10386f08d7f00445b440eb81d6460a23fc47f03121b8a359d13323061dfc3ea43319b2e0cc234ec2b30ccd0cc631b833085c30b8416f859907b20fac018469587ce3eb2346c1c915a51a166c291828cef06fc09b465fa09611f4163434b8aca0d2a11fc211047d0a96152822c88773d04370843b057d086610c89d11c6a32aa18ec31d200d01be31e806e83970cfc0e54225804e0892315c4d90d390c7631b831c8a0315e428043498c420d22300c4bd249903ae30080ea80bb024402e42258036089230ec4c1075515ce9c385728c1301446bb4607a15e42e42088e868bc34254733841121191736344844d01ae04fc34644f980b20fda25fc61d097e12f42178308883313e45fb438381960e0a1acc62122521ea48ea91830c0e18b44bd8bf906b228ca095d2d9017701042e6812b017610646db45cd80824084604897303a22f422dcc6210d09162e60793828a5735346278c9b0fde2bfa27ccd491aa22bec01c8c4a89eb144c8c444b7a6962a5223cc041219a2cca20cc491058d0e3e0208c1a86430c8460642c7916646da158c2d31781096625c82c684ab186430d8613022a06e40db8668841315948f8414b8c5a304a01bcfc120c239448328f2d0a4a00da097c1790a7502ee05d812f08d204ac2538255025604bc0a58209008218f401f86370a1e12e41c382590c560b1c1a3922105920ac41214255829604bc095803f04aa3b1c253849302d21864163c50f058e0e1a12ac12f08d204ac2538041025604bc0a5825504b300fc28784b9070e0b1c1c78258858f18dc20c42598972143c31b803f10c648a41e9812d0cc20b1c217913d0836091412385fb229e096212ac14b025e0954095441981b63c2c12cc5650a09095631b850f097248a43158254829704ac2538259025600fc0a5812f092605a4262863701b615940a78505083a142a202c5050832142a1e8d2870b250e1e9af825107a1096612c849902550966020825886630cc42ae81ea84b349c4303862d1b2609645f643818c5a2cba12cca771825082601f8ec707c20e1c30c82590b65069e25b921282df010460f412f808236da095c405008204bc09584f506d243cc1e192711b6e18b42dc852a825f04bc09584f507ce3e942cd812d041104be81084f5025601045fa816f21e504ae202812b00820fc2095c38109f200fc23c812f070e05c4020803f14b600c409581a7063e0f0c607852b8c4230645f68e1117fd11e62d0847889f340840208a2d103a25ca27ac5a10082138e8108c12891704944fb44798082303c60941fd878e07f21c0c381080b40841d7c04117c50e060208381075e0fc68108b2e875f01048108bf50802) (ReplayFast.packedGroup 6 0x1c1b4839906e201ac16c812b011e02343ff8eb91079001e1b88007060e01f41b48399028e089c0ee80c6828f001c1b4839909b6031e278906280fb001c02c830700060dc408080c709b6193c0c98003060e001c02c810100fa127493a82a48203296c4148081054901f6003837100fa031e36586d480fb001c02c83070006031c00384d906d20c1c1b78371054a092c0c59275078244f40f78629028e11842df868902561ffc3b686510e2e0a743e386c925e1001e001807d09460c1c00180070096031e4148080800f0c1c1b88007061901f61b88007044e1b2c18380030b360da41b780c7054a01f42f28137020249943cd4101854a009421484930932107c97d87e10e6a0e2c0ec844a818f1b2c1cc87210c9e13c403480c703e6064c20840078cea218c080812b00060c1c41481330b360da40788081054a1b741cc80690ffe1d8c00382eb13c104060998003060e20a409688630201066e28e864e820303c404083c10496051c36f40c782561ffc02840038006031c1b4851305bd031e001928506d20dbc063879b06d20e6427890630202000c03380c7034104060018101060e031c1b8822703ba0da403386cb00b20fdc18881370212040c17e836f044201fc0cd42218ed2088430990e283bb109c152419b88364bec0cd40c786d20e64278875d000648a41b4837106de040400183dd07c60c1c09684db09b207741f084f10eda0f8c063841b0a06141c29f86290f8e2b5a063c2dd0afe031a0eed3551dee3e8c7f984350b62035c376410180064a14080419b83360c2411380fa818f031c2df869b0ea2091a080c101010a0da41cc875e8203090c00190f306d20dbc1b881dd03ee0c1c03584f104e2471c24b8513083e0d2489487cb0202140c29f854d08061c7c132410186920e649aa8eb91dd6040413284b70ded09c61b4837106de000c12181dd060e144c17d83990e5e10ac2b784070e8a13ec27b854d05ae10ba132c3490d561c5437b41dd84ca090c001836906de0dc41a6807f092e077411385e50a26107c07d92fb0335077628c84dd110e186425e849103ba09c21a6c24306e219d4186c2270549090e1b483990ec20da412182df89e20b7a121c00321e6090c03581a188520682132c265061106861b4837106de13c41cc830d0342133c6db8278861b0d243b8406b80d61384101820f0ecd090e1b484f104860b7e1cc906284870c1c00190f306d20dbc1b8850f04850b7620482208487089c121813700fa0a92121c4f1044e0d240818109054a01fc21080fb22521f2c6db819b0c26142c29f84030d3d066e0cd85bf0d36090a167c57f08110a760958b23025636a46378cc90fde309a0cdd365059d000e001927d053a0da40cd806904220b740958d04853b000c93e8369033643cc034419b80060da40cd8211053a49f4186429d85be066c17d820f0422000c1b4836f07760d3493e829c88231cac845429d83ee0e6414e800508210d366d9834d07dd104621f85e0861b021409583990e190b7e00184190337000c93e83690732066c3b082dd9cf60b741b7836907de099418484430da90b761b78265061204cc0c980f1054a031c1e0868a83370da41cc819b0256021403b87ff211e131c2cc861b0af20c2416e8253212d0b762088e6908e6427a0cdc19b06de0da4039800504ca0c241dd82dc84cb0dbc1b4861b05be1c74062936501f6099412142dd8732045c3ab85e108e642720cdc36907320dbc0358133025a0c3409582dd010a1ffc0cd84c6861b01ac096813306de03c41e086df061a0204063443f81e6413a20cc30724810d7e9aa84ef08690b7609580cb019a17aa035c06b06110b6625f84e0853b13343ff85a10f1109a62db824a80070da41cc836f06e2000c0fb820304220b74134829d0dba13c4369821905b2117420c42d989e244a420c87cb0796192c35c86290cb2341a14ec36f0006084416e8369040609a409581f7073201a43ff829d0da61c4c3ba86730b3e0b643c0921b0a550a761b7800304220b741b482031b0e083c18381f706e20c7c14e83c3087e137a16cc623220e0b641af443f84d210fc09587ff0732133c2a8873c887f04ac3ff83990d760b643118dbb05c331841278b1685b3126c16c42dd8956000c17d820f04220dbc1b8836905ba0b846d9834d87ea184c0d242e18de210fc06280f501e60e9a16ec3690006084427886dd0c19013e1f9929f099615f42e440038956361c00183090c360b8402780030612021430b836902560e64278864b098d013e001830905be186c2558d8706de0dc41b482dd009e0886375871d0b7e4d94391404fa38e013c03d843e80a30e643d1400385fa12ac1b7837106d2000c3d2834d0c660884365822700a2160430f806509821822028c1930d96094c113831100a21da434386f480a3361c30c81d70e3a0144062843e8f4b000c1b4836f0f4a1e6e095879b1a891e960018e7b022e0da41cc8069000a1d5c290909c800712ac1b4839908761b74099812d01e20f04001812b010a1c363ff84c680071c3436f82b3000516de07a82ce881316c42db80910dbd0eee42381f307761024138460d873218323d1c52120c51c9e1b484f081f703ec68082428dd70c3407d8727056609022f5c5eb0dd51e7e2618f5a8dd702441cc8911109a223448a89130ffe1baa3cdcc671636))))) (q (q (q (ReplayFast.packedGroup 6 0x43dc0d082a503de0fcc0eb80af209610440cf86370cee089c107804b0462091a208c335034207bc87b83f3209610440cfc4a9033d104619a81a103de43dc1f981d7054a128c008877d07de46dc31b834d20b22a5c06180ad0ddd0c4631186730f024c3468f81cd14c90a960d090f7254e0f720eecf5104060a920ebc4690c6e02bc10880d321e6165402c83b5105205a452d861b06960e1c06d8311061e075c1ca81dc866b02bc95c81a1066a0f720c7c161149a322c64c818f19010e6e10885790af619847a843358cbe13d40d080af24fa019c9538349209617140028da107362c6a0b6c5d7066a05b2203c7a10ce61d643c0858d0c1613446a242e185c23652201c5c30b7a178c82d43f78b9a4ab434443f3922220f4446884d11921dec47243d38c460f4a1a2c0b507620282057c36f06d20dc4057415782ae14f2057c0af068a0f8e0d083dd997e05860b0873a87af0864311806980d2055c358425584aa04541cfc4ef03d502be1b8833f007246dc1eb81a1068a4a9c82c81b3015e0e7c251801107de1df454b83030ddd0e7e19f81a1068a00e48db83d7254e0d241bb839f00d2407465f43d7807246dc82c81b70aaa18dc1088e7b058e16542518619063a142a1e9d1050f1d08c611682310d3902be22d80ed238e02b40578245018a006c11643599fe60d6219cc39708bd0b1e16391b70aaa035c9074157867240740ab4069953e01a44f5433982c20ce21e0c83d101a071c453439f82ae2b621cdc79d197d0d668e28668869b06040d981b50cd10ce64c5837912f1055e0ab894283af00c40eb81030a090cd681986648667462c6bb42cf8c32195432f852083430684167431f9cf604aa188c3db0cc10a5e14c8297201d0c360388f0485fb072c01842fb9ea21a5c217429d826604b414e419f833e0942167c221059d0bae95090d30c390b7e1c1828905b10976120849d0456083c16d82030e36186424c80370e424d9c014832d03724bea120c20f04060b6c31d871b06720cd42be8151070610ba0a4c1490b7d07d61f9929f099617b20a9c63b06e20da47a88227021209040fa822b0b7e17042508499093a17d401b872102a64bea0fac49903260b7a084c2db06e20ce48fb810882e73d4409681330b620b6c1b8836909761ccc330822903ea097416c86b4805300a40b9849907e906962d881a500610b7e004824a84831a6c259936104820cca16ccfed1daa14da167c1d9019e00e211ec12d02660b6c16792a282130b6c19a8f5106d2479c16c4043804a006408481510caa08f47cf80431da90b7610182890e6210ba16cc3390483179412042d78b6200c495685bd0b86178c13142a58c3e13841da8580812b0254985429d84861604018861f09b205ca0bac1d102e909c625f831f0c3e44640cd42659ea204cc31c837105b6090c33082291eee03c2121c3d7255a003a04ad229012908ce2d892a283b30764110c04125b107f63108f7d2266460c3bf86051b2616241e68bec83e732f42ce8cb283ab16ec28781d483df175c31b84a5073e1992067c12b0bae476423482090bf63e0a058c54f0b96033c05886c083b349c43168c130c5a49fc60d41918bae412a0bac1c713f505860e881c7150d04c612789e680730da42788371026205840018039068a05d2098c003068a278401cc37102c200e44f181c7153100e601c81611b0a18840988785073505860b08003068a32fa0b0cfb9198105663cb880b0f9d051e90884d3079a347201cc003068a051c095803913d6331c0e38371153d00e60018345028e0da41b7812b0ffe05640b0812b19862f5c01c85c70c5e37ca0b0c12b183a1dcc58d837d0fa1051e0338003068a0da40b0836f028e36646d586230321051e3ff81d91b36051c59141d98322188c6c7416180060d147dc8d8502c1064665f8da1183a39f458d4175838e2a5a0b0c71f230500e60958cc317ae2b6401c8c3682b304ac5918c6f1b563324613932d0321055e0e38a02828f47e4664411387a61982080c23302b222d2063cc6d153e308c4f58d4f06ca35c204bc16114bd01f637981571bdd01a60e38cc680a34da42ff4037908e07cc01785ec800f051c2f040038006001c06980c709324a24001800701a6031c24e8369006e13c40284037a512001c9208369000e034c034807d018e0f0c1cc837121d6025c08084bf03ee137c27880370432044c2d089e0806f118401b4113a20e0862069c2110b2a186c18440c7818e4994069807d2496000c1b7836903b2044c01783b102e907661b8807d000e000c1b4839906de1d140808203085e17740bac5ed0f3504063ca830881a7031c0039228806f15449aa84ef006d031e03e90eb018e0fbc75882110549031e001807d21d6034c0ba9275253e0a9417d85e90c66000c06980072482031a069c21101a60402063c37106d201f4875809724ea4a7c00384bf09be1c9c1b7807d00060da41cc82a5018e083c2ee873f0b621cd20d0c0670255066e2f48308818f15449aa84ef06be055406b8743006d01f600180c7093249941b490f300fa13c41cc905f1b6e161203ec0c7033601f2063d0f32512031a0c5c4a9209d051e0a38e5f0826421a0a3c415081e3982063c36906e2000c03e80c7093a01a42788399028e417c3be81fd0f0d051e2788399211a01a41ac877c818f0e6439080c680fb) (ReplayFast.packedGroup 6 0x366234825881a7000c91040c78c6e0caa00fc01f0506112a05cd38b255902de348846b01b502c62bb85c30bb23f1a054c4b907b6195404ac3ed07b60afa042c5d71f8d01de09280ea80e739ec05d406b9f8e3cc413180d90e85019e2d9828a80cb18e406a839508bd01664e684311369013e6458cc30862329a025d1010a81010e127910d251a1a0a01cc695040d009e07a84ac800b457c05d4003800a00e41aa8002800b43dc001c36906e2000c027803906de0b6c00280270096010c02c8203041e1a5c014806680b300e431d82db067e000c7a8810904520bac33b86cb00b1010e01c82db067e000c108823f0b2a0a1424e80d30af215ec09b87210085012e02780390c76009c002833f06de000c032825d02a5009e027804b00e604cc0968003007218ec035836f1eee0b6c19f829d0486009c0c94073809604cc096804f00720b6c0d089090465012e25c8003009e00e431d8f7705b60cfc0d08f51048e3d2c054820304820254082819b045e02341c1883d114e197405b4005809e00e4025863b000a01cc03b8211041e19da03bc073000a013c01c863b0096000c36580770cee07d402cc0590c1101de027807300720cfc002863b021208ac0d0836f00960b6c11a8077010a058400180b1098246cc16c8f9f02060d42058c7550d96045c19983c309a63512039c04f0342012c03b803905b60cfc1b780031ea2080c108820f0d2e019c01f884d11ee244c2fb8910800b012c027803906de0cfc16d863b046a068403b808500063ddc25c806b000a411c95182e10ae202a43cc8133000601ac16d833f06de01cc07840a9800601ac16d833f03b901ae108843a8097013c01c82db067e0dbc31d80a9047a072c115806b0c32012c10780b08097013c01c836f067e02a431d823d039601ac30c822b05b602c402582688163089c365863b026e010c0818337073a06ec97a841d077502a601c863b05b60cfc7a881470406083c38d8619081202a40c0814d0a521142039c2290539013e0278003093a0f8a034c63702d205b2027c36f009d019e18a8031034a434c1da800e809f013c001806700e601a405882a307fa46cc0fa82fa8163068413c8069834201cc03382db00063ddc9538069254600140fb85710e6e2c7a039c0670c72013c0018211047e10ec0328f510b2e1b2c19986cb0c720fac36d82cf026d01a60d08067009e000c1e0826480cf000c0d08073016201a4101820f04f20ff48d984af00cd01a605881a1009e01cc034904b236e462482c80c30e5e490c00d80fa8163068403992a707ad02be89e823080e7000c0d08211047e10ec0574065842210ec0398577270e0f641f580650612186c25783eb0b31013e1b78301009d01a61a4806880cf0a8c1fe84c10b024062027c003009e12740d086b10342000c542804f822604841a4833f034201a4089812106920cfc00181a1058e412c8db91890162178c1bb83970366144c0278303018e40740028a4d186e329c03380b88243044c19f800303423ddc31b92a703aa12e410c862300d211a41a682f90606187c3008f4b1ec2051418e825506b2142c2b281210b02009c89e85fb027f43ac1224121a3b215fc16b4113800610ec11f833f034218dc057859521e611a424e81690c3215ec08d90eb0a424b342838dfd004a053c2fd40af8226462405786b08227148473d82c6815f055c31286d080cf29344d081211931013e55e8ac714062bf456c894316120de41b24037817e0202001c37106d202bc0cf8003022600dc12382db098218ec30e92ad009e019c0b984f9039608ac16c8f9f0a12133c2f2835309f610aa027c3ab089a3d7c06b813f0a6d00de08980af033e000c16d80370c6a013c12381cb0456130489f82d9099e3e7a0b9c003097647a4399812d085e05ca01bc113015e067c001804f048e00dc0c781f585b6089c175418f80060b6c95084c10c760844084822b077e0b642848f9e806f02bc0cf800306de044c12381170342013c260863b00ce07d40c780371dd60ee409f424780060b6c95084c11ea2080c10881470d2e434c7734147800646cc7a8820f040618ec16d82410a9608ac0a882df1f3d013e057819f000618ec08982db23d2013c0968133028e0fda027c0af0006013c1384147a3d2000c16e8172822702bc0cf8003028e193408981a104f1072e00183070211051e057819f00060d540d081cb0226363c1a48247022e1e843ac81471a8907d60d080af00060dbc1a482a503ea001433981f70f0204246c792e900d5091e057819f00060d54057819f00063d441078203020a044c0e583ef05b6068415282470e3602a42d8803f087220f20e5c0af033e000c31d811304220b6c184840d21e5058631286c71b7d044e057819f000606840b0850f227e0f04431850f000612e426f8113084a072a0b0c0af0dba0c44057819f000618ec1b782db03420fcc19a81608327000c0c982fc82c332fc2f98160866b12e41cd933484e30b6c7a882030422083c1384311815e067c001863b05b60684033804f0be64a8c09681330ae215f42bf85b125624424064803f0ace1c2c10c88bf06221ac2123c1f7048e0a963be85ce848f0f4c6c741f58692363c2c2840683af188c8d0406b845208ac38e404f815e000c1b780671ea2080c107806b03ea013a0cfc36f0b2e068487b83dd066a)) (q (ReplayFast.packedGroup 6 0x47e18993488217042c1b68c668217047c1b98003174e042c6c792b32459064e935901c82172c6c0018ba70c4e32fc91691290ca20fe40fb87250e2e1e342a48c1d021636940018ba71cf616546cf85710325042e10782ef021608448e7410b997e0dec08586a723563fd2085c21d04de2c6c1b9810a843b32fc1bd85a482172a5c3138cbf02161942108c3ff174d047e0018ba705aa2a5c5cf811f13c1083e0018ba6822b186430d811483e7136c9a241578c46055a0f3cb4f035f2564092c1d11725048626a83f482030404038c071061901de8af81dc80df07cc2ca40398072079c0018b651a1e010403780bb1cf607dc5d58be48073079c687800316ca00e462182d500ee07dc7c9407783ce343c03b8d11063e004201cc03906da297203bc1e71cde343a01cc1af00ee079c68781870072036408cc1f7115501de0f38d0f030e00e406c81f700822f943a0911b03ce1efc6874039824233f401c8577175a079c6878cdb024a01dc0208ec517c901de0f380771a1d00e60f38d0f017600e403bc07719b500e60f38d0f0176048467e81870072045c0f381191a1d04860f385830022061c6878109024234420f3d289068626b45f2800316ca0ffc8ef924723e6336a0d6c6fb0ea606b20d7c00316c906b6179860f151905de12788590dc504461c68666806f005c01b410b8e061c5c23f40f580060dd204cca2901322ae206fc2e906cd004e0498477230215dc8af8e7b00261d0c1d880df094612a415c87e1086a17d40bb86a281bf46048af8e7b00b60ec423b87430aee024c25a809308ee46042bb8e7b22be1d0c1d8805b0216044406f915f1cf6016c2bb80f4822306bc0d640f582220ba407a4111840a0a2a07ac1e70651037e07a918122be108c085801308ee037c3a1410b81ea46048af8e7b0026081420b8615084611dc3a185dd0a6e042c28140f5a30215dc8af8e7b08ee1d0c02d83b1012612d48c0857722be39ec23b8743057212ec0098435022218cc25680f501e6074c103c00304070d1c1d341118c3e440408885dc8027457c73d805b01260ec42bb8203041e050400a83a3002613b499585ad035a394c1ba40138aee024c10380130fc20d02009c47722be1d0c2bb820f05723f141d880931cf6004c31482030282081c2b9805b078614fc25a811703ee17fc18382110b8a087417b86f921a2195c6968ded17dd08765ba87d716e5084608b81f7085a17fc18385c504220bdc22c87470e9a43443bb86570ad62e6a108cf090dfd083e103857701261f841c5420788ee457c2af87428407080c92b85d70902457c2ff87430ac215ca101cf91089a3d7c241866a83fb164c2bc8577214d07d652486c9039232b20eac63109de07546fd41f386da07be0f2826304fe1f749ab41dd83ca000c10d414d8bae47640a640c3818a030c1cb41d5836e0e7a00cc0190dd1074e062904c83970a9c89141c18392071c63b41a58056006410d41a18ef224420cfc2b50bfd0676171831481170b9c045419b8a1a02220c9c62705aa093c88685af06ee1ada0c0d15f1cf61b641ea86a282e7296c2bb81730301063e52d82850a85060652d8e7b0db24cdc2ee915e82e70b8c0b6c5930b2a016c18a4161843644dc0e941578c4a189c5bd4131928604c44c54071800201c413a8f1682a7014c3784147849e2cda045c4c50115035606a80d70bdd04ce0a380350b06000c0998f8c829f0dcc084402187520082084d2d90212160c0f984b7038e1dba084c109028f4b642d08583093219ba084c003021204b614a80d88213042409685a1028e4b020a2c2d5056104b606c81f70f1503ee216824d0b850366001812b028a054c110803501f6036418f812d029e036418f89d0829f036418f8a2b1efa0c7c06c8831029e12da096c1571f7204b20abcfb91521054e0a280d9063e2c320a7c5d7029b115c0f74145828a4a9c0a68b052481053618f80d90381051606c831f0fe605145768b7b0b72255a0a2ca15125628bc53540fb80060c7c06c8a47169a266408f831f01b204640208ec5179d03ae01a837481b3088407d80d9000603ac0a28c0f258105160a2859d06410516001859d2582303c5ea40eb9efa03ec00180eb028a0464516811f12e505160018b2d039a2812075cb251446067408c40d981b204ac18f8145007e16840758d2b0bae05a40088209071503ae001863d0c422fb46448b6f05a62e2457782cb01d608748bd8318828b03ec06c8f7d17d62f1c0e68a2481b3036409580fb021205147dc814d1f7204ac31091330f42446c3a787410b0e2b44150842d08b105365c48cc10ce22b520a2c0fb17a230240e68a2c821304240018a6e8213000c5a740d9821239bc18f814d02320f240a28f7d0256053c0a991d901b1054e519811f12f5053e0088be8828b05341e692931cde04ac7be8ab50ce22fe2084ce6f00060c7c0a683cd07921afc0a28f7d0006213c59a80d982d2129c06c40fb81f604220a6c6210d6505167be8b288213000c18f81090b3a162c1c7410983fa042432040fb828a3ee42d0831f0946004407d41478006128c5b04145825606443424137813210c477141338b3a4e0c1c78d23163104b660b862d05a61af44ee4121808239ba089cfb9254e2ec2084d2a71b0904161c0918281f7341c2d08d9081e34e1c2e940b3805a02ca075c00326a5) (ReplayFast.packedGroup 6 0x3e9c0489045064e0c9414b808f262e42740468ee51fc60c2c07e833b030e026c11c905c81fb409480082ff11d100f60468ee5012241140478fe3004a420c185917301fa1aa48cc916d007a3d540a48323213a4c5c7de829911d2061c90590008293023c7f191730d5e455c048904520ae409201ec30b011e3f8c8b986a901fa024c85e808d1dca02448229083031a00f441b9317064640941e283ad075242d487790aa827f07e4325413d9afa113205bc469016d04e6899911b0f561d04107863e826f44cc098c31f223642ea065d1290f9644cc384813d0582032a097ce2b12b104860e1924682370ecc0904111a70e0602081c639022103ee0178bae81e3009424740a987c202a2066c62d06ae0df40fb80cc81db010432240e383ee0c7a066c0730cf5032e1698fc318be286418c847503464b9a02dc0f300b502f631f87a90f5e1b9433e805fa182017c7cb40b384f603ec48640b1890a4a349ac40ad8816046c76c409d800603aa038ce15081e385a014c3e10009007e014801f02d5016e875904f0b35007e7c8801e80b3166c2c985790d45007e24e801f214d015e07280e91c91013e1aa809c80533fdc014404d88261054851402980e2000c02d84a3009a127400f9181005200fc027836d002a0dcc0d5856f00a2032c02c90290262395c056815b058a3dfc2cd85930206015c2d9405986e6016405682c50b36164c02b86190c2615e42d982531ee102b66f093550a62066402a89890b35025e2098f3e809f01c404b801f093a013c02c4097893a007c8c080710006016c0268097118a04e43618de8812f007c24e804d0946000c0388029230202b40ae815b012e104c46281391e9e3d1c2798ef0815b26bc4f389b5139a24bc4af841522061d2c8928e59118a26fa014c0b3093a007c8c080b100b639fc05e84a900e2000c07b80ad1dc600a40ae8f53046642f205ec0710006128c00a80bd068e056c40681bc816302cc02d80710006128c00f80e301620db41b9801500a20d1c72381a1037902c602d804d01c6007c24e807100b2000c06680ed016237ba076c117031201f47ca8e1c81c7007c24e807100b202cc0ad80bd009f03340e3804e819b2a6c53e843114c9032e0de8346817b01c400184a3009a007c1b68373002a01441a39077037a0c940d08f748167016c24e801f230201c400184a3009a397483e80590e3205748418f35058a02c4081859b002a4a9c802405980b2279a058c8c50271020e9ad859480b7128c0c590eb0b350136251856d14b6000c00f8ff70aae154c2aa801501ee2dc4254805b009a02cc0bf819f01d501367fb804d0bfe12a42a9855700b6036c1598003141d01c600f812a80b7155400f804d006617fa026c01f093a3fdc2aa801501ee154c2ab844f0bf603b4026405390ce48b4444404d825600fc426883d1222232409b88e48067032c06685ee803f127400f4029936a4b7c497401f803e00a42fe8f308053007c014938700663bac0bc84470bf500ce24a9306803f00a42bb9015003e12a49838577270e3bac0bc83610291007e00f802900063fdc2bb85c304be164c8758202803f00a42bb938705c641ac950801f02e500a62bb85930aee165425185770052153435084c1048100a62bb80b11ca607ba011c36d001f00cc1b4836b001e111404180f103ba007418d813e801f008c00783bd00660dac1b4812f003a0e1421e853f00520584071823701a6055c02b805300b6013424e84990942067c09580bd00e20d9c32482d109d607fc0ef84330cfe2e7c50941df8cfe2e7c5ae419f87121ce2038c49d0a7e01c20b0c1e516e1003e011836b025e00a40198369003a07dc24e813f09760c6c007823702c20f0c0f484b5265618cc0958f611b02045c6058b9514023b1460a402380660dac1b4812f003a008c0ef813f89322bd40a98466825f04bc94190ad031d04be1b58033040a2dc426085010066084c1e782e9031e05ec29d8367087a06ec2fd819f0d4900ce01980f10b2a166c14286190c36184c2bd83cf00ce05ec42b853a8067090c0418032817b27f415585fe8107111404182930b8205e42ed832c806700cc0b483b7065a00a600b91e9005100ce019849d041602f4164832d02f2496205ec36b04860db4019849d041617fc05e812f065a0acc12291c7027e119a097c17921ba04ba05ec4a1017a0ad429c8179065901c633f8d808067090c1b48093087a1104011853301c600cc00d807101bd038e01180930c2e0d9c038c1bb0bf608d42ff4033a1a60da401183bd088210f404982430be211541b6861f05d200cc24e846308c2091c2af91af0d4a17ec09c828d03fe000403880e31e563c1c3b58f22848f04ac085424386d6090c222824716e2096c048855f0659091e1b4802284870d8492c42418a6a164c2308fdc809301244f481988227044c321421b84420422017c6790f5211e4322401d805e007410d423fa7062e9a04ec09d05660b0a11ec091007e244446491e111ca0a6c01a84310342410a08ac0c9036a045401841db83b600c211ac4890cc64cf2035c52308a5011e023806a83db0b4c0f692468467143409c41f3820607ca117c9b9039a2492114c63112b640cc3334051a1be0142113c27724621b9a10ec289262200c2108c20d063d083e0fb807283eb07d4396410b997e042c54b81c713c1))) (q (q (ReplayFast.packedGroup 6 0x18cc14283d901ee464452d80030a161864262862b0b2a1a8c34992c3011e216c029807d1e9a3c0c7ac80871de90216091817680f717fc2ac866680db188489987ab01da0fc2033cfc318be11d41be82d30e521c0c34083a50e820c6407481a301b9010e01981670c62184485b92a5008601ec28b89b31356019c1e38acf00d901ee0018ba302460484033806c8087000c0d781670c62184485b806705a61894318807b03ee166c2ca83c30ae227dc2458123159e24ec4938043015101ee169865305e21c043ac807b03a20bd49698d1b078e004203dc003015500ce0199265010a163c2ef8a5b045a18c43088f69015a043c2fd807b01e609140fb80031a6a0744055d31d1c122562042d2652572005c05f8085015504ce31886112572000c14292650222009401f803706b204ec03e4111a4ca18c40c780ad098a149c087c56504ce4d7a06dc2d30246436c64289f6811334d45e481d112d501ee30880db04a217fc153866680eb34d45c98c59024601d2033c01f0c6e00cc26091e109fe0cc49c291db0bbe06cc10b8397192e05ec03380db042617ec03d8088807b007c01e8469086e043c05f84ac821f18dc00f803302d205c48d7810f059a03cc103410f88d20e1c1a580db036e209433240898b2a15ec3668dfc810b08e498f40598826103c738403d87ce021400f803308d23d2c0448f7700b23e6423384a1007902162bb85931b623e442eb80850aee4e1c00f8637035200cc1049075055a0e5c1f582610b59040e0fb807e819708540654101842a151a06ec21525cd024e10a821e807318c432485150071017602e81c9038e327202ec995039a270a023c1b3036a37ea01cc9c71aae074465040118182011c02e80111ae200e428f8d5b194a07444e540118182011c02e8093002249946b288e500062e341d086510e0605a406e8c0315e200d458440dd88d60e2a049c01f0126060c63a4093a4ca042a021c2d5008501b66ac8ca303a2272202ec05d1ad2024c095405d9ad212646714047806a030406e804700ba329c0018b090742064c6ae836d039a29f202ec0c1008e03d45818ce300da044418f81f700ba04ac2bb915f0c0604041a2405d8c720b8c1c6845100ba0db47ca836680bb1b3c157861f1b72043c02e406d820601b46b0812b063e3f1c0fb8101849a2ffc09886e721823282023c0dd0216037407a8ce3008e0404088c06d1ac1040693f8b00808f011c05dc31f0215011e0fb80bb1612315465382bd044e011c6b740bb863e07dc10280bb1155011e1028577008e457a05dc0bb000a15dc023c40307be011a07ac003170d03769328c75134e07447fb8cde818303040808d728183037431080f51ace030402081371809030607a8d67018233ac97084371a6103d601a80611615030665489cf01ea273c06081c714fd03060808d730006030489387a90df62e3c0888d67063e07dc8e7836d18ad044608081271ae504064e78ff7195203d60e88d5e81cb048c0d640dd80062e3a03bd21d00ed031e1008305237503168e2810d264501de03b8db8816f074469a40a986da261a04ac015143d024e7c182cb0299022e0918d3480cb053c03080031556303c55d40619f72018481590cd02de1912030caad000609b431e92d9017601042ce8133029a03ea02cc35f018d014e07287c48067018431c846908d600cc2fd80ad0bfe3e0c02985930b36016430d815100ca1142029c033016e11a423585fb01de03cc2ff85c51f06296c1aa8053006a2dc404582e3071a41fc1b6816d10ba14fc2ae85710b22057c0d88f95063e03d2045c03308d211ac2fd8f8314b602dc077803516e2014c8c080f30bfe171403080ad06aa18e400185750126031404a80a90d1e0b9c98582c501ba14fc2b8808b063e057c07acd2901ea04044f3852d139903d658e852d16110316049806108d200cc23585fb1f06014c8c08575016e03bc01a83551ed2445407a846f25ca4b0a049c469006611ac2fd8f8300a646042ba80b701de00d40018151012a03d49a292c280cb08d41e8405380661a44356403380a61b840308355007e1484019405386aa014a030c06101261a64032409389320196030926500a74e1c14d8093000608f418f81f700a5018603280610b350196032806110c5019693280031d0a07dc0328959172644a43d480ed03a22d52032ce8500ca0db403f86c31cd501fe02088aa80cb1004032922d04e6262a032cb7f245a3132030c0c507ca0f5403f80650af612d4030406587ca0f5424f8639069e0544262833d080a08ac1a5406180560194030863907ca0f5424f857b0c3e01fc088865b1c0a0cbc140406580560f941ea849f00fe0584088816b00ca095a0b5c63904b6117a062c07f02c2044431c80c508bd0586253838680ff0f941ea849f071a01fc98583150cb60184088915080ff0e4c1bb800324ca0f8474283e507be18e430c85b30aee16440a8831f080a14fc2ae834b00fe44a43d087250eca1b3415b83a51932329c66181a71915056e06291f482af13041fd41499a864dd46a240fd8552072a053c0a7122e24d40e6893c814f05d434689f0813708bc4c9409182461bf2046c4c9025500f60cb80a68067420c185808f012202340498fe3208a3b9401e8fa7064e0c94812909d03c2026c7aa818d05760fa42d485ab0ca600ca04dd083007a) (ReplayFast.packedGroup 6 0xbc4168831480bf042c0148005017608140fb810b00de017c0608075057a040c3368063177101d60858577004a4e1c0148373156e0104911819d1589017e014837300062cac55380ed00821ea43d786e50cfa038c02f406f821600a41b980030c5a01bc008831f03ee01d42d180bd22ee2a9a03ac10b063e07dc5d58b8a80df042c014800300de2e2c09887110f9a3f0c2e28fc7049a4cbc1b68c5280df042c001806f019a2e1a037c02906e60af4581406d83f6188c8998c8303ad001e2bb800680cf0dcc014406386da00a202ec6f921a22dac62f4029805201747fb810a809f0f2c0134029844203d431080630052010e09b8bca805303d40148043009e289c8398bf0809f03d4014801700460302021c05d00c6007c07a85690252188402140298436000c02e8569025200a45c2801f009e2e2a014c06700da03640fb807f00da03640fb805d003e00a450c8c00805300a4455406d83360172033c22100c740840848bfc80bb058c02e8c9d038e270a02ec16300ba018c001806705a607347628e77022e470c64a405d82c601740368bca80c7058c02e8063194e40845e5406380c601b60e68bfa80c74084031405d844201741aa8a7c80cf07345a44063839a357202dcaa700c22e12027d1830053168c014404382723002014c029004d00fe0018ba0804f1b5c7fb8026806744a432887cb00cd00be110810a804f042c1108be32042042a011c6270195005e0958005004e005c31b80030442008c31e802f006612dc8398148806700bc084814b0f0500be0848b0c804f009c002809c804f08ec2bb8637270e009c05080831f2216b2013c5770c6e4e1c04185930b5a0d748a4402584260c7a002c36d04420194271800506e604ac9c38577063e100c22486a30aba4b5a002c373044201942718221025615dc0018025019e18dc96c8073000a07dc82d914d016a180c0368bab075e168c60d4025825618dc2f180250bf23f1a012c22100ca138a011c5d723b201ea00bc01706e6008a00bc0250006009c96c85a309ea0ebc4d58b6101ce005a013c221004a008c6a1836d000600bc6939127028a1ea43d986fb0e1e039439482f1130e25dc4a08549133d00960c8812a804746dc0958023006a000c1ba863709fa49a41c8848c8047000c01a812d044204ac0118105000615dc06c81f70c4200141e18aab16de02cc50b4023821204ac06c81f7000618845548b4d142a2db413e82b7057a3e0c017401799ae168c6a14013800604d2003c06f023d0006001801f01ee001c01e816706aa000495284ef0c621844932855d0026044400b8023004a010c06d8b4316922d147618ba2804b30240e88bcb178a2f4c7618bc68047001c3188611003e0d5407b803d254a000427792650aba004c0888c950066022200bc0070c62184400f835501ee00f4952800109de49942ae80130222005c64a803312d5005e9328007135618c4308801f06aa03dc01e92a5000213bc0b3855d0026044400b804312da25d47618968802f26544c88ec31339004e00b8025007e00dc09d807d118225643fa87e30ff2216c09040078026013c1aa8a5b000203dc00f926521fa1444275855b0282009c28082850046128404080eb0732082c10e85fb08c217fc2cd85930b8a07dc2b880068027499400081bb036a035c0648a5b01ee007c0a08b71004e035428082850bfe037c0098a5b037214fc28892890472135c2cd81150786045c02d8959130e0b544fb89bc80b701d40e890231929013e000801f08f5009e0008141003e12b4013935c80030004944823901ee166c8c880010026145c94484d70c3603dc52d82391cf62dc41aa86330c3215e4129850b26aa0b24166805b0006166c0f98199009d016e76b8dfb06b20094785404f832a0d9c07540139f9e08e43274001a1fa0004214805a800343f41aa8a5b0bfe0004680841d048a004c28082528027084c20e85ff08fa03dc00f81d3263e211c00980a1015a4c82009c47d00ed000687e83550bfe013c7c880630002429c2eb8012800343f4027806308c20002009c01f263e4af400940638932108c0fe404fa4ca018c000c5ff21fa0d54027915f0b2615c430c80f70b3607dc00f80030c8e1714288850b26aa14dc00084a1010e0db477b81d50446001e04f80071356023c04c81d117263164678808515c5026663e80991595027e006879302b2207c0e88099198a2f4c1bf8c34813318943418273028d021e0a981c48003164c8af861906aa013c87e86470a164d5429b801f0a2217fc07b80030b3611f40e990c9131217bc0f58fa306da021c04780010132288c06d8a08813310cc0e04001803e03dc0e88043172624a45f580990001023e05b8c94810f26ac2198a930136027c4934063a1fa108c52d80f7003e013c04393870aee39ec0be93370c8e16b401685010f3e432403185d0810f43f452d804f0c8e108c1e18355000617fc23e80f7010e0a341168dfd0bde14bc0fb85911bf600f406285d10a160c3c3158111026623043ec812f0fe9013e124804f0495021e87e842306aa296c2ff847d01ee007c04381d3045a37f42f783a70a5e16443188dfb007a0c3c06285d0810f43f421183550bfe11f431980d1010e032408880d4810f43f431980f723220d5400185ff010e3e8c9aa815509d2066408680f10c3e2174075408787ce)) (q (ReplayFast.packedGroup 6 0x840038c948017048c1698042800f09ac00940018002011400b80210016003400389ed0032000c98e8959006625da006c0070016278c0108019000e002c001931d12b200d400b8023126625bc80e81cd001a0db448d40198016266a00ac06d1269002e0018013001601140108123192a074401d4013808a079a005c003001601645a7800b80420074010804503a242cc69a4009a48e1bec39286f90e0a434499d81ed18be3f0c1be814308ea0a7c01283a4800f01040048021000e011c026800f02ae004c01f800b0a7e057c1e190090051004e00b93550096016c024850a8013001c00583c3001e00e4567805c800f0084005800f002e012c00a8055000e002401380190aca0db400990190aee056c19c40138042002c00a80550026005c025800706da000c00482ed020e11940cc40138042005c025836d00250066010800b002a015400b804b000e002400c80278006130c262862b118200c200cc017009601341b680530a16002c90f91f0802b002c0108047002e003c025802702b611841b9805f06da0054015801904c6028419c400b801e005c02581e302b6015c02f800b06da07ac028802f002a00b489080370b6a0e12017c021009a003c00b804b03c6002c1b681eb09ca0dcc02f8057096203bc07980790006066401b8fe700d6457c057802f0489017e00b804b007e00e43c8835b03d50176010802880b71e4400b804b06c6169a02cc045024900be063802e802b011c00a836d2411015e2b1847d23e100f609181d113ee0b4c6044009840a00f2003c36d001100060008006808f011c003405383aa001a028c229000d01369528006809718c40034049863a139a022cff7000d010e02789f6807b0894465403b81162e4a01bcd33095500be9448006804f001c01383ee8053325405b809a804f0004255401b809e006c362401f804234d200ed0b31929006e2cf8026802b148c0c24005802a001400bc355000d00561b6800b801e07d2004c0030079001602180070c62003c001926508d2192401b801d098a139414387910186001402481f4800b001c00086310006499432481d508d200dc00e84e50cca1e440f580350042047426284c300860a1c84c80090036003c86482810192009c002802f0052261c4ac8015001602940ed8016802b2a4c10c8015014d005e9328027002e007c02986070baa11c401d8e471c0e393c70e828f188d00be57a8225046200ba01bc2e50815007601a80070c62043c001864903aa142c05792650002059c00e803701fa00241144037806e091200ed32b003a012c0d282ec806f00dc2938fe8804346bc003401f8826007a00bc057002e007c20a804d214a14947e640178c0e17547a69055002e3e6c8588fd908da01141478020807b45341fa401b8006401401e813b00360912021c00700d2010c2ba8631000602e409e4043800e1264318813e8037006c1184041a4ca001a00bc051207500560fd91cf0dfe1be43c691ab05aa02c2007d251000f042c00382210082128c0074007802e010c0039021044228ac60381c9002901060ec80078442001c046800e807f15740024017802e08840074017806a010c00180170c42001c01f836d2266446c110863d2452045c96c9017047d00fe1b6812b000e3ddc0a68017008600fc02080591fde318a02cc017007e001c07080418086000c243403f89460db400380430006005c0208059167e044c02d84f5007d016e0218003155218840b24059800e005c021836d0c4244cc110911b0fa6405a020c007008630c43e9804300063e745a64017886e001e003804100e607dc20080168083001c00b8119063d001e1108043000d005e7dc801700062e04110800316c500f60df928e80731fdc002402f8a5e091408d80d2805301f400f841502ba025a00fc01f00521494038402980b239e200fce6d081e39d200ad02112e1003e007801503ee000c31e80270802073c07d4015863e00a2007c12b005215dc7298029005e18f401c8017002a36148af83c31cf6007c00b84611e624cdc2e2800f000a449c3d487a70ea643443f38c951a6a3f7c2f3402f80520c7c1068039002e361489387a90e923ee401c80170c7a00a400f831f03ee00540138003005e10045528039002e00a431e831f03ee000c2008094807300a41088029007a36da017cc8d192a2b6c52783c7062d00a6013812709c5001e00b81f0800b32840018007000a25647fb8007024900463138032800f271c0e8800717fe004401780051aae146c02e80a280230044003802f00522fea017c00500720302014c2d306fa00a40e889b7226a1c1c39287cb26760c641d28c5f0522151404980ff01f21d6a014c37d11ae34d44e191df02461be437d81ed21a21c947e18c5f074a0a7c0d18475004b03a408040119fee0012003c355000b00a400380c1000a042a003c011021600a4329812b004a00bc136800700062e147f7810a805f019c012810b0256194c0088029000e2c02012c02f00ca042a008c247021600940088d6300ce01845834011821600940018011006a016a008c10b0082004494980351605010e1108064808300946b0401182160104012859d17fa000c5c28c9f0b46008c00840258006042c3108025169202ec0818042804b042c18f810b00de017c60080ed0f521bec0018b8b0aee00949c381f7040a) (q (ReplayFast.packedGroup 2 0x7446ba4005800a005c0078013009e00f400d89de8013005c00980070016007447789d91826048c0e8812100110076009804f003a02444b9401d8016001c00880128017004c6c88c1f0016278a00cc021137900560108bf4801b00846a34007808200d40108007192a013c0108c950026024400a40079332) (ReplayFast.packedGroup 1 0x1040018001000a002400680070026005c008801480130014003800f003e074400c4005800e0024007800513b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31686 : (runProg 6 (evenMask 217) (s31686,get4 s31686 0) p31686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h44 h46 h51 h54 h61 h64 h76 h84 h94 h96 h104 h107 h115 h116
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s31686 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4030 u51 51) u76 76) u115 115),(R (R Z7562 u44 44) u116 116),(R u1 Z4 1)⟩,⟨(R Z888 u20 20),Z4933,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1789 u43 43) u51 51),Z5485,(R (R Z1789 u43 43) u51 51),(R (R Z1789 u43 43) u51 51)⟩,⟨(R u57 Z2933 57),Z6758,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z189 u76 76),Z4380,(R (R Z7763 u28 28) u44 44),(R Z189 u76 76)⟩,⟨(R u94 Z1104 94),Z5036,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2018 71),(R Z5596 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3339,Z6873,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4699 u51 51) u115 115),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u94 Z1325 94),Z5286,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u107 Z2236 107),(R (R Z5698 u51 51) u115 115),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3569,(R Z7064 u44 44),Z3569,Z3569⟩⟩,⟨⟨Z649,(R Z4816 u76 76),Z649,Z649⟩,⟨Z1574,Z5381,Z1574,Z1574⟩,⟨(R Z2556 u115 115),(R (R Z5845 u51 51) u115 115),(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3780,(R (R Z7253 u28 28) u44 44),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4072 u96 96),(R Z7621 u116 116),(R u65 Z26 65)⟩,⟨(R Z938 u20 20),Z4952,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1853,Z5504,Z1853,Z1853⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6795,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z271,(R (R (R Z4452 u51 51) u96 96) u115 115),(R Z7796 u116 116),Z271⟩,⟨(R u7 Z1149 7),Z5056,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2072 104),(R (R (R Z5627 u51 51) u96 96) u115 115),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3388,Z6898,Z3388,Z3388⟩⟩,⟨⟨Z453,(R Z4739 u76 76),Z453,Z453⟩,⟨Z1370,Z5310,Z1370,Z1370⟩,⟨(R Z2294 u76 76),(R (R Z5738 u51 51) u115 115),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3613,(R Z7118 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z4836 u76 76) u96 96),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1605,Z5407,Z1605,Z1605⟩,⟨Z2680,(R (R Z5866 u51 51) u115 115),Z2680,Z2680⟩,⟨Z3833,Z7280,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4204 u96 96),Z7675,(R u1 Z42 1)⟩,⟨(R u84 Z1017 84),(R Z4981 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1902,(R (R Z5527 u51 51) u115 115),Z1902,Z1902⟩,⟨(R (R Z3093 u28 28) u64 64),Z6822,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4510,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1202,(R Z5222 u96 96),Z1202,Z1202⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R (R Z5646 u51 51) u96 96) u115 115),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3458,(R Z6928 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z493,(R Z4781 u76 76),Z493,Z493⟩,⟨Z1424,(R (R Z5335 u51 51) u115 115),Z1424,Z1424⟩,⟨Z2403,(R (R Z5779 u51 51) u115 115),Z2403,Z2403⟩,⟨Z3666,Z7146,Z3666,Z3666⟩⟩,⟨⟨(R u16 Z761 16),(R Z4867 u76 76),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1706,Z5428,Z1706,Z1706⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6545 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3877,(R Z7353 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4288,(R Z7735 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1067,(R (R Z5007 u51 51) u115 115),Z1067,Z1067⟩,⟨(R u104 Z1951 104),Z5575,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3255,Z6849,Z3255,Z3255⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4636,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u121 Z1271 121),Z5250,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5681,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3522,Z7024,Z3522,Z3522⟩⟩,⟨⟨Z602,(R Z4798 u76 76),Z602,Z602⟩,⟨(R u94 Z1481 94),(R (R Z5358 u51 51) u115 115),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2443,(R (R Z5823 u51 51) u115 115),Z2443,Z2443⟩,⟨Z3737,Z7182,Z3737,Z3737⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4896 u51 51) u76 76) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1752,Z5448,Z1752,Z1752⟩,⟨Z2865,(R Z6738 u28 28),Z2865,Z2865⟩,⟨(R Z3988 u76 76),Z7387,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4036 u76 76),(R Z7591 u28 28),(R u1 Z12 1)⟩,⟨Z899,(R Z4939 u96 96),Z899,Z899⟩,⟨(R u107 Z1802 107),(R (R Z5489 u51 51) u115 115),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u57 Z2941 57),Z6763,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4404 u51 51) u115 115),Z7770,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u94 Z1119 94),Z5041,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2023 71),(R (R (R Z5603 u51 51) u96 96) u115 115),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3353,Z6884,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4704 u51 51) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1338 u122 122),Z5290,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u107 Z2240 107),Z5702,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3575,Z7087,Z3575,Z3575⟩⟩,⟨⟨(R u16 Z653 16),(R Z4822 u76 76),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1590,Z5393,Z1590,Z1590⟩,⟨(R Z2581 u54 54),Z5850,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3799,Z7259,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4084,(R Z7646 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z945 84),Z4959,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 Z1862 104),(R Z5509 u96 96),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3018,Z6807,Z3018,Z3018⟩⟩,⟨⟨Z295,(R Z4468 u96 96),(R Z7806 u116 116),Z295⟩,⟨(R u71 Z1165 71),Z5202,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2076 104),(R Z5631 u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3424,Z6905,Z3424,Z3424⟩⟩,⟨⟨Z462,(R Z4744 u76 76),Z462,Z462⟩,⟨Z1377,Z5317,Z1377,Z1377⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5745 u51 51) u115 115),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3619,(R Z7124 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z720 7),(R Z4843 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R (R Z5411 u51 51) u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2719,Z5871,Z2719,Z2719⟩,⟨Z3859,(R Z7290 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4236 u51 51) u115 115),(R Z7691 u28 28),(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z4986 u51 51) u96 96) u115 115),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1914,Z5545,Z1914,Z1914⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6832,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4548,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1215 84),Z5234,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2128 121),(R Z5652 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3472,Z6973,Z3472,Z3472⟩⟩,⟨⟨(R Z518 u43 43),(R Z4785 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1447,(R Z5344 u96 96),Z1447,Z1447⟩,⟨(R Z2426 u43 43),Z5783,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3672,(R Z7154 u44 44),Z3672,Z3672⟩⟩,⟨⟨(R u16 Z771 16),(R Z4879 u76 76),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1724,(R Z5433 u96 96),Z1724,Z1724⟩,⟨Z2833,Z6717,Z2833,Z2833⟩,⟨Z3881,Z7364,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4300,(R Z7740 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1074,Z5014,Z1074,Z1074⟩,⟨Z1977,(R (R Z5580 u51 51) u115 115),Z1977,Z1977⟩,⟨(R (R Z3260 u125 125) u128 128),Z6855,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4655 u51 51) u115 115),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u121 Z1279 121),Z5255,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2219 107),Z5685,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3531,Z7041,Z3531,Z3531⟩⟩,⟨⟨Z621,(R Z4802 u76 76),Z621,Z621⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5362,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2454,(R (R Z5829 u51 51) u115 115),Z2454,Z2454⟩,⟨Z3750,Z7209,Z3750,Z3750⟩⟩,⟨⟨(R u65 Z847 65),(R Z4900 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,Z5453,Z1756,Z1756⟩,⟨(R Z2874 u115 115),Z6742,(R Z2874 u115 115),(R Z2874 u115 115)⟩,⟨(R (R Z4000 u76 76) u96 96),Z7495,(R (R Z4000 u76 76) u96 96),(R (R Z4000 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4048 u76 76),Z7606,(R u1 Z17 1)⟩,⟨(R u84 Z905 84),Z4944,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1822,Z5493,Z1822,Z1822⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6769 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4421 u96 96),Z7776,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z5046,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2061 104),(R Z5610 u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3373,Z6889,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),Z4716,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z5296,Z1358,Z1358⟩,⟨(R u107 Z2271 107),Z5706,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3593,Z7101,Z3593,Z3593⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4827 u76 76) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1595,Z5397,Z1595,Z1595⟩,⟨Z2596,(R (R Z5856 u51 51) u115 115),Z2596,Z2596⟩,⟨Z3809,(R Z7268 u44 44),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4100,Z7659,(R u65 Z34 65)⟩,⟨(R u84 Z998 84),Z4963,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1879,(R Z5515 u96 96),Z1879,Z1879⟩,⟨(R u121 Z3045 121),Z6811,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4494 u51 51) u115 115),(R Z7821 u116 116),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),(R Z5209 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2081 104),(R Z5637 u96 96),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3430,Z6911,Z3430,Z3430⟩⟩,⟨⟨Z485,(R Z4750 u76 76),Z485,Z485⟩,⟨Z1385,Z5323,Z1385,Z1385⟩,⟨Z2332,Z5767,Z2332,Z2332⟩,⟨Z3642,(R Z7131 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z742 71),(R Z4848 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z5416,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6053,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3863,Z7325,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4260,Z7712,(R u65 Z66 65)⟩,⟨Z1044,Z4992,Z1044,Z1044⟩,⟨Z1922,Z5559,Z1922,Z1922⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6839 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4571 u51 51) u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R Z5239 u96 96),Z1235,Z1235⟩,⟨(R Z2161 u46 46),Z5664,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3500,(R Z6994 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u107 Z535 107),(R Z4789 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5348 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2431,Z5787,Z2431,Z2431⟩,⟨Z3707,Z7160,Z3707,Z3707⟩⟩,⟨⟨(R u16 Z777 16),(R Z4883 u76 76),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1738,(R (R (R Z5438 u51 51) u96 96) u115 115),Z1738,Z1738⟩,⟨Z2849,(R Z6721 u28 28),Z2849,Z2849⟩,⟨Z3886,(R Z7373 u44 44),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4320 u96 96),(R (R Z7746 u28 28) u116 116),(R Z162 u20 20)⟩,⟨Z1079,Z5019,Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z5587 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3319,Z6860,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4674 u51 51) u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5264,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2223 107),Z5689,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3546,Z7047,Z3546,Z3546⟩⟩,⟨⟨Z629,(R Z4807 u76 76),Z629,Z629⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5369,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2507,Z5835,Z2507,Z2507⟩,⟨Z3758,Z7231,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z854 65),(R Z4924 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,Z5465,Z1760,Z1760⟩,⟨Z2878,Z6748,Z2878,Z2878⟩,⟨(R Z4008 u76 76),Z7531,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4059,(R Z7616 u116 116),(R u65 Z21 65)⟩,⟨Z910,Z4948,Z910,Z910⟩,⟨Z1846,(R (R Z5499 u51 51) u115 115),Z1846,Z1846⟩,⟨(R u121 Z2961 121),Z6773,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z267,(R Z4440 u96 96),(R Z7783 u44 44),Z267⟩,⟨(R u7 Z1143 7),(R (R Z5050 u51 51) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2068 104),(R Z5615 u96 96),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3382,Z6893,Z3382,Z3382⟩⟩,⟨⟨Z441,(R Z4735 u76 76),Z441,Z441⟩,⟨(R Z1363 u28 28),(R (R Z5304 u51 51) u115 115),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2279,Z5715,Z2279,Z2279⟩,⟨Z3608,Z7111,Z3608,Z3608⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z4832 u76 76) u96 96),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1601 u96 96),Z5401,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5860,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3825,Z7275,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4108,(R Z7669 u44 44),(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),Z4971,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1895,(R Z5520 u96 96),Z1895,Z1895⟩,⟨(R u121 Z3057 121),Z6817,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4505,(R Z7830 u116 116),(R u7 Z315 7)⟩,⟨Z1184,Z5215,Z1184,Z1184⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5642 u96 96),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3446,Z6923,Z3446,Z3446⟩⟩,⟨⟨(R Z489 u76 76),(R Z4774 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1391,Z5328,Z1391,Z1391⟩,⟨(R (R Z2345 u110 110) u125 125),Z5773,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3649,Z7139,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z749 71),(R Z4861 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z5423,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2761,Z6425,Z2761,Z2761⟩,⟨Z3873,Z7337,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4274,Z7720,(R u65 Z70 65)⟩,⟨Z1058,(R (R Z4997 u51 51) u115 115),Z1058,Z1058⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5567 u51 51) u115 115),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6844 u28 28) u44 44),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4628,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R Z5245 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,Z5668,Z2171,Z2171⟩,⟨Z3506,Z7003,Z3506,Z3506⟩⟩,⟨⟨Z548,(R (R (R Z4794 u51 51) u76 76) u115 115),Z548,Z548⟩,⟨(R u94 Z1475 94),Z5353,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2437,Z5819,Z2437,Z2437⟩,⟨Z3713,(R Z7170 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u16 Z783 16),(R (R (R Z4889 u51 51) u76 76) u115 115),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1744,Z5443,Z1744,Z1744⟩,⟨Z2854,Z6725,Z2854,Z2854⟩,⟨(R Z3976 u76 76),(R Z7381 u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4352 u51 51) u115 115),(R (R Z7755 u28 28) u44 44),(R Z166 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5031 u51 51) u115 115),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5592 u96 96),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3331,Z6866,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4694 u51 51) u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 Z1315 94),(R (R Z5272 u51 51) u115 115),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u107 Z2228 107),(R (R Z5693 u51 51) u115 115),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3563,Z7059,Z3563,Z3563⟩⟩,⟨⟨Z641,(R Z4811 u76 76),Z641,Z641⟩,⟨Z1554,Z5375,Z1554,Z1554⟩,⟨(R u121 Z2541 121),Z5841,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3762,(R Z7244 u44 44),Z3762,Z3762⟩⟩,⟨⟨Z869,Z4929,Z869,Z869⟩,⟨Z1764,Z5472,Z1764,Z1764⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6753,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨(R Z4020 u76 76),(R Z7548 u44 44),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4031 u51 51) u76 76) u115 115),Z7571,(R u1 Z5 1)⟩,⟨(R u84 Z892 84),Z4935,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1790 u43 43) u51 51),Z5486,(R (R Z1790 u43 43) u51 51),(R (R Z1790 u43 43) u51 51)⟩,⟨(R u57 Z2935 57),(R Z6760 u44 44),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z194,Z4392,(R (R (R Z7764 u28 28) u44 44) u116 116),Z194⟩,⟨(R u94 Z1110 94),(R (R Z5037 u51 51) u115 115),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2019 71),(R Z5597 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3341,(R (R Z6879 u44 44) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4700 u51 51) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1326 94),(R (R Z5287 u51 51) u115 115),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u107 Z2237 107),(R (R Z5699 u51 51) u115 115),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3570,(R Z7066 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z650,(R Z4818 u76 76),Z650,Z650⟩,⟨Z1577,Z5390,Z1577,Z1577⟩,⟨Z2560,(R (R Z5846 u51 51) u115 115),Z2560,Z2560⟩,⟨Z3782,(R Z7254 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4076,Z7622,(R u65 Z27 65)⟩,⟨(R (R Z940 u20 20) u51 51),(R Z4953 u96 96),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨(R u104 Z1855 104),Z5506,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6800,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z288,(R Z4456 u96 96),Z7797,Z288⟩,⟨(R u71 Z1158 71),Z5196,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2073 104),(R Z5628 u96 96),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3390,(R Z6899 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z456,(R Z4740 u76 76),Z456,Z456⟩,⟨Z1372,Z5312,Z1372,Z1372⟩,⟨Z2295,Z5739,Z2295,Z2295⟩,⟨Z3614,Z7120,Z3614,Z3614⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4837 u76 76) u96 96),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u16 Z1614 16),(R (R Z5408 u51 51) u115 115),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2683,(R (R Z5867 u51 51) u115 115),Z2683,Z2683⟩,⟨Z3837,(R Z7281 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4224,(R Z7676 u116 116),(R u1 Z43 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4983 u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1903,Z5529,Z1903,Z1903⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6823,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4534 u51 51) u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1203 u20 20),Z5223,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5648 u96 96),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3469,Z6953,Z3469,Z3469⟩⟩,⟨⟨Z499,(R Z4782 u76 76),Z499,Z499⟩,⟨(R u84 Z1429 84),(R Z5340 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2404,(R (R Z5780 u51 51) u115 115),Z2404,Z2404⟩,⟨Z3668,(R Z7148 u44 44),Z3668,Z3668⟩⟩,⟨⟨(R u16 Z764 16),(R Z4876 u76 76),(R u16 Z764 16),(R u16 Z764 16)⟩,⟨Z1712,Z5429,Z1712,Z1712⟩,⟨(R (R Z2770 u118 118) u125 125),Z6713,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3878,(R Z7355 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4294 u51 51) u115 115),(R (R Z7737 u28 28) u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,Z5008,Z1070,Z1070⟩,⟨(R u104 Z1954 104),Z5576,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3257,Z6850,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z337 7),Z4640,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),Z5251,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5682 u51 51) u115 115),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3524,(R Z7025 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z605,(R Z4799 u76 76),Z605,Z605⟩,⟨Z1485,Z5359,Z1485,Z1485⟩,⟨(R u107 Z2444 107),Z5825,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3738,(R Z7184 u44 44),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4897 u51 51) u76 76) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,(R (R Z5449 u51 51) u115 115),Z1753,Z1753⟩,⟨Z2866,Z6739,Z2866,Z2866⟩,⟨(R Z3992 u76 76),(R (R Z7393 u44 44) u116 116),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4040 u76 76),(R (R Z7593 u28 28) u44 44),(R u1 Z13 1)⟩,⟨(R u84 Z901 84),Z4940,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1814 u115 115),Z5490,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u57 Z2945 57),Z6766,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4408,(R Z7772 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z5042 u51 51) u115 115),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u104 Z2057 104),(R Z5606 u96 96),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3355,Z6885,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4706 u51 51) u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,Z5291,Z1341,Z1341⟩,⟨(R u107 Z2241 107),Z5703,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3579,Z7089,Z3579,Z3579⟩⟩,⟨⟨(R u16 Z654 16),(R Z4824 u76 76),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1591,Z5394,Z1591,Z1591⟩,⟨(R Z2582 u54 54),Z5852,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3801,(R Z7261 u44 44),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4092,(R (R Z7648 u28 28) u44 44),(R u65 Z31 65)⟩,⟨(R u84 Z948 84),Z4960,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1868 u116 116),(R Z5511 u96 96),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z3019 57),(R Z6808 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z296,Z4474,(R (R Z7813 u44 44) u116 116),Z296⟩,⟨(R u71 Z1167 71),(R (R Z5203 u51 51) u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2077 104),(R Z5632 u96 96),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3425,Z6906,Z3425,Z3425⟩⟩,⟨⟨Z473,(R Z4745 u76 76),Z473,Z473⟩,⟨Z1379,Z5319,Z1379,Z1379⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5746 u51 51) u115 115),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3620,(R Z7126 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4844 u51 51) u76 76) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1668 1),Z5413,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2735,Z5872,Z2735,Z2735⟩,⟨Z3860,Z7313,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4240,Z7699,(R u65 Z63 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4987 u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1919,Z5548,Z1919,Z1919⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6833,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4558,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1221 84),(R Z5235 u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2145,(R (R Z5658 u51 51) u115 115),Z2145,Z2145⟩,⟨Z3489,Z6975,Z3489,Z3489⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4786 u76 76) u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1461,(R Z5345 u96 96),Z1461,Z1461⟩,⟨(R Z2427 u43 43),Z5784,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3674,Z7155,Z3674,Z3674⟩⟩,⟨⟨(R u16 Z772 16),(R Z4880 u76 76),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1726,(R Z5435 u96 96),Z1726,Z1726⟩,⟨Z2839,Z6718,Z2839,Z2839⟩,⟨Z3882,(R Z7366 u44 44),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4308,(R Z7741 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1075,Z5015,Z1075,Z1075⟩,⟨(R u7 Z1990 7),Z5582,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6856,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4656 u51 51) u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),Z5256,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2220 107),Z5686,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3533,(R Z7043 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z623,(R Z4803 u76 76),Z623,Z623⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5363,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R Z5830 u51 51) u115 115),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3754,Z7220,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z849 65),(R Z4901 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,Z5457,Z1757,Z1757⟩,⟨Z2875,(R Z6744 u44 44),Z2875,Z2875⟩,⟨(R Z4002 u76 76),Z7506,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4056,(R Z7608 u44 44),(R u1 Z18 1)⟩,⟨(R u84 Z906 84),Z4945,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1828,(R (R Z5494 u51 51) u115 115),Z1828,Z1828⟩,⟨(R u121 Z2955 121),Z6770,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4422 u96 96),(R Z7778 u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5047 u51 51) u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2062 104),(R Z5611 u96 96),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3375,Z6890,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),Z4724,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1359,Z5297,Z1359,Z1359⟩,⟨(R u107 Z2273 107),Z5707,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3594,(R Z7103 u44 44),Z3594,Z3594⟩⟩,⟨⟨(R u94 Z684 94),(R (R Z4828 u76 76) u96 96),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1597,(R (R Z5398 u51 51) u115 115),Z1597,Z1597⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5857,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3821,(R Z7270 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4102 u51 51) u115 115),Z7661,Z35⟩,⟨(R u84 Z999 84),Z4965,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1885,(R (R (R Z5516 u51 51) u96 96) u115 115),Z1885,Z1885⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6812,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4495 u51 51) u115 115),(R Z7827 u44 44),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),Z5210,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2082 104),(R (R (R Z5638 u51 51) u96 96) u115 115),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3441,(R Z6915 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z486,(R Z4769 u76 76),Z486,Z486⟩,⟨Z1388,Z5324,Z1388,Z1388⟩,⟨Z2336,Z5768,Z2336,Z2336⟩,⟨Z3644,(R (R Z7133 u28 28) u44 44),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z745 71),(R Z4855 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z5417,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6269,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3864,Z7326,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4264 u96 96),(R Z7714 u44 44),(R u65 Z67 65)⟩,⟨Z1046,Z4994,Z1046,Z1046⟩,⟨Z1923,Z5563,Z1923,Z1923⟩,⟨Z3211,(R Z6840 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z329 71),Z4576,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),(R Z5240 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5665,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3501,(R Z6995 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u107 Z538 107),(R Z4791 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5349 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2432 107),Z5788,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3708,(R Z7161 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u16 Z779 16),(R (R (R Z4884 u51 51) u76 76) u115 115),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1740,(R Z5439 u96 96),Z1740,Z1740⟩,⟨(R Z2850 u51 51),Z6722,(R Z2850 u51 51),(R Z2850 u51 51)⟩,⟨(R Z3895 u76 76),(R Z7375 u116 116),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨Z163,Z4322,(R Z7748 u28 28),Z163⟩,⟨Z1082,Z5020,Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R Z5588 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3321,Z6862,Z3321,Z3321⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4675 u51 51) u115 115),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5266,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2224 107),Z5690,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3547,(R Z7049 u44 44),Z3547,Z3547⟩⟩,⟨⟨Z632,(R (R (R Z4808 u51 51) u76 76) u115 115),Z632,Z632⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5371,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u57 Z2512 57),Z5837,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3759,Z7232,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z856 65),Z4925,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1761,Z5466,Z1761,Z1761⟩,⟨Z2885,Z6750,Z2885,Z2885⟩,⟨(R Z4010 u76 76),Z7533,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4060,Z7617,(R u65 Z22 65)⟩,⟨Z915,Z4949,Z915,Z915⟩,⟨Z1848,(R (R Z5500 u51 51) u115 115),Z1848,Z1848⟩,⟨(R u121 Z2962 121),(R Z6775 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,(R Z4448 u96 96),Z7784,Z268⟩,⟨(R u7 Z1145 7),Z5052,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2069 104),(R Z5616 u96 96),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3384,Z6894,Z3384,Z3384⟩⟩,⟨⟨Z446,(R Z4736 u76 76),Z446,Z446⟩,⟨(R Z1364 u28 28),(R (R Z5305 u51 51) u115 115),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2280,Z5725,Z2280,Z2280⟩,⟨Z3609,Z7112,Z3609,Z3609⟩⟩,⟨⟨Z705,(R (R (R (R Z4833 u51 51) u76 76) u96 96) u115 115),Z705,Z705⟩,⟨(R Z1602 u96 96),Z5402,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5862,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3827,(R Z7276 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4112,(R Z7671 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z1008 84),Z4972,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1897,Z5522,Z1897,Z1897⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6818,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4506,(R Z7832 u116 116),(R u7 Z316 7)⟩,⟨Z1196,(R (R Z5217 u51 51) u115 115),Z1196,Z1196⟩,⟨(R u121 Z2115 121),(R (R (R Z5643 u51 51) u96 96) u115 115),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3447,Z6924,Z3447,Z3447⟩⟩,⟨⟨(R Z490 u76 76),(R Z4776 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1392,Z5330,Z1392,Z1392⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5774 u51 51) u115 115),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3651,(R Z7141 u44 44),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z751 71),(R Z4862 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z5424,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2764,Z6457,Z2764,Z2764⟩,⟨Z3874,(R Z7339 u44 44),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4276,(R Z7721 u116 116),(R u65 Z71 65)⟩,⟨Z1060,Z4998,Z1060,Z1060⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5570,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6845 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4630 u51 51) u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1265 121),(R Z5246 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2177,Z5669,Z2177,Z2177⟩,⟨Z3517,Z7010,Z3517,Z3517⟩⟩,⟨⟨(R u16 Z551 16),(R Z4795 u76 76),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u94 Z1476 94),Z5355,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u107 Z2438 107),Z5820,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3715,(R Z7178 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z811,(R Z4892 u76 76),Z811,Z811⟩,⟨Z1746,Z5444,Z1746,Z1746⟩,⟨Z2855,(R Z6727 u44 44),Z2855,Z2855⟩,⟨(R Z3982 u76 76),(R Z7384 u44 44),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4368,(R Z7756 u28 28),(R u84 Z179 84)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5032,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R (R Z5593 u51 51) u96 96) u115 115),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3333,(R Z6870 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4695 u51 51) u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 Z1319 94),Z5274,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u107 Z2233 107),Z5694,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3564,Z7060,Z3564,Z3564⟩⟩,⟨⟨Z644,(R Z4812 u76 76),Z644,Z644⟩,⟨Z1557,Z5376,Z1557,Z1557⟩,⟨(R u121 Z2542 121),Z5842,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3763,(R Z7248 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z882,Z4930,Z882,Z882⟩,⟨Z1766,Z5481,Z1766,Z1766⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z6754 u28 28),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨(R Z4022 u76 76),(R Z7553 u44 44),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4032 u51 51) u76 76) u115 115),Z7572,(R u1 Z6 1)⟩,⟨(R u84 Z894 84),Z4937,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1791 u43 43) u51 51),Z5487,(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,⟨(R u57 Z2939 57),Z6761,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4396,(R (R Z7765 u28 28) u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,Z5038,Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z5600 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3351,(R Z6880 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4702 u51 51) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z5288,Z1328,Z1328⟩,⟨(R u107 Z2238 107),(R (R Z5700 u51 51) u115 115),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3572,Z7083,Z3572,Z3572⟩⟩,⟨⟨Z651,(R Z4819 u76 76),Z651,Z651⟩,⟨Z1578,Z5391,Z1578,Z1578⟩,⟨Z2570,Z5848,Z2570,Z2570⟩,⟨Z3783,(R (R Z7255 u28 28) u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4080,(R (R Z7628 u44 44) u116 116),(R u65 Z28 65)⟩,⟨(R (R Z942 u20 20) u51 51),Z4955,(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨(R u104 Z1857 104),Z5507,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6802 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z291,(R Z4460 u96 96),Z7800,Z291⟩,⟨(R u71 Z1161 71),Z5198,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2074 104),(R Z5629 u96 96),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3413,Z6900,Z3413,Z3413⟩⟩,⟨⟨Z459,(R Z4741 u76 76),Z459,Z459⟩,⟨Z1373,(R Z5314 u96 96),Z1373,Z1373⟩,⟨Z2310,Z5741,Z2310,Z2310⟩,⟨Z3615,Z7121,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z716 7),(R Z4839 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5409 u51 51) u115 115),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2688 u20 20) u51 51),(R (R Z5868 u51 51) u115 115),(R (R Z2688 u20 20) u51 51),(R (R Z2688 u20 20) u51 51)⟩,⟨Z3854,Z7282,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4234 u51 51) u115 115),(R (R Z7683 u44 44) u116 116),(R u1 Z44 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4984 u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1905,Z5530,Z1905,Z1905⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6825 u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4535 u51 51) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u20 20),Z5227,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5649 u96 96),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3470,Z6964,Z3470,Z3470⟩⟩,⟨⟨Z514,(R Z4783 u76 76),Z514,Z514⟩,⟨(R u84 Z1435 84),(R Z5341 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2409,(R (R Z5781 u51 51) u115 115),Z2409,Z2409⟩,⟨Z3670,(R Z7150 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u16 Z769 16),(R Z4877 u76 76),(R u16 Z769 16),(R u16 Z769 16)⟩,⟨Z1713,(R Z5431 u96 96),Z1713,Z1713⟩,⟨Z2825,Z6714,Z2825,Z2825⟩,⟨Z3879,(R Z7356 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4295 u51 51) u115 115),(R Z7738 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1072,Z5010,Z1072,Z1072⟩,⟨(R u104 Z1963 104),(R (R Z5578 u51 51) u115 115),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6852 u44 44),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4644,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u121 Z1276 121),Z5252,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2216 107),Z5683,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3528,(R (R Z7032 u44 44) u116 116),Z3528,Z3528⟩⟩,⟨⟨Z609,(R (R Z4800 u76 76) u96 96),Z609,Z609⟩,⟨Z1487,Z5360,Z1487,Z1487⟩,⟨(R u107 Z2446 107),Z5826,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3739,Z7203,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z843 65),(R Z4898 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,Z5451,Z1754,Z1754⟩,⟨(R Z2872 u115 115),Z6740,(R Z2872 u115 115),(R Z2872 u115 115)⟩,⟨(R Z3996 u76 76),(R Z7394 u44 44),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4044 u76 76),Z7599,(R u1 Z14 1)⟩,⟨(R u84 Z903 84),Z4941,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1818,Z5491,Z1818,Z1818⟩,⟨(R u57 Z2946 57),Z6767,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4416,(R Z7774 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z5043,Z1129,Z1129⟩,⟨(R u104 Z2058 104),(R Z5607 u96 96),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3357,Z6887,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4707 u51 51) u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1352,(R (R Z5293 u51 51) u115 115),Z1352,Z1352⟩,⟨(R u107 Z2269 107),Z5704,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3589,(R Z7091 u44 44),Z3589,Z3589⟩⟩,⟨⟨Z657,(R Z4825 u76 76),Z657,Z657⟩,⟨Z1592,Z5395,Z1592,Z1592⟩,⟨(R Z2585 u54 54),(R (R Z5854 u51 51) u115 115),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3806,Z7265,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4096,Z7653,(R u65 Z32 65)⟩,⟨(R Z969 u115 115),(R (R Z4961 u51 51) u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1871,(R Z5513 u96 96),Z1871,Z1871⟩,⟨(R u57 Z3022 57),Z6809,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z297,Z4491,(R Z7814 u44 44),Z297⟩,⟨(R u71 Z1169 71),Z5204,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2078 104),(R (R (R Z5633 u51 51) u96 96) u115 115),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3427,(R Z6907 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z476,(R (R (R Z4746 u51 51) u76 76) u115 115),Z476,Z476⟩,⟨Z1381,Z5320,Z1381,Z1381⟩,⟨(R (R Z2319 u46 46) u61 61),Z5752,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3633,(R Z7128 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z723 7),(R Z4846 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5414,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6005,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3861,Z7314,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4248,Z7706,(R u65 Z64 65)⟩,⟨Z1023,(R Z4989 u96 96),Z1023,Z1023⟩,⟨Z1920,Z5549,Z1920,Z1920⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z6835 u44 44),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4568,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1227 84),(R Z5236 u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5660,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3491,Z6976,Z3491,Z3491⟩⟩,⟨⟨Z531,(R Z4787 u76 76),Z531,Z531⟩,⟨Z1464,(R Z5346 u96 96),Z1464,Z1464⟩,⟨(R u107 Z2428 107),Z5785,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3675,(R Z7156 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u16 Z774 16),(R Z4881 u76 76),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1729,(R Z5436 u96 96),Z1729,Z1729⟩,⟨Z2840,Z6719,Z2840,Z2840⟩,⟨Z3883,Z7370,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4312,(R Z7742 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R (R Z5016 u51 51) u115 115),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5584,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3263 u125 125),Z6857,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4668,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1282,Z5257,Z1282,Z1282⟩,⟨(R u107 Z2221 107),Z5687,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3534,Z7044,Z3534,Z3534⟩⟩,⟨⟨Z625,(R Z4805 u76 76),Z625,Z625⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5367,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u104 Z2485 104),(R (R Z5831 u51 51) u115 115),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3756,Z7221,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z851 65),(R Z4902 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,(R (R Z5459 u51 51) u115 115),Z1758,Z1758⟩,⟨(R Z2876 u115 115),Z6745,(R Z2876 u115 115),(R Z2876 u115 115)⟩,⟨(R Z4004 u76 76),Z7516,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4057,Z7612,(R u65 Z19 65)⟩,⟨Z908,Z4946,Z908,Z908⟩,⟨Z1834,Z5497,Z1834,Z1834⟩,⟨(R u121 Z2956 121),Z6771,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z247,(R Z4424 u96 96),(R Z7780 u116 116),Z247⟩,⟨(R u7 Z1139 7),(R (R Z5048 u51 51) u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2064 104),(R (R (R Z5612 u51 51) u96 96) u115 115),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3376,(R Z6891 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z436,Z4732,Z436,Z436⟩,⟨Z1361,Z5299,Z1361,Z1361⟩,⟨(R u107 Z2274 107),(R (R Z5712 u51 51) u115 115),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3595,(R Z7105 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u94 Z686 94),(R (R Z4830 u76 76) u96 96),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1598,Z5399,Z1598,Z1598⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z5858,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3823,Z7272,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4103 u51 51) u115 115),(R Z7663 u44 44),(R u1 Z36 1)⟩,⟨(R u84 Z1001 84),(R Z4966 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1893,(R Z5517 u96 96),Z1893,Z1893⟩,⟨(R u121 Z3048 121),(R Z6814 u44 44),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4496 u51 51) u115 115),(R (R Z7828 u44 44) u116 116),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),Z5212,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z5639 u96 96),Z2083,Z2083⟩,⟨Z3443,Z6920,Z3443,Z3443⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4771 u76 76) u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1389,Z5326,Z1389,Z1389⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5769 u51 51) u115 115),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3645,(R (R Z7135 u28 28) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z746 71),(R Z4857 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z5418 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2757,(R Z6277 u44 44),Z2757,Z2757⟩,⟨Z3866,(R Z7328 u44 44),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4266,(R Z7716 u116 116),(R u65 Z68 65)⟩,⟨Z1047,Z4995,Z1047,Z1047⟩,⟨Z1924,Z5564,Z1924,Z1924⟩,⟨Z3231,(R Z6841 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z330 71),Z4580,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5242 u51 51) u96 96) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,Z5666,Z2164,Z2164⟩,⟨Z3503,(R (R Z6997 u28 28) u44 44),Z3503,Z3503⟩⟩,⟨⟨(R Z540 u76 76),(R Z4792 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5350 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2433 107),Z5817,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3710,(R (R Z7168 u44 44) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u16 Z780 16),(R Z4887 u76 76),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1741,(R Z5440 u96 96),Z1741,Z1741⟩,⟨(R Z2851 u51 51),Z6723,(R Z2851 u51 51),(R Z2851 u51 51)⟩,⟨(R (R Z3955 u51 51) u115 115),Z7377,(R (R Z3955 u51 51) u115 115),(R (R Z3955 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4350 u51 51) u115 115),(R (R Z7750 u28 28) u44 44),(R Z164 u20 20)⟩,⟨Z1088,Z5029,Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R Z5590 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3322,Z6863,Z3322,Z3322⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4676 u51 51) u115 115),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1312 u28 28),Z5270,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2225 107),Z5691,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3548,(R Z7051 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z635,(R Z4809 u76 76),Z635,Z635⟩,⟨(R (R u94 Z1547 94) u96 96),Z5372,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u57 Z2515 57),(R (R Z5838 u51 51) u115 115),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3760,(R Z7236 u116 116),Z3760,Z3760⟩⟩,⟨⟨Z859,Z4926,Z859,Z859⟩,⟨Z1762,(R (R Z5468 u51 51) u115 115),Z1762,Z1762⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6751,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨(R Z4012 u76 76),Z7540,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4064,(R Z7619 u44 44),(R u65 Z23 65)⟩,⟨Z917,Z4950,Z917,Z917⟩,⟨(R u104 Z1849 104),(R (R Z5501 u51 51) u115 115),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2963 121),(R Z6777 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z269,(R (R (R Z4450 u51 51) u96 96) u115 115),(R (R Z7792 u44 44) u116 116),Z269⟩,⟨(R u7 Z1146 7),Z5053,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2070 104),(R Z5625 u96 96),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3385,Z6895,Z3385,Z3385⟩⟩,⟨⟨Z447,(R Z4737 u76 76),Z447,Z447⟩,⟨(R Z1366 u28 28),Z5308,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2282,Z5730,Z2282,Z2282⟩,⟨Z3610,(R Z7114 u44 44),Z3610,Z3610⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z4834 u76 76) u96 96),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R Z1603 u96 96),(R (R Z5403 u51 51) u115 115),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2677,(R (R Z5863 u51 51) u115 115),Z2677,Z2677⟩,⟨Z3829,Z7277,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4116,Z7672,(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),Z4977,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1899,Z5524,Z1899,Z1899⟩,⟨Z3071,Z6820,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),Z4507,(R (R Z7838 u44 44) u116 116),(R u7 Z317 7)⟩,⟨Z1197,Z5220,Z1197,Z1197⟩,⟨(R u121 Z2117 121),(R (R (R Z5644 u51 51) u96 96) u115 115),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3449,Z6925,Z3449,Z3449⟩⟩,⟨⟨Z491,(R Z4777 u76 76),Z491,Z491⟩,⟨Z1393,Z5333,Z1393,Z1393⟩,⟨(R Z2347 u125 125),Z5775,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3661,(R Z7143 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4863 u51 51) u76 76) u115 115),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1703 65),Z5425,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6469,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3875,Z7347,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z88,Z4282,(R (R Z7728 u44 44) u116 116),Z88⟩,⟨Z1062,Z4999,Z1062,Z1062⟩,⟨(R (R Z1949 u46 46) u54 54),Z5571,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6846 u28 28) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4631 u51 51) u115 115),Z334,Z334⟩,⟨(R u121 Z1268 121),Z5247,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5670,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3519,Z7016,Z3519,Z3519⟩⟩,⟨⟨(R u16 Z557 16),(R Z4796 u76 76),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u94 Z1478 94),Z5356,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u107 Z2439 107),Z5821,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3733,Z7179,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z814 1),(R Z4893 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1749,Z5446,Z1749,Z1749⟩,⟨Z2859,Z6731,Z2859,Z2859⟩,⟨(R Z3984 u76 76),Z7385,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4372 u96 96),(R (R Z7757 u28 28) u116 116),(R u84 Z183 84)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5034,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5594 u96 96),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3335,Z6871,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4696 u51 51) u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1320 94),Z5275,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u107 Z2234 107),Z5695,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3566,Z7061,Z3566,Z3566⟩⟩,⟨⟨Z646,(R (R Z4813 u76 76) u96 96),Z646,Z646⟩,⟨Z1560,(R (R Z5377 u51 51) u115 115),Z1560,Z1560⟩,⟨(R u121 Z2550 121),(R (R Z5843 u51 51) u115 115),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3776,(R Z7250 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R Z885 u20 20),Z4931,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1787 u43 43),Z5482,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u104 Z2914 104),Z6756,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R Z4024 u76 76),Z7554,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4034 u76 76),Z7582,(R u1 Z7 1)⟩,⟨Z897,Z4938,Z897,Z897⟩,⟨(R u107 Z1793 107),Z5488,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u57 Z2940 57),(R Z6762 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4403 u51 51) u115 115),Z7769,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u94 Z1116 94),Z5040,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2022 71),(R Z5601 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3352,(R Z6881 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4703 u51 51) u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u94 Z1331 94),Z5289,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u107 Z2239 107),(R (R Z5701 u51 51) u115 115),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3574,Z7084,Z3574,Z3574⟩⟩,⟨⟨Z652,(R (R (R Z4821 u51 51) u76 76) u115 115),Z652,Z652⟩,⟨Z1579,(R (R Z5392 u51 51) u115 115),Z1579,Z1579⟩,⟨Z2576,Z5849,Z2576,Z2576⟩,⟨Z3795,Z7258,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4082,Z7637,(R u65 Z29 65)⟩,⟨(R Z943 u51 51),Z4958,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1859,Z5508,Z1859,Z1859⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6806,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z294,(R Z4464 u96 96),Z7802,Z294⟩,⟨(R u71 Z1163 71),Z5200,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2075 104),(R Z5630 u96 96),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3422,Z6903,Z3422,Z3422⟩⟩,⟨⟨Z461,(R Z4743 u76 76),Z461,Z461⟩,⟨Z1375,Z5315,Z1375,Z1375⟩,⟨Z2313,(R (R Z5744 u51 51) u115 115),Z2313,Z2313⟩,⟨Z3616,Z7122,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z719 7),(R Z4841 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R (R Z5410 u51 51) u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2689 u20 20) u51 51),Z5869,(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩,⟨Z3858,(R (R Z7288 u44 44) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4235 u51 51) u115 115),(R Z7687 u116 116),(R u1 Z45 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4985 u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1911,Z5540,Z1911,Z1911⟩,⟨Z3107,(R Z6827 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z322 71),Z4540,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u20 20),Z5233,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2126 121),(R Z5650 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3471,Z6965,Z3471,Z3471⟩⟩,⟨⟨(R Z515 u43 43),(R Z4784 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5342 u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R Z2423 u43 43),(R (R Z5782 u51 51) u115 115),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3671,Z7152,Z3671,Z3671⟩⟩,⟨⟨(R u16 Z770 16),(R (R (R Z4878 u51 51) u76 76) u115 115),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1723,(R Z5432 u96 96),Z1723,Z1723⟩,⟨Z2827,Z6715,Z2827,Z2827⟩,⟨Z3880,(R (R Z7358 u28 28) u44 44),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4296 u51 51) u115 115),(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1073,Z5013,Z1073,Z1073⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5579 u51 51) u115 115),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6854 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4654 u51 51) u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R (R Z5253 u51 51) u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2217 107),Z5684,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3530,Z7037,Z3530,Z3530⟩⟩,⟨⟨Z620,(R Z4801 u76 76),Z620,Z620⟩,⟨(R Z1499 u125 125),Z5361,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2451,Z5827,Z2451,Z2451⟩,⟨Z3741,Z7204,Z3741,Z3741⟩⟩,⟨⟨(R u65 Z845 65),(R Z4899 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,Z5452,Z1755,Z1755⟩,⟨(R Z2873 u115 115),Z6741,(R Z2873 u115 115),(R Z2873 u115 115)⟩,⟨(R (R Z3998 u76 76) u96 96),Z7494,(R (R Z3998 u76 76) u96 96),(R (R Z3998 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4046 u76 76),(R Z7601 u44 44),(R u1 Z15 1)⟩,⟨(R u84 Z904 84),Z4942,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1821,Z5492,Z1821,Z1821⟩,⟨(R u57 Z2947 57),Z6768,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4420,Z7775,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z5045,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2059 104),(R Z5609 u96 96),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3372,Z6888,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4708 u51 51) u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,Z5294,Z1355,Z1355⟩,⟨(R u107 Z2270 107),Z5705,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3591,Z7100,Z3591,Z3591⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4826 u76 76) u96 96),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1594,Z5396,Z1594,Z1594⟩,⟨(R Z2586 u54 54),(R (R Z5855 u51 51) u115 115),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3808,Z7266,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4099,Z7654,(R u65 Z33 65)⟩,⟨(R u84 Z997 84),Z4962,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1876,(R Z5514 u96 96),Z1876,Z1876⟩,⟨(R u57 Z3031 57),Z6810,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z298,Z4492,(R Z7815 u116 116),Z298⟩,⟨(R u71 Z1171 71),Z5208,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2079 104),(R Z5636 u96 96),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3428,Z6910,Z3428,Z3428⟩⟩,⟨⟨Z484,(R Z4749 u76 76),Z484,Z484⟩,⟨Z1384,(R (R Z5322 u51 51) u115 115),Z1384,Z1384⟩,⟨(R (R Z2320 u46 46) u61 61),Z5761,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3641,(R Z7130 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z725 7),(R Z4847 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z5415,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6029,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3862,(R Z7316 u44 44),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4256,(R Z7708 u44 44),(R u65 Z65 65)⟩,⟨Z1032,(R Z4990 u96 96),Z1032,Z1032⟩,⟨Z1921,Z5550,Z1921,Z1921⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z6837 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4570 u51 51) u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1232 u96 96),(R Z5237 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5661,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3498,Z6986,Z3498,Z3498⟩⟩,⟨⟨(R u107 Z532 107),(R Z4788 u76 76),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5347 u51 51) u96 96) u115 115),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2430,Z5786,Z2430,Z2430⟩,⟨Z3677,(R Z7159 u44 44),Z3677,Z3677⟩⟩,⟨⟨(R u16 Z775 16),(R Z4882 u76 76),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1735,(R Z5437 u96 96),Z1735,Z1735⟩,⟨(R Z2848 u51 51),Z6720,(R Z2848 u51 51),(R Z2848 u51 51)⟩,⟨Z3885,Z7371,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z141,Z4316,(R (R Z7744 u28 28) u44 44),Z141⟩,⟨Z1077,Z5017,Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5586,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3318,(R Z6859 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4673 u51 51) u115 115),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1288,(R (R Z5263 u51 51) u115 115),Z1288,Z1288⟩,⟨(R u107 Z2222 107),(R (R Z5688 u51 51) u115 115),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3545,Z7046,Z3545,Z3545⟩⟩,⟨⟨Z626,(R Z4806 u76 76),Z626,Z626⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5368 u51 51) u115 115),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z5833,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3757,Z7227,Z3757,Z3757⟩⟩,⟨⟨(R u65 Z853 65),(R Z4903 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1759,Z5463,Z1759,Z1759⟩,⟨(R Z2877 u115 115),(R Z6746 u116 116),(R Z2877 u115 115),(R Z2877 u115 115)⟩,⟨(R Z4006 u76 76),(R Z7525 u28 28),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4058,(R Z7614 u44 44),(R u65 Z20 65)⟩,⟨Z909,(R (R Z4947 u51 51) u115 115),Z909,Z909⟩,⟨(R u104 Z1845 104),Z5498,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2957 121),Z6772,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z265,(R Z4428 u96 96),Z7781,Z265⟩,⟨(R u7 Z1141 7),(R (R Z5049 u51 51) u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2067 104),(R Z5613 u96 96),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3378,Z6892,Z3378,Z3378⟩⟩,⟨⟨Z440,(R Z4734 u76 76),Z440,Z440⟩,⟨(R Z1362 u28 28),Z5301,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2276 107),Z5714,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3596,Z7107,Z3596,Z3596⟩⟩,⟨⟨(R u94 Z695 94),(R (R Z4831 u76 76) u96 96),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1600 u96 96),Z5400,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5859,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3824,(R Z7274 u44 44),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4104 u51 51) u115 115),Z7667,(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),Z4969,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1894,(R Z5519 u96 96),Z1894,Z1894⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6816 u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4504,(R Z7829 u44 44),(R u7 Z306 7)⟩,⟨Z1182,Z5214,Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R Z5641 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3445,(R Z6922 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z488 u76 76),(R Z4772 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1390,(R Z5327 u96 96),Z1390,Z1390⟩,⟨(R (R Z2344 u110 110) u125 125),Z5772,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3647,Z7138,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z748 71),(R Z4860 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z5421,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2758,Z6377,Z2758,Z2758⟩,⟨Z3868,Z7336,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4272,(R Z7719 u44 44),(R u65 Z69 65)⟩,⟨Z1049,Z4996,Z1049,Z1049⟩,⟨Z1931,Z5565,Z1931,Z1931⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6842 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4621,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1244 57),(R Z5243 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2166,(R (R Z5667 u51 51) u115 115),Z2166,Z2166⟩,⟨Z3505,Z7002,Z3505,Z3505⟩⟩,⟨⟨(R u16 Z547 16),(R Z4793 u76 76),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u94 Z1474 94),(R Z5351 u96 96),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u107 Z2434 107),(R (R Z5818 u51 51) u115 115),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3712,(R Z7169 u44 44),Z3712,Z3712⟩⟩,⟨⟨(R u16 Z782 16),(R Z4888 u76 76),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1743,(R Z5441 u96 96),Z1743,Z1743⟩,⟨Z2853,Z6724,Z2853,Z2853⟩,⟨(R Z3974 u76 76),(R Z7379 u44 44),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4351 u51 51) u115 115),(R (R Z7752 u28 28) u116 116),(R Z165 u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5030,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5591 u96 96),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3326,(R Z6865 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z387,Z4688,Z387,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),Z5271,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),Z5692,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3550,Z7056,Z3550,Z3550⟩⟩,⟨⟨Z638,(R Z4810 u76 76),Z638,Z638⟩,⟨Z1553,Z5374,Z1553,Z1553⟩,⟨(R u121 Z2538 121),Z5839,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3761,Z7242,Z3761,Z3761⟩⟩,⟨⟨Z864,Z4927,Z864,Z864⟩,⟨Z1763,Z5470,Z1763,Z1763⟩,⟨(R (R Z2900 u54 54) u64 64),Z6752,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4018 u76 76),Z7546,(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4068,Z7620,(R u65 Z25 65)⟩,⟨Z928,Z4951,Z928,Z928⟩,⟨(R u104 Z1851 104),(R (R Z5502 u51 51) u115 115),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6794,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z270,(R (R (R Z4451 u51 51) u96 96) u115 115),(R Z7793 u44 44),Z270⟩,⟨(R u7 Z1148 7),Z5054,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2071 104),(R Z5626 u96 96),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3386,(R Z6897 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z452,(R (R Z4738 u76 76) u96 96),Z452,Z452⟩,⟨Z1369,Z5309,Z1369,Z1369⟩,⟨Z2285,Z5736,Z2285,Z2285⟩,⟨Z3611,(R Z7116 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z4835 u76 76) u96 96),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R Z1604 u96 96),Z5404,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2678,(R (R Z5864 u51 51) u115 115),Z2678,Z2678⟩,⟨Z3830,(R Z7279 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4120,(R Z7674 u44 44),(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),(R Z4979 u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1900,Z5525,Z1900,Z1900⟩,⟨(R (R Z3092 u44 44) u64 64),Z6821,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4508,(R (R Z7851 u44 44) u116 116),(R u71 Z318 71)⟩,⟨Z1198,Z5221,Z1198,Z1198⟩,⟨(R u121 Z2119 121),(R (R (R Z5645 u51 51) u96 96) u115 115),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3456,Z6926,Z3456,Z3456⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4779 u51 51) u76 76) u115 115),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u84 Z1422 84),Z5334,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2401,Z5777,Z2401,Z2401⟩,⟨Z3663,Z7145,Z3663,Z3663⟩⟩,⟨⟨(R u16 Z759 16),(R Z4866 u76 76),(R u16 Z759 16),(R u16 Z759 16)⟩,⟨(R u65 Z1704 65),(R (R Z5426 u51 51) u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6489,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3876,(R Z7349 u44 44),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4284,(R Z7733 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1064,Z5000,Z1064,Z1064⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5572 u51 51) u115 115),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z3254,Z6848,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4632 u51 51) u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),Z5248,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5680,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3521,(R Z7023 u44 44),Z3521,Z3521⟩⟩,⟨⟨Z599,(R Z4797 u76 76),Z599,Z599⟩,⟨(R u94 Z1479 94),Z5357,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u107 Z2440 107),Z5822,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3735,Z7181,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4895 u51 51) u76 76) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1750,Z5447,Z1750,Z1750⟩,⟨Z2860,Z6732,Z2860,Z2860⟩,⟨(R Z3986 u76 76),(R Z7386 u116 116),(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4374,(R Z7758 u28 28),(R u84 Z186 84)⟩,⟨Z1103,Z5035,Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z5595 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3337,(R Z6872 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4698 u51 51) u115 115),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1322,Z5276,Z1322,Z1322⟩,⟨(R u107 Z2235 107),Z5696,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3568,Z7062,Z3568,Z3568⟩⟩,⟨⟨Z647,(R Z4814 u76 76),Z647,Z647⟩,⟨Z1566,Z5380,Z1566,Z1566⟩,⟨(R u121 Z2551 121),(R (R Z5844 u51 51) u115 115),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3778,(R Z7251 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4932 u51 51) u115 115),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1788 u51 51),(R (R Z5483 u51 51) u115 115),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6757,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨(R Z4028 u76 76),(R Z7555 u116 116),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31686 ok31686)
