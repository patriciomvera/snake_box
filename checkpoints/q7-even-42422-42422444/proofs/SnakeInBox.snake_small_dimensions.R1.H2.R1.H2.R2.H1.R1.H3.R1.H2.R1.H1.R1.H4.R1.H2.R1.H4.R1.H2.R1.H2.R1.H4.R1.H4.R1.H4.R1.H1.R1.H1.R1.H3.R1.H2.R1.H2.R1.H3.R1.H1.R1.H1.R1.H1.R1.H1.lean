import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s33161 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506533) (lf 130856782774366) (lf 90117)) (node (lf 8191210140627843104918) (lf 1008892085552283676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 119859653066816) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273252903) (lf 16845881406) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1646729) (lf 963869285364187188) (lf 1646729) (lf 1646729)) (node (lf 56628540203047) (lf 9150404814656219037748) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082829) (lf 9150593983432754987092) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 13959757832) (lf 2023635) (lf 2023635))) (node (node (lf 7674638256168252833928) (lf 13691347020) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 1008906378532044854) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 1130496974085505032) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293443) (lf 693636810684973078) (lf 3293443) (lf 3293443))) (node (node (lf 1220745) (lf 8043591149838238384156) (lf 1220745) (lf 1220745)) (node (lf 12685058205) (lf 1008918473160097850) (lf 12685058205) (lf 12685058205)) (node (lf 69825364451415) (lf 1130511268944838682) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244337) (lf 130852890460196) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138823) (lf 3408249) (lf 1044946171204288582) (lf 1138823)) (node (lf 106113677910173) (lf 8412526040109193527340) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630687899719) (lf 12885934144) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 1130514569895690302) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112710479126669) (lf 864791188308672523) (lf 112710479126669) (lf 112710479126669)) (node (lf 1400875) (lf 8265006135112823734324) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 125358687682646) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 82472767504396) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 117656804900950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 9150449851752004452406) (lf 12953460881) (lf 12953460881)) (node (lf 16711868629) (lf 1130488178260787212) (lf 16711868629) (lf 16711868629)) (node (lf 3244301) (lf 114359276191766) (lf 3244301) (lf 3244301))) (node (node (lf 981871590655615114) (lf 864776894657544220) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691372719) (lf 14362001466) (lf 106115691372719) (lf 106115691372719)) (node (lf 1004422578034032798) (lf 137999447277600) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522875) (lf 999903577189629990) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 100064618266635) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 864785693569187884) (lf 2886000675) (lf 2886000675)) (node (lf 114912455598217) (lf 126457259802696) (lf 114912455598217) (lf 114912455598217)) (node (lf 13355938164155175485482) (lf 138004279394374) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81605370723245044590002182) (lf 119856096297018) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 116560312827956) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322190992) (lf 136354072559706) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 206716307161192) (lf 122055186694156) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117108525670547) (lf 15301640203) (lf 117108525670547) (lf 117108525670547)) (node (lf 169328347856932) (lf 119858981978166) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909905947) (lf 1130485979774369812) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277079) (lf 13959905306) (lf 3277079) (lf 3277079))) (node (node (lf 103914386186381) (lf 8486367050803601473564) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557105825) (lf 15435874362) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345375905) (lf 138000118136870) (lf 141302345375905) (lf 141302345375905)) (node (lf 3457353) (lf 127554758180906) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7231862348606289805445) (lf 10469212171) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056227) (lf 1008900882987483180) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385788735498) (lf 9150611993433217990732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407076245678) (lf 936831194992132104) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187857) (lf 105562176995392) (lf 1187857) (lf 1187857)) (node (lf 846773498580123788) (lf 9150593965840568942644) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569923) (lf 15301853284) (lf 14698569923) (lf 14698569923)) (node (lf 1153058959936684220) (lf 114359141711892) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10256777044238822162438) (lf 1032203) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642841239) (lf 1116992771602710582) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853205) (lf 16442900502) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 122056528871456) (lf 3195173) (lf 3195173))) (node (node (lf 2080595991) (lf 7896161312436369653788) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 8486421113790339317824) (lf 14161633475) (lf 14161633475)) (node (lf 7047258181) (lf 1130507971483648042) (lf 7047258181) (lf 7047258181)) (node (lf 3490135) (lf 111063828348996) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3391851) (lf 114361960546366) (lf 155659)) (node (lf 53330676293663) (lf 1026906484061798428) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377247941) (lf 8486511185782886891584) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798886) (lf 16443326538) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 614411) (lf 1008905281906409524) (lf 614411) (lf 614411)) (node (lf 10847144912193109417990) (lf 954862082686664756) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 121510062301381) (lf 9150611997831264501844) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056371) (lf 855758700689211400) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 14227767303) (lf 1812127763) (lf 1812127763)) (node (lf 1071961176731410602) (lf 12214288438) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 47834326425623) (lf 1130507969201946632) (lf 47834326425623) (lf 47834326425623)) (node (lf 3449251) (lf 90170020102166) (lf 3449251) (lf 3449251))) (node (node (lf 50029859676187) (lf 98966515908636) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356244535) (lf 13690830906) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 138002669191194) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391797) (lf 11408850982) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3506553) (lf 1044957166320730182) (lf 1204363)) (node (lf 12953329821) (lf 8264961094718503436332) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821735768226848774) (lf 116561655005256) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16712016103) (lf 134703328313412) (lf 16712016103) (lf 16712016103))) (node (node (lf 112711552835717) (lf 1035927978913873974) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 9150449850652492824628) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 1035945570495938646) (lf 14966989007) (lf 14966989007)) (node (lf 8523800631) (lf 720652910891106316) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801122323) (lf 119856096428122) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 8412634131997808754742) (lf 3959857203) (lf 3959857203)) (node (lf 1761481) (lf 1130496974353940492) (lf 1761481) (lf 1761481)) (node (lf 3162383) (lf 720660607472500762) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 1008892084880883740) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935550622) (lf 119853881704506) (lf 105565935550622) (lf 105565935550622)) (node (lf 193520556818464) (lf 1130534359092019232) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408193) (lf 111055641034790) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 810733704162213916) (lf 4630683653) (lf 4630683653)) (node (lf 12013838499) (lf 112161729380396) (lf 12013838499) (lf 12013838499)) (node (lf 14027399305) (lf 116561923440716) (lf 14027399305) (lf 14027399305)) (node (lf 827469) (lf 1130534361910591562) (lf 827469) (lf 827469))) (node (node (lf 1433745) (lf 1105978) (lf 1433745) (lf 1433745)) (node (lf 3288702989) (lf 8265105214304626065460) (lf 3288702989) (lf 3288702989)) (node (lf 5839167571) (lf 1026943868799320160) (lf 5839167571) (lf 5839167571)) (node (lf 17249018089) (lf 8781505939988143390732) (lf 17249018089) (lf 17249018089))) (node (node (lf 14295474325) (lf 15435874315) (lf 14295474325) (lf 14295474325)) (node (lf 103915996995733) (lf 9150593966940080570422) (lf 103915996995733) (lf 103915996995733)) (node (lf 1558297154224209946) (lf 1130496974890811412) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195163) (lf 909811792090808346) (lf 3195163) (lf 3195163))) (node (node (lf 103914386137229) (lf 864776898818342940) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151776) (lf 16643981370) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181492323) (lf 138001460477990) (lf 7181492323) (lf 7181492323)) (node (lf 3293515) (lf 1071950177185087530) (lf 3293515) (lf 3293515)))) (node (node (node (lf 319495) (lf 918828891312324652) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 11543593004) (lf 12148121765) (lf 12148121765)) (node (lf 120410416439491) (lf 13691076684) (lf 120410416439491) (lf 120410416439491)) (node (lf 974931) (lf 90169080578056) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 963880280480464968) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 1026919679543509044) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 1117019159881777254) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884563509310) (lf 127553281785876) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12282224791) (lf 8264916049926136627228) (lf 12282224791) (lf 12282224791)) (node (lf 135252212596886) (lf 1008911876090232890) (lf 135252212596886) (lf 135252212596886)) (node (lf 15101304989) (lf 137998776188950) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 936856485370560544) (lf 3162407) (lf 3162407))) (node (node (lf 6375596055) (lf 116558702215196) (lf 6375596055) (lf 6375596055)) (node (lf 46734143692867) (lf 8043735284817523802176) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108474425541) (lf 138002669322282) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490139) (lf 130855037943876) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 1071971073275052094) (lf 548883)) (node (lf 53330676293649) (lf 126454307012636) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172896167502018) (lf 125357211287616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130857454854370) (lf 16443490398) (lf 130857454854370) (lf 130857454854370))) (node (node (lf 1663115) (lf 1035926879402246196) (lf 1663115) (lf 1663115)) (node (lf 15637717129) (lf 12080070708) (lf 15637717129) (lf 15637717129)) (node (lf 990906280989769924) (lf 116556689129556) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9224480056518695862450) (lf 114358336667656) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 116557293273172) (lf 10134659219) (lf 10134659219)) (node (lf 1369121227842879504) (lf 7527136373262611120182) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12618104419007622332438) (lf 1130514566271811592) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178761) (lf 107762206408726) (lf 3178761) (lf 3178761))) (node (node (lf 85231410240267290920763402) (lf 7084369465202851627036) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 1026937269984591930) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195679) (lf 137999447015456) (lf 123710025195679) (lf 123710025195679)) (node (lf 3359031) (lf 573478) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 12953329809) (lf 918828887084318764) (lf 12953329809) (lf 12953329809)) (node (lf 40136939708425) (lf 963880279876485192) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016073) (lf 1130525565414785092) (lf 16712016073) (lf 16712016073))) (node (node (lf 7527046280383705464964) (lf 105557411708939) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 783720904639398026) (lf 7896125296833490157620) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 8412724223781565628506) (lf 16040845519) (lf 16040845519)) (node (lf 16712130775) (lf 909804095509151756) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801122309) (lf 119856096591962) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282405043) (lf 8265096208204882935862) (lf 12282405043) (lf 12282405043)) (node (lf 16711852233) (lf 1130507969470382092) (lf 16711852233) (lf 16711852233)) (node (lf 3293455) (lf 10335076378) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305635348) (lf 1116978477548388380) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1581121) (lf 15033172026) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 16443015204) (lf 17248821471) (lf 17248821471)) (node (lf 3547567) (lf 1071967769371164710) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 918820094950866972) (lf 11074084997) (lf 11074084997)) (node (lf 1017911383730454691) (lf 116559775957036) (lf 1017911383730454691) (lf 1017911383730454691)) (node (lf 1663051) (lf 8265123241897275113548) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 1130531064717836382) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695883) (lf 9060728890) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 8265123228703135580212) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151123) (lf 136354475212896) (lf 5839151123) (lf 5839151123)) (node (lf 2056413) (lf 84672327663636) (lf 2056413) (lf 2056413))) (node (node (lf 99516339626117) (lf 126452897923174) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098977826827436180) (lf 1026920779055136822) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245001371) (lf 137998641971220) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440925) (lf 114359947018272) (lf 3440925) (lf 3440925))) (node (node (lf 8117414157133615939724) (lf 900805695837372444) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1597507) (lf 8043681241621995257920) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 138002265882662) (lf 15369789635) (lf 15369789635)) (node (lf 3391829) (lf 8781505959779352690736) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 11543863340) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 11543756844) (lf 15369412773) (lf 15369412773)) (node (lf 981896882577490058) (lf 1117004866230616140) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1666396739890462770) (lf 1044909887320277000) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805715085) (lf 13422911560) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 12080627764) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 1103458883646619656) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141303889002688) (lf 8191237155624174780436) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 7896026205551422750854) (lf 94568469331996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414164371814629418) (lf 12885426234) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 1130534358420930582) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 11006165028) (lf 3309863) (lf 3309863))) (node (node (lf 12819112095) (lf 117658213859356) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 116561118134336) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099005867797004452) (lf 16845766704) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342687) (lf 15570108486) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1138821) (lf 3473779) (lf 1071964470836248644) (lf 1138821)) (node (lf 87046201075363972919820304) (lf 136349911810076) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172896167501956) (lf 1035933475868033088) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1908841) (lf 16443621486) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 12080734260) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127555161325704) (lf 7527136372163099492404) (lf 127555161325704) (lf 127555161325704)) (node (lf 1695823) (lf 119861129461846) (lf 1695823) (lf 1695823)) (node (lf 2007221) (lf 1044949471886901256) (lf 2007221) (lf 2007221))) (node (node (lf 10403111059) (lf 1035945568885194763) (lf 10403111059) (lf 10403111059)) (node (lf 12953460911) (lf 8412580088802280210486) (lf 12953460911) (lf 12953460911)) (node (lf 14967038103) (lf 1103509461182251016) (lf 14967038103) (lf 14967038103)) (node (lf 3293449) (lf 122055857782806) (lf 3293449) (lf 3293449))) (node (node (lf 120407194837147) (lf 8486322014807327686684) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216705583) (lf 116556688949306) (lf 69823216705583) (lf 69823216705583)) (node (lf 8265145767599913156766) (lf 16845635616) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391803) (lf 15570108454) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 1335331) (lf 94566456180780) (lf 1335331) (lf 1335331)) (node (lf 1477220814650114056) (lf 1008916276150272072) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7181459499) (lf 16443375686) (lf 7181459499) (lf 7181459499))) (node (node (lf 385035) (lf 116553870163979) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 9150503893848021368884) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 1035947768177016922) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577650871) (lf 107761535320076) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312403) (lf 1117015860944044043) (lf 10537312403) (lf 10537312403)) (node (lf 12282388627) (lf 117659958689846) (lf 12282388627) (lf 12282388627)) (node (lf 2040033) (lf 138002669076492) (lf 2040033) (lf 2040033)) (node (lf 3293461) (lf 765696603746287642) (lf 3293461) (lf 3293461))) (node (node (lf 88521223397525) (lf 7822284264148849655836) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926222913568) (lf 15301640250) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890896033) (lf 137999715713060) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227975) (lf 96768432144426) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 1026906486007955484) (lf 13221601413) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 981879285223211052) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979607107) (lf 123158993305676) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324271) (lf 81372987424776) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1433759) (lf 12885426187) (lf 1433759) (lf 1433759)) (node (lf 103915728511117) (lf 9150566944242804670516) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 15301689444) (lf 14295916691) (lf 14295916691)) (node (lf 2105533) (lf 8191075026037589147668) (lf 2105533) (lf 2105533))) (node (node (lf 7822230220957683957892) (lf 9329164394) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 30239992635415) (lf 12214681654) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 1130493676490096662) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211553) (lf 107762877497376) (lf 3211553) (lf 3211553))) (node (node (lf 2214846491) (lf 918820093004709916) (lf 2214846491) (lf 2214846491)) (node (lf 5570617411) (lf 7822338327135587500096) (lf 5570617411) (lf 5570617411)) (node (lf 1035953273856082082) (lf 138004682096678) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539285) (lf 13960200254) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1188989884648439812) (lf 900818886352863243) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 125905692565637) (lf 7896026217641687826484) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 119860995244116) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 104462731952136) (lf 2007251) (lf 2007251))) (node (node (lf 14026940553) (lf 1026932871938015239) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 918834384642457654) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 1130488177992351752) (lf 117112149942421) (lf 117112149942421)) (node (lf 3219847) (lf 999913476418420756) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 7084360458003596869660) (lf 1319063) (lf 1319063)) (node (lf 12953559221) (lf 109959619084346) (lf 12953559221) (lf 12953559221)) (node (lf 53332690034719) (lf 1130496975293464602) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244331) (lf 11006427172) (lf 3244331) (lf 3244331))) (node (node (lf 14966579355) (lf 119857237147676) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 963875880487796800) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 138002669371440) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 130855440597066) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 130857453863016) (lf 155653)) (node (lf 1318945) (lf 123155772080156) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 9150566950839874437184) (lf 125907840344261) (lf 125907840344261)) (node (lf 56631493189671) (lf 16443277380) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 106507) (lf 963869282075574283) (lf 106507) (lf 106507)) (node (lf 10846928735012479320070) (lf 819754096684089396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121509793849541) (lf 1008922873220038740) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023603) (lf 122054918258696) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 963886877550231636) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 1026920777309962294) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 1130500272620437512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 720658406301761558) (lf 3318163) (lf 3318163))) (node (node (lf 1319049) (lf 8264952078723155656732) (lf 1319049) (lf 1319049)) (node (lf 12684992669) (lf 1026932871938015290) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451407) (lf 134700509741082) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260721) (lf 7231979450987862016036) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1204359) (lf 3424633) (lf 1071967769371164742) (lf 1204359)) (node (lf 15100813471) (lf 810742498040643628) (lf 15100813471) (lf 15100813471)) (node (lf 56630687883331) (lf 1116998269160849472) (lf 56630687883331) (lf 56630687883331)) (node (lf 136904835916005) (lf 138002669486142) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112711552868493) (lf 900819990092513334) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831877675) (lf 8412580087702768582708) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 1026938371241181270) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 84671790792716) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 1008926169741606923) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 864791192469504054) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761493) (lf 1130491476795719692) (lf 1761493) (lf 1761493)) (node (lf 3260685) (lf 999881586957139990) (lf 3260685) (lf 3260685))) (node (node (lf 981870491076804746) (lf 918820090991296540) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691372703) (lf 1117010363385823290) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 1130514567882424352) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 1044939574134423590) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483134469) (lf 9060171787) (lf 2483134469) (lf 2483134469)) (node (lf 3422871587) (lf 105564659515436) (lf 3422871587) (lf 3422871587)) (node (lf 15638012101) (lf 13422641224) (lf 15638012101) (lf 15638012101)) (node (lf 876645) (lf 138004682096710) (lf 876645) (lf 876645))) (node (node (lf 1187979) (lf 123154362794042) (lf 1187979) (lf 1187979)) (node (lf 3020251173) (lf 9150539922645040398388) (lf 3020251173) (lf 3020251173)) (node (lf 1008921229322158224) (lf 14630764634) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 25233924214) (lf 127552744914956) (lf 25233924214) (lf 25233924214))) (node (node (lf 117110136283283) (lf 15301959780) (lf 117110136283283) (lf 117110136283283)) (node (lf 169328347856916) (lf 981884782781349942) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909840411) (lf 1130488178797658132) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 122056126218266) (lf 3293463) (lf 3293463))) (node (node (lf 121506572230797) (lf 864776897476165660) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197630113) (lf 126452293746746) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397716005126304) (lf 138000520839206) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162443) (lf 130853293113386) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 1116978478555529244) (lf 1105927) (lf 1105927)) (node (lf 15369281699) (lf 125355869110316) (lf 15369281699) (lf 15369281699)) (node (lf 113813212455107) (lf 1026932873683042380) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040706222) (lf 8191029983444245594120) (lf 16040706222) (lf 16040706222))) (node (node (lf 1140957193) (lf 105561572507659) (lf 1140957193) (lf 1140957193)) (node (lf 846771849111306380) (lf 1008905281033994292) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569875) (lf 15435907174) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 107762072190996) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256777044239291965446) (lf 136348502573176) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 104465887019158) (lf 900825483422728250) (lf 104465887019158) (lf 104465887019158)) (node (lf 14832853197) (lf 16845553686) (lf 14832853197) (lf 14832853197)) (node (lf 3227941) (lf 127554087092256) (lf 3227941) (lf 3227941))) (node (node (lf 4228112411) (lf 8043735265026314502172) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 918839884214009920) (lf 15235375299) (lf 15235375299)) (node (lf 7047258149) (lf 1130511270018580522) (lf 7047258149) (lf 7047258149)) (node (lf 3359067) (lf 13960249412) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286731) (lf 3457387) (lf 1044939574134489150) (lf 286731)) (node (lf 35736342732817) (lf 125354795368476) (lf 35736342732817) (lf 35736342732817)) (node (lf 117111747289221) (lf 123158187999296) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214755541699262988326) (lf 16845979722) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1155211) (lf 1026919677798285319) (lf 1155211) (lf 1155211)) (node (lf 88859811120685952352403462) (lf 981883680853540916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 1026937271729553492) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 936853185225015304) (lf 1859795) (lf 1859795))) (node (node (lf 3422740499) (lf 14228185172) (lf 3422740499) (lf 3422740499)) (node (lf 1450033) (lf 1116992771199549494) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 1103489669972656136) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 10066640918) (lf 3514795) (lf 3514795))) (node (node (lf 50029725442067) (lf 9150395794262824747036) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244527) (lf 1117004865827602490) (lf 35738356244527) (lf 35738356244527)) (node (lf 105785658223678075989245982) (lf 1130525562596212762) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424565) (lf 11811553318) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3539321) (lf 1071978764487606342) (lf 1335435)) (node (lf 15100813469) (lf 819749697295401004) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 8043744296414825070664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257865) (lf 138001863196740) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552966797) (lf 1116992772206690358) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532267570048622602) (lf 864790092957876276) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 14362165334) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 936836692818788364) (lf 7986798679) (lf 7986798679))) (node (node (lf 29139004465157) (lf 1117012563415990362) (lf 29139004465157) (lf 29139004465157)) (node (lf 3557187619) (lf 8486421108292781178934) (lf 3557187619) (lf 3557187619)) (node (lf 2040023) (lf 1130500272888872972) (lf 2040023) (lf 2040023)) (node (lf 3211535) (lf 936836693758312474) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 1026906483658801180) (lf 18143888236557) (lf 18143888236557)) (node (lf 105565935485086) (lf 14630469690) (lf 105565935485086) (lf 105565935485086)) (node (lf 23623114784) (lf 137999715450916) (lf 23623114784) (lf 23623114784)) (node (lf 3440961) (lf 13959217190) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 85765799510023) (lf 4630814725) (lf 4630814725)) (node (lf 15235063971) (lf 9150503889449974857772) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035209) (lf 9150539935839179931724) (lf 128107132035209) (lf 128107132035209)) (node (lf 827437) (lf 138003609157726) (lf 827437) (lf 827437))) (node (node (lf 1695889) (lf 475147) (lf 1695889) (lf 1695889)) (node (lf 3020201997) (lf 117659824472116) (lf 3020201997) (lf 3020201997)) (node (lf 6107603027) (lf 126458870415456) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284712) (lf 1044912086343794700) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12147925125) (lf 15436177510) (lf 12147925125) (lf 12147925125)) (node (lf 99517816152213) (lf 8486529194683838267446) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558295504352788506) (lf 1130500273425743892) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 1071941381092065306) (lf 3244315) (lf 3244315))) (node (node (lf 6936696433977169445004) (lf 7822320292945868685340) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595480224) (lf 1032250) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913024067) (lf 134703328296998) (lf 6913024067) (lf 6913024067)) (node (lf 3342667) (lf 107763951239216) (lf 3342667) (lf 3342667)))) (node (node (node (lf 581639) (lf 1008900880973791243) (lf 581639) (lf 581639)) (node (lf 11611185285) (lf 1116987273641803820) (lf 11611185285) (lf 11611185285)) (node (lf 8043708269824413548682) (lf 1117004865827848268) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 9127116808) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 981894678989979720) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 126455917625396) (lf 3288719399) (lf 3288719399)) (node (lf 186922681647172) (lf 16643981418) (lf 186922681647172) (lf 186922681647172)) (node (lf 17249018081) (lf 130851816718356) (lf 17249018081) (lf 17249018081))) (node (node (lf 14429905047) (lf 8412490002516081475612) (lf 14429905047) (lf 14429905047)) (node (lf 135252682399894) (lf 1026926274868150330) (lf 135252682399894) (lf 135252682399894)) (node (lf 14832804045) (lf 1130514567211335702) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 114359947280416) (lf 3211559) (lf 3211559))) (node (node (lf 6375858207) (lf 9150539909450900865052) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 8265096213702441074752) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 1130525563669954602) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539291) (lf 13556596806) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548899) (lf 3359091) (lf 8781650082664010203198) (lf 548899)) (node (lf 10625612834976808796176) (lf 1035913684658733084) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7822338331541218279556) (lf 1026926276613275712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135255501365474) (lf 16846143582) (lf 135255501365474) (lf 135255501365474))) (node (node (lf 1155085) (lf 12080021511) (lf 1155085) (lf 1155085)) (node (lf 15637815433) (lf 1116991671687921716) (lf 15637815433) (lf 15637815433)) (node (lf 990906280989769868) (lf 136353669906516) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2040053) (lf 1044909887320539144) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 981902375571374166) (lf 10403094675) (lf 10403094675)) (node (lf 1369129474381430800) (lf 7822284278442500816950) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14967038163) (lf 134704134160392) (lf 14967038163) (lf 14967038163)) (node (lf 3211529) (lf 10066903062) (lf 3211529) (lf 3211529))) (node (node (lf 85232590831888008332066826) (lf 7822239228152575868956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 116555346772026) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245099727) (lf 1130496975696117792) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424567) (lf 13556596774) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (node (lf 15100813457) (lf 981879282807029804) (lf 15100813457) (lf 15100813457)) (node (lf 57729259986953) (lf 8265123239698251857992) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425608) (lf 1103509465208782916) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 253969) (lf 109960223064122) (lf 253969) (lf 253969)) (node (lf 95669055742090) (lf 8265060178308352278580) (lf 95669055742090) (lf 95669055742090)) (node (lf 1071978771065200842) (lf 123159932829786) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16712130743) (lf 1044912086343532556) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981046450943836164) (lf 123152416636939) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12148170915) (lf 116560447045686) (lf 12148170915) (lf 12148170915)) (node (lf 1745097) (lf 134699570216972) (lf 1745097) (lf 1745097)) (node (lf 3326223) (lf 84667093270554) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305635340) (lf 85770363158556) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356162593) (lf 1117015860944044090) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321377) (lf 16845668388) (lf 15101321377) (lf 15101321377)) (node (lf 3195205) (lf 122059750096934) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 954848891969896476) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 954857687458938924) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 119860458373196) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076833871) (lf 1130534363252768862) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302663) (lf 900825487650652224) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 8412697181293080428596) (lf 95119232770189) (lf 95119232770189)) (node (lf 102157552558725185994768402) (lf 15033417824) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056381) (lf 8191048004439824875540) (lf 2056381) (lf 2056381))) (node (node (lf 117108525670533) (lf 126452293746699) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 1035927976967716918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120410684874907) (lf 138002669142036) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 936842191719186464) (lf 3490077) (lf 3490077))) (node (node (lf 8117414155484147122316) (lf 7896125283639350624284) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4765294659) (lf 8265042170506912530496) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 16846028838) (lf 15369789603) (lf 15369789603)) (node (lf 3424597) (lf 1071953475719970864) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1188959098322862084) (lf 819754097288069172) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369281669) (lf 819754092120686644) (lf 15369281669) (lf 15369281669)) (node (lf 981897982089117834) (lf 117661971955796) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023669) (lf 1071931485487153160) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 1117002667811340360) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 1116991672091082804) (lf 4228243499) (lf 4228243499)) (node (lf 186922681532436) (lf 1130480481410842632) (lf 186922681532436) (lf 186922681532436)) (node (lf 3162371) (lf 114359141974036) (lf 3162371) (lf 3162371))) (node (node (lf 10134659209) (lf 774704906270769180) (lf 10134659209) (lf 10134659209)) (node (lf 1414164371814629402) (lf 1116998268757737530) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 1130491477735243802) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 93469494558756) (lf 3326247) (lf 3326247))) (node (node (lf 14966595743) (lf 9150548916650155622428) (lf 14966595743) (lf 14966595743)) (node (lf 97926090784102505085681668) (lf 9150539929242110165056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003056068993060733092) (lf 1130507971886301232) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375457) (lf 15972810822) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 999913479639646276) (lf 1204357)) (node (lf 10625756967207516225552) (lf 10470015004) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 47833655337027) (lf 12885770304) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500755045) (lf 16846274670) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 1116991672695062580) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15570600072) (lf 7822284277342989189172) (lf 15570600072) (lf 15570600072)) (node (lf 5302214727) (lf 8412724221582542372950) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 8781695088973470040072) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 14362402902) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 8486367065097252634678) (lf 12953460909) (lf 12953460909)) (node (lf 16577650839) (lf 1130534357481406472) (lf 16577650839) (lf 16577650839)) (node (lf 3326217) (lf 127553416003606) (lf 3326217) (lf 3326217))) (node (node (lf 120407060603027) (lf 100066027552796) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 981902372551442490) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708973726) (lf 1130507970812559392) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3440955) (lf 15972810790) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (node (lf 2617548835) (lf 7527136367765052981292) (lf 2617548835) (lf 2617548835)) (node (lf 1477237857281671176) (lf 8486529204579442917448) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7181262891) (lf 16846028870) (lf 7181262891) (lf 7181262891))) (node (node (lf 385031) (lf 117656804573242) (lf 385031) (lf 385031)) (node (lf 26941055131685) (lf 918833288486420532) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322191048) (lf 126458467762266) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1117028512710705334) (lf 9395814412) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12147925139) (lf 123154363039840) (lf 12147925139) (lf 12147925139)) (node (lf 819754100241744018) (lf 963870384271835190) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2040009) (lf 1130525561656688652) (lf 2040009) (lf 2040009)) (node (lf 3162391) (lf 107762474844186) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397517) (lf 8043645193033766928412) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421873) (lf 1117018059967332410) (lf 106115691421873) (lf 106115691421873)) (node (lf 17248821457) (lf 1130514568150859812) (lf 17248821457) (lf 17248821457)) (node (lf 3260743) (lf 792726997603581994) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 1026906486276390940) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927598900822020) (lf 8412724198492798189612) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99739700883462732043010058) (lf 9150593979034708475980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538181550126) (lf 936830095480487944) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695903) (lf 1116998268757737479) (lf 1695903) (lf 1695903)) (node (lf 103915460010125) (lf 981883683269722164) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 1117018059967381604) (lf 14698602707) (lf 14698602707)) (node (lf 2007261) (lf 936838892378947604) (lf 2007261) (lf 2007261))) (node (node (lf 1237015) (lf 16644104312) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 100064014712886) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 137998775926806) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244321) (lf 10737991712) (lf 3244321) (lf 3244321))) (node (node (lf 2214846487) (lf 112160655638556) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 7896125303430559924288) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1130500274902138922) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 122058542137406) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1188989885118226438) (lf 954862086109429812) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 125906229436549) (lf 8043600170231632674868) (lf 125906229436549) (lf 125906229436549)) (node (lf 5167996941) (lf 9150566961834990714964) (lf 5167996941) (lf 5167996941)) (node (lf 2007219) (lf 107761266884616) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 1026932874287022156) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 954863182198292534) (lf 7449600047) (lf 7449600047)) (node (lf 14832804037) (lf 1130491476527284232) (lf 14832804037) (lf 14832804037)) (node (lf 3227907) (lf 1044949472692207636) (lf 3227907) (lf 3227907))) (node (node (lf 1237129) (lf 7379508363183486566428) (lf 1237129) (lf 1237129)) (node (lf 12953559213) (lf 954875276826345530) (lf 12953559213) (lf 12953559213)) (node (lf 53332690001999) (lf 1130500273828397082) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260715) (lf 13959987236) (lf 3260715) (lf 3260715))) (node (node (lf 12819095703) (lf 981870489130188828) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 117660629778496) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273482311) (lf 1130525564072607792) (lf 57731273482311) (lf 57731273482311)) (node (lf 3514795) (lf 14899871838) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 936856487383826494) (lf 286725)) (node (lf 35736342749213) (lf 1008892086894460956) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377215173) (lf 981890280339488832) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808136231) (lf 2007110) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 981883680853491723) (lf 221195) (lf 221195)) (node (lf 10847144907794593103878) (lf 864790088797077556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 1026937270387376212) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 127552476479496) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 963886874261880843) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 1035927976698921014) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 16442785800) (lf 1761367) (lf 1761367)) (node (lf 3326211) (lf 87970996813846) (lf 3326211) (lf 3326211))) (node (node (lf 87970997764232) (lf 8412526031313100505116) (lf 87970997764232) (lf 87970997764232)) (node (lf 864795044384964764) (lf 1035940071326974010) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 69825364418639) (lf 137999044624410) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309873) (lf 8781505953182282924068) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335431) (lf 3449251) (lf 122059750096966) (lf 1335431)) (node (lf 123708011454623) (lf 98967589650476) (lf 123708011454623) (lf 123708011454623)) (node (lf 98530627489893313900199942) (lf 112163608428616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608659657) (lf 1130525565012131902) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 95118293049477) (lf 954863185621057590) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831894059) (lf 8486367063997741006900) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 126458199326806) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 693631313126834188) (lf 8523800679) (lf 8523800679))) (node (node (lf 29139004465171) (lf 1035947770123173978) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (node (lf 1843415) (lf 1130493675819008012) (lf 1843415) (lf 1843415)) (node (lf 3293453) (lf 8560289131788860375062) (lf 3293453) (lf 3293453))) (node (node (lf 981871590588432522) (lf 954848888547131420) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 864796144030826654) (lf 1008926169741606970) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 23623114846) (lf 138002669240352) (lf 23623114846) (lf 23623114846)) (node (lf 3277119) (lf 1071961172301299750) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 117656804573195) (lf 4630618117) (lf 4630618117)) (node (lf 6644097059) (lf 109962706092076) (lf 6644097059) (lf 6644097059)) (node (lf 13490495625) (lf 136352864600136) (lf 13490495625) (lf 13490495625)) (node (lf 876621) (lf 138002669584458) (lf 876621) (lf 876621))) (node (node (lf 1187975) (lf 125351036928011) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 954862085505450036) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229187940496) (lf 1026943867457142880) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 25233924200) (lf 130851279847436) (lf 25233924200) (lf 25233924200))) (node (node (lf 10537312389) (lf 15435874311) (lf 10537312389) (lf 10537312389)) (node (lf 1387137825643986964) (lf 8486511180285328752694) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224275530) (lf 1130491477332590612) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326231) (lf 8781505947684724785178) (lf 3326231) (lf 3326231))) (node (node (lf 103914654638221) (lf 105563585773596) (lf 103914654638221) (lf 103914654638221)) (node (lf 869299194305052832) (lf 868410) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1859683) (lf 2007078) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 7231979454286396899370) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 85770967695388) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 9150611975841031946284) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 126457528238156) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407076245678) (lf 84671522357256) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2214731789) (lf 918844284206678088) (lf 2214731789) (lf 2214731789)) (node (lf 846773498580074636) (lf 1026919678201331764) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8043744303020015894674) (lf 136354877866086) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1720444884563640414) (lf 9932685332) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84023517546408279781031942) (lf 7084324429206577840156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135252682399922) (lf 954868679756480570) (lf 135252682399922) (lf 135252682399922)) (node (lf 14832853149) (lf 1130507970141470742) (lf 14832853149) (lf 14832853149)) (node (lf 3260709) (lf 130852622024736) (lf 3260709) (lf 3260709))) (node (node (lf 6375596059) (lf 8265096193911231774748) (lf 6375596059) (lf 6375596059)) (node (lf 1017928978064244931) (lf 112163071557696) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6778560549) (lf 138000118366250) (lf 6778560549) (lf 6778560549)) (node (lf 3391835) (lf 122058944790596) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 1071961172301365310) (lf 548875)) (node (lf 53328528777233) (lf 1026906485403975708) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840311429) (lf 9150593972437638709312) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365787996386) (lf 2007248) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1269899) (lf 1026919677798285323) (lf 1269899) (lf 1269899)) (node (lf 11879620745) (lf 1008905279020417076) (lf 11879620745) (lf 11879620745)) (node (lf 121510062301325) (lf 126458065109076) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 8781505937789120135176) (lf 1859763) (lf 1859763))) (node (node (lf 5570224147) (lf 14227767307) (lf 5570224147) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 100064014319670) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672326) (lf 134699301781512) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3547567) (lf 999881586956877846) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 810733703289798684) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 112158642372666) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195735) (lf 1130534358689366042) (lf 123710025195735) (lf 123710025195735)) (node (lf 3506485) (lf 12751192102) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597579) (lf 3187075) (lf 8781695125257353756746) (lf 1597579)) (node (lf 106113677893777) (lf 100067101294636) (lf 106113677893777) (lf 106113677893777)) (node (lf 1646665) (lf 8265105225299742343240) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 134704134651972) (lf 16712016101) (lf 16712016101))) (node (node (lf 6346382602072256233604) (lf 1116992772475125814) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884532267569981440010) (lf 8043681235024925491252) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 136353804124246) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 90169349013516) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190509573) (lf 119855828156506) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557187603) (lf 112162400469046) (lf 3557187603) (lf 3557187603)) (node (lf 15101239497) (lf 16442818572) (lf 15101239497) (lf 15101239497)) (node (lf 3244303) (lf 90170288537626) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 85769020981276) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144030826654) (lf 119855223881786) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321437) (lf 1130496975964553252) (lf 15101321437) (lf 15101321437)) (node (lf 3506497) (lf 122052099489830) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 85765799510027) (lf 9463472261) (lf 9463472261)) (node (lf 12013887651) (lf 8412670155297269645356) (lf 12013887651) (lf 12013887651)) (node (lf 15638012041) (lf 954875279644983372) (lf 15638012041) (lf 15638012041)) (node (lf 630829) (lf 134705745363048) (lf 630829) (lf 630829))) (node (node (lf 1302667) (lf 136348502523962) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 9150548929844295155764) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933443) (lf 1035951068054077536) (lf 5704933443) (lf 5704933443)) (node (lf 2056411) (lf 8781695091172493295628) (lf 2056411) (lf 2056411))) (node (node (lf 14295408773) (lf 1117019160485757030) (lf 14295408773) (lf 14295408773)) (node (lf 1098981675319574692) (lf 1026920777712959542) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 122610379350171) (lf 1130507970007253012) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 90170691190816) (lf 3277083) (lf 3277083))) (node (node (lf 8117288054694580748428) (lf 8265042150715703230492) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231053472) (lf 136347898544186) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6913024035) (lf 138001863180326) (lf 6913024035) (lf 6913024035)) (node (lf 3277139) (lf 11811733552) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1122439) (lf 94567328989228) (lf 1122439) (lf 1122439)) (node (lf 15369347237) (lf 94566456573996) (lf 15369347237) (lf 15369347237)) (node (lf 927853687049044106) (lf 136353133035596) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 74771488620552) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 1026930675263766600) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 12080463924) (lf 4228259887) (lf 4228259887)) (node (lf 186922681647124) (lf 1032298) (lf 186922681647124) (lf 186922681647124)) (node (lf 17249018049) (lf 8781505944386189901844) (lf 17249018049) (lf 17249018049))) (node (node (lf 118209782145171) (lf 8486276978811053899804) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161174) (lf 1035933474257109050) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832803997) (lf 138002669158422) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 936859783905493024) (lf 3227943) (lf 3227943))) (node (node (lf 10805829787) (lf 954848891365916700) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 8412670166292385923136) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474179749) (lf 1130534359763107882) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277151) (lf 1704006) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 8781695118660283990078) (lf 77978150488493595035746308)) (node (lf 10625756950164884652048) (lf 10469851164) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412634141899923931268) (lf 1035933474525855808) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135255904026855) (lf 16443572328) (lf 135255904026855) (lf 135255904026855))) (node (node (lf 42334217805837) (lf 12080701492) (lf 42334217805837) (lf 42334217805837)) (node (lf 11812503688) (lf 98964502691892) (lf 11812503688) (lf 11812503688)) (node (lf 990904631520952460) (lf 14228111444) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007269) (lf 1071931485487415304) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 981902372551442443) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 8043645207327418089526) (lf 11879702701) (lf 11879702701)) (node (lf 14430134423) (lf 138002669043720) (lf 14430134423) (lf 14430134423)) (node (lf 3227913) (lf 111060741341206) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897477251082) (lf 8264961085922410414108) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576148527) (lf 14227767354) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245099679) (lf 1130500274231050272) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522871) (lf 1703974) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 94565114003500) (lf 15101075617) (lf 15101075617)) (node (lf 57729259970569) (lf 981894678385999944) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960523) (lf 1130534361507938372) (lf 7449960523) (lf 7449960523))) (node (node (lf 385041) (lf 109955995090955) (lf 385041) (lf 385041)) (node (lf 94569476931722) (lf 918833287144243252) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085573325) (lf 9150593986731289870426) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781975) (lf 93467883945996) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981059645553156114) (lf 15033491552) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12148170899) (lf 954863185017077814) (lf 12148170899) (lf 12148170899)) (node (lf 2040021) (lf 137998105100300) (lf 2040021) (lf 2040021)) (node (lf 3195157) (lf 1044919782924927002) (lf 3195157) (lf 3195157))) (node (node (lf 1279038238836817932) (lf 7379562406379015110684) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 123153758814266) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025113761) (lf 1130507971080994852) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162439) (lf 1044957166320730150) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 963856091224653852) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 117659287601196) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 8412724216084984234060) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833839) (lf 1130534363923857512) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433735) (lf 963875882433953856) (lf 1433735) (lf 1433735)) (node (lf 103915460059277) (lf 8486484157588052852788) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698586323) (lf 1117015861346893920) (lf 14698586323) (lf 14698586323)) (node (lf 2105589) (lf 87970862596116) (lf 2105589) (lf 2105589))) (node (node (lf 117110136348821) (lf 868363) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098981675319459988) (lf 126456051843126) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9224371956933029675210) (lf 1130534358286712852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522845) (lf 96767761055776) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615890572) (lf 8265060165114212745244) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033730115) (lf 109964048269376) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 138003608223782) (lf 15504007363) (lf 15504007363)) (node (lf 3473749) (lf 12751257662) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9740205138888510980100) (lf 864790093830291508) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 99517413499013) (lf 7084369478396991160372) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 9150548947436481200212) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 93467615510536) (lf 2056437) (lf 2056437))) (node (node (lf 14026940557) (lf 109960223506504) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 864791188308705334) (lf 7449468971) (lf 7449468971)) (node (lf 14295916741) (lf 1130484879457419272) (lf 14295916741) (lf 14295916741)) (node (lf 3187075) (lf 999880487445512212) (lf 3187075) (lf 3187075))) (node (node (lf 1237141) (lf 6715425576528734748700) (lf 1237141) (lf 1237141)) (node (lf 1414164371814563866) (lf 105561572507706) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034767) (lf 1130493676758532122) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162411) (lf 96768029491236) (lf 3162411) (lf 3162411))) (node (node (lf 10671579287) (lf 8265123215508996046876) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 954868682575216704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099004218327990436) (lf 138000521019440) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408225) (lf 13960298570) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1044949475913433156) (lf 1335429)) (node (lf 10625756967207516209168) (lf 1116978477951549468) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 47834058006599) (lf 105561572851776) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498697) (lf 1130511271360757822) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017453136398098442) (lf 98965107228724) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15570698376) (lf 7896071253637961613364) (lf 15570698376) (lf 15570698376)) (node (lf 6375989323) (lf 123159664394326) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 81373255860236) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 14362001419) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 864791191127326774) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568553951382) (lf 1130484879725854732) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178765) (lf 130851950936086) (lf 3178765) (lf 3178765))) (node (node (lf 711654513434574986) (lf 9150404801462079504412) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96114251527134608856825886) (lf 1026938369496236090) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1008928926708908190) (lf 1103489671583268896) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473723) (lf 882809985133166630) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 2885984291) (lf 8265006130714777223212) (lf 2885984291) (lf 2885984291)) (node (lf 14027399365) (lf 125357748158536) (lf 14027399365) (lf 14027399365)) (node (lf 61030076801067) (lf 138003608223814) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 385055) (lf 117653516009483) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 8043735278220454035508) (lf 26941055131661) (lf 26941055131661)) (node (lf 8265082710607389065360) (lf 1035947769519194202) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2039929) (lf 111060070252556) (lf 2039929) (lf 2039929))) (node (node (lf 14295408787) (lf 15301640199) (lf 14295408787) (lf 14295408787)) (node (lf 1482805) (lf 8265123229802647207990) (lf 1482805) (lf 1482805)) (node (lf 1117015867253227720) (lf 1103509461450686476) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3211543) (lf 10335338522) (lf 3211543) (lf 3211543))) (node (node (lf 86322065875085) (lf 8265006121918684200988) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 125352782102586) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101206689) (lf 1130525563267301412) (lf 15101206689) (lf 15101206689)) (node (lf 3293511) (lf 11409080362) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 1035913685531148316) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927599370608644) (lf 1008900881645305900) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 99740291179273090748661770) (lf 1008918475173527628) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902862) (lf 8191020976244990836744) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695919) (lf 1116998269764829248) (lf 1695919) (lf 1695919)) (node (lf 846773498580123812) (lf 8412724202890844700724) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14430134467) (lf 125352782151780) (lf 14430134467) (lf 14430134467)) (node (lf 2007229) (lf 8191093040436098662420) (lf 2007229) (lf 2007229))) (node (node (lf 10256632915856606773254) (lf 16643981323) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578662) (lf 136351656640566) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956382669815962) (lf 1130496975025029142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277089) (lf 111061412429856) (lf 3277089) (lf 3277089))) (node (node (lf 4228128799) (lf 9150503880653881835548) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 8265060184905422045248) (lf 14161584323) (lf 14161584323)) (node (lf 7047258211) (lf 16443064362) (lf 7047258211) (lf 7047258211)) (node (lf 3408215) (lf 130854635290686) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122437) (lf 954862082686615563) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 8264961099116549947444) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082885) (lf 981901275455766612) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056439) (lf 9127378952) (lf 2056439) (lf 2056439))) (node (node (lf 14027071633) (lf 112159515033676) (lf 14027071633) (lf 14027071633)) (node (lf 11879702699) (lf 963870381587251254) (lf 11879702699) (lf 11879702699)) (node (lf 14832803989) (lf 1130493675550572552) (lf 14832803989) (lf 14832803989)) (node (lf 3252619) (lf 8560289130689348747284) (lf 3252619) (lf 3252619))) (node (node (lf 10805747849) (lf 7527082315773431414812) (lf 10805747849) (lf 10805747849)) (node (lf 12953559197) (lf 963882476215304250) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701911) (lf 16845586458) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178801) (lf 122056797306916) (lf 3178801) (lf 3178801))) (node (node (lf 14966579351) (lf 8412724189696705167388) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 8265123235300205346880) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616135) (lf 1130534360165761072) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539297) (lf 15570960488) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 8781532989073698357310) (lf 548869)) (node (lf 53328528793629) (lf 8486529180390187106332) (lf 53328528793629) (lf 53328528793629)) (node (lf 125907571875973) (lf 8412724209487914467392) (lf 125907571875973) (lf 125907571875973)) (node (lf 108203214782563847118798918) (lf 2056262) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 352267) (lf 981883684142137396) (lf 352267) (lf 352267)) (node (lf 10847144912192639614982) (lf 918833285130829876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793849485) (lf 125358553464916) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056403) (lf 130851011411976) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 1026937272333533268) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 100062672142390) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470535) (lf 16845438984) (lf 52232641470535) (lf 52232641470535)) (node (lf 3350935) (lf 936836693489877014) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 8486313007608072929308) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 112157300195386) (lf 1564735) (lf 1564735)) (node (lf 69825364418591) (lf 1130514567479771162) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375413) (lf 1071946878650204196) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3473785) (lf 127557308317766) (lf 1597575)) (node (lf 10805813393) (lf 810742499382820908) (lf 10805813393) (lf 10805813393)) (node (lf 98531217785703672605851654) (lf 8265096218100487585864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257893) (lf 1130534361105285182) (lf 15638257893) (lf 15638257893))) (node (node (lf 112710479093893) (lf 963870384875814966) (lf 112710479093893) (lf 112710479093893)) (node (lf 90067113590792198824411146) (lf 105565196386356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 9150621006130030886998) (lf 14027448523) (lf 14027448523)) (node (lf 8523800663) (lf 87970325725196) (lf 8523800663) (lf 8523800663))) (node (node (lf 46731190509587) (lf 1035947770391609434) (lf 46731190509587) (lf 46731190509587)) (node (lf 3691421747) (lf 900819989488533558) (lf 3691421747) (lf 3691421747)) (node (lf 16711868617) (lf 137998104838156) (lf 16711868617) (lf 16711868617)) (node (lf 3326221) (lf 87971265249306) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 981870486714007580) (lf 1286173) (lf 1286173)) (node (lf 105565935550638) (lf 1035947767908483130) (lf 105565935550638) (lf 105565935550638)) (node (lf 193520556818464) (lf 1130525562998865952) (lf 193520556818464) (lf 193520556818464)) (node (lf 3350935) (lf 114362363183142) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 136348502523915) (lf 2483200005) (lf 2483200005)) (node (lf 11476967587) (lf 8265060173910305767468) (lf 11476967587) (lf 11476967587)) (node (lf 15638077641) (lf 13422805064) (lf 15638077641) (lf 15638077641)) (node (lf 876589) (lf 1130525565817438282) (lf 876589) (lf 876589))) (node (node (lf 1302673) (lf 7114014727) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 8043744285419708792884) (lf 3288703013) (lf 3288703013)) (node (lf 1728595) (lf 125359358771296) (lf 1728595) (lf 1728595)) (node (lf 16712130793) (lf 7231979437793722482700) (lf 16712130793) (lf 16712130793))) (node (node (lf 12147990677) (lf 15436144742) (lf 12147990677) (lf 12147990677)) (node (lf 169328347742228) (lf 123157516910646) (lf 169328347742228) (lf 169328347742228)) (node (lf 1558297154224275482) (lf 137998641709076) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 882790194058133530) (lf 3162395) (lf 3162395))) (node (node (lf 121506840682637) (lf 9150449837458353291292) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027620231151792) (lf 8456585274) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6913040483) (lf 2056230) (lf 6913040483) (lf 6913040483)) (node (lf 3244363) (lf 8781505956480817807402) (lf 3244363) (lf 3244363)))) (node (node (node (lf 188423) (lf 864785695783780396) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 126455380754476) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410282221763) (lf 1035940072937799756) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407076245678) (lf 87970057289736) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288473613) (lf 954873081225707592) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 125356405981236) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 15436071014) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640382) (lf 13959856148) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12282159251) (lf 7527046286976412385308) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161174) (lf 981890277923356730) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305037) (lf 1130511268676403222) (lf 15101305037) (lf 15101305037)) (node (lf 3309861) (lf 936853186835628064) (lf 3309861) (lf 3309861))) (node (node (lf 4228112407) (lf 8486457122796149047324) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 9150503900445091135552) (lf 1613893) (lf 1613893)) (node (lf 13134550210374361710628) (lf 1130514568553513002) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440987) (lf 127556503011396) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3309935) (lf 999913479236993086) (lf 286739)) (node (lf 53330676293661) (lf 1035913683316555804) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 8486529200181396406336) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365787996386) (lf 2056400) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1400971) (lf 1026919680415924276) (lf 1400971) (lf 1400971)) (node (lf 15637815461) (lf 1026919677798334516) (lf 15637815461) (lf 15637815461)) (node (lf 121509793800333) (lf 14227947604) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 936856483759947784) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 1117009264881107028) (lf 5570256915) (lf 5570256915)) (node (lf 1369129474381430828) (lf 7379562420672666271798) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12618104422856248672278) (lf 137997836664840) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3383707) (lf 104463671476246) (lf 3383707) (lf 3383707))) (node (node (lf 50031738740763) (lf 819740897981153308) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356211759) (lf 1008922871206674490) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195727) (lf 1130493677161185312) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522869) (lf 13153894438) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3219847) (lf 8781695136252470034526) (lf 1335443)) (node (lf 123708011454621) (lf 864785690750566444) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259987013) (lf 117661166649416) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 138002669535300) (lf 15638241481) (lf 15638241481))) (node (node (lf 7526974222789667537028) (lf 100064618856502) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 783720904639398026) (lf 109963242962996) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 14362329174) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 9395552268) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 119855223881739) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 918834387998048310) (lf 3959873587) (lf 3959873587)) (node (lf 1843413) (lf 16845471756) (lf 1843413) (lf 1843413)) (node (lf 3260687) (lf 738675005982015514) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 10469457948) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015575691422) (lf 123152416636986) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321425) (lf 1130500274499485732) (lf 15101321425) (lf 15101321425)) (node (lf 3522881) (lf 1044946171204288550) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 900805696441352220) (lf 10000343173) (lf 10000343173)) (node (lf 15235113123) (lf 954857686116761644) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249731208) (lf 117661435084876) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 138004682899566) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 136348770959418) (lf 1433739) (lf 1433739)) (node (lf 103915728511147) (lf 963869284760207412) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107619411) (lf 15033253984) (lf 6107619411) (lf 6107619411)) (node (lf 2105595) (lf 936831195797438484) (lf 2105595) (lf 2105595))) (node (node (lf 14295670933) (lf 1117019160754192486) (lf 14295670933) (lf 14295670933)) (node (lf 1098981675319574676) (lf 125356540198966) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 122610245066907) (lf 1103489670777962516) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391773) (lf 10737729568) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615939732) (lf 109961632350236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620096835744) (lf 7527172407557188288576) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15504023779) (lf 16844898342) (lf 15504023779) (lf 15504023779)) (node (lf 3375445) (lf 13960085552) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1237127) (lf 11543830572) (lf 1237127) (lf 1237127)) (node (lf 12148056197) (lf 136350985551916) (lf 12148056197) (lf 12148056197)) (node (lf 981897982156300426) (lf 13691240524) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 679987) (lf 114358336405512) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 13422878792) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 136351522422836) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 16644030584) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17248821441) (lf 936856484565254164) (lf 17248821441) (lf 17248821441))) (node (node (lf 118209782210711) (lf 774704904928591900) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576050203) (lf 105560230330426) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 1130525562327777302) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 1071971071261786144) (lf 3260711) (lf 3260711))) (node (node (lf 10805829783) (lf 8412679153700431380508) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 954868681233039424) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099005867797004484) (lf 16443113520) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3318163) (lf 14898937926) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 114362363199556) (lf 1106053)) (node (lf 10625756967207516225564) (lf 85770363551772) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8412670170696942895236) (lf 126456722931776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135255904018658) (lf 16846225512) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 80999653353768227677749252) (lf 12080021515) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15570698404) (lf 7379562419573154644020) (lf 15570698404) (lf 15570698404)) (node (lf 990906280989720716) (lf 1117009264277127252) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007253) (lf 999913475613114376) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 1008923970718318603) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 8265006136212335362102) (lf 106114751783085) (lf 106114751783085)) (node (lf 16577716439) (lf 1130525561388253192) (lf 16577716439) (lf 16577716439)) (node (lf 3260681) (lf 13959872534) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897410068490) (lf 8412535038512355262492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 1117009263874179130) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708973774) (lf 16442982432) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3359035) (lf 14898937894) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 8265006124671624773776) (lf 11543199788) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1477237857281687620) (lf 123158724870216) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7449960491) (lf 138002265882694) (lf 7449960491) (lf 7449960491))) (node (node (lf 647185) (lf 116557292929082) (lf 647185) (lf 647185)) (node (lf 95668988559498) (lf 112162266251316) (lf 95668988559498) (lf 95668988559498)) (node (lf 123709085556937) (lf 125358956118106) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 96766418878476) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981059645083369476) (lf 15033171979) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282388643) (lf 8043744286519220420662) (lf 12282388643) (lf 12282388643)) (node (lf 1843401) (lf 1130514566540247052) (lf 1843401) (lf 1843401)) (node (lf 3277077) (lf 93468823470106) (lf 3277077) (lf 3277077))) (node (node (lf 1279039888305586188) (lf 7527136358968959959068) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926223028256) (lf 1035953265466703930) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101305041) (lf 1103489671851704356) (lf 15101305041) (lf 15101305041)) (node (lf 3211591) (lf 1071978764487606310) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 981870486713761799) (lf 11074117765) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 119858310889516) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979639883) (lf 1008918473831350348) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324303) (lf 76974940848136) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695879) (lf 12886007872) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 119858847760436) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 126459138850916) (lf 14295916739) (lf 14295916739)) (node (lf 2105565) (lf 936836693355659284) (lf 2105565) (lf 2105565))) (node (node (lf 117110136283269) (lf 1138794) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 1035927978309894198) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1130491477466808342) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 104464342564896) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 8486421093999130017820) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 900825487046672448) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 138004279394342) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 111063425695806) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205138888510980100) (lf 900818890580885556) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229502117) (lf 7822239241346715402292) (lf 125906229502117) (lf 125906229502117)) (node (lf 5167996997) (lf 8265123246295321624660) (lf 5167996997) (lf 5167996997)) (node (lf 2007267) (lf 96766150443016) (lf 2007267) (lf 2007267))) (node (node (lf 11879456905) (lf 954875280248963148) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 900819985864540214) (lf 4228243495) (lf 4228243495)) (node (lf 14295916693) (lf 1130485978969063432) (lf 14295916693) (lf 14295916693)) (node (lf 3195139) (lf 8191264177221939052564) (lf 3195139) (lf 3195139))) (node (node (lf 10805764233) (lf 810733698726395932) (lf 10805764233) (lf 10805764233)) (node (lf 1414162721943142426) (lf 13422362682) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701915) (lf 137999044362266) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 104464611000356) (lf 3195179) (lf 3195179))) (node (node (lf 12819095707) (lf 8486484144393913319452) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 8265105220901695832128) (lf 112713432342723) (lf 112713432342723)) (node (lf 1099005867796758692) (lf 1130514568956166192) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3440993) (lf 127556905664586) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 8781695121958818873412) (lf 1597573)) (node (lf 10805829789) (lf 7527082324569524437036) (lf 10805829789) (lf 10805829789)) (node (lf 56630151028807) (lf 136352327729216) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 138001460543550) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95118293082253) (lf 864791193073483830) (lf 95118293082253) (lf 95118293082253)) (node (lf 127555161325704) (lf 8043645206227906461748) (lf 127555161325704) (lf 127555161325704)) (node (lf 7449731147) (lf 8486529212276024311894) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 8191020978444014092300) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 1117010364392734806) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 105565330604086) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150857) (lf 1130485979237498892) (lf 14430150857) (lf 14430150857)) (node (lf 3195149) (lf 936856484699471894) (lf 3195149) (lf 3195149))) (node (node (lf 8043492070650799079562) (lf 819740902544556060) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251527134608588390430) (lf 117654858416186) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1008928926440472734) (lf 1130511269347491872) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3506491) (lf 104458302767142) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 6644080675) (lf 8412580083304722071596) (lf 6644080675) (lf 6644080675)) (node (lf 128107132035269) (lf 9150611991234194735176) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030076604459) (lf 134705744511046) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647199) (lf 119852807700491) (lf 647199) (lf 647199)) (node (lf 3288703019) (lf 8265096207105371308084) (lf 3288703019) (lf 3288703019)) (node (lf 941365585509941392) (lf 14630600794) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 206716307161192) (lf 13959790604) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 99516339626131) (lf 15301927012) (lf 99516339626131) (lf 99516339626131)) (node (lf 29140480991253) (lf 8486484158687564480566) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 1130534357749841932) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 111061009776666) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186389) (lf 8412580074508629049372) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197744817) (lf 126450951569466) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821409) (lf 1130534359360454692) (lf 17248821409) (lf 17248821409)) (node (lf 3342663) (lf 13960036394) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 10469212167) (lf 13221798021) (lf 13221798021)) (node (lf 11611185315) (lf 123156845821996) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385855918090) (lf 125358016593996) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040902830) (lf 82472499068936) (lf 16040902830) (lf 16040902830))) (node (node (lf 7600842271574581133446) (lf 1116998270033264704) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 792728653582860428) (lf 123157382692916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 136354743648356) (lf 14430134419) (lf 14430134419)) (node (lf 1810621) (lf 9932423188) (lf 1810621) (lf 1810621))) (node (node (lf 10256777031044682629126) (lf 16644137080) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512784544503578646) (lf 12214845494) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 1130500273559961622) (lf 15101305051) (lf 15101305051)) (node (lf 3178789) (lf 13959954464) (lf 3178789) (lf 3178789))) (node (node (lf 6375612447) (lf 918820094346887196) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 8412634137495366893632) (lf 15235326147) (lf 15235326147)) (node (lf 6778806309) (lf 16845717546) (lf 6778806309) (lf 6778806309)) (node (lf 3424599) (lf 13153910852) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1187977) (lf 954862086377865268) (lf 1187977) (lf 1187977)) (node (lf 30239724199971) (lf 100067638165556) (lf 30239724199971) (lf 30239724199971)) (node (lf 121510062301387) (lf 123159530176596) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023651) (lf 111059801817096) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 13690830859) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 981884780365168694) (lf 12819243183) (lf 12819243183)) (node (lf 14295802005) (lf 137997836402696) (lf 14295802005) (lf 14295802005)) (node (lf 3260675) (lf 84672461881366) (lf 3260675) (lf 3260675))) (node (node (lf 1319061) (lf 7822230220953321111580) (lf 1319061) (lf 1319061)) (node (lf 12685058221) (lf 981896874993221690) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701903) (lf 1130507970409906202) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211569) (lf 127554355527716) (lf 3211569) (lf 3211569))) (node (node (lf 14966841503) (lf 8486511165991677591580) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 8412697187890150195264) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 16443228222) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391845) (lf 15973613678) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p33161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x128c8798d01089237a2879c039231201dc142871100261bd43da84268dfb07ec8718429223210b433e86850c2e386c6f882ef0dfa45e48799165857a299a879d1731a4e34d467991690946462237ec0eb01ce459c6794429885a19f4342861703f6438c6f88e1b22de45fc89991870dfa44c421446fd8dfa417625390f28dfb0bbc36687070dfa03b40758cfb19f2344482e863f19711c1e24f84a31c6d1bf68b986cd0e0e373c6c28e3722d218fc3b68bbf19721bf40c791808e0f1c1c8b4877123121c0c68887bd22c91c1e3668d771ba218fc1eb8bbf1972109c0c787bf01821c1c39951898ed21dc437a87030e221ef40035187a2fe022c8b98e1b1be20bbc6e08de51a02128c0758de901ea461406e90f31bce0f5c21387b50f7a1bd438187110ee201dc0028284a30b07ec8718d79226601bc1d780df06ae12a41448deb0eda07948c1c6fd23031cb4060517f81160c0c15982d3052945f606087290e5a1bd437e87110f72001e0038076a2df10b48b9867d0d0a185c0fd90e31c3637c417786cd22de45e44a48ce319762f046738657088a45c41818d791bca378c0c783d30182109c396917b903a1ee28b8c1fb21c60eac1d783b106ae0c4c3be86f50e521da4060828922e145e62168449085145de3b887ef0f7910a6043917305de10a46e991690eda1bf43968e3b1b12392c25181e5018145d63c28310a2e701a40358dce88530bbc2145171831e35da214c6cd1ba638ec8b484a3085145be8b38df088531dc438187bd084e10a41eb85051c8a12b42d0516d850a45ae11c82b6a2d30904142516781da11240c18da4a2cb0f5c21350f381161b348795163821244e689c876ea2c31b4c36786890cfa0da41e783a6a2bf0f5c285842aa2bb150c65f515b805e0ada8acc1bb1b29455e117859ca2ab413c6fc5153894637d2871c08d21c545462d9859ca26f021c15e80e7226d453e2518e3ca29b01cc001815ca29718fc70551498e3e1dfe417877ea28f129c06f5145961228b41518b58a28744fc060513ba27603028a0c81d0e7d44fe39f913d903a1cb289dc72f227341ac0ae47858e061e12003c007084d44de17790e1226b019c0358d68a26702140438d78a26303ac68a512f905a1cea896c067007a03a4895c0730182437686e8710a25320343a651278da61b3c06380f121a144961ab83b120e1448e17f831b0755448617580690182438439683b10dfa0e9c3b68357050543a636690e11c9e4364874511f83c205720ddc1bb220941c61869071050544764168768a23720bc3a451198da6445e17082e5011e0c0c889511585ca444e12382b6a2231204727510f905a1ed2886c82f0e55442e0f882ff077a0eaa884c757042943fe084806721fd441e10980c121ba1d5a882c6cd220702340d05101875e0bfc1e750d78d1219f4037836921ad43fe394872b0e5a1bd437c86fd0eae1d2439f8215032615cc0af50fd83ee433287dc28321f31d04406876ea1ef057403990f58e7620b43884735905e1cd2875c08f21d543ce240846ea0d3024483450f18e86090414190ef8e061dc2404c831101143b63b880c10e061cc2871c6cd21c543ae18182b2a1d3413c72950e7811a438a872c2410505438e08c81a4a1c30c3486fc0c10efa43764168728a1b7015405650d98942390a86bc0d301aa0eba86ac0c721a703241d750d1879e0eaa867d0410d7d43363669045811a06921d4c69d20890e9e1d480d9074d1e5606d83aa8e1b1c343ca50cb8686424e849879681430df42b780a0a19313b4863c7d70d861c2e3858828a18b1c3c84b50c38d3a42dc387c70f106543061b9866f0a8d42fe0b58368a17b1a7c30f86bea17706340d850b98fae0ca4385878d068542de34e86e8a117422c3cb50b5868642ce410878990621e22858c8210d8542ae34c90aa8e13208c38487ab07691c3e387881f0d8542be26484eca15b1aac210850ca1570cc41a750a983fe0eac06e859ea14f048c1a150a590661c3c3c38342a14719bc1a150a18d3a1b0a84fc2490069427610785a6a1371eb438587f90b4d42662658546a12f1aa43744791906a1e423c5c78b076e1c243d550959066424e41a8786a1230c9c1a1508f8ac61b8240bc8170ce11f4e41287d2a11b1f3c3f1c8350fc5422e41a881ea1131c243c9835ea10f14343e787db906a1f6a842c8250f15028611680a103a1420e1be86e0855f0c0c15750818ad61024248507f8b4a131641188250fed12ee25d80cb098941f634a85eea0f71aa41c8835ca0f313242755077803600c420950758d320de41a65073862241c63b4882d0ef941be1bd86e0a0db1eec835c80d0e81092e06880d700690926124824b0d2141a62568472a0cf12c406f5065822e1392831c56709254186254905f83e6166282ec53f209e414282dc567092d416606280d3046d415e2da90558952130a829c0d9046d170618086648b7317042dc86e0a0a334442a18d168b371a6413885f688d702441ed846a8b2f166c06d8596a09f07cc2da84a90b3911ae23e84a708d5413613d82670069412e2b783830dc141262b786e08fff20c43ff50478ace1b82822c6c120871b9c820c81f207f20d4419503d8d421b0a81dc6a30d8540e626b84d9006940de81b864704e22bb281bc26d04e2289281ac32f07120dc2819c573099e1512818c421086d) (ReplayFast.packedGroup 6 0x1f2404791e092b345141c382b912b2474c8718d790f92478611c82b48f930ae43668d79011e0ad4159801d0066091c06480dd05ce0bf418284731aea35dc6bd8d8d1b0e0b1403482830112127c690877101621fbc23a87c908ba0f546c0848b1b11477e21a803f00ed45166be914523bb0e5c6765145870e438c15c86890cfa0d9c8a251db83da06ea8ecc78f0f6220ac36151d78d12475633e836ca3a71a2433e836d16b547460fd8368a1c707d487141bd811a1b340de51cf811a1b3401c803b1a6235340dec113037a068a8e6c30723970bfc18750d183ee438c344867d06160c3c18390d0a3930cbc1cb8372a38f0c1c8e2c4ab0cc520ce41a8833216d470e6bc863f1b0d41468288cf8a37712c4331513186161b4c367830f060e44c41d383af03e20f3a898d0eb06160c3c18390d70d1219f41ab836903f60eac1d890e3226646fc8b991bb01c202dc07391c30cc6034425784ab096244c46e98d391b12392c7228e3b21ca013405883d70a861dc423a87ef0f92116a8e1cd291bd2022c8e0c4ab01bd46fe17482eb1b8146ee871830d0f0220743b69173226646ec14491bd8bf2197a8ddd1731aee198c24c84b121c207946ea51b98942373a8dbc0ef22dd436e08990fc9a87031c06690da9a3b46dc6a18d1d035234826a1c1af0356350a8dbcd451ae606b469151b581b6198a8d9c15d021204146a151b185524666060910d0eed45868b091991a5146be01c8072a243023c18182b3056e0ae411c9120a35b1b34237919f08ea46ae01c8098a3530904302828aa32301a487291910511469e40e876ca34b05746ae51a381d6039c6795161858a0af46d651578eb644de40e87148e0701a48c946f980ce030489f816488531b3489b430f9c3637c418786f90e0610a46e851378a0a142c2d08dd48853373c2518d5b0d1219f41b49161074e07c486f83b101ba0c0c8ab8dc1226e10a26b3d05d1ba51c0e1878e1b1be20bbc36686890cfa01a41b49161074e437c06780dd0606468c239803107a20f6c87e91a51ad2359c6ae84a30c0a45a43b887030f7a109c218818319ed46961d88ddf1c0e35f425181e1226e34bc82e8e0ea3471be47054797906a1e5a720c5ff0c0a39028d0c0db075d467e366809108de34d42408e3aa33b128c6e7519b81da03ac67d51498682435685986c08eff1ddc3bf83108df30c3c6b1830f22c2437c06e81f10cfa1a241b483a70df207840f486cd1afa452470946f9861e458486f8303019e19f43448369074e0ec40f890d51b8e386c24f80891be20bbc3668ddf226e34bc0dd8d7d0212383c8278e130a861be407581831a0d1be612080692242030415c82bb0e5636cc37c80570e9202b40d38192a3330aec6925193807601ca8abc6cd03c207a46bb8dd52293455c88250b5a16a1b0286fc6890cfa07c4868c369075d0c3e868830e94b337443028e36861f0c3c6e34a39a292026a37ac82f0e3d194e86f83108853374c82e8d26861f386c0fd90e308520c3c8ca91932266386c302824100d237c41778e372336194c15487750eee1bd437c877d0ed643941ab83a707620c3407391988ca7386c3028df10d9a194c3288e3b20ba446469a8a591472039c0c79120a337386c3028df1057a466669a905d1c75465e1ab90e4861f07ec87184291c360c3c8cacd7722bb18146c2430f9c36464c31f849f03f6438c89984291be20bbc187915d1baa45cc6e785fd07ae375c15f919706221df437a87c3232a11828cbc6cd01da36448278dd2a2bb1b348ae51958e521dd415482ab047a063c6d580c1052203ac67f430f9c36464c0fd90e3226637c415f824100d218fc17782a90eea1ddc37a86f90efa1dac8728357074e0ec418751938852386c6e091918c0a37928c7c0f5231b015c056517f8dfa45ba868c08f06060acc15b917f04be0a5c0fd86d30d9e0a4416e8177060643428c5c08700d209048b482a90ed645c64178776a27b44f43b65165845e0f3a879c06922d110a66f88429057e43cc214808722e607ec8718e1b1be20bbc8b28d77048245a43b586f90eee0aa431f8d8720ba36228b2c42922ca43cc04391730cfa1a1430b8e1b1be2462c8c68e45011607ec87182ef0d9a459c6718cbb1782339c37e80ab0cae44c423780dd22e1462e21490f322e619f4342861703f6438c70d8df105de41748c691670dfa462a8c6c63f19c5462e6e88d1122d203ac83951658cfa1a1430b8a66a1e710a48b9867d0d0a185c0fd90e31c3637c4177911902f243cc8b280871a4e3484691916901da076487650f38946459469a4429a2e619f4342861703f6438c70d8df105de1b340bd917f1b82379468084a301d610a4694803921e610c46f48de308d6379c0bc8d291af244cc36986d10d9a07446c981ab230e283c22a89f6a30f07640d580c101324616394882d0e3910a6214817b22fe34046f2808b230e10c46f48de301ea122c02c80b0885337c40bd917f1a0203ac70d8de509463704214917303f6438c17786d30da2446416e826d0116461c02b84311bd2378c07a848b230a106405780dd09fe12f42de81cea2ff023c18182b322fe44628bcc0e7058a0c428b7c08b009a02b24c3c96d130e095450351678d9a32ec5e0818d14211bf636986d102ee05cc0e74429a2e6386c6f882ef085a10a488c90eb0dfa34a46e08de501ce)) (q (ReplayFast.packedGroup 6 0x485601c803b1a4e06f46a351df80ca477a8e7c2fb1bd922c605c9214914310c421340b983da07e40fb90e303ae036403280b91162355c6b28d6f01d20bdc91888a1246e0304396881d0eda036406690e5050645ac6ae48a1a1c607dc4588d6505ee07b46ab80e901721a2433e836d030e068403286d30d9e0f2c6af83b3114247da458c1ed00e222c48e780e9233636528e7c0b903ae473c920c2f721ed44e606c80cd21ca0a0c8b58d92a1ef01948a687ef0ee20a0c007800521ed22c605c81f903ae03640668065239e0bdc89c88b1229a1fbc3b890e5050645ac6f5514d80ca1c643a1914ca273473c17b80b903da075c06c806501d2038c69181bd243a35146c9810522724392458d1cf05ee02e40eb80db01b20194458880d0e5e1dbc1418289001617e4060866721b3129486c48b1a39e02e487181f70d1219f41b688b1247a49045af513da27a0a22920c1ed01b60364371923a91631d743a091cf0172438c0fb86890cfa0db40f680db01b21b345a1923f0dc622c491dc6631b51473e05c90e303ee1a2433e836d03da07e40eb80cd00ca1b348e78d9b1c4a03a403987110e2a1c5c416881d101a1cec3ad923d02ba058c5a181030afa48ea91fc6cd16860e3457f523d8eba1d040eb80cd00ca1b340ae8163020615cc91dc1a3034e085291cc0c1073e1cbc40687a4a46b364c1668d8e9163075c06680650d9a05741098103246902e605c8187034207b40fb90e300ca1b4c3678d571aca03a417b9239079648bc1d991f711620e5c47151f7a1c607b46ab81f71aca0ecc0fc8d6f2462075c06c90e1057225646ae82a323ee2dd291cd0e32472347c01c81f91ade48c40fb8d6505ee07b46ab80e903ae019406c9237225548e687181f91ade48c40fb8d6505ee07b46ab80e903ae019406c923701821ca44168711037a464c6a05237810e020c6ae921d1a3d48c62508d68817307b40fb80d9019a0194366835b239e366c07480730e221c4c416882f0e521cec38f923101720bac1788df31bc2256490e82b7057234c40178097246b069c0d1523183ee07e471281d700ca48c46a6810502be142c70f5233893a0302918c1f703da366c07481f91c4a075c06d80cd00ca1b340de81131a62068c04181a70182127425091ad1c4148be6f9835b1abd48b617f9144a45745043a55229963a2dba886c0150182443437b522783f60d92912cdaf1bb6023c8895221a4423632166c2470599488e06e84c2a4430dbc6f6521f85fa37023dfc7a70f7d487604582d10565467624c919d1bb2486e1808662a30b4614060521981d2038c6c891db1a4d485e08381051aee48568718d5aa3671b348d9815d011a040c0d152139bb60dbc6f95211a3f60ee2697c1a703560b5c69742cd811e0b3415a520fa2ae084a906c6850cfa184a905d1370e414826084815ca40f133c2b98546a40b07dc901c2ff0755480604382a6a3e747cc06051ff871a0ed23ccc8310f31463603280e903b6084c0ae91410eb51dee406877a8e4b1fbc39242d7811603cc16b918ca3fb442c6bd51fb90461eaa8fcc7ef0e0147de87180db03f2198c6b786e31ae1437606090dd00e947d600d804d03aa068a8f9c80d0e5d1c2e38587d6a3e313142d351d78d3a1b02898c8370fcb20c43f24823904a208a88ccd7f21c63592868d10b22312d6e8718d7c8fa31f843fd883c8f9320c43e8477586520d0a0d0c6cd0f922d6c86891311afa438c8eb8df31aca019c3ba8d9b01da076c0d080d901b607e471291f11bc20adc0198dc908e60bac7108089093a194a8f8d1f10cc6389a8f8c4a523e1068687191d71aca1dd46cd81db00ce37cc89886d30da21b340d281a1005e00c408981d523e637848fa91f71c4e47c424c849f08e638828f8c2e9010e03b4060872b105e1ddc8f851f78cc612ac71151f59be6378417480dd061237248f3918aa3e7438c6b281db01da019c3668959056e02ac06e82e7060a11bc7138e210112127c3294775a262475c8718d6500ce37cc36681ed034a06840dd802f0062044c0d38d311a9a020c0738041012e1c7c38e882f105a1cac3ba91f3056e0374173830508e6389c710849f1c46030482781e91c4947ce69880831be6378417491f1855209046e451ef856e37828ebd0e30da61b3c8f791d7078e47928f7c6890cfa0db458ec3b1163a47bc5e34a6d8d1219f41b24a41946a29b41c68a40a3cb2c745b751318da6023c04582e110d9449e03490e5050645ac6bc50d196b6473418790d1236a0eaa868cb5b0f9243446bd91312232022c18791cd0da61b3c86b9127079e07c406f8c1d895636225adc7c90d1219f48f28bc523e235fc8f9838d19d92c7658e8389072e307258ecb5b071a2c728f9cc1b063629a28f8d0e3178a1a2433e836723e20c6c53691f3145547c6344867d06ce2f148f88b1d183a47ce1cb8e00a3e31a2433e8367178a38041c6838916b547be1c88b06a3db42cc1a047c98f922f128f5c2ad0ef220743b691e9a2d2479e2fc865ca1a343446f847c98d1219f43e491e59afa438c1b491d2a3c71a9c2be86e88f931f2470051e186520d028eece21093e389a4acc08d12b1474e8e6914583ee0eba3e4d1dd0f91256615a82b3005e036486647c9a28a0e1c15c86d30d1219f43678959071a1f2404690e306ce2c741e383190566377a3e4c2b91af2) (ReplayFast.packedGroup 6 0x128c6d04afd806e371c3928d6706b6056c344867d070e0db458a806501d643fc57e8d2f161a394a697c35b1a5e2c52586c08505ee43a46f5836f161a350c58350e983ae036c06c80cd0d9a0adc1598033057211cc870849f1c8d2bf603282f706b603ac87f8b15010a02e40eb80d9019a2bf458090e90dc6129491c50e9a1d2488415c82b2962b0bdc05c81d701b603640668b15224e1db440e87a3073e1b8c3318d8c9b670364580836f244a377c1668db296031b345808afe9acf359c700516385f2019407580c10e5220b43be8312a1ff036c06c86629acf03640ad803721be36626a3c2b71b251c9601b815b017203643928d471afe437c6b94d478e4a0ec46a38e00902b20c440a86709a8f371c01b815b01b6036486f83a706ae2bf417c923a95fb01940eb916322711c966e3803702b602e40eb86890cfa0e1c17b835b06da48fc58e8afd162a34bc3928dfb01d643da6a1c1d701b603646a182890ee21fbc39880c10cae48da6a1c0db01b2351a392c35b05ee075c06d80d900ca1c945868d430fde1dc41448d478bf219443338e529a8701943a192088e4b021417b80d9019a01941b7818d1bd60adc159921d04720ae469d828301c600e404b87250ee134be1ad82f703e604240eb80650d9a36942d785970a0a05943a0880d0ede44e258acd8b03e635ca57ec35b247e056c33e86870ae22c54697838d0b02147457e4d2f817234bc2858d849a5f15c40ad867d0d0e147459d4b15870e056c05c8571040248fc580838d031a087c4cf4b01961a15dc1118b0091631b3491f838907222eb21c7c6cd162a30141cb8b66806f00dc1c78dc70d9e22c41ab83a70da6080c1e781ff01d202e40eb80651afa384c0848d2f1b661c54388882d0e76057c2858e069a5f02e46be808501d2075c06d80cd00ca0b346978ddf042643fc178875d0182203424e84a10e4646b4705471580ca46fa1c7c03701d202e40eb8065071e1c549258d431afe37cc0849209231a1cec0d381ab105a46ac698871100ea0b5c01e8db49a87075c1c7871501d2490238ac38f0406056c05c8201006e03a40eb80d900ca35dc6e4810924121c548c6873f1a4e069c0d4881d1a8e1e8c6a18d671b820bcc1cdc36f07350e3e1c78dc69acf0ae4032921d05a6370c6d582ed007a0c3403991370f011c5605c8d77010a00dc07481d701b2033403281ab04261c543ae836f101a370439182b3057200e404b4715821202146b38190871f0d6c700403787620e3c1ab83a71b8e0d6c91891ef1c4646ac05c8d7f02120214101815b040203a40eb80db019a0194366803700ea1c4441686f30e7600540af83d10a0a11cc2cb8e210b461c5201bc0c7019a00dc01c803f1a62493c70e4715817235fc04280e903ae019403a87110e2a20b440e86f30eb6005410a83d524a238728f7c0d9019a08e412091eea35710b471191ab1c3a10c470f51ab817235fc08480850406056c10080e903ae036c0638065249a057c39d882d0e3a1d5c92882150b4612f423a848b235634c2928c0c7019a06a40d58d4d1a620154927c48b015d493636685050b5e165a918c0b906ae0e9c1ad8d7f0212080c0ad820101d2075c03286cd034e48c410a875b103a1cfc0af85050b2e49262d78e22a4631b4c3688203017207441ab83a706b635fc084815b0402075c06d80c700ca1b342d185970a0a057c39d882d0e2246bc2168e1f08623874711848b097946be074807b80ca01ea6b3c6cd0e961d2440e882f0e7e1d640af82150a0a168c2cb438f81d202e40eb8065071e22c46bb808524121cec3a0882d101a1c443978d67018246bc90bcdab237f00f403951af81d2031c066806500e600dc01c8d2705ae02b46e182d3237d467601c92309acf46e46ea81ff1b920ecc8ce8dc2916303a405c81d7249622c46bd91af1aea0b346b38d78a35f03a405c81d701b60364032823b21ee453417c87ef1b1a1dc492448b183ae492c45880e900ca482439d882d0e22485c8d78d2aa49703a417590f6a42f01940eb92090e8220343b7873b105a1c4407480db01b2485c87b807305f2001401e921924930a1c91ec5f90ccd48c60d58096a43337b41668dbea42f075c0748d6785e243da1c7c38f0da61b4410180b903a222c603281d71162482439d882d0e221d04406876f01d2075c06d80d900ca43dc03982eb05e20be4002803d244a0a1c90e85f90cce37b2458c0e90172075c06c90f705d60bc46bd921d1af10e3e36986d1040602e40e881a701d2056c0eb80651aee021408492090e821cfc406881d0e5e1d2c0c88193071e359c6e8438f810a075c344867d0a8637540ff836d1b922c741c58457018102e60eb80db01b2033436686890cfa438c0fb81f903da02e4458838f06da48646e48dd51b2248549188dc112b20adc15c802f0066068c23981a71ba2022490b83b3247e370c91e921d101a349c3918096a42f485490c8213231a1d7490b880d1a8e1c8c0de80971a4d491e032912aa48b0bcc1748df2a487348c0de8d44a46f198c729438f817207e46ea80b903da07dc0eb80db01b2033403286cd243237246c891b9242a48c46e08959056e0ae40178033034611cc0d38dd101120e3c417871f012e349c90e8dc307660bb4870438f8e561d64060838f042548c605c9215237207dc6e4921903ae019404382f32255))) (q (q (ReplayFast.packedGroup 6 0x214366923708de417423e847307a2437491d80650cba17e48c185831b9d460e03284a1230648e291dc0eb01c634aa91cc0650f721db4213843122d2373286ec1e5010a01948938de51bc6038c01c84a121b948de182830105ce03740328de71bee37440758582967b03ac25086011679160e120865d0bf216142c18bca9c5f48d418082e701ba033c2a186cd1c8a11cc1ed91e71c5d437621890dc9c5f07940428df91c7638bc07584a1162b10c458a51efa3ce161205cc08f056e009405c517d857a228205cc6d3011e0acc15b80df048e47ba010ce13031a063c0428065004248d41738301060e0c144718de1017237cc0718039057a461404b4d2f804e037a010c5430d9a0dbc8be80250042009c06a80d7056e34ba91ac5431c1648c62578662a44b0c1c331517d8a860dbc8be8de5239e38da8f7c0f505c9473e0478305056e00cc36684af08e5461e2fc8584a2fb0dbc2a1818d031e021401b80650d9a12848be918701fa12ac8d58de7224e024423780e30072037c23a809905ce46128c3c543006e1b443668e45012212bc237847307b6125c07880df060a37a28bec4a10a86021403286cd22fa12ac8d58de71b26449c048846f01d200e423a9187237f0b9c33151ab895646761828662a2fb150c36886cd1c8a0244257846f08e600cc1ed84970126449c18282b6a2c716f4261515d9ca6142c6b8514f9a76417472548e39c4a388c698854311c5449e6f58d291bd2150c82e8de68e671ccc06042ab8c7e2ed415550e99ade150c6b54e27903a1bea6a3cd471bc20bd47134db39b2606a46a44dad80ca057a6cfc1a1238636326b3c63f08c1351e17991ce9a8700fc21880749a5f11cc6f342ab8556193422e4bb585e60dbc0088013032e11641564b3d88662c56032917c8e0f1c1c721849b1c9128be39480c091c7417471048a187660dbc517403781b6036433180368e4b09042c2445f81b2033411c82411a8d02e62508e1e806f00dc0fd80b9073b0e7417c82fb1b910e766ec82f71c4d02e605c8e1a844334fc82e8e4e81731c9401b81fb044202e41ce8dd51c4a362c22f8deb06de453c22f8deb048202e46c5808503ae036c06680650d9a0304395872d105e20743bb87b9055a18fc72384731c7a0f441ed8605114238c222fc0b91b1602140eb80db01b2033403286cd056e00cc11c84731c8e127c2c286051c790e76392803703de07ec0eb80650da61b3436784a5162a0f2c1ce88e3010a0304396881d0f72117c59e8d911b9237446e186e317692cf659e86cf0da607ec0f783cb01b203343668239047647bc15b92250dc6364c6f38bb58766150c6024b3d894a075c032808501821cb440e876d0d9e1b4c0fd81ef07961614141860506ae387c3718b3d176a368c2a188b0967b1b8c5da83b3167a22c25dac085094a1b346029163167b150c6fb48e38d9e1b4c01b81fb03de0f2c25280b903ae35dc6bf8d731af61b8c1d988e322c50e7601b81fb03de2c5425280b903ae021c1ce8d771afe35cc6bd83b322c52c5625287250172075c06d80cd00ca1b3458a81a11aee2cf489991c3018211cc39691951b0a0f441ed881d1b021ee44504b3d8172075c06c80cd00ca0adc90e82391a42020c8ae8584962b1294392803703de075c032808501821ca44168711073a2c5438a9234962b129439281d700ca0214060872d103a1ee41ce845f0e5220b4388871d006e07ec06c80cd162a2ed43718b3d0a86379c159921d0572467469b4bb5810a03640668de10566487415c919d1a612cf6392803703de379405c80d90da61b44366921d059a07444fd81ab0e2a349258ac4a50e4a075c032808501821cb440e87b9073a117c395882f0f8a00dc0fd86850cfa185c58a8dd10a860f5c31a8460962b12940eb8065010a0304396881d0eda0364066860522da2c063668de11bce1b8c2a18cbc88bf036c06c80cd00ca1b34239803307a20f6c15b8de31b822bf46f2439d894a1c940eb8065010a0304396881d0eda1ee4395882f0f8a1ddc394882d0e3a00dc0f781fb01b6033436686850cfa117c23784730c2e11d41e8839d07b641745808b3d162a34d40d591ac967b02146e68d27007e06ac04c4b1580ca2c363029168960301946c88da11b3e2bf630288a0873b00dc0f78da5044200dc0f786cf0da2170c06680db03f612940eb8065010a0304395882f0eee1f14397880d0f4a117c394882d0e3a388c371836f073a2f0c5da820f235a18146e9445f810a12943d18dc923de38842a1863f08bd1e8e371836f0c6e2f1a392c03703de07ec11080b901b21b3407480eb01c635cc6cd8da71b5236546918da5243a41746c98da306de18fc2a18ba88b0b43b41424037806e358a22fc2a90c9a117a1cfc6850cfa185c5df4221806e07f46b140378d1219f40ad80371b8e1c946b3838706b60db458a8afd0b0a038c697838702b602e41008e1302120d6c17b80db01b203340328b0106de0e7c14482830bf208e411d8667056e48946d68ded1a521b8c16b822116450e7e0eb86cd0ee21db43f7881d0e861e8c0b2839f0afa16041c78225167916161ad8b150212021417b838702b602e40eb8065161a08047098db304760a0c3b8876d0fde207439887430f4603040b28585073d2c360eb835b05ee2c5404280db01b201940f991390ee21fbc39880c12476) (ReplayFast.packedGroup 6 0x1b3404e8091095a11bc239847500660f6c0c58db9239e0adc15a82fd057208847218df51c5600fc8cf8a39242d08862518e350442350c01f920b013536e604886cd095a11cc1ed80370b3a11bc1c381870da61b443678de51bc6128c2188ded1bd24174918904f096e34a40e883011b260f2c0d58ddb076626d20c5c6cd006e12b42d08505012211cc1ed83d100660e1c032818b239e0adc1ce82fd01821ca4396882d103a1c443dc8d431b720194212842b086218146e6418b895a062a04ec021224e1c1c04e418b806e1b34718859c813b47ac17d81e3004247bc04e818b0042078c04282fb00ca03046dcc08f0e5220b43be87111bea485c15c82b5048e1c546dc521785f61b3418683b31b7736848278e3a83170bec04281e300ca0304396881d0eda1ca441687110316374452c8285000a01ca0c5c08500ca030401b86cd0316349406e859d1a6b16bc6e94d25811e1ca4416871100ca0adc123921683170f5c047806501821cb440e87b9006e1b34302842b0a0a168406e82b70472161204ec08f010a019406082fd059a114c15982b7057208e404e8e370e5620bc37b8729105a1c7404280651b7234d401e818a813b021403280c10e5620bc37b8729105a1c74692803d1796374469383d701392f2e0328bca9a4b1cac41786f70e5220b438e808500ca36ec69283d70072027604e8096a3df0bec04281e300ca0304396881d0f72379c6e08de5006e019436683d70c0a10ac2828de9095216828f5c021224e00dc3668e4f0952472e2d7859ca35b1ca441687110e2a4862893ce1d229e46b489350f786b643da8d6d16722db37948d58e3aa2cf126c717514f85da0bdc6e151278962078c042806501821cb440e87b90eda449c6f2914f060a48f28a7c0651b9e3794047830522d9449e366803709621684282859d00ca38bc1eb842b0bf2199c1828e318b5e37a2717cde72356391270ec4b1243534be084835b0df12f2e3028584800f2f2c04281e3000d2f2e071914e800f2f2c7298e3d09460bd403280c10e5220b4388872d103a1ee47298e3d094601946ea8605000d2f2e3668e3d086238c42358e4a962b17f45df4afd9baa394c342867d1c7a238e30b87a38c0a2efa229c2fd243900860108e128317444404b8453013b062c00a4021813a1e8c0108b1517962bf407580e311c60bfc7174afd80421e8c04e8b151796024436680dd08e60f6c1e882e721b20794042806501821cb440e87b92396008470d80651c3e372457e8e1c97970dbc5e58e1a962b1e8c01b8b151a5e03a407580e311c638bc6dfc80f22163692697c09d00422c546978dbf21b202140f28e1b05ea0194060872d103a1db4586830f1b9136fe1878e1e9a5f008486c808503ca027458a8e1b05ea0194060872d103a1db43d18037101e34bc71d480f81221b344074d2f85ea00dc0328dd31c46090430283af06ae0a2a58ac0210f4602740f2808506de2c545e5c6e317952c5658a80e304412c566ec824105e61b3404890d900ca0304394872b105a20bc3888777054e2c546fe8d43057a0f6c69f848508e12c563668091006e393c407c4a701fe34bc239409d8042027470d87a3012243640f280850d9a377c40780dd05ce0c0c17e84731c3e37246f983db0c0a03ac58a8e1c901f377c0108e1b0f4636fc40782f91b8d203e3668091056e00cc238847508e6129c15982b90cfa1a1430b90d903ca021403280c10e5220b438e91111a7202ac8b3865b9ba6181471d409d8f460244366880f01ba11cc01982e70cb60bf415a809d01d638be91d905d1bf1027615c80210d9a1e8c048847307b611bc86c81e5010a01940608729105a1c446a186e3224e41745e5808500ca0304394882d0e3a0244366846f08ea063404e91ad1a4e181471751278da2125c05591eb1435350e0328e431a8638d232dc0211bda196c0719126901f1e8c4078dbf812200dc07080eb01c6449c15b802501be129c6fc921d1a71203e0108387073a1b343d1809121b20794042806501821ca4416871d1b7e1b8c32d82b3056e00cc2398471094e203c8f5c18d1795444601c809a901f11d415c806501821ca4416871d013a34e40558a1a8cb71b8c01090d9010a07941c3839d00ca030439887ef101e37946e086050cb536fe04880850d9a37b415982b7057200cc12384711b7e11d4888803d013634fa3d1c5430f4647ac2a191ef1bce00842c151ef8042436404281e50f460b9c032854305fa37dc0758e49060638843718a591c5f030439887ef101e196a3d1c0210a8639247178de705ea43640f2808500ca1e8c06080e901d6368c6fb910b23de38823d1c0210a8639247178de705ea00dc396881d0eda160c71083af06ae1e8c6e851ef86de1b8c86ece490d0a19f486e4e2f8042150c72490d903ca021471780eb01c637dc90e8d36a3d7473471050dd8c2e29645e14e2f80ca023c15b8dd104720be452c85848f47019487245838f463922010c08500ca1b3401085831c5e024425791cf08e638f46f583db1c6200fc2188e4b20ba34ec071923105ce0c046fd8dd5057a09041538077226e1de2717c583004202140328e471c5e12ac86e82e706020c1c1828dfb1baa38946f580eb0482078c8f7845723d547be255918380ca47ba86ed1c51c5f392c2c1ce2f246a0c1418082e701ba033c2a181e50042)) (q (ReplayFast.packedGroup 6 0x1cac4178749031237cc0f18df9004202148d59213032e041c0849248a4ab0dbc1ad8afe86270e341895253810a0194060872d103a1db401090e105060d5c45852518482460a927c67d0d0a185c3668df31b8637f46fd924d8dc6181465e51e7810a37048f39216a49737ec2858d5e99771b346618cbf0ca232ea5c6cb8d1c3549266af81751a9549066df8e3ca43348646f291ef1c3e38f490fc6cd06de1b8c5d651ef9c8647ae2558e3aa27b12c42558e4a9acf18fc71b4007804202147298deb000e359c7234e0787ee113a6b3c3d71acd2e6e3668bad174a15f45cd49298a16057a493c1e303ca38920c4c0370312249c24c921b05fe386c2518e3b101e1c1a493c18905fe00dc86b80210d9a44f44938dd301fe203c90d80df1ba2386c04789290c7e3702493ce07227a062417f803721ae008436686850cfa486c70d86170c0a383c49380ff01bd44f689e8e06a35b442c6cc513d8312442c89e81d91b3144f689e8e1b1b8e00dc0c482ff075e0d5c042806505f218146d0513d8956383a6d0d13d0181088617890e48313062401082212436387c498ce1b1b921b34342867d126108860c48e231b92008436686850cfa12ac70f861722d6386a0c4c021031212646d0921b044236fe3668499006e36fa110c6cd093200dc2ce84a3044136866d090d91ca6128c8f54da18932486a0c4c1891b42078c0428065006e486c1ce80c10e5a20743dc8a391a6a1b346df4a398d9a00dc51c4da180421b34342867d095212c40c592191ba624c630b916a8313008401b86cd0312486c6d08dd51ba6376437180ff175a24b449880df06de487a6d0c1e3010a01940c4921b073a03041ce80210d9a1a1433e861723d636848b5c60519753686395882f0eee008404286cd235a0dbc1208da1175106260c4839d23de078c042806501821cbc40687ed00421b34342867d0c2e45ac6ea8dd31bb2162e371858b197a10842fe8c35088e375a8b5c1e3010a0194060872d103a1db406e80d100421b349208605174e32f41b783970dc637ac8b5828aa483078c0428065018200843668e531c9e46b4253858306de18ec5d4418981ba078c0108085006e019425784ab1c8a392c6e98e3b07ae0bdc060872b0e5a20bc40e87490f7246f48af842b1ada14140c4523f905e1f1291bc08f05fa037a237c09108dd485e03280c10e5220b43888077000a16120c4c1790311162e371858aa3df00848f5c6cd1c7a390c6e6c6e3198536ee6e084531a4d36ce69884531bc1062606b86890cfa06241b281708313078c06e80d1010a00bc0818111056e065c0c9836f1b6502760f18021010a00441eb819706de38ba010c037004202740c480e101d203ac071818f22aa485c17f910b011636942549126831306243668021006e36ec6dfc59d0b5e38ea6cdce1b060e00dc1d586cd0da61b3c82783ce91c7030489f815e831306246dd809d0042021403288e31c36128c69a8b8d0f72207439680c103b20c3c0c7c6cd031d238e01086cd006e36ec2ce809d244a49220c7ce23209e366a0c4cdbb013a0084042803700ca486c70d84a3246e34d43dc881d0e5a03040ec8189031e368c6cd87b585fe36fa0c7c6cd209e442c71141899b76486c70d84a3010a00dc91b8065004234d43dc881d0e5a03040c4818f03b21ed4416871d030e1b4c36886cd08a247bc8f580930072026422a88e3135a413c0e84d358d9a00dc2ce8d3507a20f5c6e6923d8d9a48e60488472a46f0b9c17a82f9073a37046e9808f01fe449e86b80de9a6b128c36680370b4214142ce80650856181469a4dbb804212a47074b8d85de0be46e14b85970e2e343288b84813b0084366809d01d2449c6dd523586b6487631f8b06a43312a471d51278042027407480e3242e03ac8aa91eb06de00dc36691270b3a47bc82e85b31b49449e01084ad224d485e3668d39209e348a8f7c6cd0d0a19f490d86171c6a413c6d18da91b2218fc3d14e359c8a38d472751558d9a45546ca51eb8d9a467c8278d9308a6348a8cfcd3908a637a28c3cded08a634fa893c09d01c603ac01084a90962062c7228df91a72114c6f4836f1c6b18fc47142ab8e921ddc3e282aa91c71a1433e88e31ba5368632382a6813b008404e86678d9a12b401b859d0b5e383a04ec0210cce2ed471b8021013a199c5da836f08ae12646d0921b0e0d36861c386d30d9a1b3c71d8df5209e36841e58e3187662dba5dac6cd006e12642ce849b1b99199e04e82f303c6021403280c10e5620bc3a487770f8a199c5da82ab1c6d2ed63338021176a0274179808503c6373c12091831c8538ae03291869a5f078c0428d2e976b12c47214667813a0bcc04281e300ca0304395882f0f8a1ddc3a48021006e1b3433382ab176a16746e6c5af1c892ed604e82f3010a078c03280c10e5620bc3a487770f8a199c155802109523912392ca590e490aae1b782f303c602141554a3984421672333ca391c160274179808503c60194060872d103a1ee4395882f0eee1d241508387004200dc3668bb50316199c2d083090a0a479c2154a39804228e470e8e4894730274179808503c60194060872d103a1ee4395882f0eee1d2401080370d9a2ed40c586670b3a0c041104667806e0194366818b0b421674282842b0bf2199c110c5af1c9d062e25484b11c9d02760f18021010a) (q (ReplayFast.packedGroup 6 0x69401782b71bca18fc71b880f1c7534de06e80d1000e068401b86cd0952062c2568d891c8a069431f802f056e37a25e5c67d0cce1a1430b80dd000e00dc3438bcb101e393c6c48dd31c96181487186e31ada147469ac50b19512f2e00380210cce0e7406e80d1034200dc36686890cfa2f2c87181a506da00bc08182b71a6203a40718b0d175218fc6d181bb1a6d2c3633e86850c2e37ac59e8b0c9797126406e80d1000e06846c68d771b0e470c0448453056e348411c80e3179534c624c8007034201940c4808701821cb440e873f1a4a18fc6e88bad1ad534960328d71175a37620c4c49901ba034403281891b823574044835b018244fc8d24cb9800e36125dac63f1ab92eb61ad815c975336a40dd8d3e967b37b43028dc0961b37b46e08d5d14db1b8c1ad8b5694730bdc6e046678efa199c71148c1811a44140d280230226230406f466786021df449386670cc5249e003803701d2038c6d28d3903763622333c0070962008424c80d10cce0bcc043877d006e019436680c10e521cb4416881d0e221cfc51c8d89227a438c0d289271ad928e6003803700ca1b346c281a50226464c6a84927820624a2333c77d0ccd230607980fb03a922c688787108efb12ac90d40b9800e00dc3668d7f1bc2023405c4667a4362304180800701a212bc25886670efa062401082f711612306071919e9163022424c8301000e0194060872d103a1ee46c4913d237a438c8af8d6c8efb001c01b86cd1b0a02e46f24667800e00dc3668d77017237020c4c007006e1b346c38de70173456c0d2402183ce07ac6b790e31b15001e01b800701c203ac01080b9247637e4045830f060e12ac89340b98042001c07491ac8043199c010800701d6038c05c81890efa34c470d905d1c4218fc3e2cdc91c361b34342867d0c2e387c3028cb88efb0084333836f01721b345d68ba90d0a19f430b8ba70ca2386a333c00701d6199c05c80e922aa00849278df48ccf001c07180b9230e008405c86850cfa185c65d41898d9a1a1433e8df91c46393c8cf836f17522eb43288617174d02e670784ab2436001c075802103ca37ca003c18901720c3c05c80070932489205cc0b91c3e00840c481e58da61b3c53683c7071d02e63be81e50172001c24c80370d9a128433391cb1c49199e00384a109360624010836f0f8a199c5da47c585421b4c3668e4720ba0b8469d82bd14651df671d80070936128472286671c9507960c481e51be90e3e458838e83cb001c0c4849b094237dc3338dfa8173001c24c80b921b2079423584a32481162e1d9838e88d700dc36691cb1ca5079600390d91c9e392c2518dbe832f454c6fe40b9800e02746f08de50942459c6dc8dea813b12648ce40078312001c1878007060e02748e28dd2813b492404e82e9006e001c18383af06ae021403290e50ee21fbc39880c103ca44f4331409da492001c18391c7006e0ebc1ab83ab076201946f4808f21d60adc6e982b904720bac8384007924e0214032809d073a0304394872b105a20bc3888749000e02e470f8927010a00841b781970007000c189c06500e502e60038e1f000e373c0038927010a019404e839d01821ca4416877d24920084366846b0172390c66186cd0ca20c4c5d4446b800e379205cc08f01821ca4416877d1b4216141ab823911620ad415c830c800f249c0428065013a0e74060872d103a1db4395882f0eee1d24394882d0e2249240108de3000e02e41b78dc9161a386a05cc67d0d0a185c01080850d9a2ea45d688c1032e06545d3800f020e069c32882a71aaa350c15c82bd00ba34fc07a80ac800f02741ce89272492021403280071b92378470d808f0c0a161411c82b50572194a003c021013a378c33e86850c2e249c0428065073a0304397880d0fda1cb440e87b90d9a001c6ec8dc1017234d42c58dd48173037469240078042062404e8de30cfa1a1430b8927010a01941ce80c10e5a20743b68037000e38bc05c80c90cfa1a1430b8021197600846f1808500ca0304395882f0f8a1ca4416871124921b3451c8d431ca611ac59e8e491caa0f5c21f92589c5f1b346f691910c0a2e9c1cb8cbc800f008404e8de30cfa1a1430b8927010a01941ce80c10e5620bc3e2924901a2037425484a7000e0adc92982b2800f37b400386051601378e33e86850c2e1b346e9916b1c9d02764938189010a02748f58de3248a38bc8b692511b9145b6042806501821cac41787770e9247ac92480210d9a0dbc4608197032a003c0d382a705720af415d9183231d38be49380850312378c922809d23d649446e94de3924e02748b6492783c607640c78926813b02746f18189248a4924010808500ca1b34060872b105e1d243bb8e2f1b920dbc4608197032a003c0d382a705720af415d918f9a4e463c6d54e2f8e5a20743b684ab00ca47a26f1c18900421b4c36686890cfa1b3c711836f06ca0f1c4588b66813b008404280650d9a495c25591ab237e37840f180c123ce1cac2168431105e378c3a487c508d602743318e2f0192496622d8475097d495e9248dd31bd2388c17b808f060a0adc15981e324a708e415c9252a4930624924830f249206248e38df8a49306246fa81891be6078c0428065249237f417d80c10e5a20743dc80211bfa37e492784a91a6949260c48df303c60214032914f0182) (ReplayFast.packedGroup 6 0x44920b2c007004234e41838c1d0cc501de0b28077004200dc07481890f6a230203bc165012200dc36680b900ee0694018847301ba12642578b8d085101de0b280b90042001c6bb8d7b05d601dc18746678efa36220b2c0210d1219f40b2818921c62304235c3692459062607580e90042001c8fe8d7282cb008401b86890cfa059417383af0312438c1b44165817200841878165093248940104165804205948e684298d9a023401b81a5020600bc88281a721c6008403283ab075e437c15b83b106ae2f2c04380c10e521cb4416881d0eae1cfc109815d1aad059605c8021000e35ec6c38d7702ca127424f8d8b1b3636220b2c0071b0e0224010803700ca0304890872d1a7235e440e83070eda465c1d740b98042001c01b86890cfa0bfc1d78b5b06d10086003803700ca1b3433380211afe446404690e3034a23040178031020610a471084731c3e037424c84af094e12b405c82b71a8e389404381e902ca0302214c0211b92001c0109119085207a40ed818f831e3892214c667004237cc00391191afe1b340468037034a044c6a688c10e061c44416873b0e520bac044810300ca03040af8499093a14142d08e2482cb0194396881d0e7e35b44948e4a80431b340b28007006e10a401084ad0b42146449344298cce453c00384291bea36146e780eb21c636e2214c66702ca453c03b86cd012200dc344867d0d0e10a487181a506da00c423984a7095a35b46e98e4f1c9614741ad86e30a162cea214d14f00ee001c0328d8d1af635dc8ca84a301d610a491e83db1b0210c490b918900160a12214c007094e362203bc007006e019425791cf247a00c41ed90cd1b0235ec6c28d771af200fc21880eb00ee1c44416876923d105962148cb921c605940f38d6882cb199c0b28429073a32e446090e31a8605941ce8667085232e404690e311821b3401b81a5005e040c38c8919101e127424f846b1c9d203e4ac80890d9a023401b81a502062304871806501821cb440e873f175202244074ba980ca357c5d68dc292331b340468037034a040c8718d351a491ee65da8d708e4b37dc6ed863f1bf910a6003818921c610a40108d37124d10a63338165073a0624366808d006e0694081802f21c6230438c895302ca0e743338189011a438c46086cd006e069401781030e321c1c032891901821cb440e873f08520594333839d0312438c48c86cd011a00dc0d281030d1219f41b688c10e0e1c943dc8959101f0ae440749198d0e19f428e86850c2e02247248d6b1c8e29642858918901f019432947b99bee48bc6af924b01121be2392c189011a438c46086cd006e069401781030e321c1c03287b9161a2ea404387248e33037415b8d308313001c6be41658312355487189270cce06246aa808d21c600dc46086cd034a044c33183050206453c0328d410b4214140b28dc11ab63744043815f0e761d04416880d0e221cbc40780c082cb062432e81890d9a00dc6a085a10a0a199c6aa808d21c623040d281130cc60c14081914f00ca17e46b39169010e09043b88e2b0fde1c643a1880f1ad60d6c0b2480f8d1219f41b68667000e068436986cd0d9e115c407838f209e0f2a6a0c667031235544608663060a453c0328d411b8248546ea8087237244aa6a0c6670312355487188c10cc60c148a78d670cba3504120808700ca17e47159169093a1dc46b787ef06b645326dcd0f71ad1359e87b8d5c9aab001c6c38007233a35466bc863b0341350e6e88d41a1ee35aa493c007006e1b340f381dd004245446ab48c1806e03a4075915924751ee61eb849b0112453c366808d006e069408190e300ca0304394872b0e5a20b4417881d0e221bdc39f876d0f722304214cd5b0852057a460c6cd011a00dc0d281130206438c0328241002a00ec6a0835b21c91ee6366808d006e06940898d490e0637020c4c0dd01a21b3401b86670f72069401782b70226040c8718007096200842558927093201948a78189010e0304394882d0e22203e4938dd30e06354a3dcc0071839199e00381a1006e1b3433387b91afe386c04681a50062203c31f8e2108e6129c711480f8f7202e417e8de08f73203c00380370d9a1ee4460809108e6361401881a491831ee4333839d101e001c0d080370d9a32e404690e3034a230408182fd1a4a359c8718de71aba079c69a4d2580ca35c46f68dd903ce0d6c8788d249a7f1dbc8724d358d9a023401b81a50206438c00381a100ca022424f863f1b8235741ad815d0e82203439780c101d2038c6c981bb1a512ea600380210d9a023401b81a50206438c0328ded1ca6349404390d90e8220343978ba901811ee640786cd006e1ee44a9c5a10a4a16723dcc67d0cce1a1430b839d101e001c01b80650d9a008469a809108e600c41e883db219a36046c68d8b232a10c425186e3084e254c3dc881d0e5a0304071892720ba348269ac67d0cce1a1430b839d101e001c0d080370d121a1c3838d3f21c623041b6851d05fa2c340438d430c7e29647238d6b0dc634d26a1c6cd011a00dc0d2810321c6001c0108d7122ba37641ad86f9175303a40718ba89a7f19f43428617000e00dc6c48d8d1aee362c69c80ff0dc6181404782fd12a2037a460c6d30da21b344604d39800e367a5e5cd5d231a364a407c0071a6e037406881a1006e1b345e591ef1b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x196e32d836f02ca1b4c36881d1076603b44508b6f13420af422b8d1d1a5e05cc68f465b800e33ec8be8cf28433078c04286cd1bb634a46c981ab01ce0ecc10c89c313761d7422b91f28b071cbc0604479817a079601b81e4888306546fd41658d9a2d9c51983b3057a348a04ac165030602546e0836f017a370c36986cd0d9e0f2c6c883b316ce150c2208dd4812b05940c18094832b150c0f24095817a05948a786cd012a0654220c4b112a50656077806903c602146f4836f048210a4395882f0e921ddc15382b922de06240d381950322042487444299bf2369472580ed24650626077917e812b1b3c36980bd07961b4436686890cfa124c0e880950962168428c836d0851025636982e10da21b3436785c31bd20dbc7258543134e2dfc5d28b67146602541078d22817b001c0c480cd01b2031c06d81d7017a35fc6c38cf91aee022403482f70b06367c6c682cd08a60acc24f8d751a420ae4021844108e603940c18d728883001c67c847508f236046c48441097d160e06d921a88531b442498de906de1ed40c7c6cd160e2bfc22a8af8817b380433e818901b6486c34286170d1202f46e88e4914b21cdc06d921b1c92296433e86850c2e1b4c36886cd03de07f472386e321ba32f41b7818d1bce284c22981d0817b062406d921b073a19f434286170e0e45cc04281d701b2033436986d10d121cec1b680bd03e610a40c782a1059a114c15982b703a20ae411c85830cb6373c6ad8d911b7636ac1eb81090356010c07280150ed2025a32dc35b1ad2355c68f860501ca16122c1c0070cb6160c6e78cff0bfa0a4c6eb45838cb6160c1498e408cb71b345828b3f031a26622c1c0071a1e33cc67d8605035626620c7c67d0d0a185c0c7865b05261bf46e78dc11bae0dbc31f8b14885319f43428617000e1b4c36886cd1a3637646b88e4305260d6c72a8601160a2cfc910818d08a607444cc40bd8d1219f439d836d0312036c90d80d9019a160c40780bd052610a4159473b8cfa062436986890d9e07bc0fe8365079200dc1c7473786da35ac1ad8b548dfb0d6c3d1836f1ab9196e39d839f86de48720c7c0071a020dbc37e40bd817a37aa0c4cd7d073e0a840c48db3059a36d40218dc900d21f148ee8e1b1c4202141ce808f05fa0adc11c8e1f07ae181432d8d650212078400a86f7105e1cac3db80c122be03940c7465b800e05ec68441898f8a0e7c04782fd056e009422986d10d121a1433e861703120db439b89270926196c6e88d6b1c9229641ad8b530c8a2caa32dc6d108a6124c33e86850c2e393c32d87b59b8e0d6c6b6465b8cb61b3459f8b5308aa2caa39bc6890cfa06241b687c50d0a185c39b8dd11ad6392452c8a6d1c8d1cde1cf808f05fa0adc01282b30f8a230433e829303121a241b684298e6e10a43da47378cfa1a1430b86cd0e6e37646e78dd51bae150c2fe8b3e8e6f1a1c33e851d0d9a1cdc59f8b371c82457472147378a86394c720873691830594493880e83130e7c04782fd056e00944608927031124a64cf898f071a2642493c0ff123312a406f48c18f8a05ec407c67d0d0a185c00386cd19fe346c6879051249a345a3e2c77d1b121df4711877d073e05940bd8e451c3a19f4344836d0efa023c17e82b31c96150c3dac31b071d1da6713872088e7461404d44298a8643a41ad8dd4873f380433e84730d0a185c3b48d9f0d1210a41b6836f073e37446b58e4914b20d6c582439f8ed211cc6cf86890cfa10a41b685830f6a12a41cf47b58d9a254a3d1c35b1ad235c43dc87a2873f0dbc37e87b51ba60d6c6b48d710f7218141cf47b58cfa1a1430b8b07160a18fc6ec8e430c020a4c72a46fd800e33fc67b92351a35160e37e85828ed311cc344867d08520db46f08de71b8235741ad873b9bda1a1433e8de50c2e2cf439bc63516a511ce2398d511b0d11ce21484730d1219f41b68e1d0b06380470e921b0efa0dbc0c186870cfa147436886cf0b861cec39b8e448e771b3457f8b9b1baa0d6c6b747378a8644f22c1c6890cfa0db400386cd19fe33dc684905124a911ce344867d06da37846f38dc11aba0d6c6ae86cd0cfa1a1c70e8de50a3a37ac2858543166d10a66ef84291b3e160c23947038632037a239c4730d9a1cdc7108e1f1262150c3818e248e6f19f4342861706de1cdc6e88e371c9218145e047378d9a1bf4381c5190b411bf61b786fd0c7e2f1c3718afc8dfb19f434286171c86394c2a182930e05160e6ef842908e6160c2548e450cfa10a43428ddf08e6160c30b84a90e32372470f8e1b0c0a18fc3e28bbf031a1bf4507471986de38d471d458385261c6471085831c8d1c6638c8e251ca60dbc31f8afc8e3319f434286170a86486438187c50c7e386a381c6cd06de487c5d38dd90c023952239c0070d0a19f467f8d091a22346c1b7863f0c2e1e8c68744298efa06260bd8165800e345205ecded0d0a19f46f28617167a2c0205cc0b905e60bc46e440b99472378201bc5431c250086906865e800f02e40038021061e00841839230800f001c05c8021006e0c3a03bc80d0e6d00de010803721c60c1c1d583af21be0ec41ab91bb0d9a023401b81a5020644140d390e300ee02f48c681e91b4d02f66ab81df1add001e05c8077016602f40108007006e01946bb8d7b02ca023c8758303056e0ae41d583af0472) (ReplayFast.packedGroup 6 0x2240c381a1229e0e3c22b845908aa0e740f3842901b2031c05e8d951b22363c1ad845f22721dc43f787310e0203040739243020a0a9a05ec1e7229e438c89a80bd037a0e7c07683b30182438439482b9105a45bc3ab81a7042502f605e816508a60ecc8b090e088a734ac6d78ddb0582010c2394429a1c644d48a7839d011a1b340d28103022610a46c88d8f1a8a0d6c11d80470506110600a91f90ee110a6366808d034a044c88281a703ce453c8719135073e03b41d99106873f44d46e18d4b1b5e48bc11d90fb06110e768718d571abe35640ee80ed0766438415c82bb12b235720ddc089030e068487180070da61a2433e86cf1a12340c67b81b905da019c0f383cb233633ec1ce83b312b20ae41b690e108ae162a0dcc08903da44140dc81a70376438c00386cd1a0633dc8d18cf319ea0bb403381e700820e7c04b871f105e1cac0608d15093a413c68b439f800e0ae415e89591a010e7604490e3000e340c8cd8cf719f6019c0f383b3073a33d4082839f03f2345c24e80c10e521cb4416881d0eae1cfc10d815d02be0d5c2b9838e873f001c8718cf700ce02243669105034e084c3ad875d103a203439f872f02be03042828499093a168468b439d800e340468186d3037a33cc17082bd0c7629021cdc089018237e40768da4861304140ae418b831637aa155c08d03f2249a153c047002902e605c818304310a161428d628433001c68340b99c02025487186890cfa0db404686d30da21b3410c80b908a60bf415b802f034606040ea418f854e0e3a05cc6cf012a438c344867d06da0aac36983c9073a063c05c42cda296386a0c7c219051a020470580f70612438c89a81870342023436986d10d9a1ee40c781e7050a371c1cd81d501560c8c06c80dd034a130c08185af059a05721cdc1e721c644d488291b303f20b363a0880d1a7e0b32184c6d3037a044c17190cd01b20c8a027c04f011a1b4c36886cd23e90b365868de4831f0e3c3dc8455031e0d6c6e0863f1bb10aae04a90e30d1219f41b6821906020a4c01040b98da61b3c1e4809521c61a2433e836d0172382c1c790e3226a061c0d086d108aa377c6b181e7050a063c24981bd1b8e43943b887ef0e8605740828d52854f11546b1818f050b0d6c6e3418f831e2c4210cc1870342438c04680070d9a33fc6888cfb19ee01a417b808903ba0d6c10c8d1b093e18fc6808959059a114c17e82b7057233f4679802f01ca010c23990cd08aa07e45a186e31a2d0866003877d1a29065e0b38120832b06040e740bd81da039469540959afa38043668095017a413c707418f831e0e3459740bd88f2382a04ec5431975025604a80bd229e078c04286d30d1219f436783cb013a033406c81951ba237dc7248da300d20ecc07681971c8e07f41b68d6b23ca0d6c57a8b2306de195c10c8de6832b027406c80cd0d9e1b4c05e83cb012a1a2433e819503fa0db41c78285056605941848d911b52355c1ad82a7163a1154155430985721a2433e836d071e453c0f1808506120ecc07691e508ae18d46ec806921c10c26344867d06da370c6fe922f054e2c7432282ab96120e3c0c6838d125202ac59742858d1219f41b686cf0da60f2c8a78285055636446c98da91aae0d6c1cf42ab871e078c04283b301da479422b87b900ce0304397880d0f4a18d40f18dd91bda0d6c1cd42858e4a484c9144195817a0654220418b8c7e394a04ec6cf0da602f41e58095229e078c04286cd013a37446fb8da300d20ecc076818b032e391c4a984990509065e6d18e4903c6021436690d90dc603046028b750e52063441687570425062e6fb8da307661b3c36983cb1bce0dbc5b8409d817a1b3404e8197032a062c4a984a91b490a9e31a91e48317453c366818b12a612a46e9418b81da0ecc0f180850d9a062c24f8953050b01a404780dd04330acc15c90e083171b340c58952832b02f404a8285032a0862142c6cd1b52369c2a18dcc832b0a1436786d3079606541d986850cfa185c71e86050c6a3052142c1951ca5065e36681951bf6065c4a941e580d20a120cbc4a91bf1059604786d3222a0aca04ec6cf0da602f41e580950612027423c819700da059404580ef01be12a438c8de882cb02f404a86cf0da60f2c04e86d105c207440f282a708f21b3c36980bd0796453c36682ab095216742d085a302c90aae05e80950d9e1b4c1e5809d0da2074438c81e58da60b846c98d29076606ac4b286471385065e0038d1b1a0233ec31f836f1c6102768a787251b86376c90981971bfa231c5e38b6f07220aac417876b235237d204ac095013a382a04ac095060a46d204ec6d3017a0254047830505660adc12382e5013a03c401280df0962079204ec095060a023c15982b9017a453c0f18085085237446fb8da300d20ecc076809d21c110a605e8095060a46d4369808f060a0acc15b824705ca08e401282b9229e078c0428007013a10a425880df01de1bf46814429a29e078c042865b0dfa03bc06f84ab22e6374c04281e3229e10a4396881d0eda46f414246fd800e33fc67d919b00d20ecc870465b800e340c07780df095637e204ad0ff01290a9e6c8917d1a4d08660ca8dd4812b382c04a84ab0d9a472c23c41658a0a01a40f180850da61b4417081d104320dbc1208df102ca196c69182bd01ce28d415384572331)) (q (ReplayFast.packedGroup 6 0xde43704b1186620d42586c379069d2c26204839e960f1e6c842877496031ae40b5836695ff15c422c4afd845e0f2257cc7c90afa2bd63fa85a494db174c01a4a5986060eaa520c7f50fee1f2441184ed0cd21b0a51cc5d30ba200d251ac4ed0246075410185aa94671a543704a2f8d421b0c4fbd1fb076d275e0aa8352933319d44b2c12f036925661948376878f0c6c1e34953810a020c498c20f036524a641186c2924f132c2a5491986064512005c0690f7a45ec877918100160792050c56f01420df406f808b03a1231e2b184528ab71824333855a91830164057446f88de48e41ed905a83e707cc07e89189143010403380e511420c24897871c914306bc04b48358ad20752418c03f086220be213882d916201d2412c04d015d207618086618956198240dc59309b610a240cc1f50232067240bc0cb0192198a409c11d033920460f3835b02b9203e0ce9103023e10a23b4c2bb047a1da20e2c1c50dc1203601c81ab0131202e16c86e0900f15b43704805839e15bc05847fb85fe0c8a3fcc3810699063e1ad818f21f20a0a3f8c2570bea1d0a3f7c5bd09751fb61ef841287830f0c1e086e08fd312a43f0c44909851f7e33f839a8faf0cc41a647cd8356084a3e5c06f03f6037a3e2d20b01311f0e18083228f27038c3c947c18ad61b823dcc2ff03fe249a3dac1ff0f491d3611e82a90e9a09623d9c3d308491ec60888170837707ec03781ba8f5f085404c86f50eb11e9e1ef84168f4b0c1c83347a3a2ae08523d0c32906e11e4e01c83128f1f057c3bfd06b0aa90dae078836a8ef70b6c37047778e3244223b8c5af09851db60af922b03251dae1ab86f88493092413e45bf8b7e1b823b4c2e90efe0aa23b3c5ed082d1d8e379855c8ec31d3c390475d83b206a401d80728eab03d424580b08ea743d418943df87be0f74348474fa26e0c4a3a6c71f0ef116e637d85a486d716e4261436386c61a0c1b54749a2ee109a2c2c0690b091d1e0348da08e8301ac8c4473f83b644b205ec2f301790c260ed83088e77076c6d6473781064442398c00720a101e6032807880eb019403a4191810a0642141c0690505026e041809a8553021c1544193810a064a213c06b084d025e041809688bb022422e442580d61092215c06b08550a1e0348286851301a4144415f80ce057a0b0c06702c1058e033816282bb019c0ae445b8112116a04cc0830131118604484608e5f209440b472d904a2012395c8250fbd1ca641287928e4b20c43a74503903a140a38fc81d0ec51c664168a2e88f320b423c4707905a1f0a382c7b10f5d1c063d887a08dff1ec43c746fd8f621d5237dc7fb0ff11bde3fd87e88de71fec3f046cb8ff61f5a33ac7fb0ea519c6408880a8ccf2044403465b90221f022acc8350ab117de3d387f08beb1fbc3b344d3901a134a2f9c80d0fd917c6406875c893f20bc24f45ef905e1eca2c5c82f0ec1157640d86708ab720643384559902619c2269c7cd09a5005638280148aaf1c0400a45558dfe0052281c6fb0029127e37b801488f31bcc00a407381d20194039422180d20882239c10900ce447a157c08f055d11c607e90568163022c058446d8d2a17c21a8c69906a10d4e34c835288d70244236445f812211c215bc08f056d0ac604782b08567023c15942b5811e0ad222cc6cd0aad1156366855888a71b342ad44298d9a15520b8c06f02e102be04580ae815b022c05643cd8d2a17da1e2c6950be50e7e34a85f4873b1a5c281434f8d320d3a1aac69906a90d3634c834c87371a4c365419f811a067a0cec08d0339068e04681a2871f1b342ae402188a200821b7c0071a2d0db60038d10855b001c68742a7800e340a145c00719fd0a160038cf6839b001c67a41cb800e33e20dec0071a1106ee18391c080e7483c03941b9839a1b7c0e541a586fe0b7205ec08703c60dbc05e8190831f078c034835b241106262da9060817b02f415640c18b3a167c26d855a817b1dec3a6409d81fa12fa01bc3cd0db20f12010c04f0d1219f401090e308d500866be804f00420bfc1d7821901b61a1433e80370526198c0604037809e0bfc1d781ff006d008602782ff0d1219f41b481fb0756008418d90ea80430864027867d22161b4c36886850312074405e81a10042387430b8e1b19762f140c68a148043068417f86850cfa0a3414980210c1e386c04e8dd51bd634ec6de8e5105e20b042ff918a831319f434483690312013c0fd9122817b013c33e868906d207ec86b910b05fe1b4c36886cd0d0a074405e8e1d0c2e386c6cf863f1b82364c6948de50356181442e89f7124e115424989d6817b02f43338d9e83171e9c3e540bd809e086417f867d0d0a02f414980210183183c65d8e1a817b150c0c5877d1c9502e64168746812b43b4145404f9c16380404a80b9009e060c0dc404f9c0202540c386890cfa438c1b381a10d9e02e436983c7071e115c10c8089011a44d4142914f017a0a4402780d903ae063c6f881811b32444c07683b321c2030457a872d054620746a4873f0611063e8718d571abe03b48fb404fa1c6061c0d0818f229e0a1489a838f08ae013c04686d30da219d436686890d0a44140d2802f0206044c0ea834f015609f42f7848b1ac6079c0ae913f0735059604180e7058a010c04b40bd8d9e1b4c1e590e3226a1a2433e836d0376) (q (ReplayFast.packedGroup 6 0x3d823b8c42d1ff616dc2dd852f1fca03a40038027002e105c209869508ea122c3708e211e863784760445b9fc616bc7f24385870a1b12122c8210f1242420e6c1cd048a3bca1c2c82104b71f242794245839a3bd42d78e26839b10b406b80c5048a10cc0e68efb0ee23bf20e6c42d039a36bc77341cd885a09142188e3100da0734721806f004e005c22d85af1d9e3b8477785b30b5a16c476b80e903b614bc3b384171db61b842ed803d04761c5438987170b1617c412d8259042a086c19e82b9034e0ec41c2445b9df23bc42de85b71db203a4723847508fa387477b8ed309360f5c6f9853f0852116c27a87c70ece44dc38a8edc9c8f035c06284be9c3b03a423a848b1d3e37860d58e1c848b01b46f08525085a36bc72d4243848a090c2ac4e458d7e156440f4de180da39746f085af1cb537860368de11cb9390e2d185129c8310bc74745138a2610b406b80c5098638da71ec5cf08d9370634c8dc09c77218c10788dc9c6f01b47404e3585ee43da30ac789068d184630a867f0c2138c601380170d2e1a5420b8d4e9c5f00e48954513885a035c062851309863b9a289c17f0a2610b46d9853d09fe388a715ce2b086a10c47f84e2b9fbe10cc7f34e23885a36bc70fcfed1bdb10c47f14513885a37b403780270046005c01285050a46388c21884331c4e38347fd8f951e2e3d7c7f18ffd0a2e144c07481db082e1d9c2ed85e91ef6387c3484e27885a36ba3b3c027002e1d9a712c1c90159388e6d78fec9c43034c6d04e1f807a1c5411d87110e2644bc2c5816304b60d5c19e833a9c3b00e43b0c7610131386e70d8f29035a3aa270dc1af03523a92709c70b20f1202e247880a9c171a743724e018156125a6fec06f00da06126fdc23b1b5921be49f864b10dd37e68f886c49bef0e3485b4df587ae116a6f9c0d3004641126f8d14102c537b606b80d300da1b342ce836e9bd71e241a0486d90da1b12417c013000a20ba6f4c2030309379e01f807507ea17bc3894de5899242b26f1c8e7025e213a6f0c0d701a6167a6edc6b31aed376638a871105021c62418c3d31061375e06b80d30d62167a6eac3911f41374e36680d7018a423c25e4dd19ba23ed47d685fd1f6d37466e890290bfe40aa6e8c6010c0a40ba6e7cfef0c0a40026d9c0d701a614ec295859f1b65373637485b98b7220f26e4c3b51b871c1441f4cf5870633d26e0c381209136fe2b286e09b7b09dc6ddcb71069936e6037833106d11d8e3558763215936d62d287db0fe536ce7fd8daf81ae03142614dad85d616123a0c74103c936ae11d8da985f207926d3c0cb019219926d2c2ef01ce46022a7c54f20890f8e1f186909b47078408481a90ed927de4fb86c49b4306fc5d647ab8fa61eaa6cfc6451659366e634864d14d131963228c64989319146244d998c8a276a37bc79f0dee151a6cac69f0d7d364e35c86909b231bbc8374d8f82d61ae46c54d4b8cd219ac6a54d8d8ad2170a6c5c4db0a39362670d83070cbd18962e786249b0f11b483e805f16fd361619a814306a5101e1c180ab05c10fe61fc8407006936061c883b69aff39ac7c784311f2135ee7c48f930c7e3e6a6bcc6af1aef1bb41cd4d739ae621c26bac08b011e09dc1714d738116023c18d826905bd35c613483549adf022c0468229037135b63ed850e8c4b189483e4d6b858a3ad26b4c3d7221934de06880c30122022c69b4d678efe0c226b2c235079d15762ae86cb09d5358e2b7849291fb193447e4d5f9daa3b440d58e9c90db20843c4877490d321b44344d5da3b20d0a436c64510d9356e13682de9aab0df4045808d1aa935661cb83a89aaf20843c491e09aab15a411781d09aa7186423648fd8c8e23f26a8c4cb09d93516048808d0ac235126a6c78d0d9642ba6a5c4ed1a930d0c6a3c6ff0fb1351626a84529a87022c04782e29a7f0dfc69f487192ae191c4384d4186360b824a1c9430c86255a69fc26905c534e63518d389a77422441c470d8e1a0d7a69cc35f0d861c36386882a962b1a6458a4d378986124a69ac5770a8d34c626d84529a5f08a41e44d2b811602342b4822b03a11cbe3978838982b0dec60a4d2980b202c2165c78905960d1a126c24d049e1a42693c7e51a4b1fd42d34b9b97360e0c0574d2380d208ec23c4d218112127438c4d1f85ee07ac8c04d1d8476095a68dc14b06a9345e0fb819c9a2b07c406f4d118c42310247dc61f0c3630f2419c833103d23b602f87a691cb23b447283ef11f523b61f883eb11d9343e4fb903a9a1344c42a3401583160052683c54308b51bae37586e08323078408481909a07023c18180de9a03047482248e380ce238a67fc5d519fb1adc3484cfb894617f4213411983ea04640b84cf986620e041a74cf7872e431267ac56f01560752679c4b10b8130762648c1c997b15f48f18cbb8b4e32e637d883c983b478c27687d31071305618d83ce980b051c1a74bcb84d20d325e3c14f069d2efe37686e0976b136c22c4bad822606725d4c3e709d52e9e07a84c0974b02ac17244198c5a11b2208c411003e10625cdc0f501612e3602c848516ff0f6c2094b758dfe0d025b8c68d073d2dbe2bb85a696b713243e484ea96a713541ce4b43871a0dd259fc27706a52cf60b58b378d721472597c6b906cd2cae2be85a696470de41388354963b0c9c1c8835e962b) (ReplayFast.packedGroup 6 0x1c8438f82588e6715ac1ce46798cf219cc28e4715899613aa387c7c90fea16aa384c70f0dc9199602086648beb1c2436245bf8d2a1cc2289c1db01da238a22dc6951b210dae04180891d610b4e36284cb11c90a9e2728690801301b40048e231d0109fe0208083020a076c3d180e50e421c748a085030e3209fc0ae4009854e10b406b80c508660b4c07180e9001238ac7fe8ec31ec6122c2de84bc80130b4c07480eb01c60a9c218806d043210b40048fcf1f963adc1b58f5480130b4c07480e3054e10c421680d7018a002425f84c308b6122c6ec445b8b7a3a9a004c42d1c3e0b4c0718ebf08b600240378f17020a03a47af8f951c1a00ec036821901aa03141478f7b0476144c1e0832301560b642df90588a2703140138017082a02c428985db05721ce427dc5f504b1116e0138017091e360a169c00900760c4c1538433001200ec21680d701aa03140378063004a1c4c37a82d31c563e6478d8ffd0e2a16f408284bd08ea11f42458ff71d860f5c04d87af05720ac47e042d38e26116c71182d3001201bc78b8105085a1cd437a803b01a6009c01180170ece104c28984e71d7e04cc39981a709f51d9e069802308ea121475f8099034e06b427dc19d1e810b4e00482a700de3c5c0828f950e261cd4388803b085a018c01380171fea02241eb8d230f5e3dec7df87670bda139c27d84150266069c16984929c4738c438a4df383d2142c0af445b8e2244bc1538431001201bc7f18f11020a388c2de845b1eb2142c39d42a7854e10b47148fec8a2703140138017015e104c0d38df286d7144c06b80c5002e0dac2458b9a9c6b07a40ae4e31885a38a606b80c522c5389e80b8435204d389621a8e28854f0a9c7ad4e1b83ce38d26f9c4e702650a9e1538fec9bc3009c00b85631b0713ec209474f871a16c238ac009024637f2153c06f054e076c78942a7885a035c06284c3054e0024074803b0e9e1c52398c5b70e611d3e3a7875a8e2b168c153800901d2034c0118215034e1c540ce8e1a8e2b06a40d380d3018a008c00b80af0ace122c24087151b06067c0628017015e12042b3806d055a378433c85af085137860628017015e159c3984d8380da0ab46c187308e2b03140d38017015a06a4074803b01a601bc031802305aa0b6c0ce8f491e5e3ce47a38f331e020f5438a81050f5e1c4a3d1c1af0f450b4e062801705a602b23d7c0870482127a3d1c0e501311cce02081ad026519960d787ae854f01b473e4013a0fa0036345839c801310b406b80c50012130c153400b8c020bac076800b085600340098dac854f1e8c71b41cd80da3a447208e98801300243d1806d1cce16f474040099bc21e8c00481cd085a01b40ef82191a0a396473e8e7b09420f4c74085b70cca1ccc72b8731054e07241bf8e428e671c9c06b80c500da018c011808301ca011439982f7097e39e423a8099034e06ac68b8e648ccb01b473e806f1cbe142c25080d701aa1efc21585f90c0a199474347318b761b8223cc42d08f11a1e2b880d701a601bc036802700461a1c33e86cd050a48f4866851d0a161cc44894de18f4601b473547a39be600fc6f08007039a034c7128e270b4616dc2de85bb1eb603a40ef8ee51c0a1b847188e4306fe368415387a31e7a06ac75d4e438046005c29781589c6303a40d387a29c4f389c712cde11fd91e8e3d183129c430b1404d4df380123f7c6f0c431039a002421680d7018a378470f84c30a16149448d45f78b1217dc3a24de180de3c426ecc5bd1eb136be11d8282924b0a8c81a49078e161b12004c42d0a26035c0628027002e241c0048dd9082611d424589251dca3aec261806d1cfa038c10c85bd0b763d6c3708e211bc23cf2492c009085a009c00b8dd9082611f4483806d0432144c0e6857100de249472c8e5f1cfe142c6d785bb0dc238842928e6508aa150c4894925839a00242168dd901ae03140378433124a3c6c2858e25098524966f98433001210b401380171bb2104c23e8417120e01b410c8513039a15c40378daf0b76389437084210a16388478a8eff08aa150c31389249c4b0f9c292853912060e1448f4df3801210b403680d7018a01bc26185bd03093766004842d01ae031427f8dd922c63b526ecc06f00da37a2004c00909fe3b9a004c06d039a10b403780631fda12847738e811e2e3e5421981e90a163ff43b3817f1ef63d7c01e80e906261c44887912f02c61cec00480111bb210aa483c42d004e005c27d8413091237cc4838fec9be701b4013801709f6104c2448e80920f10b4013801709f6104c2b18df3090615bc24486df039a15c4037802308663b9c78b8ff51e823ff40ac850b0a861d9c1a6891311ef1a3c341851c91cb1c2c2754845841e16aa001c4a100c607a4285884501d60bac38c88e30e22000a419c2410b091dc617890f28b6320cc8eb42a7818a005c712402180da008415345ad8d4643548484513804e005c34b8695082d0736289806d039a16b42d78e828043035c0368027247a00841b645ad839a38da23cc8e511ee0fb448341cd8a26073421883e71c3e16bc7f741cd800e144c0e6842d00de018c01380170ee216bc2d985ad0b623d7c074852f1fc6105c34a86e11c423fb478b8f411f2a10cc04281091ffa1d9c7bd803d04761c54388912f08f2106c39d4e1da3b21dd23b8c77102fe)))) (q (q (ReplayFast.packedGroup 6 0x40be8f1902f107135b66b6881ea32b09841378034a3271adc8c8c5d50c2542fe183861099b71ae485f4a6594ca191c66d4a698c96190c53450b18e0e1c72535c64b0c8629aa662c6a32161296e6a384f08be7296c66245898b0617cc2c440a7814e1c828c7c187039d32ee65d86e8a2434484323864314c546362bb857d1931462e1f787148b3312b42cc51898ae6169a8c3c0cb0b3d410e82186c2a30b002447743c584e20f1257ccaf920f1460e1fc907ca2ff18b46bb517d895a11aa8bbc6b50c25431e35190c70e292ad683f86c2943f287c55a40f1839e074c07880b0a23f0074019841299fb1a542e78cfc9a6b132c69a4a47948e447a8b9c273079945be1928efca2db0ff41cf516b991e191c5285169845200da8b3c56f003e029c2069056a2c30c9c351835ca2bf1a74351869f16ad2bd62e98263073d2b3e903857315e92b1e5638adb0ae62b3a563c57d0aee2b1a8aec1f1039d456e046808b03a545662e98250a2ab05241ce5057a0ae12528a9c4a72471454617e82b0a29f18bc83e4a7199da191c538514d8cd2152a8a5c4091b37366c32286471491451665f864714ad31ae6758a6f8c8e29ba525ca4b18d544fe3238a2ca27b15f42dc8e0aa273080c01b51078292441a89ac6b70b9e189c30750a7898e19bc85351338d6e0d92898c5811c15291e3238645148d372679c83911b91429e853839ca25b18a46bc51278d7a28548678ceaa24b0f6c22f512399b21884621512199b2192c5345061a0c20d1a88fcc570c9a297288cc39123c5445635b85d70d21444e1938d5ca22347c4361510d8ba6098c2364c678d3a1a7c6334dfb81da37ea594c6451651442683f91d6a1c30c2c870427f80d209fa883c22903a944161f784eaa1f7017c20b50f78ca21a9437250b1864e20548584efb841e3bea87ac6730cee18326a4cd4909e543ce2be86e49db30c9c3568558990b17243288ed894db0f34236840d14d9293e52790f30c963212879c647149f29343218a4ea1e31bec876c57d0b4943a635b8368a1cb094c23650df8b9e2b9635b861292df2b94321896e95cb2b945045093a12640ea4b7c64b12dd2b96323896a94b7191c52d4a23a1be288c3258ae4a1c3080c1dc50df8c86191c51043e3864e0d021f0c3e107c5292e32286471495287e3238645143d43660918f1498d729ac3268c6a956b288c3268ab4a19f04bc78a4803864e433a400c80110061bfc36590d90689437618582dc9e2b352c78a4efb87223bea62acc55198a192462b50d98cde13c262ac6450c86315286bc0f5015d433e1298340a19319fc83e50c5894e11aa851d0a309e142ce13682dca1270c9c8f6508f87c2047c1259238a1132554838c643128141be25384c29d6b0dec75a4ef39de61b0a833cef50751418685986c4a0b718844e75057a472129c24b505181b60eb2827c5a7098b131435f50498f3640be34e8928a0570dec5df50299886190c61e4e9f9d3e33aa80bc20f20030e246874ff7801223ca469c00911a53f2e1078fc18722343a78dc0d901b63c6a7dbc1f707552bd63f28af49f5b061c4ac4fa189963d860558383146a1b127aac64319c13d261c180ab1c9d1bae34986ea9e8f137401a4f43a4221b0a79cc6a907221b9a51ac56f104220a43e486fb146939162e4869f1c893cbe1c691d721161e82794c7752166475a127c24f048e11b278dc2b7006648e278ac6c31a3b20843c487c91a393c0607e84c29dfb47b43624efb8f16424277cc62d1ca5393e18d8e4e988319446204ef78ca2323277ac65115d53bce30a88209de3137c3484eef870e16c2754c4c91d513a3e2648e8e9dc3431c2794edd804a035415b4bbf8d262efa76dc9592126478276cc4210c0d3b5e2e486510c813b561c68ba09da704bc8574ed187de41e2767c6cb1052475a75ac31b05c93ac6097820f0e1e42ba754c12f1d1d3a96313846c9d3f190c66f4e8f8d4243223d5c7ab215d0916122903a9cbb103413c839e9cb728640978c928f5f18043d74e5584da0e7a43bc00910ed394e13683cc9ca309b42364e4f84da0b92725c009109d239e00488e69c93083c0d84e478c561842720ce21142938de60d8e318c863042715c31d05c938863218a0a9c03190c6634da58c86321a68fcaeb0ca22bc268ed0a309d93446573864315d933de3548cf68ccb03943324c3f81063692602c0691a3d063e17b818e978f1a8461f47a581161e925cdc0431c411e8e2198e408ed700f468e47678c36344239bc1f90ecd1a1e1c08c048b4301043d143af8ade38021b7c379178d0db61c89096861303d45cd428580ce0c220e5c0e30e6d009e36681a30062440c06d923903ee013a010c02501aa0adc01180d3219a44cc037806d050a072c08482ad004e1b3406b923906da126c010828b05d61a1c1b785a10a0a078402790df23361dac1d7454f83f2153a6bac37f1ae933e60a38cf88e8318143a04e23810a021c4ac4e1f845e36326ecc68d0c2520be34783688e8320bc3a04dbd80b605626d4cce919b219246344ce98c8a190c62f4c3f8992144261dc6ab0d421a9c67448fb987e23ec61d454f823e153a3d2c06d01de1e926c1c23b05ee0a0a412c0ef1049348e26a845891cb175c01a47af8d3a433c3724767895a15442ce465f86fe36f232ec65d01ba197a39cc6051b511c862b781d48e3f) (ReplayFast.packedGroup 6 0x24d4469857b91aa15f447043f187e2378449a80091226455c29488ea87e324d42bd85610aca158c34d86c310521bec41087c9108a002433f8853109e2144294885520f20f9c1f8914f10b115ee34d92870d8620843cc80091bc215c40e6868108b2061c80e857b0e7e22ec29488b28e7f0e24461457b9bc24a1c0e686810ae211640c3928d203a24d42bd869b0d8620843c483e3064e0d5c3cc884310561c1440f879101aa034c03683a511a245841da8d3905d61cfc74448d1926a15f41c488d0a03b24d434d86c310421e64004901d0afa1d54457501da4ee1ae480e88c3117549de93b88a6a03b1ae480e838d11754a3634d89350d864a2e41492898df616aa943cde110ee227449a857d0a5222022d4c8290df608442d444d1820a1344287428185021822940c30b0529234e29488d2a2af14a447a501d8d7224827d9cfdd0c0a3f523a4c4a304761d226f0cde112693c963cc88c290e7034c037806d004606741148149030907364398935039a378634d8ab49adb01bc1b1492d825e4242421ce2310852446086810509d9230e194837290e721cc49a81cd11de24444908009250a230c194869b00de01b46ae8123125a215411481849223073449a903d10421f244778009250a15f443988658a6601bc0368911215e048c097818504522192496c12f0a66240a448c4c90a1921ce49a88ef1102035c069859f113a15f47f7893511de220444e857d01ae034c2cf81cd10e622447da8877088e3eca448c6bd0c32220444e857d125921ce34d87af11221adc4398d6d0a12378430c86110c9e1c226f0c06f1e4a18ac43b47af8c0a1eba6b6d0c306b635b481e4dd780de0d6c78c45b980de01b4091812f030a08a4431453181d2084c8ab8074839b23bc29881cd123e243c26489350d36035c069859f12c64a0c29e892d088e16e42d287f70e56143c2868fb30d361ba4372835b0c0a22ac35b894c9ba7061c8e4492d8b721a6c03786e90dca0e1c327861106c61aea0e6c8ef1b66375c37686c70a76244c3398681126a4a140e6928088f310c480e41cd8cfe19cc03686df1bc2158c6e9907d039a11e471387a32039244e49a892d0afa15dc489453191de24d400488f31b6614c4942c8e90afa23d2940d28108b123ce004853311e54a0e4b1857d123d4a0601080d300461b841be819ca4ff229c2be88aea4fb1e641b848eb8aee23aa93dc12f09e549e62948ff6a4ef14a445148ef801214a447752758d6e36e2939cf9124e3142c7cb526f84a64182936c68d24d719fc1b4526986521562933ce6b0c0a39f2932c5610dc1498e197838906b9472e2e791caa4c300341cf4e898a163a226c1c24d056d110611d84411b05393e1bd8e4ea38702ac8e151ed870247b28c9c62b2325387e3778e1e8f4b07fc3d24b9b81ce2e6a915c55f245544ee033913a8e9318143a48738a13f076c909405180a2427a92fc26d1c792f2e1bf8bcaa4bb41f488683f8a4b704bc3ba525986fe1b82209c05d0825495e07e91c098db33ac3228c6c862f0b941718317056d49562bb9096a4a7022c0488494a4a302340488452a49f05b41b4524d82ce0da2925c38d0f154926204907c81df03bc05852458ba20ffc83e481b8aca206a921c3cd08da17442095241837204640c243678d1a19fc1b3523d8ba6098c128523b83060a6a91ad11b0e25329e34e8ca6906b0df41178834a37f07fc1d5481ba37e114c40d81f901bd48ce2e9826508d9093e12782b6a45f07b4822522d833604e40e9520da41a308a654c1f1037130ee61d8ca899ff0cc467f522b8b1a2ed251dc64514753ee615d83b49ee70ffc26b839c8dc71b8c7bb4ef18d6a3bc26b5cfb91ad63dca90ac091242948863669220a4530e341b95221a37a364a90fc4a90b3d48763408612a4330bf41594d9389b6364a060c0c108a9485e01081d103aa023487e811321b60174027921587b600d222fc45f0ba20f6c1cf5213820a057a908c303056d43f6019802f0d9a411487e80db247a013a3c5c78b068115063cc88150a820dca653cc3b194d2c763548b1ca41b2f341c48b60a4130e341db517d8aca138c0cd920922fa114a904c565237e1164235819b0495481e0cc84588e1b1a7438690a0a3f31adc8de8690a3cb47948fc4af7871a2bda09fc13f006947f61998335006946f619b91fc8eab03548de451b80b21d5228ac51b0a2a1a428fec339006912f625484bca0871a7482147098d3a1c228fccb73072e2c8249dc5971276167a8fbcd8506a60ccc01a493b8332087c0e7492d927624b42b98920a3eb1ae426f83390d2147ce0558d62a3df05ac1b151ed828e0d528f5cb3d0a7947a61c68370a3cf2d941cb8b12a3cb0e441c68b0aa3bb15940cc8452a3b305bc59b46eb8ad21baa8e7c115022e1a428e5c6230d5e184a8e3c1f10755470e2b78494a37f159421448c3918615f445d4d579aae475a8dec06f01a60eac1b14ca98d3e32a2834c383015611be13682e288c7418c237846320d146e634e86a1195d46d634e86a316bd46ce08c81ce994f1a9465351ad84a60a528d5c61d19c946a68af86bea34b132c2648c98962b1bbc58a51a3a32a0d328cfc3910769466e35387d10dc934263538581099e342437244b5897212d406f51998d6a1a44472c5d511c9175e2eb8612a22b445401a519787f60e723e8c7d10a1d)) (q (ReplayFast.packedGroup 6 0x2c641cb8b6aa0470e441c68b02960b25341c8838d160940868f2920ca03b03a41094bf397e6271c0978aa8965f46f459747698aca481a248c56f09211d96076876880ef01dc3b24fb180ba05627d4c01108492cd62ce80c101bd2bde1c88af692af2cd45cc838917e9252e29c852b0b2d240600e8033082d23c610790ba90e305547d4446f928621c430c846f04da0f3420189570c8a2402237c8f108de186430f925f12953ea61c0856d22b53c960a3915a9e4709c44324f0da076422c81a4d3f8116023c69f4e958ad610249294e2784a62192489c91306d935a6048808b0925030636680d1019a024404680c09ab7022c04786d905c52c6e341868d0c19257e30c84331c4d253e24d8d6888df11bc6ad48ad9a6e100c929446f915a18642378ddb12bd237e3008e9488df250c456861912be033c061808b011e348c36c846f0645233e30c90de915b250c30c88ad0b9e394443848ad9286022c047861910e2393c728826d0cfe0b8c36c839b019e03341d288ad11be233c4a783891635356e4a18d5b10e13b7622283cc9ab7022c0478d5a9bb31a0c6ec4ed5835608526a0c08b011e21c41bd8d40878f0dec1e34ecf8b5e4152318c6311a453a96019803106753a8e13491ec801b15ac204800d16113a2617182e5118f3b7491b48af8062138446388af0851398e232858f0851391e17180f381e602ba196c5d304ca2c22092c32d024a0d0a2bdc38d0af64822709c6950cee19cc3498dea8397482c0e54deb8c2e18ca3ffc7ff1bd619b42f34e0b8aa2417a143c23b050d378635190d507c522c6458860291a7120407a88d29baf08ec0f2c2eb03c9309e613812f1399375645880789b87122c4604db58b8e3b626c0c32905460dda6b3c389206a0ed415090dc900f1a5c1c188069a7718ac14d4d238d660e6a628c56f0ad21594628458385d2160a3e8c6970d9a4992374c5771c15025e35387d10dd101060d7804101ca025c32685a099ff1b7c17040ef809a03ba60cd0790992421a5b6c397065e0dc2475c4b1244923865b688e111d52e9e2b6839c860b023c182925696db06bc4754b1b9faa18047c6428985ee0a224a6cc1916da0e5c58d474189461d0249dc0e300e924ae18282b69227370c6c0491197f63b5465748f391e63ebc8108605205923ce4798fa90bfa3ec2479c6010bfe408a475cea703523a8a470c1ad1e4d1c7e02182c50e3e2e6a3c1c5f10f05107e035841f0e31057e084815e91bb0df40e8453183b614c20cfc53f033d23562f687de91a7129c25f48d187ae126c21348cd818e036c25f4373865e0dca457c1f9033922a688d8758913f00cc018833b07bd22762e7862308d921ce25285a490cb173c7524863829e0d523efc05f04f90d361388859069a1b643ef846c90b31a342364851a3fa00d409d834e909f132476784ec8e5f1cbc37448478d3233fa41dc6671075210e32589689083017c90a47f38db21b5c0a4852312751f762408ba68f5f384c850477f8a863cc2372c6050bfe3fc20f6c6a91a76425a0e3c1ed011a03f48a341c5838e0712358c03b020e06a40748193246a01d2301c49b07ae10922dcc10703b2064a2d4c44901f216bc25e457b9e4a1ea2284c5611a4513461be8697100d0e4e6a68774848747c481e406380c624d4268891b113a025681e857d20fd018e48d84d1126a40f440f903f10421f2400480d701a6167c03180950af6090a04ac063126a40f441087c90012035c069859f012a090e43288f4812b40f440f903f001201bc2be91e30e123fbc7cb83870c9e1ebc1b188a91c8e228a031c935207a207c35080d701a6167c03780630eaa16e493f8841115e227c38490c31e323fbc7cb85a905f6128c1c985090f5e090c04a45b9926a40f440f903f10421e24350806f00da0c9c2bd88e107c635741298123030a080c9408f428af715f42bd91e289fb094c30c829a89a31344372891e89a3035c069859f039a24d406a806f0c06048c3bf8db312c6226c26888ab06c60da41c3868f23c6307446683ab106e243c4398799029213f422c88c310c6063449544d1824616e44b184d1183a1ac41ad92728eff24d442192828d631324353806f00da143c8cd8e631e1a3c8c3ee84a30c0a03a43e4883120f1180e06b80d30b3e24d4037806d030a080c3729283113613442dcc8f3121d13464b186a7108e01bc03184c90b4e1fd43fb87f30f921cac81f9079215e143c28691e3009216e4268838711ba1ac41b186028dcb24d44218db28d631424353857d0b4e1fd43f987c9207e090c83c91e307a61dfc408457b9bae3e5a211c7990f5248221f8cdc32411073642783f10d6236cc49a869b039a214448784c91b6a14320e6c3f10d6236cc7fb8533109e1ac46d983f1039a15ec06b850501a6167c211860300de258c49a806d121e1b941c383628dcb32f460e820302460612301c96301aa034c45583ad1ba9108e42786b11b660fc44b181cd0af6226c49a869b10a2243c21188ab07223732211c4c9108e1a6c03183570d6e253421186050c061b948cd8837107a1f2440a86fb215e244419585a70262359a428c3f10d6236cc479484f87e21ac46d988508d630fc449a884f10a21ac44214851a4f2247a427c84f07e224d42829282909f24d42828843801214ec942457b926a23746d986b10af50fc60e683f11bc2) (q (ReplayFast.packedGroup 6 0x1e243cc86fb0686230c0c3922b08b215c42d38913025e28140f689949227320c0f68b30884721341bd837f0706148c4258423150625d42928a7d041e14ac94c8a80884721341bd837f0706148c42583890846343c354898d041e1494571442386fe108c2958af2884721341bd837f0706148c425832f0dbe14ac2928ae11316083c4898571176a061c2119228909b0dec1bf884d132214ac554499186fe0dec4268a7515560e0c291884b0d531aa41cb86df21861b0c2b88821176a1e646e9484d86f60dfc1c1852310960ca4295884d18462c845f991e5132215c4852499186f6148c1c1837f17e62c8419486df176a061c8658372909b0dec1bf83830a46212c36f84db109a26448678b12909b1a8c3618e1d1042207c4e48799207e0e5c8e48aff212d212e4258b65150a2684097852b1e2a2dca425c52510962a544bb8a8d14e60e441078d0f0a562a4a425c5050a5621344d4812f109526a678a8bb313522f32426c84d15f5212e4d2898f109626b24d4c9a9064e1aa477d8d5d136126a657d8f15161521365cc8b97134a3f2c5c7484b864e04bc4d9884d135226c442583911a72410c8618fc103d2427c32b86590422450a5c9cb95135e04bc54841ed87120cbc0f6836c935b26b40978b92a14b429484b4b91972224b44d54f559eaa33b2959cb4f0c862d628bad1750e854ac652c8362a55f0c5418e8b34a553148c29592a8a55b0ba43a652ab83524822954d2a9255619141c19127a24e323a955c64519d5351e1f38500868b351c1a252a98c8a0dfc57652a7871a430a5f6c9bf025e2fb2952ca0b15ce321c8678cdea547146440c8bb496d7322c8678a0c96332c645b54aff830e2bfa950c38d11852eee5478b911356433c5dd505b8d0619ec344868f1b05357e82d8a0a8c1f0dcc1b8815f21f21dc208dc11b1abd093634686830d121a3c126892b0c1d114e9058452823b04740d1529f872e478a94ec397212d2cee351869d1675487609e814d006907860ec81e0860f03f418346098d4a1822358c1d90d612f0e0ff8bc2a42f076c0b150f38d4e43ca457c467115d40760ed901c987700bc61d519d8d1648726fac49b1be9465e07f92788bab1ad42ea427586fe09d28bec56b232d398e2af8e62927700e449d50e78d6a46423eec4a70fb9423e257919c8b7306a42dc4c2b8d7a30aa76ac1f521cd0d36316834c9b8719f434286130cb9364e07a8dc280a301b4028481b89b6206a18bc37b062d30ee00d917c986b1b4c90b4c338d9a364a615c69d187520462a9908e8bef30ac61a857d186516662fb92128aa315442cc41e181ca3b520afc1e102bd10563df871b0625003e8a091a7001e204202cc05907b6121420a4d0383ee340a94dc3bb077e1b82417c681105d4a6690491fb214128d62648a349b9b15f46e64cb98afa446465c909ca52f20843cc8372845b0df4190822d079d4a56878883c9a5f0df46974913841e244a8b9c62f22e5463e091918ea527173c58452918806394e3178e52a51f18bc8a4528d8d2a411a943c1f722054a161c483730352343a183c4ab060d4a0e0c6838d216d42ce1bd831b216506c609781b0a503330c0c68a1aa4ff33943288ceaa4fb158c23383fd092938be041806501c638ba93cc4ab098545e68d3878122f118262e486510c1149de0ef81dd0b6127265fa812f139146c604391b0a4e71b346df526586520d1292fc62d1bb548de1189236a4bb0cbc40a41ed83da20dc41f87890f321c143ba92091b4648a292cc63724f9435686a860ea4af0e348f1523786420f3a912c447097548860ed8214a41b1a5472e9220a293100c1e650c18c361a7c8a450b7a16e20dc3cc87e52181482e0ce81a303f210a2903c093057a35aa8fbc02f0066447c536841697af0e241cb8bd69a0f1274683405583a201540e7482d905a180a4a7c089129d3d1e06180cd046d045e08b8f46a3570e848f75115a0fa174482b48478662211c88a4cdd8c92191466e50d7947209dc1cf4d2780aa435a5b8c055015d0ffe13b86df07fe2dc41a94b61a3ca2d823b4c5771a4e151a3b3c7670ed2188430f8cd68ed346ac66f45918b221da215ac033056945ce92e910d14720fe48b9509587c6425479c51f186fe47f41a951c188161cca8d9c37906a91836198814b06a117562ea860ca3370cc466d51638d3a330a59fc37f167d1f5e1bf82690fad45862b98caea2b732cc8c68cc28b3307e42cc4afd8dde0df457e483385e220ca85cc0ff20a9140609790b909e50ffe1ff840f0a0247da8abc69924b145568e683aa93af0e044eb514f81da194a8a3c56d22a91ebe1f387aea24b094c5844805900a06e288dd1b3030943760ff859e84eb09d40ab8352a1ab1a3433f83649a2b09b44324307860e3452855c4852249421e0769086888304141ad844085130d6c14290f905110f2e1be83ca995307dc65448fb86f242aa3b3c8fb0ece3112845c4851a51382e2d98e0aa10f0bbc8c0502381fa12ac8114cfb886633ea690c1df1a4141fe07f907e9c1712b4705442789461814213507f8602470282fc2930c2140b61858296a047111c8b14d5f83f605c2609c1dd05da1c625e1c4ab0b5e167a007c00f05052ef615d83109067021c4194b07960e230a04fc383013e07525abc8e11abd25364a68bc307122d5a5b5cb5118260e245de4b19a046) (ReplayFast.packedGroup 6 0x132c4838743130a1b1413688210f921c541f38977073d097615c88e103520b5416d8eff1e6e3cb40828161008e08f43f8412d86ee05ac1c181ed023a0dfc291819306f6090409a850505723c14793810502c21cf42c58363070e15fc0c688e1153e2af455682db13ee04b4310825d1e9915fe0c9837f06f60e0c4bc897b0e8627da08ec11d220607dc5804549a5322b6a23bc6c510421c943e487e50e2a249c69a83e708ee11445558abb1262024c24a4457958a0e344ee899486ef064c09a837f070625d42918a7703da29ec1bd852514ea29f41078241031a132c3b48a828327148c0c9420986ee15fc22b854883270dec0c9820917e115fe31d8bee88af15dc5fa420986f607b41c18193025e26ec265845704820ca410482530afe186436288210f921c541f3839f0b9e270c72289c08aff0f3471e846d07ce27042e2869f0ab908261bd81ed0706064c09789bb08ae176c12086bd23c21e3437f86cb10561c5436286c307ce1e0c34f82091381115e0c981ed07060dec22b84e7025e2fb44dd84cb120e14a44da44578a460dec0c98bf086e30e344db42a99892323a0c9c5290325082631287848327090419481ed0706148c1548457025e04a42ca838d25324a9c850857f0d5215141048211104220ac042819310ae1e64382912906e2160c8ff459593a227ec2658907141a165430f8d151425165626586c51dfa208412987c90e2a0f9c1cf85cf0b2a391450949078c42241c88249a18ae247aa4bbc9a314711e161c1837f25491e0e3a18383139d1d0e1c1861f142234546af44578552148c12081ed0706115c4f189ed0a8b15dc953445784820aa4291820f25323252154c523048214940f683830552115c63b818d13c9115e29285230706309c0f68241065204bc4fa84cb08ae1b1441087c90e2a3bf41f382530bca27f41cf8a010b9e39144ff44578c42187c4fe8d1513fd0aa6292838304821aa4154812f14090aa612085250a461aa464142418a460dfc1c18b92826b115c273837b06fe0e0c09a82410a4a151409782a91519151627381ed07061af41bf89a712ee431c265909307ce17946628253177617141cf4457870604d422b85231349115e1bd837f070604d412085250a462e3c154c20f1f821e0a120c9a1150a04bc2918b64826b07b41bd8383026a1a8c1bf8241055226ec4bc84cb2126331436182530bbe171441089bf0f922ea41cf42a9825e2a9a120c37b026a148c5f84135865e1a8c28282b90712277c81d8d0f1a72208440f882b020a427c3cc87e50f221c1439e8743206a0dcc1ae83b522e21cd43c280870352368c178824101da144c15484570a8a132c5de90930269277e2828389065e40ec6878d39104220ac0ef8105213e1e643829141206a0dcc1da875b010e0ba40d48da301da144c2ba821493bb2afc2bb8abc8c1f183c1ae49c981160b7a4dbc3b723f6475a489c37b2406244a4d9c645156d26c65e289ad8c8a2e224d4c031003e05624d1c68d0d16267e0b68120933b149c5e846f7831a132c37b8372932b063485b40cf819e46f44ca498f94e6263c0978afa8f072a544d9812f17310c3612f826b0069086e076830d0f06086a4cac6b906d1264e78a8b6493232a148e48a749227296416f484d81d2386a41fc38906e51d3e5ee83eb17a51cfe10792088e531a3419c918283db14a40f64595942e433c648441987de14020f6c4190dbe0e0c95187290b2a164c2c681ed0d72136c928837b0eaa0da49578da906f61d541c186df115e46f495880a904d60b7a20cc5230e52106436f8383254616542b881ed0d724aa426d925106fe0dec3aa83690d1a204c19b83391a6220fc1f383db1f62210490a920d08da014c30c818504061d3c39f8b8b13ba1404625473f8e7e21345bd90cf13451cfe39f8bd8909b4a64425c9df219e313241fc68d0e5216342b8838303da4aa426d86df24a20dfc1bd86dd0da61b641cf82530ef609e48de907d24fa186441f874f95322a1c55d874f157120fe192916f18e2316c5c589dd17ce083c92544198dbe0e0c29184db083200c42e888af08a618b46c3441987061ca42c685711b661b7c95181ed0d72136c9288419237a0da220cc6df07064a8c0f686b904f2106434683688e7f433c4db472983da1ae41c186df176a20646c546a9a0924a822cccadd130a083c55144238c862f120f6c52307060dfc1bd884b109a108c0f68389071a267c4ab812f1e2a2d842938b270a020f9c1f78ef9163107b62928913109a0dec1bf83830a46212c0f685990e522cc4354852b19011ca61c18523109a244c0f6859906f60dfc425820f132614ac35489ea8b33320c10789ec83db244c211884d06f60dfc1c18523109614fc28281ed0a561664097820f1e2a33522ccc329143a267c78a8d392076368c94b41ed9226108c426837b06fe0e0c291884b09b614fc28286df0b32083c10882090e52230c0c384590ae207b429590c313391ca615c837b06fe0e0c291884b08460ca442685050f36208c394852b21422672394c7990f521c0441f879b0e52421458e907b1e720d0c1da921305f245d22ccc3290a7e14144c881ed0ae2077c5da81870e7e1e6c38090850e5220fc1a18b1d1e7212942cc4991932a04bc78a852b1691244e1bd837f0706148c42584230652213426d853f0a0a1b7c1db87a90f5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20ac38288bb10ff0e241db400391ae01bc03690591e0a3d6c7a78e6700063d0a42bc78b11ae212c1218203041e14a442ac06f00da220442a814703091e2e037806d207a132441087c909da048c6f4928b207913f6037806d06c60da41c383250f1613f44fb484b848614a419e853700c51d56037882f166d090e40988d70eaa37f4121814f1bfa048c7fb88e7109624d45208147108a392a425c8e71fee37f409180090a4a3a3c47442438eaa37f409188131fee21dc1218f1511cd090e46b875510263fdc29789351bfa002403781490a46392c474820f04863c142858f5a909305541c08ba70d1e0d3a3aac7550406204c7fb800911ae228c00490011165204e29d91848fe33de47b886051f011f06291806286df0dbc8d98d730af20cd43e0886f23291f9635086a3114d1f8e531864d18bd1f061b7868f22fa36a223cce9908f2409a3d4c24120290c0e181905a8f37053c2bc4013881215ac009478d86722c023c3d12319d513c656384f115a11e1676181af1ec51e0e36a86dd079d1da682281b88ea70aec756474f826a0b923a1d27b025e0d1217ac7431fa60bd47dd474385d20bbc7e447358d422cea271d0390739138627184e100691c3e6cc8a148dcb07c411b44f989f24192335cdbd1f620e7a119c48f1181040603f8233020118ee31d8bd48cd32ee46088df719c118ee6228c47155e3cbc5bb4595998e32842be8ce08b070dec1bf83830362271450d89af1e5e26222bfc5b9246a0dda2bdc075127600ec74e457986fe35c22bad0eb06c91526257846a8a8f138c090454583ee204a293c0eb00ca0bbc251912a8a43031c06d84c289e32b8c2c08ac888ef15dc2b98c3088af1a5c3e04451a076410479c4419a0061b947cc4377807603a4189420988620822179c8191e810b6e04382e92301097607f84c2848349fc67742098f6600fc6ea41ed8156415a0d9ca6b14c906c61c18a188327094c8f041618672065a09ac52b070604b450c8525025a07b42958193036606c45d98135196a0634097925b0f0e1e343cb867502c106c60d8812d0a5607b466041b18326083c38781b1036606d60978d508363064c107812d03da14ac2918c7b172e0634096852b03262e5c0d9857b192d064e0d9812d0a4a07b41c1837b0dbe064c5b48bfd137a30340c6852117d6149c92d812f09961e1c3c687e30cea1b2c493896509e2114404983e7092a1d3a0c9c1ed06f60e0c0d9812d0326300c4dd8b670a422fa40d88bff083226720d8c19303da0dec1c1812d180614845f48b67137606cc6a38ef8832704b41bd8c1f06f6064c2908bf0832706cc096838306fe0dec15c81930a562dcc0c689c6832714ac26584e716e6271c46d8bf30326354446189590f9e1f6417987e30dfa1bfc2a38927036249942ba85790c76083411e91b0836714ac29281ed06fe0e0c096837b0366262c5548ae1041e3494549898b15b206343f290990a462b0a0d9c37f0a4a04b40f68ad915c215dc57941938f361f4c6a84161a542392466a41358a463202096c1b3032604d40b0812d10da187c31081b506f6305a0dac37b1a2a30420d9c38303da04b409a8161036606d43ba87870f2e1f8c2928e1d0cd2458c0c689590a9618ec66741b58eea1bfc415878d0cea42849408e48836704d409681610eea1bfc41581930d7a0e0c2918f150d8a42f431089e71a2a1e120c9c523026a04b40b081b30eea1e3433a819303da0e0c10488f103690826096813507063c544f441b59e2a1dd43c487a913c61cfc63e41b383da0dec1c18193026a058409685231e2a1dd43c387970fc60ca45f489b9031a08220c9c1930a4a0dec6054193826a0584194812d03da06cc0c9818d0369064e09a812d02c21dd43c686cb032614940f68383139a27d428f89e5099613c41f38e52836704d409681610eea1e1c3cb852507064a8412081b31409090609a812d02c20ca40f681b5a2c635720d9c135025a05843ba87870f2e4a843c686750fc6064c29281b5012630e428f81b308f6249c64141b3826a04b40b087750f0e1e5c19492a10fc607b41c1851f10961b7c2019115092a1864228914d2169064e09a8161025a14940f6838306f6064c60389fd196206343ba87870f2e4a8466441938c86149466741618a4a2ec40c98523025a04d41c18f1502c226920c9c523026a04b41bd899282c3083c94586c30cd60d0c944878c826f2bdc5bc4135825a14940f6837f06f604d409b8a8d150a2a2c0b08523151105861078a4116de2a5209bc37f0a4a2b7c09a81ed06fe0dec09b8a9f041e152209bc1350a4a07b41bf837b025a063409b820f02c2148c54d8d51211a42620b0c20f0aee2aaa09bd0bb0ea21f4c6a881370a462a6a09bc52308ad04d61bf8383131104b6291852503da0dfc1c1819306f6090436f812d08de2224443887f1092063423b412d86ee05ac1bf81930a5207b41c18241026a14141bd811d025a080c0c1825d05b615140c68eff1cca06cc082816100761d4439e906b0fa61cd438b813700f210d438a4545955a188430f8ad31a2a2b5216dc6c510421c940d9818d0a922a7a0d9ceff1cca06cc08281610076038c3a9425d83260dfc29281ed070609041bd8979130626042a2898c825b0e0c0f68377023a05ac0c9837f0a5221dc2918135024614140c2807d025a09744bf897b1302) (ReplayFast.packedGroup 6 0xc0435b8ca10746282c67085cb0cd2114c65b818d0b9a183468444538abe46742294669a46218422fdcc1119420e8c5058ce10bf632dc2c09283177117ee65083a31416057423786190d9a46742fd8ae71d5214bc643430187420c0401b460d8c9e2c6a2fdc6b70b961a6430688468b9b1604267836506d20e1c0ad809686031adc17f830121a9172e19c924c87470e8c35e85478ece14dc0ae446999ea36a21d1cce119421a840ae846f0c3233e4573854706fa1bbc11783c9079e2ee41c383a107460c8419480df08d232dc26785810e5e17145724547994240f440f903f0b96151c65b45cba07e33842c086688a8f33e4573815d0ad218648ce8c1119c22ee43348aff0d5111a62b4919d0327163c2148e631c3e11a4862415d998e064c67c815c8a1b066c2a3415d95ce1af4384876719ae05742948ca082bb1a7c361881f0fb620843c4893d12820d5c5dc8e1d23c2011c2998c87099204a493484c90d3e17ec2e685cb178e14342aa81e920d60572384c6190e1232846ec8cda8e13186467086b70afa1c24861864f070e4352477c141006923a6186912091cf0e34821419383263884504419383262ee46638c11041e4a6467041938c322ee467090a1224220843eb831b0f122b9c0c9829691cb0e8c06f4345899204bc1a284ec8c1b09bc30648519416321c8678ae6822f045c09d885091b706a485748d78bee15dc2c08c2c8f2f0e0c284c0ab0ade07421b9c397207e1e5c84b857106e6061c28443cb8dde08bc1e548c98dde3592419c397065e1a74228903b2002208440f882b19ee077c3cc87910e0a12945b6835d23fe03b441948c18ace455a09bc137161e04dc5eb8b62826f04dc1c48af7164d0dbe0a7836e91770c5418e80de916f032482948b384a6228a455c3e32122094c453c123114522961fc8368914733d487083b69137060c14a40d38706034a44ac29122351c0e0fb915c89c70c8438140038006138a270c00309c10c36001830c9113000c90e40cf8006033a394c0030e510c1e0018306910f000c68143ff80060ffa440c00323e121ee00190d690af000c8fb41178006045a42ac00311c921460019198908f000c42348418006210240dc00320fd204e0018b2e8fef000c8fc47e5800628e23e0c00316691c0e0018702860b000c18241c78006071a3dcc00310a11ed600191728b7f000c40d459d80064852262c00323f912d600184b487f3000c8de43f3800629b21dec00307f1028600180a083e7000c0f943bb80061ed21d2c0030f710aae00182aa843b000c82640df8006037a01ac0030069085e0019038839b46243fb86a1125104fe26486ab0b8e157206bc80f08a903561bd831b0af205fc1e740d381560b8a062c643188501be1bd83ce80db000c8d140638006054409f4025805e48ba011c4311f4d000e4098002802f0f4c1f9400987a61d22001c02311de00240e68003051e005c03188571215005e0e68009051e008c477895b0c32005c41087c9000600940918063a366018a011c0090c32256c477801710aa048c29b852f11ce20843e48024802f475c35f86a1124100264ad8009230a14a4299806d0536008c091801724ea03140378820818b1f943614017802e01bc41091d71b2a2542037c7c912160096857891a8047000c036829b0a6e24d4294837900de23ec0c2834f0fca080c6ec85ab098a005e00b861b128d00861bc86ef046a0f2200bc271127d00260018025074a005c3778855046a390c6c68afd0ae20e1c00440178f820e940e68003004201bc0368023002e14f40628d6d042e034c1de83bb077e06146df8158801300242ce40c591ce031478a8894818b24d406b80d50cc618448af821c804b00941d280c4804b0734001802100da005c012837d074a21ec18d829b0b7e09f243dc1cd01ae09721d2c5370749031671480d7018a01bc03681851c86130a43bc27705c921be2b38b14839b21bc03681cd052921be44a895b230a01b414e82950c5e18ac129893f1192251c19490c090af053c03141cd839a09c44374855800601bc036823503091d56377837d22c9167686188f4843b002400181231bfa080c11491111bc615c443b821d1619034e06b80d30b3a1d52429c15513ae1a3c5d3421d80de23da10bc06f0cf619cc1b440b3843a02cc10b484b88623daa0e6c00300da0c6c0e647ab899215722b0c56116a51e2e80a8fa50c02403227ec3891f7240d21dbc38317490e962948062848702cc03a41cd84d20a52001c3a511ae0edc42a89350f16090c48186a1207a20a437d81cd10a6083c001909c839b01bc03681cd030a051c03141cd920640f441587050406073443d8cf9114a21fc45b41cd920640f4415870500da0cf41dc81cd061613f445291ad2125090e29482428f1714cc12143b7874a090c4098533121d0e96121853711ae204c3c5884b1136215c12180d501a601bc03689350f5633e40a38185040614a41d2891f1e1e3f541db850b21351eae409893511ae1e2c42b824300de01b482c8e3b0a5206141db891f02461eaa42bc06f070e0d8c455839112c51e2e3c5893510ab14dc121478b91ae212c121806f00da1e2c101820f0a52061442a81231d1d1e2e037878b06c60e1c2d1884b0486235c294885719f236e434d80032221215e51788808f17235c121878b10ae14a43f288a70d86)) (q (ReplayFast.packedGroup 6 0x14428f8735080215ac6888e37012e1b0c41088290f121bec85387870c8617746628b588f0f331c4228a0a8c3f187c307c0510f0e183a48fd1a509d5222e867899a8f0f4a442cd461f80a236a42028e528c1f01446d4843d1ca5178e6278645195512de25b8da88b37025c35e8d11254a15fe2f1864321262d622a2c5430afd0e06582894c862325bc52790cf1445096e345891f0fc905762a281f7175a0d3a0a8d0931541018e0a8826f04c2018a0a8c3810ff20d540a884c480c70e0403184c5069d014635e846f0c3201440ae876704b61e1c3518921246639442cd868d0ba20f9c59f812302863b84614425b80a21af43b3815d012e11bc30c861f16aa222c9198e510b361a342e883e7167e40ec09181431042096c646415d80a218640ae83112052183c13689650799183e4b1831180a2187c3108cd702ba1864445826d079a10244a8415d80a2186449083112052251c614826d079a0f9c30789cf127a0c2c18d8bd500a240a41368619079a0f9c30789cf0f0e1a8c7a182450406048c67a815c927b0e0c49e460f8f0e0d9e193895a8623248415c8051012e1864310861f1292335c5758b55191a338c4a2869504da394419383cd0d0a0f9c307895b142215a41b38c170622339a4adc12f1a91183e04b8b551996262c3078ce6927b0edc17280a5248524864b1888b8c3e0144498483392da191c5074787812e2c9226cc95b191901463c38d1500a240a210ec267042d084626c821c80a30144297821090072d3c49e894105720c4467047a395da289455382a315211e1e6cd861900a244842e792488423084468a8619042201442e792491b351e0e13891ec8e1b09c443142118c4217e404b8cd9169e331c89082b90e1a30441088bb88f03228c6d442a5a07620a437d8844842340ec4158705103e1e4435183891e1a400493183b5054a1dc410890728e1b0144310831b012e2d3c351879b15ce1b0c41087891006186414b460f8d461b0c40f8791207e20843cc8327072e4a7c3078d388ca7257c3d18e908a1b3a042198fec80a3014468a850d04a6014404b90370bc3424c2ead13f16b11436490805088a71c5456b4095825e3532028c051012e1af481487870c4233846508b4f128224f489082b9012a3044188c39108a20c44861409586f60c6c04a88c9198d0a8e1518f0c825b0c9c351903b219e424c6ae882b1416094c0918705114633a2028c12d08a6014489082690a190c4632c83108a1b025c5a785f90c322ee41cb90430c9e2c6c83a883318210c4681d882b0e0a11442528fc1233e077c8a7415b87d6317a028c051025b17846704051a2420ae4282845300a204b48508821103e20ac3c4903f0f221c14608836d08a212947e0919f03be03b417783110f0245040ad888d1116194a0add09124262c72096c097169d014609686b5012e11bc30c831b1192331c5738b4f190e0c9c850881f219e40fc5058229006e1e0c1e783870d9e410c38692550c9e056c65b85d516360a7414b850d09b601424c5cbc10c3e2dda4c1c383146526062e18d8d0dbe08cc171497981960c8a4bbc9b315d92596204815d92a2187c0ae495198ca338a473ca9115e2239c5534947955e187c575493f9ca6366a0aec9651885025e04b853302b9233e26c895082bb251c0ae861f188e310c3288c2f012e44f42978c3682bb233c04b815d19c624fc2048c64927f233c0ae893f04da24c23d7c6471449143609c850c8e5315a41b34097919e251c0ae8619012e1ca4646861f185225dc15447298e52339c30f8537188d1ca63d785370e5125de20184b70102113a394c61f185e1ca462149658c8a3092394c15d0c32191c3948a448f5f32940ae861912621ca613687af07990d9e3779082812f233c4a3809718fe32546478ef712c9025e467815d012e339c676861f188e29c4322929118dd025e4a388cf23720574237861912ee25e404087291b361ed40b380971ca20e1c1b34097930232ac04b8cce93031944821497f89c210a2394c15d08de1864201910d0e521ed483e897b82ce49aa4bcc61f186e30bc6218651227925de4a3815d0c323294665893104da0f341f38af8919f233c0ae4965a27a31ca4add0cf1421251e294815d12b609b44a389310c3e258e62186471489256e0ae861908da1a3466d49478d2a18642e7913521ce370c8fa894692a309cc1318034928f11bc30c8865221a09cc01a493f8c320f3249ac5d10ba6050a498cce30c8e299a494cced0c8a31ba490c5cf1aa5205e40b92788447088c0c2491f82822e9a48dc7e520f9243e0b4836292170ff483e43f3879a0ff41f949078ae63332481c57d213923ee237861911ef4914204801320fa174c44448f58196036c11b40978afa132404b8c1d1976048c0ad8de88abf157c37048e98afa2ad2423ca21219e29323fbc37d220d1cbe06391868e131a5c10b87f68d532d6c41b466987ce41e2306ccdd18c5055e09a82e28287055c0a145fb8d3a15dc55a45e18c42311a180c5290ecd05760ae8621205214a418045cd8c86323a2a3c1130345114e31090288603057430d83010d7a1d9c652861b207a20843e484530a663232180c15d0c420c0481444538bc241e21d1c64319550c0635b85cb08de464c30c808111d20a6a0aec15d0a4a1af418085468287050c01a43018bf6057411a8bb90c32) (ReplayFast.packedGroup 6 0x13642e48ed909aa433c29644d593d20a9463f4311862201dc00984c50f462b7c5658ac109923d82262c31100ee1a8c0a880130d8220ac38288210f1222ac35180130d8220843cc864722d6242c51b84c91e1a18e4662431180ee0c444d986450552433c4ed43119b360e0c09686a302a2004c360882b0e0a20843cc826d0547359c4d6425993c2279c21089ca80ef14bc03b812d0d46054400986c110521bec4108725136615ac204825913122b7c565909d0ae62b5c26a8561024604ca12cc9b308123a540a49147001a135c4674133a13a2bfc72440778a5e1a8c0a880130d8220843c49091024604b46f08253001a01dc00986a30d8220a437d864513b6211462c40778d46054400986c110421e248488123025a3784129800d09ce176c0d389ad1bc21a8c36088210f1242440238327103e1e443cc82a3071220fc786835f021208f412c8077026504b639984c50c8604b418847339a221a8c0a880130d8220ac38288210f123784848825302461e0489044c58a5e448468881510026131470082a51c41131635186c110421e244158705115633a21ffd0af07ce048c262839e82a3251c5fd8e3702a21a8c00986bf10420ffc3e48bf1215e048c2bc44c58d1a2cfa1ffc14f07fd103e204856087ff09d4323894f10ce0846204870d09ae0844399427587fe35d413b8275167e3dcc20784c482a305440098e3109de2a9c35186bf10421e2484883e30246094c00683bc8a0f20a437d88270cb61694283843689df2a9c35186c110421e244e2892d17e10546718878302a238c4009894d0a6e13bc4a3822b19ea0ef2277c6a30d7e207c3ed88270cce20843e487890246051409c9091153a21d454b84c90fca13bc1f3835920fa189c552494d8a5e2fc20a8c1510d46004c35f88210f1238c44b28beb17ee13245b4925d0b9230244a6878315412596009815117e20ef45fd84c91ec2251a078c0f1069d0546718814912ca0ef4204800d02aa094c0a8496580261a8c35f88290df605241de8409001a05542b0825321262a7c54e85730b49258e3218b2892bf09941cf4945864e25120a9c00d161205060a981410fc9256e1d7859d23e5253e3238a3a929b389c1f1493d992a24f464643c5878a3ce457849478c8e290a4a2c32f150924d62188e8486b313243518358924b18bc138914886b3172472284210c160d645e3491f8c8a2f6a140c5c90caa0a02477c56d073e498457a85d102a623ba485ca55124a2e82386cb091d2a24d4006427586fe36141b7839f0d1a09d2078c68f01e10876317821c805700ac386435d86f20d720aac87102a913e61ee84f8915f158c45748a38da230d243dc5d11215046e1b0811a89af135c8be485785d645e2220c0690881214e035894e8e830c2c903470d803a215a334c0ed1825161617c874087ff35d41ff436f9aea21ea1aec70d06dd0c0e3e48668834b12dc1ae817d979615e4134831b034a0c0c14a817d006d0d7625b826917960c943eb8d150bf246d41d380130d7e207c415903f0f221c148448f551c6e4acc1c88fc108a20db48cf8f7706ba49dc07682ef094a08ec2c247b5814638aa361c6b50d1a185a30fc2e50baa0b8a30dc0d3076e175618a82b6896f3c8c890414384de01741aa40f18666050c8e084c480db1314036405181e215bc028412d99b23044643812d15cd125e038829a81e30df4114911a80a308a41be9241030a02c408c92370dae03c2009c09700264acc04b801316b201443228647165a4a4451640138026125c8908ea31a2244846d480ab0d461b0c84991131056094c09187051d6a228c71b449780a2004c3518619092e45241299093206d125e028846f0f6a00c4299861f055230ec36183e710421f24294891e849b0c6c6cd4013892e214c126801310a6014404084b7092e17543518619128a186c1078f4306160a7c1349120928b214c00980510102186414c406d8f7200bc0364299a24209a418d829890a718642378051043a004a1dec64517c9087613883bd06a204ec3da415582aa214c5d3827b043924f63288450878b347c57643bd8d1a0ccc19a83bd0789186e608861b182d24866d28c8e91d3266c50a8971138a24944d7424d80260144126808108de18646d4912106fe2f2c2bc83330296381c3dc424d80a20934009488b84de052c8d9424d8d3211bc30c8da922420dfc1348bcb0af21a3c3468333066a09340a5803505c60fdc3ee83e48b37314c3228cbe892f14dc02844019a2a366a009c0510026166c200888b080a18642b58497089e4a448db488b8b36014420084050c3f24fc02844018b36014430c84010c3e40dc8a4461f92ee10062cd80510c3e4a442004787a0f227c230fc0970c1e0914154812f0e1d183e596864516b11756663861b1995166e02885330b3514b626489f0896f284430d8a0a8803025c3074013896e014429686192292100404b861f0026048c2ea8245206d187e25b80510a5a18648a48401012e40dc307d1270bbb177432389708bbb45ac323812f048a28b2296c4011b35147e4458b32896f4484200c051096e14b420044b780a212dc28f457f86f60c6c464451f8802014428f852d9ca6364c727451f8a3e14cc028451f8a3e14a4028451f812e214439a851f15be2b2c4748af08a3f025c2bf440180a2183c29680510c3e4a44307861f012e))) (q (q (ReplayFast.packedGroup 6 0xd540a58699026621dc16e80af0192360a1b6c8d70bee11dc61c411b869e046c0c2402380463eaa1afc03b00723a721a9c65308f10cb62188f20863f0de4148831183020d5216bccad1982160467742bf8a1a3ff213acfed1bda3a02078c4ff07f603c20f2c23b10ae0792133c26704e90a963538c84846b31046234021804203520aec7670c66400a010c53900420de44648235143205740c082190c86337c3778379119229bc151c3790cbe09dc099831f146608cc88f831681ab035429e4275993a334c2c0915a84cf46348b0915a84b703748d041cd95da073460d421198d604cc636415d86aa057416b8b56839b33ac06ac34d0dda03548904155a44a11fc1f241518d9a1594519413b9d2a102412d405780ae0032056cbcf190a2f8202bce95081215ac7b9905700ae000c19680ad019603d491c9080825b22bc1fc410fa5424aac3ba407780ee2d640aa810f039a054403b8013227e0dfc6cf82750e6a04ec0a586c106de20841f387c9166641e459c410f80ee0734087899b16662ce47548a7e821f04b408781cd00ee08ac009913f19ea048c5998b5f109e2ce20e6c52f02590556292812c827b3a540068b09027a05343f2413386fe0a8a096c0770026043c0968151227e08441bf8275024604ec0a5836f07ce1b1441087c909e62cca096c077168e055403b8a7f002601dc087812d163e147c362882b0e0a20843c48b33026629fa0aac077227d04ce7b08f150cde048c4598340825b01dc08781511d2a10242b580130c8e04cc53e8a29065a04b4091813d029a41843f29124826701dc0a8913f002601dc36288290df62084392810f1d2a1024291856b065a0554133812d024604f40a681330fca29e49378b08825b04b493041338d423a542b58123027a053427b87e51612094c7798975041e04cc0e68a7a84cf01dc58f4155881215ac0a491c3075e3dcc2b0915282a301dc959410f9b3e01de03b8151054a0afc0aa810f06a60c4410885250d46004c36088210f921e648b58a15178a099c655435382a2366a15fc15100ee0c443518013021e1b04410882b0f321c141a98baf057e29721a9ca15041e40045e242119d2a053c108431182aa1e0c152415580ee2bb400982a50bb6306c5e286a30d8220843c483e310561c143cc84fd02a90afe1c49035057e0ed2152d12102a31a8c03b815106fe043c00986c110561c144108799178a09a46b341558d461b04415870510421e646f08327216a011c1c49035255a0ed20a8c07715da0c9c0a886a30026306c85a8155142a04bc6474155942a14bc1528cce82a33a8c03b810f0d46004c360882110561c143cc838315da37841298d67178904b613c8002821f306c03bc0770a4a043c09686a302a2004c360882b0e0a20843cc864711d228dc0aa8a5e821f01dc291812d02a214148b581a70d46004c360881f0f222084323810f146d04b60968077026a0c44151801300ee0544188852306a61a8c360881f207e0db4282835f1a2a0f121afc6a30d8220ac382881f0f2240fc4108789212224b4094886114360e448cf89b71e722c7432c835e86db14144f486a30d8220ac382881f0f2240fc4108789121a32545608391233e26dc79c8b1d0cb204941afc6570a250d4e1888077026a04b41a9814704e90d4e0a8812d00ee0c4429183530a4a04d42b786cd14660d6635e86f086a71a8c00986c110561c14410878911561f241a9822b19ea048c5608d5115ad0d4e35186c110561c14410878911562b0456f8fa115ad0c46351815100261b0440f903f10421e643218f5506222ee20aac20f10fd043e3cc8389107e40040ec87990d460cbc41f815506be043c265876c862340d431b8f3882a3251c03b812d02a204d471882a39aea09d40a5813b06de0ff4036427584ee0d4c13a868d22d909d613b8d7506a622043468e5c82a3251c03b80130a4613bc03b812d00260544055856f026a08ac0e881870e42048c35186c110421e644a290b513222aaa0a8c6bd00ee04b4718852300262fc40a8856f026a1b343788a3282a3302c7d08c00825b366c1de903b10561c14410879900ee04d40968ce904ee0a8a096c9b3002601dc1de8135207620ac38288210f32378412982a280ef01dc13a812d0d46054400986c110421f243cc864722d629544b890af250a28da133d285215d01de096807702a20c44351801304cd0c460a886431005099e360882b0e0a20843e4879906fe09dc6b38b95174209dc13341558d46055213ac0770f0609d213dc33506660e7c1fe840d006909d603b8ea32241099e1ff907882ab3c3431c925c825b14bc03b814f025a05543868e950ad61024133827b000505560a88077025a05540a782750c8e19145238967202e28c20aac14f04ea452c0aa412d80ee1e6c890407786b21ebc096831106b201dc68a8013158214dc26a435986da04b4188807702a2004c6f0825308a214dc8b58865219e0d62228c451219e14dc68a83598d461b0440f87db104e199c4f889cf06b22842228cd1512790db61888151098a069c2d186a300261b044158705103e40fc4498acb112e2bc4228836d0cae19647e0919f0b0e03b43bb44d58d461b0440f87db104e199c5658aaf06b22baa188c15100260c4426a86a30d8220a437d8989108a2b7a26ac31100ee04b40a880130bba1a8c360881f1a2a) (ReplayFast.packedGroup 6 0x24b20e5c1cb0f25086e17683b3043509a6221853c84c3323463984211851084611d871e83db2e845e0903116ed06ce37081d504561bc20d2c6ef07fd00561eb80151be905ce516864d1659015e207805681ab15bc0f6404382e6010c3eb80d482fb12d4831417380861f5c0b981b3042205ce0be81730fae01da0b9c1a5224209c423c8261073e19fc0b94261a24209c46cd870d08f22c448cd83e70246025c61586bf10421f241d7425782ea0d8a100c3df054d06f6943836282e70cc41b4922706620d940be8b1124060da40b9829482b71a8434f8c9e829f212c7b441478b22037a031c9ef0842281a021c17d00860dfc031853b08ed03ce2f9864b14bd03c6222829a80c7018c29c80f080c7010c1bf833500861b7c0318d3701e60d44346827b028d04ce47a8f0081e703cc0a78133028f010c1bf9120828741bc24a4133869a14f2079c52b01e305f4021837f08ed018e021837f08a205f4021837f00ee292a021c0f1069a0984031804301e21a2437540f181e219740be8077074e0ed2078c0430d0e3764078804300c615a40a391ed04562252078c52500c501b606e905080c7010c03680631e4a15bc079406d8066010c036814301e221ec89040f180da010c019814301e2249489040f1808601b4019814301e203540994155992a3bdc647414384d2186a078c0f10286010c58d8686828705f402180f100da18a437883a702860f6c0278dc0828721243158629003e00c401683c50a7904de2ff85fd1f3d04ce3c1863281e734fc26240f180da010c079834d0cba18a435780f1026e050c099804300da03cc32e86290d5e04dc0a185d7069a00c41fb881712b6448209bc65d0ade494c8c88062826714ec20b40f382fa0e9c079804f008601b43788dc081e701b4021817d0122018c03b865d01e618a4357919081e705f41d390210de237043448dc3037a0a443fc40c181de060c0ea406d80863a8c3c1815a808711fc021826f04d204cc1bc8bcb06661a0c344868f0baa0dba021c47f1796010c09b865d04de36a469f806d0af20ccc13485390182151c43187b50a760c94344817d074e14ac0bf818102ea252c14d82010d92455c079836d064a03cc32e868d0d1e0e9c0aa83db0912123c2598e8882ab05540e6413784de11fc6d4857917960ccc0218539018205f429d86290a5606044a58b1b102e04dc1d38267201d04de15f813681e72c641c881370702171c1338911234a1d8a021c47f04d2218c1718bcb0d12010c460826f1ab601b40be88af00ee408429282d706b9010e171853708fe15e4091826910c605f41d384112052135403b83ed008618cc3b382410cba407a021cbcb066615e4134826f067a17e41f28f8305720c5407982b71d8e3f14021823d04ae1d7c88e87711f390f9617288251a4e07321bcce4705b90b8e137847f1b5234fc0368bcb06661a34344868f04d20ae40be83a7067a1bc48ab83e5085a02041fb807705c640841bc82411f0a401c746804b096d0f9623f8bcb0d1236a40be86f122ae09bc69f806d066609a4431857902460e9c81484d500ee14f41f2848f0c3d0f96199868d0d1e09a417186c30c661d9c3d442e392560b8c24383e489ab2c6481083910c420fbc27986cb105246d435f44b780f21c4c2c5876b1f490fb61f684b719110e464ab91e7071a0e4457d426f84de346a1b6c36d046a404a23fc0d508fd030606088af00521ee2262c8fd10d112de1f583ef18c10fb61f683ef189511fe635847982fa01da23bc07718d511461a6815a87ff1b342af43c380ee0ed681082411fb9087606e8978818322bc2b180c1006905f60be80211ae6087489043798c562c6a1aecc9316ba286466086f717910d5636b83c311b9056e3f186490c962922010c15b00420604591415ba24200840c0857880b7056c643402180b61494010405b84320084295805a84c32f2c890414b8c660afa02dc05b1ae6052c445837900da0984134833584e24482130c379076a18cc14d414b829609a425b414b80421ad41bc835520ea1a3c19a814b04c20a5418c91bb07890d2e78b8fd906b63e5202dc05b0a56008202dc24d00b509860ba851c80b7016c14a82710c660a7202dc35d0976016c5918117882209d4814405b9ae6008434c829500b60d2c1308116878b1ad442a8616877b1cc425d41cda00a3a2c2189008823700c420b40218236073408d8021077a1d5414691ec81e321c40788848823700841e286ed02350f1601083bd0dde046a1dec35d0a79046e1148147023500861ae8020865b3c7c1968e60846b08d46214389871217fc3008ff287133e442fe8f9a863f0c7c73685fd1ce50d3e02e841682370de408d83c8863f17fc46f431181c603a475342f19fb63c641ad8f9685330bc417c82f71f8d008601081cd053215fc1888c6a8533008429e81cd86f20c7c6bb81810d060d3a06ac34d22410086010829b004209c414c4023804639ba010c379004235cc445806d01aa15fc0e683b51b3507361c483bc80430ec419e802104e20e240e643bd867a00841d881cc875f13cc8b542a384b6148486984c280430084151831186f20c4435e8379051a0ef2151c3af05460a6a1dec8c90a790ed61fe8dba854700841c48379075e41d434483b50dde232443782a31b350ed635e853c875f09c4010829907131af40d2863286df)) (q (ReplayFast.packedGroup 6 0x17c400482131e0507360748f0680133c747848f1300123c420a7c193004701c40a78023065a21340e643538452024425684e30bc601c41be81f903fe0f2457e83550fba0c6c190908b06a6024425684e303f207fc18d822915fa0df41e486d700aa0c841aa908b0fba178c03881cf0272246c22790288bc708a41be8091095a138c0fc81ff07921b5c0e781810452024425684e303fe07e457e837d07920d543ee8e808bbb023406880a109810b1e31987671dd10916129902c832709140c9801318890aee16383b8848b311c81482bb17aa00845578193188a475c4108789048a094c2ee424585762f540108aaf048a273c1be8193188a475c4108799032e15bc5bb8f29024608a467a81cf148a061c6c08c428577064c62291d710421e248148043155e0aec2eed1e116ed0aee1d88193188a475c4158705048a273c129819716ee18ec8ff82a10576034c52242458bba064c622824505523094324864d187a09b45224245832631142f18c2904e2064c62285e3012e091459245e38326311400981a7018a30f40c98c4500ae048c830825302790916614812f03260914622419383260e1c2958c2f0bc62f5401086ed1a5e14d455789cf185204bc1c98b768bc7311c0c9838d16ed064e2958c470a7230dc0c98c2e8a3f1abc28f43f187e2495a2eec043155d09e63e487890595043e38286ff0e02043a132c27904ca00d22eac1051c690d7e1af83128b3b0e5c0c9459181d23d9a2c7c605094636b22c5c06b0112126c8c045879cfe3a0c2a18e64848f091c021827c85b7039c16d4579a25e443c28584a11f5237ca08dc01b0235159625284a31fdd149e01e8526814b4a3c052455f814a157620483cc801b003405245479f2212847cb452d812e0ea228fc6230735147629e86f1100d0c5e00e827901520c5a289c5d312bd033e1368135019e187c05487e522da00d2221c26d0636393c0548443052a11443f2851288ff09b40b5847f24da0e7a23fc4b919b5110e35c847e86730ce4221451380fa00d443d83fd05220e7a27ec6a721ee20ec64244f7827a065a0b6c62721bd05062f48140819f006c018816d09be033c40944ef928e306a26cc4930cd61b448e744d58dda13541e444b7941a12dc57444d582f20d8a25cc3fd081a0fe225bc12f1915121e2ce84928287050c25d447f8672493a0b7c16f1025035e2c7846501ad029e1be8229014d11e635490f288ef48448f7445f89921aac2ae44539b4e1f0a0dec167037a0582228c33719b5111677a8aec8887137c4cf40cf819e110a080c4b901460c740804443875646fc8ec406180fa0182205c29305220eda00cc019005a105c929414d8bb638da030c0a9029a102c0304441811e2722207c7890f320e42202c3ed00ed0f960c1818119e90ed618d83b507c9100688083c887ff0c6c1a643f781d63a021f6c33104520cc41c08a69015615bc46e83ed12320c6c20343ed94d20f9618d8036876b246420343af807a01ca053c145014d0d361be834c87231dd48c788c28703176c6d4437f9d6618147654379a01618147d1433180ee004c198436f84aa0c9c1a2433186620d762ed8f5486b7176c72090cf191d0cc6321804314d2475c41087890bb62bb450a8331256624b4647869d199e148c18d8cab0afa40bc827838722710cc62bf8a6885ef020418d829485c70e1c2fa42cb825e0d1c2f290a2836f0b2c0db42a9832e36a2126c24d15cd0a9e0408d3a85031ab4140400f86b6003a124c04304910a7e023844083271a9c6e6400f85ee003a0a3cd550ad2064c0a3424d8c922ada0e1c37d24e5065e20080a482a319fc2e587e4815b16744bf40a5853e02b412686bd0de202946cd83831a86054427f88ee82a315b41c1880702a2117c02791cd0e060eaa052c6bd053e09340098043015a1bc46cd838302a21b1441087c91a860cc44bb82a91e2a0b8c09183e7073e029434586850d1a174c0cb89830386187a14fc52f015a366c1c183311a560a7c1cf80a50d1a25ea052c38301490a7e2928c2b00261b0441087c907ce0a7a052c39f0ba61f94052861e815b0d740568405127d02b61c08043049a004c1ae82a706de31bc63386c510561c1441486fb103e40fc413866710421e643c480ac86df1af437886c5103e40fc6cd8951026a1f446378c690ca231643748c52854f0e0400986c510521bec1ae85230c8a0a9c2f190ed199d02b61bc80ad06de0dfc1c89257021e27521c8cb81170a43ca1bccbe313b2315c39f8b8686df0de44e9810f156102b632280ad06dd0e06297835d8086004c1ae437f9566240c4be437996fa19145cf436f923e2fe21b6c4cf24d10d76154897704e21c3a1a8c0dd0f290d3611483ce82831a2c0a08ba6853f0aa483c85e2849b07b4126862f1dba0a7a19ec56d0fed0cd68e7866a83db09340f6424f830a05ac29e41ed83da189c14b41ed8026093c19a837d0ada366c16e82a1011e23bc1f38523029245a411481cf070e061c61586bf104e196c410879906ea07b2127c331066a0df46cd82dd22d20e8412740c18302030219acd9b06f60b94412829482ef00dc0bb83628663183c0098d9b00ee42cc15086a30d8220843cc89b116da24a2127c24f056e18bc88f8af4861f0c6c18742e385521c542cd42a78c8a33b213dc453158109c60978d4b1a3a1afa137c12f14b6) (q (ReplayFast.packedGroup 6 0x29c136829300862c240128d1508ea0ae405b88bb0052350c33586df1ad222b4045808d0b7a02845ab885c816f3454136839f07fa02dc053829306362c2472e862d00f611d415c8695017a09a409a86e1091e030403b80a119c90306066816e817b01ec34a904705b202dc0538293063618b468a847505720284672890f00ed02de053826d073e0a4c18d8b090c5a4a4468a807b08ea0ae434a80b703e207fc05e807719ca03042b385c309160282060c475057209a409a86e1091e028205ec1ff03e207ec1c382930616186441791eb08ea159c2e1848b014233942fa8c16816f02dc13688bb0116244c6a140b78636036c90140a79a2a1972048c62d1a2a024425785c081231a5403d826d073e120c37082cf026a4a4468a847d01220c7418a831b07fa2c2472e80a70d021a0c8ac80350d76059c1b1910b237e26048f540a78d2a01ec136839f09061b84167831b1a2a0e7c242809107fa39740538913074e07ec45240a7873e12140488e5d014e12e41e140a7826a02441cf86950d2245641b284e1102201dc27c8241204206c47768f45035a3b2203dc6850d9a1b4c68a826d1ca219741cf807b009e42ac1728293043101ee344867d061e45548e883a6804b1a54055802500f6412c34288a31ca901ee83480a70d9e009467a83830a12044c04680ab0d2a01ec13283fd24fa470c1f08f1b1a0101ee0128cf507061424089807b076e0bf41c180250a12023467a811307e6054c05386cf01561a540cc82b71b06144c26d855302fa02ce3168268814f00941c18509011a1a04834826d076e0bf405381990166119445d40b38ade47cc1558428814f41a41c180250a1233d4089807ba08a031c06d8f1b23e616ec03d4025843e089c053817f04da0e0c2b780ab03a6358c06983b7118e1194012861e814f029c055838304da18b405840a781560e0c053826d081602c6919861e814f08ac2b788ad044e3d2405580b1014e4a4410c81430972336c28e40b181560e0c919826d0c3d029e7a48077045615bc45680a7043e02ac23a82b90162034c68a8ce5060a02860508e8703963b12050d26703960282058c0ab0ade0e0c2f68265245a0352053c3fd0ba23952050cebb0c0a3aba03dd1f32386100c261407384a61c144534055a042101458c40518bda1042017c03901c6341c858809880471a2c346812080371ebc576400989ea105a000c22906420c6400d842d00463d7c18c91bb06320c8418d801b045210b4011800100fa0a4c82f805500e6036c028828d06fa00bc03d83f300120f2437687671ff9002600d8321085a01f414980510636002402a807300f60efc06d90cd06420c64822854f028e16fc12d8d2309a214f203dc3190636006c216807d05260c84114802300e6066c4a58ffd002631aa017c18104520df406080ef0da21b6c2b685690a9a490c6808769005e00c408f85d90d22145c2cb407384520df40c0880480ab08a4028837d09c607fc0fc83c90dae0652028c1811add000600088eb06320c84114801b085a008c15f828f04ea0c6c7ff80551a520cf4028405580360c641908229085a008c15f8e13000208642b7929a80a31044316886503da0902000c319064208a400d842d0046069c1d88051093212c402a806501d201ec0ee821300e61d5c000871905f63ffa03dc22906320c8400d842d00463f6202ac22906320c8400d842d00463a02028c319064208a400d842d004600241be83c906361b5c57e87c103f201541aa80b109220f9c3f986ed0a7a073c09c8123019a143402890ff1ffd014632783c502aa0e141204023895201ec57e825c80370024114837d034e0c6c19083190762006c15584a900f62bf41e4905509820d5404080a70142022c0fe81d7088e14a42cb91dd0d02138411c85d70cc20acc02880231cf2397c73a8e7f1cca3a1c084863f01790146114807b15fa41547ae80511ec901ee0ff83a51aaa1772028c2291cce0aac1be83c906aa146c7ac803f07aa111c03c8f5b1ec61c448878cfa804703a490791ae80373fb4011801b06320f5c8dd805100f60a4c14683891efe3e643a4900280f73a1c3028e6a80a323443de90ef1d023ffc1468f951b563dea011c0091fe9006e0048229034e0c841d8802300f61c5c2f88145042607740ec801b1e7e3f5c04683bb1ff23fac2c28f92803708a40a7802300f61c5c2f883b1034e051405985a3042602fc0ee87110e0e447488780b70636006c1eb86030a0a165c29f8df50c8a118200dc0710a32006c1ab8fd521d63e441108fbc803705c43d8801b00a105161148f5e816f053c038800904520c6c1908185028a063c05b80e901c63db4755808b0162138c23a84b11ed63dbc1eb81cd0f6e48fc22e863f24323d4a0e6c4271ea1063e1148f5f00f61c5c2f881a70762407478b414f801208a40d383b103ae07fc0fc81fd004601ec38b85f104263d5c1d8807b0e2e17c41098f07076201ec38b85f104261c4405c912f226e3d6c7ae8f270b1611cc1ca8190804703a47af400984520df40d3831b06420ec404884ad09c6075c0ff81f903fa2bf41e486d706aa073c02a80b121161f7409c85e306a60a3c011814f0a520a9c2cb8cf308ce00d411c8009039a063c70d8f77075e3d5a0c7c0e90b22063c79541cd839a03a47a841cd80f61c5c2f882131ea100260e6807b0e2e) (ReplayFast.packedGroup 6 0xbc7c781811cd600fc7cc8089085a0304388910f11a217e41c48bc31f1a05fc7a78669103a3e2a060c0791cd500be7ca843d0023040c04d81811cd603a40178f8f007e004429581751e163e547c88d7f07a601d461787130a1617bc7cb84bd08ea0302008c02f1f1e005c0c08e6b007e05fc7a780e902ea3c2c29e850501c201d4388912f0e76004481485db1bce11d408640e19afe00be04d8f9520aa043401783fd1f2a122423e8017021605d4785809b030239ac29e80e11f2201741f381231b8a371c7cb850b185e10cc7cc86230d921b1c2f486e109861484255824b1f36055408082011b421152080c68f064a0ccc2148d4909e100be7c8810d1f2a11f47c983d709163abc2448475002e042c0ba8f0b030239ac29e80e100ba37146e3834f02023e5c2858c2f08663e6436486c70dc20f7c1a48159034e06fc0178f30820304047ca410b8302042c086c4bb1f29042e2828f911f2a05d478580cd020705fc7a740cd9cd6122c757847d1f260334219849b07ae038c1b58475020610ac3c981db0e22107c89787070e76058c22e810b021a1ab42e486550ab5040e73580e300721052080c09b20a903860888f0b02263cc4070850502be1cf437a801720ee11d40bf81811e9e39ac0748f950916203475740e1802e046c0708f911b8a371c29e81811cd604048e785e90bd60a6a080c6c71f3210cc11a865d1f35038608a80171b8a371c2e78ef1239e1abc29e4017802e3e5206bc1811cd5005e00b85330975035604d84a70981033e25484c0819b22c449d401788ea05fc7a784e7030213fc7358f8f1afe03a401f80751f221c4c2f78016818f142c7c840c58d623cc2060c0c507e902f63e39137127502c60d58f308137026c7ca40a182f63c2a04dc0f501f23abc735879301423e6c07c80fd1e9e03d475780ff1f1603843888713226e1bd405880b7017a3b7c060842d1cd6019401c80831f2235fc2a3843309fe017433482db1f323e347c4809b1ee22e6c0b28475034e06ac83b8d171e61026e02885ed08ea091c15c809a818339ac01c85af1f2235fc219805d1f32489423a8b9b01363dc415c82bd0bda091c7c440b181423e6c07e8f4f01ea3abc05b80bd01623b7a05ec71300831bd402040b783be07740ed8f971f1a3c2c28c8bc281633e4438b85f10e2244bc0508f9b01f239ac03280fd1e9e03d475780ff1f160384058849b0a8e3e4c2d780b70a0a1464785815f0e6e3cc205bc5af178615447c68f3107661f32058c711221e020c3348f8d016214145e18f97016715e40ba8f0a816310943d9860307a23e3c7c9847d0a9102867c884a301fe3e2c17780f91cd603d4757803901060384050924701fa3d3c0ef8f970b5e1cba050c0fd1e9e02840ef81db1f2e028e28c8f0a81433e4425180ff1f160bbc07c8e6b01ea3abc01c808301c2491a048c1d305423eb2039c3290d8a21b477e80731055012e1368196805309b401483cd1a2a4a44025813507ce394433f85c50aba0094021839b0122004c3628ff110421f240c98261014227c42108a10814341e493d8aca812304d41f38ce51792324c5778cad0652117a025c26d00520f3434a807b0dc2123c058402980520284048862d1a2a3394014867f0d1a171430c929100f61a54120804b0ac61b8409a8c4519de329c05186e710721cb430384211959028e1c383652041012e3168d1500521974048824104da33942f485d10c324a4415c85db01461b7c09a905719de0b6416a8c45195a108480c8f8705ea3f24025874d05ae13f2051c26d012200a42e9807b0d2a1b849468d430c3e1234948862d1a2a09b409e865d048214f423f9021074e4042048c0290ba609b404881351a86028406780768143174c8599211078d0246136813d252200a42f4862d04da01ec34a853d0ace411c2bf925300ee19fc346836502a20da405481fb122500a6316929104da009468a807b0d2a3974584839f07fa00a4220809106f6028416a80b300ee0fe491e8035020602441bd80770916028c24282d5026a0f9c30c847504d21b140b388270cb6226c4c0829500e206044178363037a1e9429f80b71f023fcc7fc8eeb1f8608f4023801580d6022400a40b7887608d2059c69500f609b41cf8029012218b468a8b092522009402180b70362339409a83e7030231140598421014e3b9205bc26d00520a52059cc751746140456640a19a2a09b401480a10d2a01ec1cf809106f618b423a85db00ee19741d3902104823e147e88ec904223e92050c0b304da00a416f82a101420e7c34a807b012218b430c8101052a060c0bd818106c6221c5ab8582816709b41cf869500f600a40488135161202ca050c69500f609b41cf8029012204d436f8441161218b401280a101b6037413484b501ae118c44d85c2814309b41cf848b090a1a5403d802901220b5458480db1a2a04d41bd86df0c5a009413480d70cba0282053ce5b15dd028601280db2206168c31680dd04da345415c84b30b660eac050817b06c60f0a050c0a11fb207740f18f268143028473b8e790436399a050cfbf010e3fb47ff8f7b0a4e3f3a048c6e1091e0b92014c26d073e2c24316804300f6009434a831b062a0a4c18e8091014e00a406880db014208dc4058269026a055c370848920b614540c284b30a2e1362050c07b0d2a05f416c90468053))))) (q (q (q (ReplayFast.packedGroup 6 0x3d3c044842d1f2a10cc7cc90231f36028c7cb81e91be61e3c39e8745047248fc3df845d085635ec32a88e301d6038c7c58eaf05a24542024c0491cd600b47858f91002e3d3c282850b1f2e013421684711f2901367ca8f91002e3d3c0178f930312013429f848b1bea02f4757404980223b7c735803b005a3c2c082802f1f263e4424d80171e9e3e3c6bf810900923e5c2828f95031214fc6fa87c7226e01e2026c0171e9e16cc04d80ce805b004476f8f0b020a00bc7c98f910936005c7a7809b08ea3e540168f8f007e35fc0848f9709520402024c0490f6601163dd87bf20d61c6c1219212807f005c0c18f4e805b3e5423a80171e9e10f43f740179f2a00b4022809d03be00bc7c980111dbe3e4401f858b009a450400b404d805a004476f80451f1e012404e81df005e3e4c01f858b22f644dc03a8603009a39aa00bcd7f02f6005c056403f808a3e3c0178f93013a12740088edf01d203b47358f8b02f60a4c7858f99020a10bc084402d807e39ac0168f91009b005c04e403f816a004476f80451f1e01240178f93013a127402e842d00ea1c447c888310af23c2c223803f009a3e647c5846f10360e2202ec071008a35fc0c9404d805e3e4c0fa877f018900b605a80111dbe01147c78049005e3e4c0168e6b1f2235fc416402d805a028201fc09b05da0ba41778f8d1f123e6c04781ba805b02ec173802f1f2601147c783d500223b7c024809d03be0224082909f0f1e00fc73580af1d5e01340168f8a809b08e41468f71047a01747c4402d805e3e4c04d82ed05d20bbc7c68f891f3600b425585a30fc100fe8358717007d01160228f0b00223b7c04e80c7213e45043ad80b7009a02d491085a3016210b40178f93015e3abc24584ba809b02740228f0b018e004476f8105016210b40178f93093a077c0448dc51b8e238c07280e91d5e39ac026848b06120ef2022c17b01663cc4022853f1da901167c880b102f639ac07480111dbe10b405b802f1f260ddc38887170e0e17c46fa804508ea12ea059ce6b00223b7c0178f930a8a0272058c0b701723cc404680b103ea02cc0bd8e6a816700bc7c9809d093a077c0088edf0136019401d80e900ea1c4438b910f0e0e34842f882e7042a037c2558f9b1f220f5c30188d10ae6195423040b1813a004476f8f0b016239ac01d80e900ea1c442bc8f90816302e421e802f1f2602cc757848b016230bc29284ba817302740178f9300223b7c08385430d6216e4735874b228205ec7858df31f2102de0088edf034e06bc6c98eae813b3e547cb809d0147026c767409d9f2200bc7c980111dbe10b406a809d0a0a146430180c11e150276216802f1f263e4424d806b0112004476f809b1f1e3e542548449088e39ac7cc80e91062477c23783890e2202dc38c82e701be07e40fe8f311e1606a405c405d85a20ac2017c0bf1d5e028c7a780111dbe06bc7ca84a7013a3e3c024805d08ea00bc7358d7f01c102fe05f84811f2902fe05f8f94818341b484f40bf814601747a740a38136028c7578f95094e120406040a3830603340498e6b01c639ac282809d1f1e004476f8f911afe15ec388910f225e1ecc05f85472426028a066c09d030635fc008809d1dbe039c79881ad030639ac7c7804901c211d406640e7810602747c780111dbe05e478581051c163e5c0f48f95038e0b9c7c885471be6142c3a288e30f7e038c07387b31cd63e2c21782931f3104266f9850b0e8a1efc3d94103895e486a080c5b5098103160088edf03de07d40628f4e81af038c3b0409d813a035621e8f94813b3e54253847d00ba02747a740cd81363e5425380c18b7a1302059c0111dbe3c2c0ed80af016611d42d086650e3a1c1c5678df51f2102ce78580af01633c2c7c885a924e102be0088edf213e1cf437a847b0b4100be22480111dbe026c240802f1d5e1c8c07281af0be2011426140ada13e3c2a02ec4a7013601747358449097d017625380111dbe026c074803f0e2e17c402e81a7035e3abc057801f08d50176253809b098201162d185af042a077c7cb403f80220ddc76f402f80223b7c23a84810b423aba016c09b011e0eec7cb80111dbe0c1c2558f4f110e03b40ef8f310352150c10a88a90b71005e28580a080233e540178f910022005c0c08e6b0b7a16dc2d78f4f1f2e00fc7c7805d1b2613fc75781750a4a14e4785850b185e0334219841320ee447c7cc802d015a014415481a3016227ca01fc0110b7a3d3c2d78f97030239ac0748f91086200fc03a80b30e2100be29b8010802f005c75781c9002200bc7ca40179f2a005c79881bf002200be6e28dc70e61005e00b8f4f0022168c0f0875b22823e5400885af1f2e05d47858f91021237ca00bc0110b7a3e52008c011085a3e540178f8f0182005c0d380d508ea1204757804501ae038649d80e30f8903567ca80d50181005e0608f950136005c2408b70802f004400b80811cd5005e0088f95088e3abc7ca80c1094e026c00b81131e621304008842d12761c4c37a80e3005e3e3c0228475013206ac0814017802e125c0218dbc818305d47ca8011088e3c2c7c9802f1f1e06047358f91093608247c880670a0a142c0608f96817312a401f8f9108de019c04d80e903b614c48ef88310e220e2405c871917860b9c7c680df071607e40c88f3081833e540088f910936) (ReplayFast.packedGroup 6 0x12ac8cb8225119a423c1e484950f9601520eac1e31c6500ae01581ad835a385202ac223056a0d3a015c09303b2064c36d86950d2e186421780551c5a344c208811b0056014c243405583b2064c21786190126015436d86950cee19cc36e86930d2e1a640f18d0b1b6e14f40c085bd0c26372c6a781d51b3a18040d7898683c70bf40ec869700560ac20f0c6130ecd030e6d882c11bb900660ec86970d2a1b6c00c84c501a2076434b86950db6006423780c30dba350c25f828f1c9907660f080da839b38442858d60835b0a4c68240db839a1a543498e9e80ab076402a80d101b6078c706405580aa06b46a084e2835b19dc0ec81ad0a4a1484706405583da1a5434981f11c1a03fc3fd805483e307c40f681f503fe07ec33c41f5862a0eb20f8c1ed1bfe1a4c03b902083df11d42d041ed8cf6336a0f1c6770ce6206c30b41d983b21a4c34a863303c3111c70641d98d261a541808e1483af33643288ce0839b004c70a405580aa37fa0e4c4bb1ffd01ae0358f80801b378400685ac838f0dc4101838d072102de377807b016d04560f4850b022906fe009804304e2006a0decadf014627f20ddcb91131d02260448a1e82e705cc51b412d89f604b20d8c0430035039e6b580e70ea63ada0d6c62b22ed06ae505801b04e2321a0d1c25303450006000834c8347093484981a28353004c15482531bc2068e4b18b4c8337094c02181948333191c50a41958d7a178405940e1863e038209bc1370f15064605791a8817302e456f418f827a14f20c4c55f028201e209bc13706f105f61c3839082e7191c5e241718ace01ec22d416f8d2a0cd20b2c6770d2a37aa041c0830f1d057e041858e82b3020c6fd41578106421a0a9c083053d05460419246829f020c6d64147810630120a2c0830aa9050e041849e8277020c38c413981064602096c0830aad049e04185028243020c3a3411581061be2089cfe7126a3fc2088c06d21b9025604a892c821b27e4085d0cf18f104263218cbe820f09b4052410184da13da075c19722ce04ec03c40e79ad61d041608f7481c339c474986051d3502268498172810b02ac41a4033824600ca041c08501061b140098082810f010c05940859196010c41087991c46006c041c08311b20224042808701d621ac4a986fd0ffa2112044c043112e03ac49b808712ba254c3a8908501120d1c09780e68113021c4a986750f5a083c15d4085810a2582043c0e110c102164aa80830112021404388cb16862362044c089010e1e7433886431dae25240808897020e232a080c95d02022502083c94112ba0214043889d04a63b6a080c277113903864ae80830a722364080810712c2042441b88cb24ae0382084c085010e1e645a188ca820f21ac3238932820304044aa802520e1040647f864512a9020e04180eb8a722572041c08301d625740218101110a14ac48a892f21e21e7c71188be820314d429d852b0dda04043f58701020e388c084410782021f9c39587d3110621e443e84cf0ae644146f281071119042608087e70e561f4c45c88bd116a132c2b991051bca2314083c51f129104060428089124e40cc48240eb810624e4491852b122e133c04280890086152c56f87eb0e02388c5d8408392ba1bb434988cb0086020c073c5351219020e0428083112e388c0e1879f13322182070c52b123903561d088e481a720843c480cf868e02ca066c34115bd031e7e68fd507663d6a062ce9f18da009463540c18192488a05fc5ed11d902f630e81928177017c12440b9a3c22ec205bc569130500261ee8008814b219405240b59d2a23da059c01b15dd02c68ed90d10d12438c8ea40af812e1b12056d1e10eea0036129812310ca0032014c26d0052065a051c27118fd028694c8bb0813b33bc1c68c1e81370dfc76640919a32023e71f84311c6501e6584819680eb3ad4378406b8dc63df202ec3890831013694a91188037006c578804d00ba0f9c03a404d95e2004c8eb881f207e013456b86e9226201ac56f405d95e2004c8eb88210f922bb46888049158201342228625155e09ec1f58ab7004a18d402e4075809a0124850870b04f5012e012804a80bb2bc434e8a91009a2b5c0248ac11312063449387e70fd6208c38086c123920172035c52515950136688804d00d6065a026ca91009a29fc197801315da2bc48eb8397104249641d4404d95e201d456f8aed1522004c3628821009a26243d7882b0e0a20a437d881f0fb61f2468888990e7e2a9c18b812d00f20e1c1cc808f16562c04565408f8d3a0d5c0248ac1112e08341038b0115961324857857d227a049c2878873227501e600986c5103e40fc57686cd1a22478c8338acb09b633f203acaed00922a4400986c5104201344c487af0f921e642b18d110d9a14fc34a8ac11126225c2d18d91154e2bc447392a706e20e3432b86590c6e082c102837511b61622035c26d143d0126297804915be004c35086bf10521bec8768af080bb025c53f404d95da344401287ae8093148c565404586f608a42b780ab076a0742019c56f070602ac04880d2803f00cc00f827c807f499c743402f831a4722016c38d0a59005e2b382a88023005c7a78179007e3c2c7c8802f1f26004476f8e6b0076012401680450c0500b602480111dbe39ac01d802d1e1604140178f931f220f5c24d806b002e)) (q (ReplayFast.packedGroup 6 0x14dc03a4031840608ac114803107722fec8578bf08153049c00640a38852003201ac6a106d900c60c880af10521bec410878902d6080c01890e9064a47bc885818300860a5412985ab019900c601880a1116e471c8f781908063064422880a3006209ac18d82a901521d3a018c231032203440b580a1006a00c426f881301aa05fc19c811d0b262cf201ac19101a21af401a84dd0a5246ac0c98b3d030607cc0a540d18322025c35e80d10a5218cc7808ffc8147010c2918191015e208439280a10406028c2b88d8f001a06940ca81a90aee2b7c63f89fd025e06da0d4cb6b15d1069605788210f92192c0d2857712e6289c0da8a52834b192c05788210f921e2456f8c7f059625a2051c2030142064429180a2832b211c4b540a3812e37e456f80a3108606f2050c0a1032314a401040a1832a33e41158adf1762148c63f8191015e20843e487990f12025c1148203034a192c32481a901421c540198c5117ba071c62e41a98f12179405c41a584560654101822902c906561018194832308a41158203026a06443258195014329840508a3c832b4a2c0574191815e20a437d85ab02cb301c0508cc882b31b4430f90fd03a102de36783fe810b02dc0428da8828f1a242ba8dde828b04bc5834141815e005205dcfe51fc2150c79d402380461f92019d1e10eea094c0194019803202ea05fc019017d04ae00c880a824f00640e1412580320692086c0190365042e00c929a8213006444f40f98032412a06dc0190389034e00c87a6818700643f6409f803230ca049c0190e61024600c877a811300641e0407980321b8202dc0190d21015e1368014804b008402d802500ae148c35e8043002a094c091873511f6034c35f405b80420054129804304da0222012c0210096366c010801504a6010c0128194802b00840cb801500b601e42ae8e950281016e0108197002a15bc012801300861af4362882122d6016c86c80b280b71e6403b837d0d7a02cc0ca8a7102e608a40e7840f030e0e5c4ac913f058628aa00ac02109ee064c02180210026219400a86bd0322207c81f88270cce20843c4815522be02cc6478c8d13d232544848b330b920a94304812507c642440958cc50c0e31cc11d83d9028a149426986e918fd005602180210026065c23a886522be1afc41386671042202435e80b304e228544cd8a111436217c1938de10b5a172414086510c12391402381290c0e356411d84cd0996049c00a87790c8e4804320402f8ac60032010c02100ed009e00c872880434484010805b004e0fb4428402787da009c663802f012217ec0064091805e0fb495990a1103e0dcc5dc405b808a0fb43068013004e12ec0c983ed23ae20a437d8cc70b4a1654291841100b63f8a013c027002600bc0428569045e1bbc0488123013e0c6c1e5838704b616c42b884bf0b850246009802f01220fb47948bb8810b006411786ef06f60214825879721b60f22017c3ed19c1009e04883ed0042004c0138b51064e1a8c85a852f096d009e00c801306f602441f6802101260694006802723ae16b441087890f3200bc29781ba804f0064048809306f6030c0d2800d0ace364401383ed160606346be40c387da06a2049c01307da265c504832723ae208440f903f00321e6434e837b034a26ac0068d59253a0e5c5b6863d0a81024601083ed15cd023e37a81ee810309d40c9401d9b5e469c0a3400d821232dc006801d14ae00942cd401d85724512006c01d001a330202ac3ef032500364fc800d037e31e200dc82b0e0a20843cc920923fe1d948f4400d8a5e32cc00d85a304ce003400e8cc1012e4424661401b803a3304021801b0a4600740868cc0803b010c56b852b003a32645d58393025e27e2006c055001a33041988cb6801b01546608081168227e4009800d021502060218ad680ab010c56b852b003a32645a0809513f1007629a8c78803300640bd801c8033006400e8081011e076402a90f50d2a1a4c3b38e4c811f03e42d787e88033036c00e8e0d0d2a1a4c22586330bf200741488055003236c470c8d611c2237bc0088183094a07a40ac8d968103015400e86730d2611340b24055803a020402a801d1c1a03e493c40559c1a007422484ab003a03e400c8def0d2a1a4c25f8055052218cc6d88e050bf200440f28dd71a5a023c3b988d307a61efc704849b0b5e05ec0e6842a80ab1a5433b86730d26078470a401d803a383200fc1ff0759007600e80190529007600e8e031a0a006434a86970d320a7421f805121f611d4047801f00570ae40e5401d80320a746828e050862111c0c94019805606b47028e0d03b2064c2188055003a0064709881b119a11d40e5808f9c06122c6964055803a07640c986950d2e01542088475011e393424581cb1a79023e34a869703b2104423a801d032610cc71c848b039634ca02ac0710186023a00ec1d903261a5434b86990572007400f828d21f60a3c048401d85720074706805503b2064c049877d1c25024e049851b01230244061c0c31c4a3432061c42f0866342a049cd3d1a6610cc67840558526036a00ec0c305720072015c61903b21a5433b86730d26078200ece0505fa024c0ec81930db61a5434b802b00e210cc21880551c5a104424983db082e0074158405585fa00640ec86db0d2a1b7436a869701fe07541918e131036) (q (ReplayFast.packedGroup 6 0x3ebc2a18f3480e70cec2ec805a8007000c04e40638006029a030c00319c9015e00182408093000c93f4045800632b201ac003143100ce0018cd08063000c677402d80062f22014c00316b900960018c928043000c635401b800631b200bc0031d3d005600180c48027042c3fd40038026008401280150006004c27b80168007005c009840915ea02bc410878900861af412982730006048c0674015802a366a00bd121002b0054154826d1b51005601480130a5e005c06685330a460054136825f04d6094c05788210f12064c0218031017200cc26b802d07f2061c40c90e9003626148f089aa803700c40ad8043015e20843c480b910521bec3928045003647841a08b9d176e19b4337832b0069006e00d8031002e010c2cc85aa808b006c0218031068e392455140338026033405788210f121c9400b801b008600c40918889068e22bc5518985151e23c4006402d802a09ac12f80130052085c06684d702c20c32014c0130a5e033400a826d04a602bc4108789002e006c0218031011a022c42d888f068e3d1c4704015802600cc00a85330d7a00a431982968053004c0668533002e148c0198029002a025c0c980310d7a18cc70b802d1fe248ec27f812b00c61e1416340338026005406680af10421e2404b801b008600c44a18033064a01141fc84d7024605d40c0829506860d8c18582e31545011603080128067004c0308013019a14cc2b580290d6e006c297913321d2172c69b81fb02ea05ec42a915509ae0a543848251059e115a014c02900360d62016c013019a025c29981930ad6044c0c0817b105e0e7200bc0570c8e011401680130042009405788210f321e2400d80430062005c0248aa3006628fa024c045002e4484010802d0026009404b804300e6012200bc045002d015e022803119b1012e0eb8cd6808b004c01680b104e6098c2048149000500b66d4804b1b35008629980128037008405788210f12006c00980430d7a05cc0569120805314bc009401b80360086066801280370dec18d80af10421e64010825303620b7414a82a102ee0e1c3d0801a804302bc41087890026010c00d91e10091006e00a801780622ee200ac1010027005435e801b04da00a402b81971ab6004c22185250de1004e00a801b002e004c0d8827100963c544f8801500363454615826d020e00a40a088210f92005c0d886d90d9e1af4264907907ce39542e288150a7a024c19f8f7a8037005c00a81b10062006c1c18021015e20843c48799005a03540918045015633d40198203045202840b28a3517390116016804518aa14a40168021015e20a437d80310b2a1692022c02d00361af402280a10a79011600b8021005a064c02280d5024602bc413865b103e025c01886bd049e01c404f83eb00ee1a74631409f8876064a03bc03107d62e0c0d881310252005415c803107d20fac27488f924d208fc0964045815e20843e48789036200c41a091e10cde13ac1f58b82805b006c01080af10421e2400a81b1045600b41a3812308d100b600d8021002e08ac00a808504a600b40228797076e33d49028256808b14dc115809706ae1af420880451eb23f9c73d863301d200f418985f90e22004488e8286808b02bc41087890a6e064c00a83830ad202143cc8097036200c41f58c6317be071c5c1402d803600541f28da8804301dc010801b002a010c018804503460bda00dc013008600c40d54017802a1af400d801704da00a402b81971ab600b40b884430a7900b664a8015002e015c68a802d02aa14b2016cbf1071a2e5200dc0150062041c64340178062321a00ac013002a02bc410801704a61e240d891e102e5005e5389121002e1af4052801b073e1a2c346802d16020e1c4d085b0805b44840cb80a5002e1af40c7401ba24202940cb80170d7a063c8908197002e02948b583e705a600342b180af10421f2427584c724a212e42068a710d7a027c3f291eb0ae23bbc3c64015a242066c00a401794e2004c89081b1002e00541298d5702e5005e0b9801b14e2004c8eb88210f1245ac0d891e124b6094c00b80eb0f321e241be822f02fa2bf200dca710026475c4108789036213bc0b9802d1e5e0ca48f08637003503ae0cc8970802b029400a40d59e2a06c202bc10700ad02b605680b281a31e1c4f440cd8a660092058c0eb032e4a4c6a28188806b02bc40f87db104e199c04b8357084242b4303860b0a220be414190f90ba900c61c081b1080a02bc41087990f1229a4321803100662f12018c0310bb63902018c6430362101405788210062148c13c8c8e8063190c6558031080a02bc41081b10f321e2453485db0c862f140198e408063101405788210f9200c40c98ed103621e243218c8f006a048c05840358362190c20280af10421e2401a80b18eea2f1201ac405012e06c41ae80af104200d42b083e70ffe177c321803103261a8440f882b14d20cfc2ac8bc5021e05341bd81250a0e333a01ac1b1080a02bc4108789103e003421191e10162177c01a40b18162148c1d140b1880a02bc410800d0f9200c40c9918b0b9901d62288476800715ac92980028063190c018853306b606c2018c40514d21af42b78383015600c467a81d3045202c4086403194d214cc0d88405015e2084055838310561c143e485db0d7a048c30a8253076e0c2c018815901f2) (ReplayFast.packedGroup 6 0x30548db817b03020ec47738f5f1e2e3afc0ed81af01ca084c0208758804f000c00086ed07620d5c6ed8631002a009c017805b006e3d7c027817b05260a448db8f171d7e041c450404f9ebe3a040c2875d05e500de00180370dda18c400a804e80b7000c01b86ed0c62005460a804f8306020201bc0030dda18c400a8e0f24be000400c8411006e0dec8158c15063648dc119818300120b9201bc075000500be00180270dda18c400a8ee6804f000c3768631002a497c0008043003226a41a780030a760604040401d804e0004012801918fe04bc5014015800600740c1802f0432497c00a9120805f000c00e80fd0b7a130c253818309761bb415183c7009e4484001862d008a0a742448088802b000c00e85bd01fa000423884c309761484253902b091200bc0538014803b00d400180010dda12ec29080630912122c23e801d08020a8c369837b006e42e412e9197101e037424c82b3225a029402d8d770cfe01ac236828d126203846e888f30a8601bc05c8f330bfe3d2a037cdd1026e07ac03b809b053238ba035c0010086006408d89011f621f7c02e8b571426261c035405b800644b402180190d8e18b4084811b120201cc29580aa803b000c25d8063091234dc245852100021acc6ed806f043240ac00e825d006e01ec2f484b900b643ac043811f033901ee01b80010032046c480819d055e01ea00ec0030086000425d8063091201bc10c902b1bb61acc1ab847d0916148400c80dd093212a425582b3101e02942c38311010e042c147912d24be046c0088fb105322d5c41987f11b9e00747d940878002010c00c807b0bda17a4073816f16ae25c203dc0010086006408d89011f6223545ab80e712e101be0018ddb0dda0a4c0378075a4be4482031c0030dda3054022912080c30054052405f84aa299c6da8a2c800308a400040578d4a1a9c65240138c5a000a000c001009200d425d800306fa1bb41e780130092006e146828f0195004e001837d0dda0f3c18d800300021bb41be83c9079e0bfc00980ef01ee06040dc8ca90526023406f8ddb04b5004e00180130c5a0a6a009c049000200d425d8019022d0006001853b00be000c2b786ed06fa0f240308703030207dc46e912d0a5614e4290822d0002015c1e78063090a006c00981251b120a2c30282ac80c7000c376837d079201840fb85390a420004080406180061bb4030837d0801018600186ed06fa0f3c2b78ddb052608645df405f80061bb4054405780061bb405b80f8809314ec001402da25a000a012c003225a010c00c8ac1005a0f9c012804315ce0116001917f0c5a4322016c043006a00b456f40358a72000a016c02d0067010c578402d8042010c0168479159500b60218444804b000c29d8003008614e456f801915820154016862900860064560805500422b2c26484eb0faa196c0128aeb006302b406a402d800600640218ac100422b2c3768d7907362bc4575869b005315f408940258006010c30c80bd1af22baa010c52b0005005600a80ba80373a5c80d80c52049006629a8002802f472c00140158b0e031400c400d8c52000e001852f001a000c2918033005a00c4022859d00510036006816d002d0036001865d00ae14cc006815d0006102405a813d05220182006c0030a66003402b865d0391003629780038036005c0438049002a00d4012800d005a06340018144801b017c010813500f6012400a802f146600b404e8035004a000c3788145013e0032024c0211a2a00c400a804300c61974024826d06360a540c08eea80bf00b400a8045004a010c0598063072500667f78f3d0a863faa004c0af0c5202bc2f6805f04321acc004868d0a6a034a004c0af0bda017c10c85390d6600243478019011601d487d83f90ad634da045c37b0116135203ac0090a720fec05785ed01260cdc42086b304321a3c00c832504a60f9c021807505c233fc203813509263ec49058521243e04cc5ab80a1030a27141b080c704b2132c27587d916ea344203ac53900ea0adc06480d901ba130c2cf8d63022a067c0804009815e17b402f82190d66002402d40af8a72376c0578e851fe2031408e8fe70976122c761829d005712ec23a825d01fe037401540af815e032e08e8fec815f14e46ed84bb08ea049c73e80af1fbe122c75d812b01ba032c094802b80560c8a095c4bb015e3f7c2458ebb08ea0974094cfcd0592072a093c539097611d42958521243e02c405c8e7b1d06122c23e8e571cfe048c0938ca5024a142c6fa8e5f031605d40bc87271cb2168473341278c020042092cca50b02241a091c8170c2104767fe80b91d0104360868ee2822b00bc249406180c2197402b810f007d044e0568c18820304047fa410f9fd203147f9410d9cb2031477240278a72009a042c055027d009e29780270086018a013c123106a02143778569045e04342e1837d039e009c0c3867d0342417402791d30742051c8e282cc821b1bbc00041079d7e3f3c1628f7a82033fec2a18f40801b061c00640eb8872064a06ac4370325033e20d8192819b10740c940c58862064a05cc433032502c62178192815f10d40c940ad8842064a055c53f09c9029e29f9102801b116400640a588aa0032050c38f0019027e2c6800c813b136c006409789420452049c6b30b95020e033808281170dec88b40779f6a)))) (q (q (ReplayFast.packedGroup 6 0x18c6634023802e05ec007826d00260a6a007c035001e004c890400f802e05ec024829d001e097406540178092009c00b8035004603040024023804e008c1368013000a198402e89308047009c009846d0cfe00bc36b83cd10ca0a6c02986850d1600c401685050cba216401a8019030201fc06188ad0046061c00285210546487c0158009159e0bc46e88b448063009c00980f1079900b60228027002e00b40108ca4805b01b401080270026010c59c8acb005a1944655402d9b92091484a4027804200b401a803300de01ac01080570092010c0138adf19962d1c1938085198d009e013857d006202b460c889100aa1bcc5a7883d223100c601e804d1695009e0138037006200f602a8af8806f15f405680730081009e023803d006e009a039c055183101be00c8920806700cc036c021195d00ce00c8b5f192a00cc193804900da0214670406d80d6339a022c021008900de26480430b8e015483c80371db21f3a035c04900d500ee07f803a803f007c57c8acb13e20d9c59c401f9436007c5788eb1195d018e031804080d7003401a81230009018e5058b4f194232e4670405f9fe600a47ef402b8a42487c26184a7014500262b9858119a5000e004800280030004015405b815e000a02cc00106a101460008132809f0004901404b80023eda023c001181101160008bfa80830004608403d8002301a01dc001064500de0008aa680630004607402f8736000a013c001162d007e0008c2080371b240014015994615dc64d400f80020872005c01513d10016001853b0006383c0218535003e001400d800b015e0204364862d00a224043ef8009091e0242005c00300023fb400d8fcf00620044175800506ae14e4295817b03023c5c1b18ee7020a025c8548ffa800b004400f801b001e00dc0bd818103060a4478b8ee71ebe00142fc82891fb2184485f8662800b000c000803702f63c5c0c18f5f03b6007c1488ffd00363f3c01880110a7214ac0178ff51fda126c300800b004e001201bc0030036007c29a8e0f00860a74363862d010202fc75290fa8037006c00f400f800212647e7800f00da3f62007c03100220bac0348037027604e4388800f1e2e05ec0ba81791d023b9c1bb8f5e806f079c0ee8f1702f23d7a018c3f701da060c7af400580220bac0a78121000a0d2c0a8817b1d01009e28581111ff5007e00180010022007c14d86291ef63a0401e829500623fd411d85390a6a3fb404083d7006e3d7c0bc817f01f6009c78b8ee70dca054c7ec401f800200c47fa8f7b002208ec034817b0302060c78b8ee71ebe076c023810500763fb41eb81530286020c7ec873d0a160bfc1428ffb06ae007a01dc17b1e2e060477381051ef6011c0c18f5f03b600c47fa801104763f3c17580ed10a63fb201bce811fda03a41898711223a1ce401d40319fda3dec008823b006200bc01b8fcf052a05ec0c18f171ebe076c076815f007719747ff402f800614ac7f685351ffa04740178601016205ec0c0818300fa3afc6528fe31e2e3b9c7af8b7f019a033c23a827e806f000c0008fed0a6a18b41498e81010201642088ebf08ea072c3c982b90e22114c88e87391ffd00c60018629052e040c308402f800614d45c68fe301623fb2014c04b00aa0552013c00303063a040d38e0f004e1b24316841108ea036c06b8ebe804f060c0654025800603a401d862d062610440478712803b3d6c73380c51eb100560018539192a00045f88c7f041e00541f88b94802b00846394001800614ec00180350032000463f8015040614ac0138b3318e6325465e839717290006001801d22fe19fc3168015000200a4101852b004e00d4012802f0062280c5a3832721ca0d12018c57d0b4e1fd4181907c805f000c8bf867f0c5a176c0138001004a27c459c8327005e0f9c020401d800614ac00e802d8746328200ec029002a080c0008025099200742be85a70fea1f2483c8ed300aa282a00ec027006a00b4012801d198e2d1c66584ed1b6a1f3a014c003005214ac013802d004a2d7c6738ce1195e0c9c35680550b8e1eaa014c003004e0004012862d22fe19fc02283e71436013c5af4015800614ac00a83e700520154017c001004e00940228a0b169e025465040298006006400a83e70dda3054528864b008a321a00ac003003200543768c1522d50056001802f0a5600b40008015006235dc34d8037142227c40148a1a806f000c0178015006235dc34d852b004e00b40128743064e2d7c5aa8029167100c60018027004a18643168031025e1d0c400866d064e179c5a74031800618642958019005a00040188a10802b000c3768c150a5600640168001008600dc00a86190c5a261c018c0d10faa196c01889f0802b094c00a829a806f094c00a829b000600940978d490cde49ec3ec86ff125a1f3c3768c15004e00b4316805f169d00be00186ed182a00dc316802f0536094c02d83e70089016e00080351406006463f8027004a1d0c1938b46806f00d4079402f800614ac00180350dda3054017862d01e500be00180710dda305401a802d00b61f5432d802f193a332c01b80ad07ce03aa02dc035003231fc00e84f309da0f9c02a84c9006e326a027c327008343943a14037800643246bb402f804e00d40008025003231fc5018b47198e32741b78a5e802b005400180010dda) (ReplayFast.packedGroup 4 0xc15c82b101cd00460058049001e01c402d8013003205a40ba8179000a12ec060921f0cc2007c245847d06220d7c38887070046002400080030529002625d847500223b0475e83d71bea117400486430029008e7728f5b004a3aea00fc005001601240608661097611d40b4921f02f205d40b3800f00e2016c009801b0032007408683770e221c4c38386f50b42017c23a800700e2031475c88d3091a3f8403080791bea07040cf40118932159426180f51d89003e024800f0e5e4154002400f8cba002c024801102f60d8c03f800e8023008c005804900b63a0c7438013051e39dc00f800b00220bac7438e83094a0d5c0bc8e6701da077c01f81208047002c02483570046009c10c805b1cd23a0c743801b094a0044034823b05f20a0c3b791a720d600a40bc8e6703be04e407280051cae12ec060848d00760b6403c402980160d5c72f836308e60bfc0258e64804f002c024817b06c6013c29080048047005c14a401f8032012472f801f005239ea00fc1e900ce0bbc252800b06ae104473e850b02c6450461f81391cae122c1fb401780fe05ec005804906c6003e02c84c30009002e01a8023001e005c010817502f204640058383039e15bc6d4400b8042006402480230086002c0138055003e010c56f8c9d14062d1c264826e804f)) (q (ReplayFast.packedGroup 2 0x11d40328071000200e407187930e221c4c89b912f0dea02640d38051003a00547898fef1f9a07a40ab401580160d5c0628fe51e22142c90b40099d72031475d4003809212ec00c8901091611f40018ea11d76002c290921f1d8207a41ab80090a1637c43e34003809212ec2458475018201c400580010396) (q (ReplayFast.packedGroup 1 0x3402d400180420014008800b0092003c038805b0026006c00384bb0182148490f86610006043c000800911a6123403080790382203a000c5650976) (ReplayFast.packedGroup 0 0x6a002c00080170092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33161 : (runProg 6 (evenMask 217) (s33161,get4 s33161 0) p33161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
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
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h54 h56 h64 h76 h83 h84 h92 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s33161 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,(R (R Z7767 u28 28) u92 92),(R u1 Z4 1)⟩,⟨Z754,(R Z5038 u117 117),Z754,Z754⟩,⟨Z1749,(R (R Z5629 u56 56) u120 120),Z1749,Z1749⟩,⟨Z2623,(R (R Z6536 u28 28) u92 92),Z2623,Z2623⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4278,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z935,Z5325,Z935,Z935⟩,⟨Z1954,Z5772,Z1954,Z1954⟩,⟨(R u121 Z2956 121),(R (R (R Z6843 u28 28) u40 40) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z386,(R (R Z4544 u56 56) u120 120),Z386,Z386⟩,⟨(R u71 Z1165 71),(R Z5424 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2180,Z5984,Z2180,Z2180⟩,⟨Z3325,(R Z7181 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4944,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u126 Z1545 126),(R Z5535 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2413,Z6264,Z2413,Z2413⟩,⟨Z3547,(R (R Z7530 u28 28) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3859,(R Z7821 u99 99),(R u65 Z24 65)⟩,⟨Z787,Z5202,Z787,Z787⟩,⟨Z1773,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1773,Z1773⟩,⟨Z2680,Z6580,Z2680,Z2680⟩⟩,⟨⟨Z288,Z4319,Z288,Z288⟩,⟨Z1023,Z5345,Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R (R Z5804 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),(R (R Z6907 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,(R Z4618 u127 127),Z436,Z436⟩,⟨(R u84 Z1225 84),Z5441,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2271 108),Z6040,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3375,(R (R Z7273 u40 40) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R Z649 u93 93),(R Z4966 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1584,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1584,Z1584⟩,⟨(R Z2453 u127 127),(R Z6324 u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3596,(R Z7602 u83 83),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3915,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),(R Z5243 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1857,(R (R Z5699 u56 56) u120 120),Z1857,Z1857⟩,⟨(R Z2745 u61 61),(R Z6648 u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4392 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R (R Z5379 u56 56) u120 120),Z1082,Z1082⟩,⟨(R Z2080 u120 120),(R (R Z5835 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6998 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z473,(R (R Z4683 u56 56) u120 120),Z473,Z473⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5485 u56 56) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2308,Z6104,Z2308,Z2308⟩,⟨Z3427,(R (R (R Z7357 u28 28) u40 40) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z686,Z4986,Z686,Z686⟩,⟨Z1646,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1646,Z1646⟩,⟨Z2500,(R Z6404 u83 83),Z2500,Z2500⟩,⟨Z3656,(R (R Z7650 u28 28) u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4111 u56 56) u120 120),Z87,Z87⟩,⟨(R u84 Z892 84),(R Z5297 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1897,Z5741,Z1897,Z1897⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6759 u40 40),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z334,(R Z4466 u127 127),Z334,Z334⟩,⟨(R Z1126 u118 118),Z5401,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2126 121),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z7102 u40 40) u83 83),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4727 u56 56) u120 120) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1379,(R Z5508 u127 127),Z1379,Z1379⟩,⟨(R u126 Z2380 126),(R (R Z6194 u28 28) u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,(R (R Z7450 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z716 7),Z5012,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z5603,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2572 54),Z6460,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3722,(R (R Z7742 u28 28) u92 92),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3803,(R (R Z7777 u40 40) u99 99),(R u1 Z12 1)⟩,⟨Z768,(R Z5043 u117 117),Z768,Z768⟩,⟨Z1755,Z5633,Z1755,Z1755⟩,⟨Z2635,(R (R Z6546 u28 28) u92 92),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4288,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z942 u20 20),(R Z5330 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1961,Z5777,Z1961,Z1961⟩,⟨(R u121 Z2960 121),(R Z6849 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4577 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1177 u83 83),(R (R (R Z5428 u56 56) u93 93) u120 120),(R Z1177 u83 83),(R Z1177 u83 83)⟩,⟨Z2204,Z5996,Z2204,Z2204⟩,⟨Z3333,(R (R Z7205 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z603,(R (R Z4949 u56 56) u120 120),Z603,Z603⟩,⟨Z1554,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1554,Z1554⟩,⟨Z2423,(R Z6276 u40 40),Z2423,Z2423⟩,⟨Z3564,(R (R (R Z7568 u28 28) u83 83) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R Z7830 u99 99),(R u65 Z28 65)⟩,⟨(R u76 Z796 76),Z5215,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1790,(R (R Z5669 u56 56) u120 120),Z1790,Z1790⟩,⟨(R u84 Z2701 84),(R Z6602 u99 99),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z292,Z4350,Z292,Z292⟩,⟨Z1046,Z5350,Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R Z5810 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3031 57),(R Z6939 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z450,(R Z4636 u117 117),Z450,Z450⟩,⟨(R u57 Z1242 57),Z5458,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6056,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3382,(R Z7300 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z653,(R Z4972 u93 93),Z653,Z653⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5562 u93 93) u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z6348,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3615,(R (R Z7612 u83 83) u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4060,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),(R (R Z5265 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1862 108),(R (R Z5714 u56 56) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6672,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4410 u56 56) u93 93) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u54 Z1092 54),Z5383,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u57 Z2086 57),(R Z5842 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u108 Z3114 108),Z7008,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4699 u56 56) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1320,Z5492,Z1320,Z1320⟩,⟨(R (R Z2319 u46 46) u61 61),Z6124,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3443,(R Z7377 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z695,(R Z4990 u127 127),Z695,Z695⟩,⟨(R Z1655 u92 92),(R (R (R Z5584 u56 56) u93 93) u120 120),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u57 Z2518 57),(R Z6416 u83 83),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3668,(R Z7672 u99 99),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4212,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1908,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1908,Z1908⟩,⟨(R u57 Z2940 57),(R (R Z6796 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4478,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R Z5407 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,(R Z5868 u127 127),Z2145,Z2145⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7135 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),Z4930,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1391 u83 83) u92 92),(R Z5514 u93 93),(R (R Z1391 u83 83) u92 92),(R (R Z1391 u83 83) u92 92)⟩,⟨(R u126 Z2390 126),(R Z6208 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3498,(R Z7463 u40 40),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5018 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1714,Z5609,Z1714,Z1714⟩,⟨Z2589,(R Z6476 u40 40),Z2589,Z2589⟩,⟨Z3739,(R (R Z7747 u28 28) u92 92),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R Z7790 u40 40),(R u1 Z16 1)⟩,⟨Z778,(R (R Z5048 u56 56) u120 120),Z778,Z778⟩,⟨Z1759,(R (R Z5640 u56 56) u120 120),Z1759,Z1759⟩,⟨(R (R Z2662 u83 83) u99 99),(R (R Z6558 u28 28) u92 92),(R (R Z2662 u83 83) u99 99),(R (R Z2662 u83 83) u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4294,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1012 84),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1971 u118 118),(R (R Z5785 u117 117) u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2964 121),(R (R Z6864 u40 40) u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4586 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5432,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2213 u44 44),Z6008,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3351,(R (R Z7249 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z620,Z4953,Z620,Z620⟩,⟨Z1560,(R Z5545 u93 93),Z1560,Z1560⟩,⟨Z2431,(R Z6300 u83 83),Z2431,Z2431⟩,⟨Z3572,(R (R (R (R Z7590 u28 28) u83 83) u92 92) u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z801 76),(R Z5224 u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1822,(R Z5679 u127 127),Z1822,Z1822⟩,⟨(R u84 Z2712 84),Z6620,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z296,(R Z4371 u93 93),Z296,Z296⟩,⟨(R Z1072 u117 117),Z5364,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),Z5817,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3047 121),(R Z6965 u83 83),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z460,(R Z4648 u127 127),Z460,Z460⟩,⟨(R u121 Z1265 121),Z5466,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2282 108),Z6068,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3388,(R (R (R Z7322 u28 28) u83 83) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4977 u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1606,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1606,Z1606⟩,⟨(R u108 Z2486 108),(R (R Z6362 u28 28) u92 92),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3620,(R Z7622 u83 83),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4078,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z859 u83 83),(R (R Z5274 u56 56) u120 120),(R Z859 u83 83),(R Z859 u83 83)⟩,⟨Z1871,Z5725,Z1871,Z1871⟩,⟨Z2836,Z6704,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4418 u93 93) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,Z5390,Z1105,Z1105⟩,⟨(R u57 Z2099 57),(R (R Z5850 u56 56) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3198 126),(R (R Z7058 u28 28) u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z483,(R Z4706 u127 127),Z483,Z483⟩,⟨(R Z1338 u92 92),(R Z5498 u127 127),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2336,(R Z6144 u99 99),Z2336,Z2336⟩,⟨Z3454,(R (R Z7418 u40 40) u83 83),Z3454,Z3454⟩⟩,⟨⟨Z702,(R Z5001 u127 127),Z702,Z702⟩,⟨Z1659,Z5590,Z1659,Z1659⟩,⟨(R u121 Z2541 121),(R Z6428 u83 83),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3708,Z7704,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4244 u56 56) u120 120),Z141,Z141⟩,⟨(R u84 Z905 84),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1922 u117 117),(R Z5752 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6816 u83 83),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4504 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5954,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7149,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z545,(R (R Z4934 u56 56) u120 120),Z545,Z545⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5518 u56 56) u93 93) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,Z6232,Z2401,Z2401⟩,⟨Z3505,(R (R (R Z7491 u28 28) u83 83) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5026 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,(R (R Z5614 u56 56) u120 120),Z1729,Z1729⟩,⟨(R Z2608 u118 118),(R (R Z6496 u28 28) u92 92),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3757,(R (R (R Z7752 u28 28) u92 92) u99 99),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3839,(R Z7802 u99 99),(R u65 Z20 65)⟩,⟨Z782,(R (R Z5054 u56 56) u120 120),Z782,Z782⟩,⟨Z1764,(R Z5646 u127 127),Z1764,Z1764⟩,⟨Z2666,(R (R Z6566 u28 28) u92 92),Z2666,Z2666⟩⟩,⟨⟨Z269,(R (R Z4304 u56 56) u120 120),Z269,Z269⟩,⟨(R u84 (R Z1019 u83 83) 84),Z5341,(R u84 (R Z1019 u83 83) 84),(R u84 (R Z1019 u83 83) 84)⟩,⟨Z1977,(R (R Z5793 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6876 u40 40),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4603,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1213 84),Z5437,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2222 108),Z6022,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3357,(R (R Z7254 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z629,Z4961,Z629,Z629⟩,⟨Z1568,(R (R Z5550 u93 93) u127 127),Z1568,Z1568⟩,⟨Z2449,(R (R Z6312 u28 28) u92 92),Z2449,Z2449⟩,⟨Z3591,(R (R (R Z7595 u28 28) u83 83) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z811,(R (R Z5234 u93 93) u127 127),Z811,Z811⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5692 u127 127),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u54 Z2726 54),(R (R Z6634 u40 40) u99 99),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4383 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,Z5371,Z1076,Z1076⟩,⟨Z2071,(R Z5828 u117 117),Z2071,Z2071⟩,⟨(R u121 Z3060 121),(R (R Z6993 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4667,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1277 121),(R (R Z5478 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6084 u40 40),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3418,(R Z7336 u99 99),Z3418,Z3418⟩⟩,⟨⟨Z679,Z4981,Z679,Z679⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5574 u56 56) u93 93) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2495,(R Z6376 u99 99),Z2495,Z2495⟩,⟨Z3645,(R (R Z7633 u28 28) u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4098,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z887 u20 20),(R Z5291 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1888,(R (R Z5735 u56 56) u120 120),Z1888,Z1888⟩,⟨Z2840,(R (R Z6738 u28 28) u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4459 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1116,Z5395,Z1116,Z1116⟩,⟨(R u121 Z2119 121),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3203 126),Z7079,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z491,(R (R Z4720 u117 117) u127 127),Z491,Z491⟩,⟨Z1355,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1355,Z1355⟩,⟨Z2345,Z6180,Z2345,Z2345⟩,⟨Z3470,(R (R Z7445 u28 28) u92 92),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z707 7),(R Z5008 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1674 1),Z5598,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2556 u117 117),(R Z6448 u83 83),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3715,(R (R (R Z7736 u28 28) u40 40) u92 92),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4267,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z909,Z5318,Z909,Z909⟩,⟨Z1931,(R (R Z5765 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u121 Z2952 121),(R (R Z6839 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4529,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),(R Z5420 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,Z5968,Z2171,Z2171⟩,⟨Z3320,(R Z7164 u40 40),Z3320,Z3320⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4939,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u126 Z1539 126),(R (R Z5531 u93 93) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2405,Z6248,Z2405,Z2405⟩,⟨Z3521,(R (R (R Z7524 u28 28) u92 92) u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5033 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,(R Z5621 u117 117),Z1741,Z1741⟩,⟨Z2613,(R Z6516 u40 40),Z2613,Z2613⟩,⟨Z3762,(R (R Z7758 u28 28) u92 92),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R (R Z7768 u28 28) u92 92),(R u1 Z5 1)⟩,⟨Z758,(R (R Z5039 u56 56) u120 120),Z758,Z758⟩,⟨Z1750,Z5630,Z1750,Z1750⟩,⟨Z2629,(R (R Z6538 u28 28) u92 92),Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4279,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z938 u20 20),(R Z5326 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1955,(R Z5773 u127 127),Z1955,Z1955⟩,⟨(R u121 Z2957 121),(R (R Z6845 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,Z4554,Z387,Z387⟩,⟨(R u71 Z1169 71),(R Z5425 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,Z5988,Z2187,Z2187⟩,⟨Z3326,(R Z7189 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4945,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u126 Z1546 126),(R Z5536 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2415,(R Z6266 u99 99),Z2415,Z2415⟩,⟨Z3548,Z7531,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,(R Z7822 u99 99),(R u65 Z25 65)⟩,⟨(R u76 Z791 76),(R Z5204 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1779,(R Z5652 u127 127),Z1779,Z1779⟩,⟨Z2694,(R Z6584 u40 40),Z2694,Z2694⟩⟩,⟨⟨Z289,Z4322,Z289,Z289⟩,⟨Z1032,Z5346,Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R Z5806 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),(R (R Z6922 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,Z4623,Z440,Z440⟩,⟨(R Z1232 u120 120),(R Z5442 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6044,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3376,(R Z7275 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R Z650 u93 93),(R Z4968 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1585,(R Z5557 u93 93),Z1585,Z1585⟩,⟨Z2454,Z6328,Z2454,Z2454⟩,⟨Z3609,(R Z7603 u83 83),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3919 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z825 1),(R (R Z5244 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u108 Z1858 108),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6652 u99 99),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4394 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u54 Z1083 54),Z5380,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z2081 u120 120),(R (R (R Z5836 u56 56) u120 120) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6999 u28 28) u92 92),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z476,(R (R Z4684 u56 56) u120 120),Z476,Z476⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5487 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z6108,Z2310,Z2310⟩,⟨Z3428,(R (R Z7359 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z687,(R Z4987 u117 117),Z687,Z687⟩,⟨Z1652,(R (R Z5580 u93 93) u127 127),Z1652,Z1652⟩,⟨Z2504,(R Z6408 u83 83),Z2504,Z2504⟩,⟨Z3661,(R (R Z7651 u28 28) u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,⟨(R u84 Z894 84),(R (R Z5300 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1898,(R Z5742 u127 127),Z1898,Z1898⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6761,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4467 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1127 u118 118),(R Z5402 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2128 121),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,(R (R Z7129 u28 28) u92 92),Z3231,Z3231⟩⟩,⟨⟨(R Z518 u12 12),(R Z4730 u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5509 u93 93),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u126 Z2382 126),(R (R Z6196 u28 28) u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3491,(R (R Z7451 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z719 7),Z5013,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5604 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2573 54),Z6464,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3733,(R (R (R Z7743 u28 28) u40 40) u92 92),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R Z7780 u99 99),(R u1 Z13 1)⟩,⟨Z772,(R (R Z5044 u56 56) u120 120),Z772,Z772⟩,⟨Z1756,(R (R Z5635 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2637,(R (R Z6548 u28 28) u92 92),Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4289,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z943,(R Z5332 u93 93),Z943,Z943⟩,⟨Z1963,(R Z5778 u127 127),Z1963,Z1963⟩,⟨(R u121 Z2961 121),(R Z6851 u40 40),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4578 u56 56) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1182,(R Z5429 u93 93),Z1182,Z1182⟩,⟨Z2207,Z5998,Z2207,Z2207⟩,⟨Z3337,(R (R (R Z7217 u28 28) u83 83) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z606,Z4950,Z606,Z606⟩,⟨Z1555,(R Z5540 u93 93),Z1555,Z1555⟩,⟨Z2427,Z6284,Z2427,Z2427⟩,⟨Z3566,(R (R (R Z7578 u28 28) u83 83) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R Z7831 u99 99),(R u65 Z29 65)⟩,⟨(R u76 Z797 76),(R Z5218 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1791,Z5672,Z1791,Z1791⟩,⟨(R u84 Z2702 84),(R Z6604 u99 99),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z293,Z4362,Z293,Z293⟩,⟨Z1047,(R Z5351 u127 127),Z1047,Z1047⟩,⟨(R u71 Z2013 71),(R (R (R Z5811 u56 56) u117 117) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),(R Z6941 u40 40),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z457,Z4642,Z457,Z457⟩,⟨(R u57 Z1244 57),Z5459,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6060,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3384,(R Z7302 u40 40),Z3384,Z3384⟩⟩,⟨⟨Z654,(R Z4973 u93 93),Z654,Z654⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5563 u56 56) u93 93) u120 120),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z6352 u83 83),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3616,(R (R (R Z7613 u40 40) u83 83) u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4065 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),Z5266,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1863,Z5715,Z1863,Z1863⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6680 u40 40),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4411 u56 56) u93 93) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u54 Z1095 54),(R (R Z5387 u56 56) u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u57 Z2089 57),(R (R Z5844 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3119 u92 92),(R Z7020 u99 99),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4700 u56 56) u120 120),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1322,Z5494,Z1322,Z1322⟩,⟨(R (R Z2320 u46 46) u61 61),Z6128,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,(R Z7382 u99 99),Z3445,Z3445⟩⟩,⟨⟨Z699,Z4992,Z699,Z699⟩,⟨Z1656,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1656,Z1656⟩,⟨(R u57 Z2521 57),(R Z6418 u83 83),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3670,(R (R Z7689 u28 28) u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4227,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),(R Z5308 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1919,(R Z5748 u117 117),Z1919,Z1919⟩,⟨(R u57 Z2941 57),(R (R (R Z6808 u28 28) u83 83) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4482,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R (R Z5409 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3302 126),(R (R Z7136 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z529 76),Z4931,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5515 u93 93),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u126 Z2391 126),Z6212,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3500,(R (R Z7469 u40 40) u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z725 7),Z5019,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,Z5610,Z1723,Z1723⟩,⟨Z2596,Z6484,Z2596,Z2596⟩,⟨Z3741,(R (R (R Z7748 u28 28) u92 92) u99 99),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,Z7795,(R u1 Z17 1)⟩,⟨(R Z779 u12 12),(R Z5050 u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1760,(R Z5642 u127 127),Z1760,Z1760⟩,⟨(R (R Z2663 u83 83) u99 99),(R (R Z6560 u28 28) u92 92),(R (R Z2663 u83 83) u99 99),(R (R Z2663 u83 83) u99 99)⟩⟩,⟨⟨Z247,(R (R Z4301 u56 56) u120 120),Z247,Z247⟩,⟨(R u84 Z1015 84),(R Z5338 u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1974 u118 118),(R (R Z5786 u56 56) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6867 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4590,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5433,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 Z2216 108),(R Z6010 u40 40),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3352,(R (R (R Z7250 u28 28) u92 92) u99 99),Z3352,Z3352⟩⟩,⟨⟨Z621,Z4956,Z621,Z621⟩,⟨Z1563,(R (R Z5547 u93 93) u117 117),Z1563,Z1563⟩,⟨Z2438,Z6304,Z2438,Z2438⟩,⟨Z3575,(R (R (R Z7591 u28 28) u83 83) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z802 76),(R Z5227 u93 93),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1828,Z5680,Z1828,Z1828⟩,⟨(R Z2713 u120 120),Z6622,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4374 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5366,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2024 u99 99),(R (R Z5820 u56 56) u120 120),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z3048 121),(R Z6969 u83 83),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4659 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1270 121),(R (R Z5470 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6074 u99 99),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3390,(R (R Z7325 u83 83) u99 99),Z3390,Z3390⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4978 u93 93) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1614,(R Z5570 u93 93),Z1614,Z1614⟩,⟨(R u108 Z2487 108),(R (R Z6364 u28 28) u92 92),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3633,(R (R Z7624 u40 40) u83 83),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4082,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z864,(R Z5276 u127 127),Z864,Z864⟩,⟨Z1876,(R (R Z5729 u56 56) u120 120),Z1876,Z1876⟩,⟨Z2837,Z6708,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z327 71),Z4422,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,Z5391,Z1108,Z1108⟩,⟨Z2105,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2105,Z2105⟩,⟨(R u126 Z3199 126),Z7065,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z484,(R Z4707 u127 127),Z484,Z484⟩,⟨Z1339,(R Z5499 u117 117),Z1339,Z1339⟩,⟨Z2339,(R Z6152 u40 40),Z2339,Z2339⟩,⟨Z3456,(R Z7429 u40 40),Z3456,Z3456⟩⟩,⟨⟨Z703,Z5003,Z703,Z703⟩,⟨(R u1 Z1663 1),Z5591,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R (R Z6432 u40 40) u83 83),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3710,(R Z7717 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4254,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z906 84),(R Z5313 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1923 u117 117),(R (R Z5758 u56 56) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2949 121),(R Z6817 u83 83),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4506,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R Z5417 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5956,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3317,(R (R Z7153 u40 40) u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z574 76),(R Z4936 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5519 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,Z6236,Z2402,Z2402⟩,⟨Z3506,(R (R Z7502 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z740 71),Z5027,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1734,Z5615,Z1734,Z1734⟩,⟨Z2610,Z6500,Z2610,Z2610⟩,⟨Z3758,(R (R (R Z7753 u28 28) u92 92) u99 99),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R Z7809 u40 40),(R u65 Z21 65)⟩,⟨(R Z783 u12 12),(R (R (R Z5055 u56 56) u120 120) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1767,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1767,Z1767⟩,⟨Z2668,(R (R Z6568 u28 28) u92 92),Z2668,Z2668⟩⟩,⟨⟨Z270,Z4306,Z270,Z270⟩,⟨(R (R u84 (R Z1020 u83 83) 84) u92 92),Z5342,(R (R u84 (R Z1020 u83 83) 84) u92 92),(R (R u84 (R Z1020 u83 83) 84) u92 92)⟩,⟨(R u7 Z1990 7),Z5796,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z6883,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4610 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),Z5438,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2225 108),Z6028,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3359,(R (R Z7255 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z632,(R (R Z4963 u56 56) u120 120),Z632,Z632⟩,⟨Z1574,(R Z5551 u93 93),Z1574,Z1574⟩,⟨(R Z2450 u127 127),Z6316,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3593,(R (R (R Z7596 u28 28) u83 83) u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),Z5236,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5693,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u54 Z2729 54),(R (R Z6636 u40 40) u99 99),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4386 u93 93),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1077,(R Z5372 u127 127),Z1077,Z1077⟩,⟨(R Z2077 u120 120),(R (R Z5829 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3069 u127 127),(R (R (R Z6994 u28 28) u92 92) u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4670 u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1282 u93 93),(R Z5480 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6092,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3422,(R (R Z7354 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z680,Z4983,Z680,Z680⟩,⟨Z1634,(R Z5575 u93 93),Z1634,Z1634⟩,⟨(R u108 Z2497 108),Z6380,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3647,(R Z7636 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4100,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z888 u20 20),Z5292,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1893,Z5736,Z1893,Z1893⟩,⟨(R Z2850 u56 56),(R Z6743 u40 40),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4461,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1119,(R Z5396 u127 127),Z1119,Z1119⟩,⟨(R u121 Z2121 121),(R Z5858 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3205 126),(R Z7090 u40 40),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z493,(R (R Z4722 u56 56) u120 120),Z493,Z493⟩,⟨Z1358,(R (R Z5505 u117 117) u127 127),Z1358,Z1358⟩,⟨Z2346,(R Z6184 u83 83),Z2346,Z2346⟩,⟨Z3471,(R (R (R Z7446 u28 28) u92 92) u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5009 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z5599,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6452,Z2560,Z2560⟩,⟨Z3716,(R (R Z7738 u28 28) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4274,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z910,Z5319,Z910,Z910⟩,⟨(R u54 Z1934 54),Z5766,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2953 121),(R (R Z6840 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4530,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),(R Z5421 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2173 108),Z5972,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3321,(R Z7165 u40 40),Z3321,Z3321⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4940,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u126 Z1541 126),(R Z5532 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2406,Z6252,Z2406,Z2406⟩,⟨Z3522,(R (R (R Z7526 u28 28) u40 40) u92 92),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z748 71),(R Z5035 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,(R (R Z5622 u56 56) u120 120),Z1743,Z1743⟩,⟨Z2616,Z6524,Z2616,Z2616⟩,⟨Z3763,(R (R (R Z7760 u28 28) u40 40) u92 92),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R Z7771 u40 40),(R u1 Z6 1)⟩,⟨Z761,(R Z5041 u127 127),Z761,Z761⟩,⟨Z1752,(R Z5631 u127 127),Z1752,Z1752⟩,⟨Z2632,(R (R (R Z6542 u28 28) u92 92) u99 99),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4283,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z940 u20 20),(R Z5327 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,(R Z5775 u117 117),Z1957,Z1957⟩,⟨(R u121 Z2958 121),(R (R Z6846 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4555,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R Z5426 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,(R (R Z5990 u28 28) u92 92),Z2189,Z2189⟩,⟨Z3327,(R (R Z7192 u28 28) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4946,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1547 u93 93),(R Z5537 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2418,(R Z6268 u99 99),Z2418,Z2418⟩,⟨Z3550,Z7538,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R (R Z7824 u40 40) u99 99),(R u65 Z26 65)⟩,⟨Z794,(R (R Z5205 u56 56) u120 120),Z794,Z794⟩,⟨Z1787,(R (R Z5660 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2695,Z6592,Z2695,Z2695⟩⟩,⟨⟨Z290,Z4330,Z290,Z290⟩,⟨Z1038,Z5347,Z1038,Z1038⟩,⟨(R u7 Z1997 7),(R (R Z5808 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),(R Z6925 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z446,Z4630,Z446,Z446⟩,⟨Z1235,(R (R Z5451 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6048,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3378,Z7290,Z3378,Z3378⟩⟩,⟨⟨(R Z651 u93 93),(R Z4969 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1600 u93 93),(R Z5559 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z6332 u40 40),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3610,(R Z7604 u83 83),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3939,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z827 1),(R (R Z5255 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u108 Z1859 108),(R (R Z5705 u56 56) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6656 u40 40),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4399 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R Z5381 u127 127),Z1088,Z1088⟩,⟨(R Z2082 u120 120),(R Z5839 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7000 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4697 u56 56) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5489,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6112,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3430,Z7369,Z3430,Z3430⟩⟩,⟨⟨Z692,(R (R Z4988 u56 56) u120 120),Z692,Z692⟩,⟨(R Z1653 u92 92),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2507,(R (R (R Z6410 u28 28) u83 83) u92 92),Z2507,Z2507⟩,⟨Z3663,Z7652,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4118 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z5301,Z897,Z897⟩,⟨Z1899,(R (R Z5744 u56 56) u120 120),Z1899,Z1899⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6769 u28 28) u92 92),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4470,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1128 u118 118),(R Z5404 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2131,(R (R Z5866 u56 56) u120 120),Z2131,Z2131⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7130 u28 28) u92 92) u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z519,Z4924,Z519,Z519⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5511 u93 93),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u126 Z2384 126),Z6200,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3493,(R (R Z7452 u28 28) u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u7 Z720 7),Z5014,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1706 u99 99),(R (R Z5605 u56 56) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u54 Z2579 54),(R Z6468 u99 99),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3735,(R (R Z7745 u28 28) u92 92),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R Z7781 u99 99),(R u1 Z14 1)⟩,⟨Z773,(R Z5046 u127 127),Z773,Z773⟩,⟨Z1757,Z5636,Z1757,Z1757⟩,⟨(R Z2660 u99 99),(R (R (R Z6550 u28 28) u40 40) u92 92),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4291,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5333 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1965,(R (R Z5780 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u121 Z2962 121),Z6855,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4579 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1203 u20 20),(R (R Z5430 u93 93) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2210 u44 44),(R Z6002 u99 99),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3339,(R Z7224 u83 83),Z3339,Z3339⟩⟩,⟨⟨Z609,(R Z4951 u127 127),Z609,Z609⟩,⟨Z1557,(R (R Z5541 u93 93) u127 127),Z1557,Z1557⟩,⟨Z2428,Z6292,Z2428,Z2428⟩,⟨Z3569,(R (R (R Z7588 u28 28) u83 83) u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z7842,(R u65 Z30 65)⟩,⟨Z798,(R (R Z5219 u56 56) u120 120),Z798,Z798⟩,⟨Z1818,Z5673,Z1818,Z1818⟩,⟨(R u84 Z2707 84),(R Z6610 u40 40),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z294,Z4364,Z294,Z294⟩,⟨Z1049,Z5355,Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R (R Z5814 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R (R Z6949 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z458,(R Z4646 u127 127),Z458,Z458⟩,⟨(R u57 Z1245 57),(R (R Z5461 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2279 108),(R (R Z6062 u28 28) u92 92),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3385,(R (R Z7310 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z657,(R (R Z4975 u93 93) u117 117),Z657,Z657⟩,⟨(R Z1604 u127 127),(R (R Z5565 u93 93) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u108 Z2481 108),Z6356,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3618,(R (R Z7615 u83 83) u99 99),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4067 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),Z5271,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1864 108),(R Z5716 u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6682 u40 40),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4414 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,Z5388,Z1103,Z1103⟩,⟨(R u57 Z2091 57),(R Z5846 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7036,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4702,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1336 u92 92),(R Z5495 u117 117),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2325,Z6136,Z2325,Z2325⟩,⟨Z3446,(R (R Z7401 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨Z700,Z4995,Z700,Z700⟩,⟨(R Z1657 u92 92),(R (R Z5586 u93 93) u127 127),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u57 Z2522 57),(R Z6420 u83 83),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3703,(R (R (R Z7690 u28 28) u92 92) u99 99),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4240 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z903 84),(R (R Z5309 u117 117) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1920 u117 117),(R (R Z5750 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2946 57),(R (R Z6811 u83 83) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4490,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3303 126),Z7144,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z535,Z4932,Z535,Z535⟩,⟨(R Z1393 u83 83),(R Z5516 u93 93),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u126 Z2393 126),(R Z6216 u40 40),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3501,(R Z7474 u40 40),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z733 71),(R Z5020 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,Z5611,Z1724,Z1724⟩,⟨Z2602,Z6492,Z2602,Z2602⟩,⟨Z3754,(R (R (R (R Z7749 u28 28) u40 40) u92 92) u99 99),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,Z7796,(R u1 Z18 1)⟩,⟨(R Z780 u12 12),(R (R (R Z5051 u56 56) u117 117) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1761,(R Z5643 u117 117),Z1761,Z1761⟩,⟨(R (R Z2664 u83 83) u99 99),(R (R Z6562 u28 28) u92 92),(R (R Z2664 u83 83) u99 99),(R (R Z2664 u83 83) u99 99)⟩⟩,⟨⟨Z267,(R (R Z4302 u56 56) u120 120),Z267,Z267⟩,⟨(R (R u84 (R Z1017 u83 83) 84) u92 92),(R (R Z5339 u93 93) u127 127),(R (R u84 (R Z1017 u83 83) 84) u92 92),(R (R u84 (R Z1017 u83 83) 84) u92 92)⟩,⟨(R Z1975 u118 118),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6868 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4591,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1209 84),Z5435,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2219 108),(R Z6012 u40 40),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3353,(R (R Z7251 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z623,Z4959,Z623,Z623⟩,⟨Z1564,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1564,Z1564⟩,⟨Z2440,Z6308,Z2440,Z2440⟩,⟨Z3579,(R (R (R (R Z7592 u28 28) u40 40) u83 83) u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u76 Z803 76),(R (R Z5231 u93 93) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1834,(R Z5686 u127 127),Z1834,Z1834⟩,⟨(R u54 Z2722 54),Z6628,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4375 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5369 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2058,Z5821,Z2058,Z2058⟩,⟨(R u121 Z3058 121),(R (R Z6972 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z463 u12 12),(R (R Z4662 u56 56) u120 120),(R Z463 u12 12),(R Z463 u12 12)⟩,⟨(R u121 Z1271 121),(R Z5472 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6076 u99 99),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3413,(R Z7330 u83 83),Z3413,Z3413⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4979,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5571 u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z6368,Z2489,Z2489⟩,⟨Z3642,(R Z7630 u83 83),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4086,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z882,(R (R Z5282 u56 56) u120 120),Z882,Z882⟩,⟨Z1879,Z5732,Z1879,Z1879⟩,⟨Z2838,Z6712,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z328 71),Z4434,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1110,Z5392,Z1110,Z1110⟩,⟨(R u121 Z2115 121),(R Z5852 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3200 126),(R (R Z7072 u28 28) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z485,(R (R (R Z4711 u56 56) u117 117) u120 120),Z485,Z485⟩,⟨(R Z1340 u92 92),(R (R Z5500 u56 56) u120 120),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2342,Z6168,Z2342,Z2342⟩,⟨Z3458,(R (R Z7434 u28 28) u92 92),Z3458,Z3458⟩⟩,⟨⟨Z704,Z5005,Z704,Z704⟩,⟨(R u1 Z1666 1),(R (R Z5595 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R Z6440 u83 83),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3712,(R (R (R Z7734 u28 28) u92 92) u99 99),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4264,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z907,Z5314,Z907,Z907⟩,⟨Z1924,Z5759,Z1924,Z1924⟩,⟨(R u121 Z2950 121),(R (R Z6819 u28 28) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4510 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R Z5418 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2164 108),Z5960,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3318,(R Z7155 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4937,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5520 u93 93) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2403,Z6240,Z2403,Z2403⟩,⟨Z3517,(R (R Z7512 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z742 71),Z5029,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,(R Z5616 u127 127),Z1735,Z1735⟩,⟨(R Z2611 u118 118),(R Z6508 u99 99),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3759,(R (R (R Z7754 u28 28) u40 40) u92 92),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R Z7810 u40 40),(R u65 Z22 65)⟩,⟨(R Z784 u12 12),(R Z5056 u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1770,(R (R Z5649 u117 117) u127 127),Z1770,Z1770⟩,⟨Z2669,Z6572,Z2669,Z2669⟩⟩,⟨⟨Z271,(R Z4310 u127 127),Z271,Z271⟩,⟨(R (R u84 (R Z1021 u83 83) 84) u92 92),Z5343,(R (R u84 (R Z1021 u83 83) 84) u92 92),(R (R u84 (R Z1021 u83 83) 84) u92 92)⟩,⟨(R u7 Z1992 7),(R (R Z5799 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),(R (R Z6891 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4611 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),(R Z5439 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2241 u99 99),Z6032,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3372,(R (R Z7256 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R Z646 u93 93),Z4964,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1577,(R Z5553 u93 93),Z1577,Z1577⟩,⟨(R Z2451 u127 127),Z6318,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3594,(R Z7597 u83 83),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),Z5240,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1855 108),(R (R Z5695 u56 56) u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2732,(R Z6644 u99 99),Z2732,Z2732⟩⟩,⟨⟨(R u7 Z314 7),(R Z4387 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,Z5374,Z1079,Z1079⟩,⟨Z2078,(R Z5831 u127 127),Z2078,Z2078⟩,⟨Z3071,(R (R Z6995 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4681 u56 56) u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1288,Z5481,Z1288,Z1288⟩,⟨(R u108 Z2289 108),Z6094,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3424,(R (R (R Z7355 u28 28) u92 92) u99 99),Z3424,Z3424⟩⟩,⟨⟨Z683,Z4984,Z683,Z683⟩,⟨Z1640,(R (R Z5576 u93 93) u127 127),Z1640,Z1640⟩,⟨(R u108 Z2498 108),Z6392,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3649,(R (R (R Z7645 u28 28) u92 92) u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4104,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z890 u20 20),(R Z5294 u117 117),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1894,(R Z5737 u127 127),Z1894,Z1894⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6745,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4462,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1124 u118 118),Z5397,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2123 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3206 126),Z7092,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4723 u56 56) u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1363 u28 28),(R (R Z5506 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2347,Z6188,Z2347,Z2347⟩,⟨Z3472,(R (R Z7447 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z713 7),Z5010,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z5601,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u54 Z2561 54),(R (R Z6454 u28 28) u92 92),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3718,(R (R Z7740 u28 28) u92 92),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4275,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z915,Z5320,Z915,Z915⟩,⟨Z1951,(R Z5767 u127 127),Z1951,Z1951⟩,⟨(R u121 Z2954 121),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4540 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),(R Z5422 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2175 108),Z5976,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3322,Z7170,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z583 76),Z4941,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1542 126),(R Z5533 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2407,(R (R Z6256 u28 28) u92 92),Z2407,Z2407⟩,⟨Z3545,(R (R Z7528 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z749 71),Z5036,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,Z5625,Z1744,Z1744⟩,⟨Z2619,Z6532,Z2619,Z2619⟩,⟨Z3764,(R (R (R Z7761 u28 28) u40 40) u92 92),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,Z7775,(R u1 Z7 1)⟩,⟨Z762,Z5042,Z762,Z762⟩,⟨Z1754,Z5632,Z1754,Z1754⟩,⟨Z2634,(R (R (R Z6544 u28 28) u92 92) u99 99),Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4284,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z941 u20 20),(R Z5329 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1959,(R (R Z5776 u56 56) u120 120),Z1959,Z1959⟩,⟨(R u121 Z2959 121),(R (R Z6847 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4566,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R (R Z5427 u93 93) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2200,(R (R Z5992 u28 28) u92 92),Z2200,Z2200⟩,⟨Z3328,(R Z7197 u40 40),Z3328,Z3328⟩⟩,⟨⟨Z599,Z4947,Z599,Z599⟩,⟨Z1553,(R (R Z5538 u93 93) u117 117),Z1553,Z1553⟩,⟨Z2420,Z6272,Z2420,Z2420⟩,⟨Z3563,(R Z7551 u99 99),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R (R Z7825 u40 40) u99 99),(R u65 Z27 65)⟩,⟨(R u76 Z795 76),(R Z5207 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1788,Z5665,Z1788,Z1788⟩,⟨(R u84 Z2696 84),Z6600,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z291,Z4334,Z291,Z291⟩,⟨Z1044,(R (R Z5349 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u71 Z2007 71),Z5809,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3030 57),(R (R Z6936 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z447,Z4632,Z447,Z447⟩,⟨(R u57 Z1239 57),(R Z5453 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2276 108),(R Z6052 u83 83),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3380,(R (R Z7297 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z652,(R Z4971 u93 93),Z652,Z652⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5561 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6340,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3613,(R (R Z7607 u40 40) u83 83),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3967,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),Z5261,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1861 108),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6664,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4405 u93 93) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u54 Z1089 54),Z5382,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2083,(R (R Z5840 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u108 Z3105 108),Z7001,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4698 u56 56) u120 120),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5491 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6120 u83 83),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,(R Z7370 u99 99),Z3441,Z3441⟩⟩,⟨⟨Z693,Z4989,Z693,Z693⟩,⟨(R Z1654 u92 92),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u57 Z2509 57),(R (R (R Z6412 u28 28) u83 83) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3665,Z7659,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4204,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,(R (R Z5304 u56 56) u120 120),Z899,Z899⟩,⟨Z1902,(R Z5746 u127 127),Z1902,Z1902⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6783 u28 28) u92 92),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4474,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,(R (R Z5405 u56 56) u120 120),Z1129,Z1129⟩,⟨Z2136,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2136,Z2136⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7132 u28 28) u40 40) u92 92),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),Z4926,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1390 u92 92),(R Z5513 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2388 126),Z6204,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3495,(R Z7456 u40 40),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z722 7),Z5016,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z5606,Z1712,Z1712⟩,⟨(R Z2584 u58 58),Z6472,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3737,(R (R Z7746 u28 28) u92 92),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R Z7788 u40 40),(R u1 Z15 1)⟩,⟨Z774,(R Z5047 u117 117),Z774,Z774⟩,⟨Z1758,Z5638,Z1758,Z1758⟩,⟨(R Z2661 u83 83),(R (R (R Z6552 u28 28) u40 40) u92 92),(R Z2661 u83 83),(R Z2661 u83 83)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4292,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1009 84),(R Z5334 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1968,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1968,Z1968⟩,⟨(R u121 Z2963 121),(R Z6858 u40 40),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4582,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5431,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R Z2212 u44 44),(R Z6004 u99 99),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3341,(R (R Z7248 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z615,(R Z4952 u93 93),Z615,Z615⟩,⟨Z1558,(R Z5544 u93 93),Z1558,Z1558⟩,⟨Z2429,Z6296,Z2429,Z2429⟩,⟨Z3570,(R (R (R Z7589 u28 28) u83 83) u92 92),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z7852,(R u65 Z31 65)⟩,⟨Z800,(R Z5222 u93 93),Z800,Z800⟩,⟨Z1821,(R (R Z5677 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u84 Z2708 84),(R Z6612 u40 40),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z295,(R Z4366 u127 127),Z295,Z295⟩,⟨(R Z1070 u93 93),(R (R Z5360 u56 56) u120 120),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2019 71),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R (R (R Z6961 u28 28) u83 83) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z459,(R Z4647 u127 127),Z459,Z459⟩,⟨(R u57 Z1248 57),(R Z5463 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z6064 u28 28) u92 92),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3386,(R Z7313 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z663,(R (R (R Z4976 u56 56) u93 93) u120 120),Z663,Z663⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5568 u93 93) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u108 Z2485 108),Z6360,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3619,(R Z7621 u83 83),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4074,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R Z5273 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1867 u99 99),(R (R Z5722 u56 56) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2825,(R Z6688 u40 40),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),(R Z4416 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1104,(R Z5389 u127 127),Z1104,Z1104⟩,⟨(R u57 Z2095 57),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3195 126),(R Z7048 u40 40),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z482 76),Z4704,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1337 u92 92),(R (R Z5496 u56 56) u120 120),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2334,Z6138,Z2334,Z2334⟩,⟨Z3452,(R (R (R Z7413 u28 28) u83 83) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z701,(R (R Z4999 u56 56) u120 120),Z701,Z701⟩,⟨(R Z1658 u92 92),Z5587,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u121 Z2535 121),(R (R Z6424 u83 83) u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3707,(R (R (R Z7692 u28 28) u40 40) u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4242 u56 56) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z904 84),(R (R Z5310 u56 56) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1921 u117 117),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2947 57),(R (R Z6813 u40 40) u83 83),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4502 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R (R Z5415 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R (R Z5872 u56 56) u120 120) u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3306 126),(R Z7147 u40 40),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z538,(R Z4933 u117 117),Z538,Z538⟩,⟨Z1461,(R (R Z5517 u93 93) u117 117),Z1461,Z1461⟩,⟨(R u126 Z2394 126),Z6224,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3503,(R Z7482 u40 40),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z736 71),Z5023,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,(R Z5613 u117 117),Z1726,Z1726⟩,⟨(R Z2607 u118 118),(R (R Z6494 u28 28) u92 92),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3756,(R (R (R Z7751 u28 28) u92 92) u99 99),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,(R (R Z7798 u40 40) u99 99),(R u65 Z19 65)⟩,⟨(R Z781 u12 12),(R (R Z5053 u117 117) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1762,(R (R Z5644 u56 56) u120 120),Z1762,Z1762⟩,⟨(R (R Z2665 u83 83) u99 99),(R (R Z6564 u28 28) u92 92),(R (R Z2665 u83 83) u99 99),(R (R Z2665 u83 83) u99 99)⟩⟩,⟨⟨Z268,(R (R Z4303 u56 56) u120 120),Z268,Z268⟩,⟨(R (R u84 (R Z1018 u83 83) 84) u92 92),Z5340,(R (R u84 (R Z1018 u83 83) 84) u92 92),(R (R u84 (R Z1018 u83 83) 84) u92 92)⟩,⟨(R Z1976 u118 118),(R Z5788 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6875 u40 40),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4595,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,Z5436,Z1210,Z1210⟩,⟨(R u108 Z2221 108),Z6020,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3355,(R (R (R Z7252 u28 28) u40 40) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z625,Z4960,Z625,Z625⟩,⟨Z1566,(R Z5549 u93 93),Z1566,Z1566⟩,⟨(R Z2448 u127 127),(R (R Z6310 u28 28) u92 92),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3589,(R (R (R Z7594 u28 28) u83 83) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨Z808,(R (R (R Z5232 u56 56) u93 93) u120 120),Z808,Z808⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5690 u56 56) u120 120),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u54 Z2723 54),(R Z6632 u99 99),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4382 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5370 u56 56) u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2067,(R (R Z5825 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u121 Z3059 121),(R (R Z6982 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4663 u56 56) u120 120),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1276 121),Z5473,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6080,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3417,(R (R Z7333 u28 28) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4980,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5572 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2491 108),Z6370,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3644,(R Z7631 u83 83),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4089,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z885 u20 20),(R (R Z5289 u56 56) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1885,(R Z5734 u117 117),Z1885,Z1885⟩,⟨Z2839,(R (R Z6721 u28 28) u92 92),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4458 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R (R Z5394 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R (R Z5854 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3202 126),(R Z7077 u40 40),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z486,(R (R (R Z4712 u56 56) u117 117) u120 120),Z486,Z486⟩,⟨Z1341,(R Z5502 u127 127),Z1341,Z1341⟩,⟨Z2344,Z6176,Z2344,Z2344⟩,⟨Z3469,(R (R Z7444 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨Z705,Z5007,Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z5597 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z6444 u83 83),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,(R (R Z7735 u28 28) u92 92),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4266,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z908,Z5317,Z908,Z908⟩,⟨(R u54 Z1930 54),Z5761,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z2951 121),(R (R Z6829 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4514,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R Z5419 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2166 108),Z5964,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3319,Z7160,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z577 76),(R Z4938 u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5529 u56 56) u93 93) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2404,(R Z6244 u83 83),Z2404,Z2404⟩,⟨Z3519,(R (R Z7522 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z745 71),Z5031,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,Z5618,Z1739,Z1739⟩,⟨(R Z2612 u118 118),Z6512,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3760,(R (R Z7757 u28 28) u92 92),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,Z7817,(R u65 Z23 65)⟩,⟨(R u76 Z785 76),Z5197,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1771,(R (R Z5650 u56 56) u120 120),Z1771,Z1771⟩,⟨Z2674,(R Z6576 u99 99),Z2674,Z2674⟩⟩,⟨⟨Z287,Z4318,Z287,Z287⟩,⟨(R (R u84 Z1022 84) u92 92),Z5344,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u7 Z1993 7),Z5802,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z6898,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4614,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,(R (R Z5440 u56 56) u120 120),Z1222,Z1222⟩,⟨(R u108 Z2270 108),Z6036,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3373,(R Z7267 u40 40),Z3373,Z3373⟩⟩,⟨⟨Z647,(R Z4965 u127 127),Z647,Z647⟩,⟨Z1578,(R (R Z5555 u93 93) u117 117),Z1578,Z1578⟩,⟨(R Z2452 u127 127),Z6320,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3595,(R (R Z7598 u83 83) u99 99),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z821 1),Z5241,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1856,Z5696,Z1856,Z1856⟩,⟨Z2735,(R Z6646 u99 99),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z315 7),(R Z4391 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u54 Z1080 54),Z5375,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z2079 u120 120),(R (R (R Z5832 u56 56) u117 117) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z6996 u28 28) u40 40) u92 92),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z472,(R (R Z4682 u56 56) u120 120),Z472,Z472⟩,⟨Z1296,Z5483,Z1296,Z1296⟩,⟨Z2295,Z6100,Z2295,Z2295⟩,⟨Z3425,(R (R Z7356 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨Z684,Z4985,Z684,Z684⟩,⟨Z1641,(R (R Z5577 u93 93) u117 117),Z1641,Z1641⟩,⟨(R u108 Z2499 108),Z6400,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3651,(R (R (R Z7647 u28 28) u40 40) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4109 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z891 84),(R (R Z5295 u56 56) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1895,(R (R Z5740 u56 56) u120 120),Z1895,Z1895⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6754 u28 28) u92 92),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4464,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1125 u118 118),(R (R Z5400 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2125 121),(R (R Z5860 u56 56) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3209 126),(R (R (R Z7097 u28 28) u83 83) u92 92),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4724 u56 56) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1364 u28 28),(R (R (R Z5507 u56 56) u120 120) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),Z6192,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3488,(R (R (R Z7448 u28 28) u40 40) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z714 7),(R Z5011 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),Z5602,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2567 54),(R (R Z6456 u28 28) u92 92),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3719,(R (R (R Z7741 u28 28) u92 92) u99 99),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4276,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z928,(R (R Z5324 u56 56) u120 120),Z928,Z928⟩,⟨Z1952,(R (R Z5771 u56 56) u120 120),Z1952,Z1952⟩,⟨(R u121 Z2955 121),(R (R Z6842 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4543 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),(R Z5423 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2177 108),(R Z5980 u83 83),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3323,(R (R Z7178 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4942,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u126 Z1544 126),(R Z5534 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2409,Z6260,Z2409,Z2409⟩,⟨Z3546,(R (R Z7529 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z751 71),Z5037,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z5626,Z1746,Z1746⟩,⟨Z2620,(R (R Z6534 u28 28) u92 92),Z2620,Z2620⟩,⟨Z3776,(R (R (R Z7762 u28 28) u40 40) u92 92),Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33161 ok33161)
