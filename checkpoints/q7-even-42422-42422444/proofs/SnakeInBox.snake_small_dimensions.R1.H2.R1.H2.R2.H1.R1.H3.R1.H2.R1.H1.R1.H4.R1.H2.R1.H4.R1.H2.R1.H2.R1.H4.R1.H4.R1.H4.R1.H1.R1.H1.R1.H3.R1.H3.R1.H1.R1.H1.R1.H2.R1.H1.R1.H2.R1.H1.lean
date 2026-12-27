import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s19449 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1026920777309962294) (lf 286739) (lf 286739)) (node (lf 7449468967) (lf 96768163708966) (lf 7449468967) (lf 7449468967)) (lf 794701) (lf 3457387)) (node (node (lf 1140957193) (lf 117653516222522) (lf 1140957193) (lf 1140957193)) (lf 11437512784544503578662) (lf 61030076604459) (lf 1053952273296474184)) (node (node (lf 84122707067016) (lf 8265105225299742343240) (lf 84122707067016) (lf 84122707067016)) (lf 55531042054213) (lf 811059) (lf 8855337958876459368472)) (node (node (lf 11611185285) (lf 1080990361923141716) (lf 11611185285) (lf 11611185285)) (lf 1008921229322158224) (lf 3326223) (lf 963864884029325356))) (node (node (node (lf 7158066364012550996100) (lf 100061195894838) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416605713) (lf 1654858) (lf 35737416605713) (lf 35737416605713)) (lf 1843297) (lf 3473785)) (node (node (lf 5570207763) (lf 1053967664244621370) (lf 5570207763) (lf 5570207763)) (lf 12685058221) (lf 16175177957) (lf 131948912214027)) (node (node (lf 103364831641740) (lf 119852807913548) (lf 103364831641740) (lf 103364831641740)) (lf 5436416009) (lf 974903) (lf 8486466127796380549144)) (node (node (lf 15503515811) (lf 9150593986731289870426) (lf 15503515811) (lf 15503515811)) (lf 696341) (lf 3227943) (lf 819754093328646196))) (node (node (node (lf 1122439) (lf 1116992771199762486) (lf 1122439) (lf 1122439)) (lf 12953460881) (lf 7181492323) (lf 810742500255236140)) (node (node (lf 10268876947) (lf 981890277923520576) (lf 10268876947) (lf 10268876947)) (lf 106115691372719) (lf 110620845065368920025317422) (lf 810731500911099928)) (node (node (lf 12953329809) (lf 1117012562409111628) (lf 12953329809) (lf 12953329809)) (lf 44535388921925) (lf 2105581) (lf 7084360466799689891884)) (node (node (lf 1400875) (lf 87970057289736) (lf 1400875) (lf 1400875)) (lf 5839167513) (lf 3408183) (lf 8265042163909842763828))) (node (node (node (lf 1663115) (lf 1053947873035026490) (lf 1663115) (lf 1663115)) (lf 12282388643) (lf 125909316706469) (lf 5100748811)) (node (node (lf 963853893275631750) (lf 963880277192048712) (lf 963853893275631750) (lf 963853893275631750)) (lf 9445602264933595480224) (lf 202317723713616) (lf 963853888912834584)) (node (node (lf 15235113123) (lf 1117010363385823316) (lf 15235113123) (lf 15235113123)) (lf 14966972619) (lf 1157561459784024256) (lf 1053936877918699564)) (node (node (lf 1351106279510458404) (lf 104463000387596) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 8120770585) (lf 3547567) (lf 1053941275965423668)))) (node (node (node (node (lf 1204357) (lf 864791189114060854) (lf 1204357) (lf 1204357)) (node (lf 16040468655) (lf 104465013653546) (lf 16040468655) (lf 16040468655)) (lf 6510338135) (lf 3408241)) (node (node (lf 9731940489) (lf 126450682986554) (lf 9731940489) (lf 9731940489)) (lf 1107989974220161190) (lf 131407546245347) (lf 123154362794060)) (node (node (lf 10404368998033136959498) (lf 9150548940839411433544) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 125357748953282) (lf 2023603) (lf 1008889885857775640)) (node (node (lf 15369281669) (lf 1117024657037197396) (lf 15369281669) (lf 15369281669)) (lf 1728595) (lf 3227927) (lf 1053936877918912556))) (node (node (node (lf 4630683653) (lf 1026920777310109750) (lf 4630683653) (lf 4630683653)) (node (lf 11215908654132681342992) (lf 8781532989073698357310) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 794705) (lf 3416479)) (node (node (lf 10403094675) (lf 7896107289032050409536) (lf 10403094675) (lf 10403094675)) (lf 35738356244535) (lf 1957999) (lf 1008926172627337306)) (node (node (lf 2080595991) (lf 128649974677580) (lf 2080595991) (lf 2080595991)) (lf 13490487432) (lf 16712130775) (lf 8634058094784834912280)) (node (node (lf 127005875298467) (lf 8855464099248444571744) (lf 127005875298467) (lf 127005875298467)) (lf 778327) (lf 3260715) (lf 900818886352912436))) (node (node (node (lf 13490004101) (lf 8634058111277509328950) (lf 13490004101) (lf 13490004101)) (lf 8855301943827497320592) (lf 15369789603) (lf 900818890580885556)) (node (node (lf 12147925125) (lf 1053947873035190336) (lf 12147925125) (lf 12147925125)) (lf 12819284142) (lf 132507192058063) (lf 819738698957897752)) (node (node (lf 123708011454609) (lf 1080987063388209228) (lf 123708011454609) (lf 123708011454609)) (lf 42336231399437) (lf 7449862207) (lf 8043591158634331406380)) (node (node (lf 90068884532267569981440010) (lf 107761266884616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 8120885321) (lf 3391803) (lf 981883680853688372))) (node (node (node (lf 774698310208405636) (lf 109956800512058) (lf 774698310208405636) (lf 774698310208405636)) (lf 29140480991253) (lf 1062975421309026468) (lf 136348770959418)) (node (node (lf 18143619768341) (lf 1053952271081635912) (lf 18143619768341) (lf 18143619768341)) (lf 5570601027) (lf 132507192107217) (lf 1116976278525132824)) (node (node (lf 29140078338053) (lf 1053962166686400596) (lf 29140078338053) (lf 29140078338053)) (lf 62127843418185) (lf 3318163) (lf 864785692092792876)) (node (node (lf 97318390243469) (lf 96767089967126) (lf 97318390243469) (lf 97318390243469)) (lf 122610245066955) (lf 3211615) (lf 8412679166894570913844)))) (node (node (node (node (lf 1204359) (lf 8412580088802280210486) (lf 1204359) (lf 1204359)) (node (lf 12819226791) (lf 107763548586026) (lf 12819226791) (lf 12819226791)) (lf 105784551419033653416149022) (lf 3359091)) (node (node (lf 10805715081) (lf 1026938369496236090) (lf 10805715081) (lf 10805715081)) (lf 9076653868811560468630) (lf 1071986469458690250) (lf 136348502523980)) (node (node (lf 12684894363) (lf 8855446071655795523656) (lf 12684894363) (lf 12684894363)) (lf 6912925769) (lf 135255098540210) (lf 1008889885857841176)) (node (node (lf 125906229436549) (lf 8855464093750886432854) (lf 125906229436549) (lf 125906229436549)) (lf 14430134467) (lf 3178785) (lf 9150548925446248644652))) (node (node (node (lf 11074084997) (lf 1116992771199696950) (lf 11074084997) (lf 11074084997)) (node (lf 12953460911) (lf 111063828348996) (lf 12953460911) (lf 12953460911)) (lf 140752589668560) (lf 3441023)) (node (node (lf 12013723795) (lf 981890277923455040) (lf 12013723795) (lf 12013723795)) (lf 35738356211743) (lf 62129856929839) (lf 7379472332187444281368)) (node (node (lf 6375596055) (lf 1026938369496236108) (lf 6375596055) (lf 6375596055)) (lf 99739700883462732043010058) (lf 16577650871) (lf 9150593950447406153752)) (node (node (lf 11879637129) (lf 9150621011627589025888) (lf 11879637129) (lf 11879637129)) (lf 122060220809366) (lf 3178801) (lf 7379562419573154644020))) (node (node (node (lf 7379382255801213173892) (lf 900825483422728250) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3557187619) (lf 15772442819) (lf 864791193341919286)) (node (node (lf 47832447000599) (lf 8412679173491640680512) (lf 47832447000599) (lf 47832447000599)) (lf 175926222913568) (lf 1080995317913796814) (lf 7896026202248525037592)) (node (node (lf 2886000675) (lf 1117021358502264908) (lf 2886000675) (lf 2886000675)) (lf 5436465227) (lf 210014103650366) (lf 819749695819005996)) (node (node (lf 1053937981860438154) (lf 7453160222693544607756) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 8120967253) (lf 3277119) (lf 1053941275965358132))) (node (node (node (lf 1433745) (lf 5637767226) (lf 1433745) (lf 1433745)) (lf 99517816152213) (lf 135805726941351) (lf 105562445086784)) (node (node (lf 1677910025) (lf 981894675970031688) (lf 1677910025) (lf 1677910025)) (lf 15235326147) (lf 141303419117745) (lf 8412580072309605793816)) (node (node (lf 10773348923200854310916) (lf 1035951066443415636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 123709085573321) (lf 3383707) (lf 900814489111822380)) (node (node (lf 8707709976289488437388) (lf 7674728322658879438870) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 122060489244874) (lf 3424613) (lf 8855419039062914973748)))) (node (node (node (node (lf 1597579) (lf 900819986669961270) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 114361960628286) (lf 1450033) (lf 1450033)) (lf 122610245099727) (lf 3375481)) (node (node (lf 14027071633) (lf 1053962166686400570) (lf 14027071633) (lf 14027071633)) (lf 1414162721943142426) (lf 1071985919098699946) (lf 117657073008724)) (node (node (lf 87971266199692) (lf 8855473093253559795784) (lf 87971266199692) (lf 87971266199692)) (lf 598085) (lf 8121147479) (lf 1080947480969510936)) (node (node (lf 1324087980348203042) (lf 9150639020528540401750) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 5704933445) (lf 3227941) (lf 8412724198492798189612))) (node (node (node (lf 13221601413) (lf 1026920777310175286) (lf 13221601413) (lf 13221601413)) (node (lf 11879686289) (lf 130855843250256) (lf 11879686289) (lf 11879686289)) (lf 140752589553824) (lf 83571944095768)) (node (node (lf 1220629) (lf 1053947873035124800) (lf 1220629) (lf 1220629)) (lf 4228341815) (lf 7449960551) (lf 8264916047727113371672)) (node (node (lf 10625756950164884619280) (lf 1026940568519524428) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 981897982089117834) (lf 17181909238) (lf 9150620972045170425880)) (node (node (lf 96768164659336) (lf 9150639029324633423974) (lf 96768164659336) (lf 96768164659336)) (lf 1108007568553951382) (lf 3424565) (lf 900818886621462580))) (node (node (node (lf 614411) (lf 981890277923356730) (lf 614411) (lf 614411)) (lf 3959840787) (lf 195719848542276) (lf 981884783653765174)) (node (node (lf 100615582834835) (lf 8634058116775067467840) (lf 100615582834835) (lf 100615582834835)) (lf 141300197630113) (lf 1080995317645164718) (lf 9150404799263056248856)) (node (node (lf 12013838499) (lf 1026938369496236116) (lf 12013838499) (lf 12013838499)) (lf 7449862223) (lf 17249018049) (lf 94563100737580)) (node (node (lf 26941055131685) (lf 93467883945996) (lf 26941055131685) (lf 26941055131685)) (lf 8120868889) (lf 3408193) (lf 981883680853753908))) (node (node (node (lf 1433735) (lf 126450682921018) (lf 1433735) (lf 1433735)) (lf 846776247694688404) (lf 135255434215590) (lf 109960223096904)) (node (node (lf 88520954912905) (lf 1053952271081701448) (lf 88520954912905) (lf 88520954912905)) (lf 1613893) (lf 1153054011731607728) (lf 900803493995544600)) (node (node (lf 99517413499043) (lf 1053967664244621396) (lf 99517413499043) (lf 99517413499043)) (lf 123709085524113) (lf 3211535) (lf 9150485875051465343020)) (node (node (lf 7449485359) (lf 93469494558756) (lf 7449485359) (lf 7449485359)) (lf 794715) (lf 3457383) (lf 100061195747382))))) (node (node (node (node (node (lf 9518817198302440800260) (lf 1035927976698921014) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 11879702699) (lf 1359910) (lf 11879702699) (lf 11879702699)) (lf 696397) (lf 3285391)) (node (node (lf 3288604689) (lf 119852807913530) (lf 3288604689) (lf 3288604689)) (lf 11437512784544503578646) (lf 1630363545429098570) (lf 9060384844)) (node (node (lf 87971199107208) (lf 8412679177889687191624) (lf 87971199107208) (lf 87971199107208)) (lf 55531042086981) (lf 1666396739890462770) (lf 9150485864056349065240)) (node (node (lf 15369347237) (lf 1117019159478976596) (lf 15369347237) (lf 15369347237)) (lf 1080978823360086160) (lf 3178773) (lf 981879282807242796))) (node (node (node (lf 872488965) (lf 963870381587398710) (lf 872488965) (lf 872488965)) (node (lf 62126769446957) (lf 1704016) (lf 62126769446957) (lf 62126769446957)) (lf 794719) (lf 3539321)) (node (node (lf 1812127763) (lf 1053968763756265530) (lf 1812127763) (lf 1812127763)) (lf 1548469) (lf 16175177901) (lf 136348502523988)) (node (node (lf 2214846491) (lf 123151745450060) (lf 2214846491) (lf 2214846491)) (lf 114912455598217) (lf 7986798647) (lf 8634040080386325397528)) (node (node (lf 12282355879) (lf 8634103167064992415834) (lf 12282355879) (lf 12282355879)) (lf 5704818709) (lf 3309863) (lf 819754093865517108))) (node (node (node (lf 1237127) (lf 8486466144289054965814) (lf 1237127) (lf 1237127)) (lf 16174817457) (lf 15504023779) (lf 1053936877918584843)) (node (node (lf 12147925139) (lf 1008911876090396736) (lf 12147925139) (lf 12147925139)) (lf 105565935550638) (lf 132507192090855) (lf 810731501447970840)) (node (node (lf 15100813457) (lf 1026943867054456908) (lf 15100813457) (lf 15100813457)) (lf 5436448843) (lf 2105533) (lf 7379508371979579588652)) (node (node (lf 58827831877675) (lf 104462731952136) (lf 58827831877675) (lf 58827831877675)) (lf 6510272585) (lf 3424567) (lf 9150485879449511854132))) (node (node (node (lf 9887797105876965343236) (lf 1080969471201902650) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 12282388627) (lf 129757741859012) (lf 5637619723)) (node (node (lf 7896026202252887867526) (lf 981894675969966152) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1153027620231053472) (lf 202317723713584) (lf 981868287690752024)) (node (node (lf 8338730055520019054755) (lf 1008926169741606996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16040714443) (lf 3227907) (lf 1080958476085575724)) (node (node (lf 1351106279510458380) (lf 104463537258516) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 1794139) (lf 3211591) (lf 1080962874132299828)))) (node (node (node (node (lf 1335429) (lf 864791189650931766) (lf 1335429) (lf 1335429)) (node (lf 11745452199) (lf 1392682) (lf 11745452199) (lf 11745452199)) (lf 6376087639) (lf 3441009)) (node (node (lf 10805715085) (lf 128649974677562) (lf 10805715085) (lf 10805715085)) (lf 1107989974220161174) (lf 131407411962059) (lf 123151745384459)) (node (node (lf 14698111123) (lf 8412724213885960978504) (lf 14698111123) (lf 14698111123)) (lf 109964384813188) (lf 1859795) (lf 1026904284635693080)) (node (node (lf 99517413499013) (lf 8412724221582542372950) (lf 99517413499013) (lf 99517413499013)) (lf 5839167571) (lf 3162395) (lf 1080958476085788716))) (node (node (node (lf 4630814725) (lf 1035927976699068470) (lf 4630814725) (lf 4630814725)) (node (lf 11216124826914795126800) (lf 111063425695806) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 794657) (lf 3359103)) (node (node (lf 12013707411) (lf 8265042170506912530496) (lf 12013707411) (lf 12013707411)) (lf 35738356244527) (lf 62129856929895) (lf 1117018061242564708)) (node (node (lf 4228112411) (lf 131948912214092) (lf 4228112411) (lf 4228112411)) (lf 13960290440) (lf 16712130743) (lf 8412724187497681911832)) (node (node (lf 8486322024707295297670) (lf 9150612004428334268512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6376054807) (lf 3309867) (lf 98961147248692))) (node (node (node (lf 10268844169) (lf 8412724203990356328502) (lf 10268844169) (lf 10268844169)) (lf 1466419) (lf 15772475619) (lf 98961147199499)) (node (node (lf 810731505810817156) (lf 1080969471202066496) (lf 810731505810817156) (lf 810731505810817156)) (lf 1581121) (lf 132507192058031) (lf 7084369463003828371480)) (node (node (lf 1008911880453030032) (lf 1117015860944044108) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 5436448837) (lf 210014640652382) (lf 819749694074175532)) (node (node (lf 129204361732267) (lf 114358336749576) (lf 129204361732267) (lf 129204361732267)) (lf 5839069209) (lf 3440955) (lf 1008905279020564532))) (node (node (node (lf 9961593105864873607178) (lf 1008916274136809530) (lf 9961593105864873607178) (lf 9961593105864873607178)) (lf 169328347856932) (lf 129757741613220) (lf 900825487650652224)) (node (node (lf 13745439023113) (lf 1080973869248512072) (lf 13745439023113) (lf 13745439023113)) (lf 614467) (lf 141303419363537) (lf 7379562404179991855128)) (node (node (lf 55528894341157) (lf 1080983764853276756) (lf 55528894341157) (lf 55528894341157)) (lf 62128917192781) (lf 3449251) (lf 8043645201829859950636)) (node (node (lf 8707709976289488486564) (lf 104463671476246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 122610245066907) (lf 3318163) (lf 8265123228703135580212)))) (node (node (node (node (lf 1597575) (lf 8486367065097252634678) (lf 1597575) (lf 1597575)) (node (lf 16040452263) (lf 104465416306736) (lf 16040452263) (lf 16040452263)) (lf 123710025195735) (lf 3391859)) (node (node (lf 11879456905) (lf 1080981565829988410) (lf 11879456905) (lf 11879456905)) (lf 1414164371814629418) (lf 1071986469458690218) (lf 136347495530507)) (node (node (lf 12684845205) (lf 9150593976835685220424) (lf 12684845205) (lf 12684845205)) (lf 1468220762757857346) (lf 2023543) (lf 1026904284635758616)) (node (node (lf 8412526040113556504708) (lf 8634112172065223917654) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14430134419) (lf 3211553) (lf 8265123224305089069100))) (node (node (node (lf 13221568645) (lf 963870381587464246) (lf 13221568645) (lf 13221568645)) (node (lf 16174686383) (lf 114362363281476) (lf 16174686383) (lf 16174686383)) (lf 123709957996704) (lf 3473791)) (node (node (lf 14161207443) (lf 1008911876090331200) (lf 14161207443) (lf 14161207443)) (lf 4362592311) (lf 7584211047) (lf 774702704428941336)) (node (node (lf 6375858207) (lf 1053959967663112268) (lf 6375858207) (lf 6375858207)) (lf 120410416439491) (lf 1117028512710705334) (lf 8634103130781108699160)) (node (node (lf 11879620745) (lf 8855491120846208843872) (lf 11879620745) (lf 11879620745)) (lf 1108007568553951382) (lf 3211569) (lf 864790089602433076))) (node (node (node (lf 106507) (lf 105558217064506) (lf 106507) (lf 106507)) (lf 3959873587) (lf 15772442787) (lf 900819990092513334)) (node (node (lf 47832447049751) (lf 8855401031261475225664) (lf 47832447049751) (lf 47832447049751)) (lf 106115691323553) (lf 1080995317913796782) (lf 8043600154838469885976)) (node (node (lf 3422904355) (lf 1117024657037197388) (lf 3422904355) (lf 3422904355)) (lf 663631) (lf 1720439936224313406) (lf 8043600165833586163756)) (node (node (lf 1053936882281627786) (lf 7674521151578461880332) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 6510256153) (lf 3309887) (lf 1080962874132234292))) (node (node (node (lf 1695889) (lf 119852807847994) (lf 1695889) (lf 1695889)) (lf 103366241173668) (lf 135255904018658) (lf 981890281211904064)) (node (node (lf 2214797321) (lf 1008916274136907848) (lf 2214797321) (lf 2214797321)) (lf 14161633475) (lf 1153054011731837136) (lf 8633941001194523066392)) (node (node (lf 11611185315) (lf 1053965465221333076) (lf 11611185315) (lf 11611185315)) (lf 132505178595529) (lf 3178761) (lf 7896107278036934131756)) (node (node (lf 3288719403) (lf 7674755344256643710998) (lf 3288719403) (lf 3288719403)) (lf 122060489244826) (lf 3457381) (lf 9150593965840568942644)))) (node (node (node (node (lf 1335443) (lf 8265042165009354391606) (lf 1335443) (lf 1335443)) (node (lf 35737416622125) (lf 122058542137406) (lf 35737416622125) (lf 35737416622125)) (lf 123160269373646) (lf 3408249)) (node (node (lf 14027202705) (lf 1080983764853276730) (lf 14027202705) (lf 14027202705)) (lf 12953559221) (lf 16175177963) (lf 119856096297044)) (node (node (lf 103364831690900) (lf 8855491107652069310536) (lf 103364831690900) (lf 103364831690900)) (lf 663625) (lf 8121147447) (lf 1116976278525345816)) (node (node (lf 1324114368627269666) (lf 9150666042126304673878) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 5704933397) (lf 3309861) (lf 8634085127377715462188))) (node (node (node (lf 11074183301) (lf 1035927976699134006) (lf 11074183301) (lf 11074183301)) (lf 16174686381) (lf 1859683) (lf 1026904287253135384)) (node (node (lf 46732801122323) (lf 1080969471202000960) (lf 46732801122323) (lf 46732801122323)) (lf 4228309039) (lf 61030076833839) (lf 8412490000317058220056)) (node (node (lf 10805780625) (lf 1035947767908483148) (lf 10805780625) (lf 10805780625)) (lf 1053955576127045770) (lf 17181909238) (lf 8855491081263790243864)) (node (node (lf 11141415048) (lf 9150666050922397696102) (lf 11141415048) (lf 11141415048)) (lf 6510272597) (lf 3473717) (lf 900818887158333492))) (node (node (node (lf 1155211) (lf 1008911876090232890) (lf 1155211) (lf 1155211)) (lf 12282405043) (lf 195719848542244) (lf 1008906381418037302)) (node (node (lf 118209782161559) (lf 9150593972437638709312) (lf 118209782161559) (lf 118209782161559)) (lf 869299194305052832) (lf 1076488969238724782) (lf 864774695634288664)) (node (node (lf 15235063971) (lf 1035945568885194836) (lf 15235063971) (lf 15235063971)) (lf 14027448523) (lf 17248952545) (lf 94563637608492)) (node (node (lf 26941055131661) (lf 96766418878476) (lf 26941055131661) (lf 26941055131661)) (lf 8120967241) (lf 3440961) (lf 1008905279020630068))) (node (node (node (lf 1695879) (lf 128649974612026) (lf 1695879) (lf 1695879)) (lf 103366241058964) (lf 135255904018598) (lf 109960223162440)) (node (node (lf 720660063086346376) (lf 1080973869248577608) (lf 720660063086346376) (lf 720660063086346376)) (lf 55531042021443) (lf 1153054011597390000) (lf 7896107267041817853976)) (node (node (lf 125905692565667) (lf 1080989262411497556) (lf 125905692565667) (lf 125905692565667)) (lf 132505178546321) (lf 3244303) (lf 94563637755948)) (node (node (lf 3154468903) (lf 96768029491236) (lf 3154468903) (lf 3154468903)) (lf 745557) (lf 3359083) (lf 963870381587251254))))) (node (node (node (node (node (lf 1106053) (lf 1116992771199549494) (lf 1106053) (lf 1106053)) (node (lf 11879702695) (lf 96768432144426) (lf 11879702695) (lf 11879702695)) (lf 1826911) (lf 3309935)) (node (node (lf 5436088337) (lf 123151745450042) (lf 5436088337) (lf 5436088337)) (lf 105015642742935) (lf 1630363545429098538) (lf 9328820300)) (node (node (lf 87971199090824) (lf 8634040106774604464200) (lf 87971199090824) (lf 87971199090824)) (lf 125907571876035) (lf 2023651) (lf 83568521478168)) (node (node (lf 12148056197) (lf 1080992560946430036) (lf 12148056197) (lf 12148056197)) (lf 1080987069898670224) (lf 3195157) (lf 1008900880974118956))) (node (node (node (lf 1409392645) (lf 981884780365316150) (lf 1409392645) (lf 1409392645)) (node (lf 62125695672337) (lf 1949806) (lf 62125695672337) (lf 62125695672337)) (lf 6510338129) (lf 3187075)) (node (node (lf 5570224147) (lf 900825483691229248) (lf 5570224147) (lf 5570224147)) (lf 1548461) (lf 15906676909) (lf 136347495596043)) (node (node (lf 2214846487) (lf 125351037141068) (lf 2214846487) (lf 2214846487)) (lf 13960290500) (lf 7986667575) (lf 8855401009271242670104)) (node (node (lf 15503581351) (lf 8855464095949909688410) (lf 15503581351) (lf 15503581351)) (lf 5704818709) (lf 3195179) (lf 8043600170231632674868))) (node (node (node (lf 1368199) (lf 8855401025763917086774) (lf 1368199) (lf 1368199)) (lf 16174686353) (lf 15772459235) (lf 1116987274916986924)) (node (node (lf 12147957909) (lf 1026926274868314176) (lf 12147957909) (lf 12147957909)) (lf 12886466742) (lf 132507192090831) (lf 7896017195049270280216)) (node (node (lf 15101075617) (lf 1035951066443415628) (lf 15101075617) (lf 15101075617)) (lf 44535388921869) (lf 1941693) (lf 810742496027377708)) (node (node (lf 90067113590792198824411146) (lf 1114120) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 8120967255) (lf 3522871) (lf 98961684267060))) (node (node (node (lf 11611021453) (lf 1116998268757737530) (lf 11611021453) (lf 11611021453)) (lf 819754100241744018) (lf 129757741858980) (lf 9328820282)) (node (node (lf 963870385950048390) (lf 1008916274136842312) (lf 963870385950048390) (lf 963870385950048390)) (lf 1153027620096835744) (lf 1657386792661942320) (lf 1008889885857628184)) (node (node (lf 1351717) (lf 1026940568519524436) (lf 1351717) (lf 1351717)) (lf 16040845519) (lf 3260675) (lf 7379562415175108132908)) (node (node (lf 1351104630041640972) (lf 7231979442191768993812) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 6376087627) (lf 3195211) (lf 1116991671688134708)))) (node (node (node (node (lf 1597573) (lf 7896071254737473241142) (lf 1597573) (lf 1597573)) (node (lf 12819226795) (lf 104465013653546) (lf 12819226795) (lf 12819226795)) (lf 6376054863) (lf 3457393)) (node (node (lf 11879456909) (lf 131948912214074) (lf 11879456909) (lf 11879456909)) (lf 1107986125593821334) (lf 131407411962027) (lf 123154631229516)) (node (node (lf 119857170497674) (lf 8486511190180933402696) (lf 119857170497674) (lf 119857170497674)) (lf 125357547602052) (lf 1859763) (lf 1116976278525280280)) (node (node (lf 125906229502117) (lf 9150593984532266614870) (lf 125906229502117) (lf 125906229502117)) (lf 5839151171) (lf 3195163) (lf 1116987273641623596))) (node (node (node (lf 9463472261) (lf 1053942375476985910) (lf 9463472261) (lf 9463472261)) (node (lf 11879702701) (lf 114361960628286) (lf 11879702701) (lf 11879702701)) (lf 6510223393) (lf 3383707)) (node (node (lf 14161191059) (lf 9150485886046581620800) (lf 14161191059) (lf 14161191059)) (lf 35738356244511) (lf 7584211051) (lf 1117021359777448042)) (node (node (lf 6375596059) (lf 136347495596108) (lf 6375596059) (lf 6375596059)) (lf 114362699776136) (lf 16577781975) (lf 8486511163792654336024)) (node (node (lf 11879637157) (lf 8634112177562782056544) (lf 11879637157) (lf 11879637157)) (lf 712727) (lf 3391789) (lf 98961684119604))) (node (node (node (lf 13490069641) (lf 9150593966940080570422) (lf 13490069641) (lf 13490069641)) (lf 3691421747) (lf 15504007363) (lf 98961684070411)) (node (node (lf 1237015) (lf 1116998268757901376) (lf 1237015) (lf 1237015)) (lf 175926223028272) (lf 131407411994831) (lf 819738700165857304)) (node (node (lf 2617548835) (lf 1117018059967332428) (lf 2617548835) (lf 2617548835)) (lf 44535388872717) (lf 210014640652350) (lf 7084369473998944649260)) (node (node (lf 129204227498147) (lf 130851011411976) (lf 129204227498147) (lf 129204227498147)) (lf 8120885273) (lf 3473723) (lf 1026919677798481972))) (node (node (node (lf 1187979) (lf 1035937872303685690) (lf 1187979) (lf 1187979)) (lf 169328347856916) (lf 13208400242012121219110) (lf 105562445021248)) (node (node (lf 1677910037) (lf 1117002666804346952) (lf 1677910037) (lf 1677910037)) (lf 13624713411) (lf 141303419363505) (lf 864774696976515096)) (node (node (lf 55528894275589) (lf 1117012562409111636) (lf 55528894275589) (lf 55528894275589)) (lf 62127843418129) (lf 3482023) (lf 8633941012189639344172)) (node (node (lf 8707709976289488486540) (lf 1228822) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 122610245001371) (lf 3375461) (lf 8412697181293080428596)))) (node (node (node (node (lf 1204363) (lf 9150449851752004452406) (lf 1204363) (lf 1204363)) (node (lf 16040583343) (lf 1441840) (lf 16040583343) (lf 16040583343)) (lf 123710025195727) (lf 3473779)) (node (node (lf 14026940553) (lf 1008926169741606970) (lf 14026940553) (lf 14026940553)) (lf 1414164371814629402) (lf 1071986469458493610) (lf 136348770959436)) (node (node (lf 10805747853) (lf 9150611991234194735176) (lf 10805747853) (lf 10805747853)) (lf 1646665) (lf 991351) (lf 1035911484024717336)) (node (node (lf 1368103) (lf 9150621006130030886998) (lf 1368103) (lf 1368103)) (lf 14698569923) (lf 3244321) (lf 8634058105779951190060))) (node (node (node (lf 10000375941) (lf 981884780365381686) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607919) (lf 8781587035567761784900) (lf 132504104607919) (lf 132504104607919)) (lf 140752589668512) (lf 3539327)) (node (node (lf 14161240211) (lf 1026926274868248640) (lf 14161240211) (lf 14161240211)) (lf 4362592303) (lf 7584211023) (lf 7895981166252251250712)) (node (node (lf 1318945) (lf 1117010363385823308) (lf 1318945) (lf 1318945)) (lf 129207314800843) (lf 2039929) (lf 8855464059666025971736)) (node (node (lf 96768164659336) (lf 9150639026026098540640) (lf 96768164659336) (lf 96768164659336)) (lf 135254360342678) (lf 3375413) (lf 864790090139303988))) (node (node (node (lf 221195) (lf 105558753935418) (lf 221195) (lf 221195)) (lf 3691405347) (lf 8634112179769926238370) (lf 100064886882358)) (node (node (lf 10256777031044749778962) (lf 9150548936441364922432) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 141300197744817) (lf 8855513644349823500462) (lf 8264961083723387158552)) (node (node (lf 11208532131) (lf 981902372551442516) (lf 11208532131) (lf 11208532131)) (lf 6376005711) (lf 17249018097) (lf 864785690750566444)) (node (node (lf 1053937981793255562) (lf 90169349013516) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 8120868937) (lf 3350935) (lf 1116991671688069172))) (node (node (node (lf 1433739) (lf 123151745384506) (lf 1433739) (lf 1433739)) (lf 103366241173652) (lf 1108016365720846502) (lf 1008911878976176192)) (node (node (lf 88520954929301) (lf 1026930672914825288) (lf 88520954929301) (lf 88520954929301)) (lf 15235375299) (lf 1153054011731837104) (lf 9150449835259330035736)) (node (node (lf 12148056227) (lf 1080987063388209236) (lf 12148056227) (lf 12148056227)) (lf 132506252353743) (lf 3178765) (lf 8265042159511796252716)) (node (node (lf 3288719399) (lf 1310752) (lf 3288719399) (lf 3288719399)) (lf 122060489179290) (lf 3539301) (lf 900819985864540214)))) (node (node (node (node (lf 1597587) (lf 8412616117599299239990) (lf 1597587) (lf 1597587)) (node (lf 62125695688749) (lf 1556542) (lf 62125695688749) (lf 62125695688749)) (lf 123160269340878) (lf 3424633)) (node (node (lf 1543675923) (lf 1026943867054456890) (lf 1543675923) (lf 1543675923)) (lf 12953559213) (lf 15906726117) (lf 123154362794068)) (node (node (lf 103364831690892) (lf 9150639012831959007304) (lf 103364831690892) (lf 103364831690892)) (lf 5436416009) (lf 974951) (lf 8265105198911463276568)) (node (node (lf 1324114369164197927) (lf 8412724223781565628506) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 5704933445) (lf 3162407) (lf 9150593961442522431532))) (node (node (node (lf 13221666949) (lf 1053942375477051446) (lf 13221666949) (lf 13221666949)) (lf 106114751766673) (lf 6913040483) (lf 1053925882802143243)) (node (node (lf 46732801155093) (lf 1116998268757835840) (lf 46732801155093) (lf 46732801155093)) (lf 4228309023) (lf 7449960527) (lf 8486276976612030644248)) (node (node (lf 12953329817) (lf 1053962166686400588) (lf 12953329817) (lf 12953329817)) (lf 1053962173398212746) (lf 2040054) (lf 9150638986443679940632)) (node (node (lf 11812520072) (lf 9150666053121420951658) (lf 11812520072) (lf 11812520072)) (lf 5839167561) (lf 3522869) (lf 7896107282434980642868))) (node (node (node (lf 1269899) (lf 1026926274868150330) (lf 1269899) (lf 1269899)) (lf 12148170915) (lf 1603336999258325028) (lf 1116992772475125814)) (node (node (lf 118209782145171) (lf 8855464081656258527296) (lf 118209782145171) (lf 118209782145171)) (lf 1153027620231151792) (lf 1974385) (lf 83567984459800)) (node (node (lf 11476983971) (lf 1053959967663112276) (lf 11476983971) (lf 11476983971)) (lf 14966989007) (lf 17248952513) (lf 981879282807029804)) (node (node (lf 24741897609229) (lf 104463000387596) (lf 24741897609229) (lf 24741897609229)) (lf 6510157849) (lf 3473729) (lf 1026919677798547508))) (node (node (node (lf 1695919) (lf 131948912148538) (lf 1695919) (lf 1695919)) (lf 1499191) (lf 1108016365720846502) (lf 1008916276754251848)) (node (node (lf 720660063086346376) (lf 1117002666804412488) (lf 720660063086346376) (lf 720660063086346376)) (lf 46734412161093) (lf 974947) (lf 8265042148516679974936)) (node (node (lf 125906229436579) (lf 1117018059967332436) (lf 125906229436579) (lf 125906229436579)) (lf 132506252353681) (lf 3260687) (lf 1008900880974053420)) (node (node (lf 7449468971) (lf 104464611000356) (lf 7449468971) (lf 7449468971)) (lf 745549) (lf 3391851) (lf 981884780365168694))))) (node (node (node (node (node (lf 1138821) (lf 7379562420672666271798) (lf 1138821) (lf 1138821)) (node (lf 12819243183) (lf 96768432144426) (lf 12819243183) (lf 12819243183)) (lf 6510338139) (lf 3375473)) (node (node (lf 5436219409) (lf 125351037141050) (lf 5436219409) (lf 5436219409)) (lf 855784546461073558) (lf 1630361895557480490) (lf 119856096297036)) (node (node (lf 1269787) (lf 8855401035659521736776) (lf 1269787) (lf 1269787)) (lf 125907571875973) (lf 2023635) (lf 963853888912982040)) (node (node (lf 15369412773) (lf 1117021358502264916) (lf 15369412773) (lf 15369412773)) (lf 1080987069898621072) (lf 3277077) (lf 1035922479140995116))) (node (node (node (lf 2483200005) (lf 1008906378532192310) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446929) (lf 107764890763326) (lf 62126769446929) (lf 62126769446929)) (lf 6510338081) (lf 3219847)) (node (node (lf 10134659219) (lf 900825484228100160) (lf 10134659219) (lf 10134659219)) (lf 1564735) (lf 1080994218402152620) (lf 1008923973604081750)) (node (node (lf 6375612447) (lf 126450682986572) (lf 6375612447) (lf 6375612447)) (lf 114362699776136) (lf 16712130791) (lf 9150548914451132366872)) (node (node (lf 15503646887) (lf 8634103170363527299168) (lf 15503646887) (lf 15503646887)) (lf 1761367) (lf 3244331) (lf 864790088797077556))) (node (node (node (lf 1188989885118226436) (lf 9150548930943806783542) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 132504104607889) (lf 15369789635) (lf 98965375107124)) (node (node (lf 99516071190661) (lf 1035933474257272896) (lf 99516071190661) (lf 99516071190661)) (lf 12886466734) (lf 132507192090799) (lf 8486313005409049673752)) (node (node (lf 123708011454617) (lf 1053965465221333068) (lf 123708011454617) (lf 123708011454617)) (lf 5167996997) (lf 17181802684) (lf 810742496564248620)) (node (node (lf 90068884478223274941366282) (lf 7674728314962298044424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6510272537) (lf 3359035) (lf 963869282075770932))) (node (node (node (lf 11610988677) (lf 109956263641146) (lf 11610988677) (lf 11610988677)) (lf 1482805) (lf 125909249589412) (lf 123154631229498)) (node (node (lf 1253401) (lf 1026930672914759752) (lf 1253401) (lf 1253401)) (lf 5033730115) (lf 202317723467824) (lf 1026904284635545624)) (node (node (lf 55528894275619) (lf 1035947767908483156) (lf 55528894275619) (lf 55528894275619)) (lf 1712209) (lf 3293443) (lf 864785691555921964)) (node (node (lf 97318390292645) (lf 87970996813846) (lf 97318390292645) (lf 97318390292645)) (lf 6376087579) (lf 3342667) (lf 8265105214304626065460)))) (node (node (node (node (lf 1138823) (lf 8265006136212335362102) (lf 1138823) (lf 1138823)) (node (lf 16040452267) (lf 8781505956480817807402) (lf 16040452267) (lf 16040452267)) (lf 6376054815) (lf 3482023)) (node (node (lf 14026940557) (lf 136347495596090) (lf 14026940557) (lf 14026940557)) (lf 1107989974220062870) (lf 131407411765419) (lf 131948912148491)) (node (node (lf 10805797013) (lf 8634085142770878251080) (lf 10805797013) (lf 10805797013)) (lf 125357748953220) (lf 1728691) (lf 963853888913047576)) (node (node (lf 125905692565637) (lf 8634103164865969160278) (lf 125905692565637) (lf 125905692565637)) (lf 14698602707) (lf 3277083) (lf 8265105209906579554348))) (node (node (node (lf 10000343173) (lf 1080963973643862070) (lf 10000343173) (lf 10000343173)) (node (lf 106114751783085) (lf 130854635290686) (lf 106114751783085) (lf 106114751783085)) (lf 123710025113761) (lf 3408255)) (node (node (lf 10403111059) (lf 105558754033728) (lf 10403111059) (lf 10403111059)) (lf 4362592315) (lf 62129856929871) (lf 7084324427007554584600)) (node (node (lf 4228112407) (lf 1008923970718318668) (lf 4228112407) (lf 4228112407)) (lf 1663051) (lf 16577781943) (lf 8855446045267516456984)) (node (node (lf 11208532105) (lf 8855473106447699329120) (lf 11208532105) (lf 11208532105)) (lf 135254830145746) (lf 3440941) (lf 981883680853540916))) (node (node (node (lf 13490135177) (lf 8855473083357955145782) (lf 13490135177) (lf 13490135177)) (lf 3959857203) (lf 15504007331) (lf 100064886734902)) (node (node (lf 30238247673875) (lf 8265105220901695832128) (lf 30238247673875) (lf 30238247673875)) (lf 175926223028256) (lf 131407411994799) (lf 819738700702728216)) (node (node (lf 2885984291) (lf 1117019159478976588) (lf 2885984291) (lf 2885984291)) (lf 5436448781) (lf 210014640521278) (lf 819749695282135084)) (node (node (lf 783720904639398026) (lf 7231799293808627335180) (lf 783720904639398026) (lf 783720904639398026)) (lf 6510256201) (lf 3522875) (lf 1035926877187440692))) (node (node (node (lf 1187975) (lf 1117002666804314170) (lf 1187975) (lf 1187975)) (lf 169328347742228) (lf 131407143526567) (lf 105558753935371)) (node (node (lf 2214797335) (lf 963880277192114248) (lf 2214797335) (lf 2214797335)) (lf 14161584323) (lf 132507191877809) (lf 7896071238244798824472)) (node (node (lf 10773132750418740527108) (lf 1026943867054456916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 62128917192777) (lf 3547567) (lf 900814488574951468)) (node (node (lf 8707709974640019669132) (lf 7453367393773962166294) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 120410684874907) (lf 3391845) (lf 8486484157588052852788)))) (node (node (node (node (lf 1335435) (lf 900819986133090358) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651750) (lf 104465416306736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 123710025162959) (lf 3252619)) (node (node (lf 11879587985) (lf 1026940568519524410) (lf 11879587985) (lf 11879587985)) (lf 1414164371814563866) (lf 1062978719843958954) (lf 117656804573268)) (node (node (lf 12684894357) (lf 8634112164368642523208) (lf 12684894357) (lf 12684894357)) (lf 5436416069) (lf 8121147495) (lf 1053925882802634776)) (node (node (lf 56628540203047) (lf 8855491115348650704982) (lf 56628540203047) (lf 56628540203047)) (lf 14698569875) (lf 3277089) (lf 8855419034664868462636))) (node (node (node (lf 11074117765) (lf 1008906378532257846) (lf 11074117765) (lf 11074117765)) (node (lf 12953460909) (lf 130855037943876) (lf 12953460909) (lf 12953460909)) (lf 1153045214564843680) (lf 83571944030232)) (node (node (lf 7748434236364146507923) (lf 1035933474257207360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362592287) (lf 7584210991) (lf 8043555118842196099096)) (node (node (lf 10625612834976808763408) (lf 1008926169741606988) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 129207314768067) (lf 25233924214) (lf 9150611964845915668504)) (node (node (lf 11812520100) (lf 9150666047623862812768) (lf 11812520100) (lf 11812520100)) (lf 135254830145686) (lf 3391797) (lf 8043645206227906461748))) (node (node (node (lf 352267) (lf 963875879145439290) (lf 352267) (lf 352267)) (lf 3691405331) (lf 1876069) (lf 100064886947894)) (node (node (lf 10256777044239291973655) (lf 8412697187890150195264) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 106115557105825) (lf 1080995317913600174) (lf 8633895965198249279512)) (node (node (lf 11476967587) (lf 1008923970718318676) (lf 11476967587) (lf 11476967587)) (lf 647243) (lf 17249018081) (lf 900814488306401324)) (node (node (lf 1417261) (lf 93467883945996) (lf 1417261) (lf 1417261)) (lf 5704851481) (lf 3375425) (lf 963869282075836468))) (node (node (node (lf 1695883) (lf 125351037075514) (lf 1695883) (lf 1695883)) (lf 99517749035156) (lf 130857387704486) (lf 1116998270033264704)) (node (node (lf 88520954929289) (lf 1035937872303784008) (lf 88520954929289) (lf 88520954929289)) (lf 1017928978064244931) (lf 1085498367919390896) (lf 900803493458673688)) (node (node (lf 15369281699) (lf 1117015860944044116) (lf 15369281699) (lf 15369281699)) (lf 132506252353737) (lf 3162383) (lf 8486403088396713525292)) (node (node (lf 4228259887) (lf 93469494558756) (lf 4228259887) (lf 4228259887)) (lf 120410617757850) (lf 3359079) (lf 100060658876470)))) (node (node (node (node (lf 1597603) (lf 9150485880549023481910) (lf 1597603) (lf 1597603)) (node (lf 62126769446959) (lf 130854635290686) (lf 62126769446959) (lf 62126769446959)) (lf 122610177982670) (lf 3449251)) (node (node (lf 1812111379) (lf 1117015860944044090) (lf 1812111379) (lf 1812111379)) (lf 1581245) (lf 15906726061) (lf 123154631229524)) (node (node (lf 103364428988556) (lf 117653516222540) (lf 103364428988556) (lf 103364428988556)) (lf 598025) (lf 974935) (lf 8412679151501408124952)) (node (node (lf 12282290339) (lf 8634085152666482901082) (lf 12282290339) (lf 12282290339)) (lf 696389) (lf 3211559) (lf 8634103141776224976940))) (node (node (node (lf 13221798021) (lf 1080963973643927606) (lf 13221798021) (lf 13221798021)) (lf 132504104607917) (lf 7181475939) (lf 1053925885017407512)) (node (node (lf 10182981044251920580612) (lf 963875879145603136) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 96111964126363120197550110) (lf 7449960495) (lf 9150359763266782461976)) (node (node (lf 15100813465) (lf 1080983764853276748) (lf 15100813465) (lf 15100813465)) (lf 1053962173196812426) (lf 2097401) (lf 9150666008041444212760)) (node (node (lf 11812503688) (lf 82472499068936) (lf 11812503688) (lf 11812503688)) (lf 8120885333) (lf 3359031) (lf 8043681235024925491252))) (node (node (node (lf 1400971) (lf 1035933474257109050) (lf 1400971) (lf 1400971)) (lf 12148170899) (lf 195719848296484) (lf 105562444922938)) (node (node (lf 819738705199775878) (lf 109956800544840) (lf 819738705199775878) (lf 819738705199775878)) (lf 1153027620231151776) (lf 62129856716849) (lf 83568521330712)) (node (node (lf 12013887651) (lf 1080981565829988436) (lf 12013887651) (lf 12013887651)) (lf 16040730831) (lf 17248821441) (lf 1035922479140782124)) (node (node (lf 26941055082509) (lf 1146892) (lf 26941055082509) (lf 26941055082509)) (lf 8120967193) (lf 3522881) (lf 1035926877187506228))) (node (node (node (lf 927837190414745734) (lf 136347495530554) (lf 927837190414745734) (lf 927837190414745734)) (lf 34638307581975) (lf 1925227) (lf 1026930675532202056)) (node (node (lf 87971199107220) (lf 8043744296414825070664) (lf 87971199107220) (lf 87971199107220)) (lf 55530505183301) (lf 974899) (lf 8633977029991542095896)) (node (node (lf 12148121765) (lf 1053968763756265556) (lf 12148121765) (lf 12148121765)) (lf 1080987069898670280) (lf 3293455) (lf 1116987273641558060)) (node (node (lf 4228243495) (lf 130852890460196) (lf 4228243495) (lf 4228243495)) (lf 794709) (lf 3441003) (lf 1008906378532044854))))))
set_option maxRecDepth 524288 in
private def p19449 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c0f14b29831a09e2593c53105152c962ae824309e92c8e14d818704f52c862af8430963f156c2a34b1d809e041258dc55b06ee10e258cc24d162f0acc1414b158a161194231803f05de0c2a589c29b0a8d09de12d827696230a6c13a4b0f880a2a22219c13f08652c3629880db05152c2e22284909613051416f43b38a62036c1d94b078a8a150c279432d809e0cb2582c55d04860b92581c449088e0082580cafd086d2bfe55f82ce95fb050c03f41e38446078a57dc44508c92be6127829880b3016402b848695ef18742ff4af5846e0b72579c35d06fa01fa243c43f090d2bc610682c895df112c2484aed88320e3c1f841598a220564010844703252bae1c7841307e12ac608280de84571274558414f83b2053c1154ae980722a6a56ac45315a9166e15182728007166c0014ae780720b66308830a85af0b6416b854694b329642184ae584b609ca571c03515352b86217814a8bcb111423145698ad2179256fc04300fd2b76046803703d22a6a2ccc2a5094607ba103c207159905c60a781c70b3205c256dc4d909ae2b66225849695af131403f45038ada140a52bc21514ad2ac622284968b17162c084462d849e0a4a314c26b0b6e1764166462580e20b1a2c8c5770b21161e061817500410e8e1d180be8acb161c2b2461f892e111422981928ae715cc2f24617893e07aa115c1f30456071a045c08b1535185600d80b104ea064a308c2f105de1442307c5bf0b6918162aa853e8b3316642d3460381320e02147c03b01950a1e1438509051d17c628d8ab0825f04a4097459f83f6167a0e3c057038d042602a810886630164198406380a6018a0e4c0570391170e30f85c28bc3187c2f845ad8c5216b22b1c6170ac5166630b85988aef18942bb45df8bc2177a2e7c5e10b9d16f62f085bc8c03183c30045f98c1e17e22f9c60f0be5159e31685668bf718b42fd45f78c5a17da2f5c5eb0c09166e2f5859a8b2f180c2cb45038c2a140a2b3c6110a05000e2b380028acb159400145638ac6000a19cc06106710cee030833a867f018419f41ab808a06aa0eac05f03a9073e02f81ce9493017c52441d380be074a072c04301c90146020805081c7010c07140e18086038251ec0451479164e02180f50b252b56228802081bf010c06f4ad3853a07aa560c5290a71179e20d841d0ba70e3c1fb458f9582163a171c5eb0ba50b6e171854305b517562ea85e68b1718942c54ad180ba2b3205bc0d9016d292e02f8a4a949f00cc527457d8a3a298a035c57d00d52b3e016808915352b3604d835d00fd2a7e00e830c952308cc03f45878c06161a313c37709f506760ce806a8bcb07ec54845e38bc6189c2f24a9d812e01fa549c06b153e03522c0c58100d515de2bb806a83372a4c0cd46138c52184c281419d953a06722e8c6030ba12b2e10382c88b5717ac2d54ac98412136a2bcc57900d52b1e10382c6838b015c0e24ac5855e0b32097c131025e2a2414a8ac38c5e172631485c89583180c2d44abf8c3a176a53cc5150a6d171e53c85c68c3b187c30e457f8afe01aa55ec24f04d92aee16685718ae2171a55cc24f04d52ade1ec883c956b10f45234ab384a60ae414a462b8c5a18ac5444ab1849e0a54557c5c70c5a186429b4aad86be01fa54cc365083516960e3806b153216922d0c6170b412aae31685c6955309ac2d9ca850a6d08ae2d285b3045503e601780f8950f2a1c29b45b18b6208aa034c05b00d12a8e52185ec952f140c54b85ec8b3f015c0a88aa3038e167c31385a4953b2a742d04aa7828a0b92552c05b006e01a60478068867b01841ad833c8af715ec0354aa382a2066a2d9c6270b652a86030835b00fd162630b8588953f162454ec6170af52a6e02d80688b3b180c2c745738ae61672108c21105191636313858c9533189c2bc45918b2204e22c9c0a701bd15ce31285728b0b164c3138584952f18b430841d180be07422d1c05b00ba04722b4c5690b452a5631785fd8c5217f2549c5a300d615a42bf41d1841a0742086c05d02192a460a88198821b02bc0864229845216c603585b10c4a15da306c071059115b62b6860c951f061c52e4a8d80ba0432522c5151489171610a82c68adf15bc2e24a7394e6171a545c0db05192a2628a854e94d729ac2e34a8784da2a1630d85b78c5216da2b5c61d0ad6176c1664a838546151a540c25b04e929fe2958a7d8ab214ea2ebc5550a7115c62b885d694f714842a74a798ae2175c1674a77859e0a0c2eb85bf8c5a16fa2dcc5b9059e15ac2ed4a758c5629ce31685b494e309341364a6f809e0caa536c0d1050529ae316861894d3051421c4a678ad6170c1414a658c3e16e211ac247046a01fa531c54b09c20e1e315862d0c0d0dfe1bf8073070d298629082b30501297e004801d0615297614d827294b7155c29f415b853a151a07cc041012203e4028407b80ee01ec010415982b2056c2884a5989e613ec1048a5786ca01fa52ac5050a160eca529c5590a7d0ede293853c87630edc28383b094a3061c235419180c20bb40c84a4f80820254191805083230d6c19c417d832205f40104a4d853e151a525c20f03a129260ae81ce948f14dc22d85ef8c360de631485ee86e30dc41bc807e948b14dc2a68619148718b43154a418446139a51fc25305520a4a51ec15d041606aa51dc22303c1) (ReplayFast.packedGroup 6 0x18b2535c2af14f229ac3164a85957a2a1453c4bfb85ea0bb4231416182c2055c2324bf997de2fde5ee8630921f0f441ea890e92230f441ea891097eb142c28283ae97e70d8c26b4bf18bfa18242704bef8a3a12cc2a54beb97d626125f6c52708e52fae259897e923312b425c8918935f12b425c89ae97d312b425c898097a30f4c5e84be7878a0f6c4774be58726144255fcabf0a6d2f8e2ad843697c308f40f8491b8602289a449c2af1125245e48b891a97bf1804319854c97bb187453c4bdb89662d8a324c9cb0c912f660c1846a97af0f3c1e8891497ab060c232467b939619ea105c04f01f905760ae820b03a92f4e1e783d1077624225e8c3cf07761bea5e7c3c50e1d2f36256867697970ae45598ac30a99189e1e783d10f85161e0c285868c2b029c30a43518ab6189a173c35105cd2cfe1518b3e96eb127c5ba4bc9856629ea585c49d1615199e1508666978f03145a34a498416292202ac05500ae2be25e2c61d0a6d2f0e28684789783111424e8464977f288451284811415245e25984ad122d2ef6221847287d702d41f54bbb8a221844198c44f00410b9e173834106612ece09f8afd082e03821f7c0b507de2a3220dc36107da106a5c0c2a50ab62eca269c15503551346268807d09a52d9e1e083c7079a25da2d5c517087a2e0429b41c5838a16ac5b34637880618da5dcc22305a1066642484e0829b05340cc4bb7838628fa5dac4b305662d8a4e4c31f1391272e18f804113891a3618d831f1395117e346845e8c5718ac53c49c9863227225d9c4a30a8d2ec62d98a70975f004c002830a975b15745264bab888611925d4c50b0a0a0ed25d3c4eb0a8d11ee2db826e88ef11ec2828476974b14542a54129829a04a25d1c2af15112e861758330973f16dc1354b9d887a11625cdc16b08bd2e662508462972f12942a34629849a18a25cac1e316812e4e28e8b918966298a4dfc0ef137d2e3e14f814a971b0acc53d8a77859a066e2ef86348257110c23c412983ea066a044c129025629da016c02d011201425c5c07300e2136a5c4c2ed06710fae1f58a8c970f0e4427cc2f50a2103d607a80e089ef13dc2a084f8970b2234201887c89170d8c24582f506752e0e4b583fd07f624aa4b5c96b080624fa5c0c61b06f211625bfc5310a21056e2af815a96fb14ac29d4b7b887e11625bcc2ff08b12b8e2a2811d15c6046a5bbc44308c52cb62328463007e2cb25bac4450396124a5b9c531075d2cc621f8b3109052dc6255844109052c5e182830700412b660278100953f002454f4a1b85660b3a500c06100be2b624f8c21909c527a62f0860a93af149c53e45f5887e116c0f1c1e30be9199e02d805f094a06340f7466582fe09ea205c40b0cca196c333427f93d2280413f8a128ccb0ffc33249d380ee01d4030805f0a0a149c533440b8cb6102a4e7c1df13ad102e205861f139e2c5c34f49cf8816187c1ff83f90d35102e20586a707fe1a6232bc36909c1102e32b840508161aa6030805d07e90d261a489d30682273a1a4c345069227c232bc657074e01dc03a82c9083a0ae450d440b8816102435446578cb6195a5b7c14705c92db6027810296870ae45a146598806196258bc3fb0d512a0e250854694db05ac55c4a67892e126424d84d893fb12a42a6468d8be616ea336c05b00ba047a32dc29f00b6017433646578cb60ffc32b46778572291233ac61b0b6e2ae2339c43f08b519b60a2811c8cb31a341ff86848ca3149453645cd8c021732327c2b9055e1942320c2830c8214da323ca670c6119062b786228c3f018402e85d28587191c00a80df01ca033402d805d0c3e196416186410a86193a161c01501be01d402d805d058619a614f813d02391906320865f853e04f416f465980b601742a2864f8c9e0472320ca830c820a942a3465580b6017409f811c8c83018432a86410ce20f4433a8aeb0ce60ff433646418a36094c02d805f00ba0aa432e8a0913ba0a0c09a85c10b8604642db85db01720b3413681db0c811956030865707a2196c575865907fa195232ec51b04a60aa453b461f802a191c07280750cbe15142a182a5053e0a8c161806100b6001c02f8ac10cba19dc32282a9141227740e181dd0d5a187c4fe465f80b601742d1864f8b26047a323c01501ca016c02e8b6d0b26191c3348ac10a860472323cb6d0b26016c02e811d002a037c5b680c50c8e193c28d824d0172033414f826d0cbe16d42df8b1696db005406f866500b6017408c813f07fe199a5b5c52914f92da632f82b30c9d057e0af81610a212d9e02b81f30afd2d9615280688af7026c1c241ff83fe04cc2bd4b638a3a15325b0c20303ce2d7e0ab81ce96bb00c4028462b8c5618625adc45f0bdf17bc29b4b5980860ec25abc43f08b92d56201894095ef2bdc2424b5389c621262b68620874720f41fd8848805300a41d14b51807e00825a7c5290a73155c29c4b4d889a14bc2884b4b80e601c426b4b49815e03925a3c25b054609d2046c08d15352d1653285da9687070c2568a0e840f0b941038438968310f422d45038a06138a59fc0c504e92cf60bf8272967715642a34b398a56175a59bc38f07e52cd6256854c9667126c2a34b3188b217842ff4b2f8aaa151a187c4a109f50c26184800d061d2cb6176830a965714e4282846483c716f4135405380a6)) (q (ReplayFast.packedGroup 6 0x349609f8b1a9a2b34541df8d1507b21bba691c3bf079a0ff43824d218dd60f04454472987f61ca268dc13f16db036c5b647239a360efc1ec87229a2f0f3438c4d15917e0f343764d139a2e3452688cd131a220f5c1e089089337262439f83c11335235646a83c10de933e628a8cf89a3f0acc5224d1d86f22dea67cc39f0bdd1ac667c83d507b21ac267cc77107c21aca37fccf907aa0f6437f4cf991f20f8438b470f87aa0f843874781802a33e235ac781077e0f6435a47818f020f343594d1b92ba0f3438b47739a320f541df87729a331e041e48770920b34641ea83bf1209346647c83c912b9255645383c9117d23fe4aa83d5077e23fa4aac955079223c268bcd170e460ef437f4d1787ae0f044824d1592ba1c5c1e588f89a27258438d83cb11f9344638183bd0e4d1e463c6879107821afa22fc45f04d5343e06f83b48f7f1efc1fe87b89a1b10fc5bc4d0b9692046a512c4b3144934260478ae88aaf155c5be4d078a3a2652682c43f0905340e0de8b5d036d34061bb832a99ff0fec201882499fb0acc1664b8787222e1c17b4cf1860633c267dc07115351f8620187e098ab312462a4cf9800e032c3364cf7856633da4b4c40312a524f649e840312d133de256822314ed33d628f8521108d33ce0cd854c98af149c29c4b5580e6107a4b6c96d07f6315a4b6cb5512d9308e2028c2299e30c044764cef878a2562413c8370806209a3a9c75307f61d42676c3ff08022082650c52d0a220cc62268330889f113c6504ceb809e06ea674cbf718ed339e0fb8087045130fe2ae8c3e99cb0f141e8878083c7078c5ab4ce382ea06140104ce18a5e069c66fc44d08f12d361c88b4c9287250c4b7492587fe249266ec9ab07fe25f266dc04f065117862f08ccc838b07cc0e24cd9848a0dec27b471d87b20efc38e4cd788021c124a1c403128530f615984ad187933562568bde99a7041c08d4cd1954619ca54acccd152a15423c1c3f907fe1e0a667cbc914ea30ba5efcbdf199b10fc2424be797ce0fda2fac16b0be9332e5a2826c924b10044924cc990721c4c06889589983129c2a34cbf997e23bc1e386f89203330448083c10df926864d08972998f0f7447e4467830e119a662c3910a21330e2568c7099830ef41eb871c997f0f0c1ee870e8073022c01c811e997b2c5c2314cbb895a300265cc22309c532de1838466996b088410d806a9293100c4a44cb3817a1c22658c3ff08021f12656c7db08061f2a4a5ccad129532be25685210a9532b61ff84011259252e4bb8403129532ae1b0833a995310044944ca7895a32961118c709947110c6094ca1834211e264fc479035e0ca264ec44308cd326e2978478993312845d54c97895210145d24c95894211aa045c11b0116047a49bc4ad09c1002e005801f0615248649b89209927237c20088f2992306242354c8d991a3222647c3d107aa0f6437e4af795ee14da646c3d307ae244a3f9c84d079e207a3e1cc8d1185189e31387c30fe60f3c3f24627991e189c1ed87ba991f1f041ea87da991b0f6c4534c8b906e0f5440d4c898e621c0c1e7871a97cf0d8420e4bd399162f4c5f38c889917323c6468c8a991f255c4bb83c911e532361df83d51201322e48983bd131932264b083c311f9321e224817708d1320e23c8473034a135a3f5cc830fd5321654d8120990710041fc87c899030f7c1e283db0df531fe036814b0b4531f663e83cd07c2240263ec6fd07921c7263dc2230599161605f8585027131e6176833a98ef12b45d24c7598be0cea5c8c515172131ce29781a7088611d261ac52f186929de53b854c98e32d4c53c4c6f896613820ccc36f033229e2636cc01056629da635c1af08ed1e4e3c983fd0ef931a617a846298cf0d9c1924c6582d62e7e28a8b9e8c53088c0b58628973f29e4523861b0a022e7a5cdc16b16b62e6c27f81e28773037c1dc499f933e268620083f91279267e4cf83fd128d24e620083f9127125064a083fd07f2252a4a0c9a1080225023f5c7cb07fa1faa4cec94307fa2672631c44902ee11925bbc4a116ed31861ad836309ed317e2508bfa985b1284616483590420ff441a456b8ad614da626c4a1189931764608c5b87fa22ba4b3c96707fa249a4b2c96507fa249262cc2b30c51302660483ae8bdf17bc5bd4c5787fa24b2490c92107fa0fe44914921924210044b14c558fb2314e1fe87c498a30fec2018938989f0fec1ff899e98930fec6244c4d97f60cfa625c4b90a3a152a624c4030f9124de1fd840307fe24da623c37709ed1f3620187cc8bef17dc30c4c4582d6310e21e8517148d310612685230acd30fe12182dc987b29dc6004ac9959213ea61dc52f051930e61c78b72986f110c60dc52f183526d61ff89b4952309145484c35834e0a22619c5170a6d30c60b58c2f849a09aa27cc2f309f130b62aa84f298570efc1e8898a985305ac1374c27888212e42414c2586ee13ca611c13517c530861ac85b0983f08ec0f54c1d843207aa60dc1a708f1306617a8454982f041c59b4c1586b60cea602c3771809304e29684729823060c0f54c0f856620d233ec9cb0cf93036296847c981708dc0db45ff853a2cea2f0c5ff0bc22dea335c9cb0cd530262858472980f0e440104c058ab610c2601c0db0761300629082b30a992ffe0d3847697fb14b41d74a7394e6) (q (ReplayFast.packedGroup 6 0x8cc1218463088e059457d8c8716ee2c54089855b027e0554060807b09b613cc081843500860b0c5664155827e0412089c6491242207c19d8d8100f61072088cafb0942297c276855b05b2313427a84fb06ea055461b84db1aaa068c58f8111007a032c08b8113086a34c420f411189da128457d82d9189a156c27d837509ea055461b8d55163e0a7c26d81a31a1212a452f8b1508c2293c0dc816504ca044421783f716e6344c68883d70d6223fc69184f10fae352444044f187b20f5437d4265823210d4546840508260992230c13f1a6206dc0b28435080a099613285151a0d09962a5862f0c6216dc30e8a791a96100c432415589da156c25082d909f60dd427a8afb14be2c542788a4f037a06fc0aa821308c2099426d88ad88e214423f9c29f028a0482278c4ed0ab6128416c84fb1a1213d42548afb189a297c58a8b1f027e10d420284f1007a044c185801f088e099428885130a9618c430e8a7912d91de62a5862f0b6e09bc4b68c4918a623fa278c13f0ab610d452f8119151a104c278467d880a10d2278c0e501fd0b665d784ed14be091433e8ae909e2360c2788233048a090c2ad84a110360b1c3bc84650a1a141416c800714ad1de652f8189035a0c2c143801901c22ecc45644f1846609141218a5f0ef213c418580190fe513c609f8007007a04642788a8c8cfb0914574823309da156c52f84a10cfa0624185801900261fcc6c1881b14af2bf41ba8a58903710e421a8ad102311fce2ad813f08722bcc21a46c9855e1b2233ec23309422eac232850d0a0a112416c81ab006606ea278c07f06ea10545f144ed94be2bec2508b1509e230dc2768d610a861fcc0398b8b09ee3424301867d051e04745468c61191214c406d83b48fe712842788c3709da2bec6b08543175a2c54574867d0312189c5e9830b002600645b98cc709ee295c1b28d310346136a276c4f1186e091457d8ae90466091412184a1162a13b45e98b730a620ed46bf80db0a86189e0a5828e89db08cc122824314be128458a84650a1a141416c8007000a00f42768bd301b60b1c59344ed8c4e13b426d848b1afe0fc46c2462780fe36146968a05103513c652f84a1162a13c45d6867d02ca11840bb82650a22144c31387c30fe6333c3078405019a354a33ec4a108ca143428282d9006606fa278c219048613c40b2867c99272bb403f44f195f6091411984a1162a2eac232850d0a0a0b6401984f1091613b46bf868d87e22482278c921103613c434688e599260ffc20188e4903735fc27983f106b60e0233ec6270f8631643f946498c9219ac4e586530cfa0acc667824d084e16e23f9c81b0fe505ee224817b08c905860b081d4851f048408e80a9051d32366968603191936166968d2a9b0700f40654d818c3e207c0104d7f998e13cc1b284da9afb11244fb4cc58a62331205bc0c1016d35b61518121023a030c6b64113807a044c18582ef07ed25562098b37022210d2454c955077e0f544544b3788262cda6bdc3fb18b535e63ad8d7788061d626bac1d9059935ce3da84030f6535c66b8889507fa21d26b8c3f9080221ca6b7c4c309252f962968be49adb01740104d47949211da502c543024127de2508464939f28144e789f698eb2e2c27b4c5f80c2351a626cc4d18be32ac630c4a1162a0fc46308c749ad70acc157874a9ad30abc14a4d679a4e2dfa6b2c3ff080222ba6adc0c5029534860858d2096ff0e3c5bf4203840608242494afb9ab62bea6b1c203039d358669b8b8b09e9357e1538a449abb055c0e94d5b894211145968d4e9a8f0bb4010486b9a8e21ac1ea88849a8f0f446a34d59880a18aa57dc4a115f5035604e80d499170f4436f420d841a0752179c2f30671206e64583db103516e62dc826a9a0f147c6834d57854614345d48b3f04ea030c06f4d55842a136a6a5cd4b0f192c662908b189aa70ec45e94d51855e0b3a6a7c44509422c2c24b81571a7d353619b8b0a903f0e5c085833b19560fda19dc3f107e60cec085807a8c1f30bc3078b189037206440d83d1103d34de27d8d3709e9352e466888f130e1f946a4c1c314e52b0e2978d270a21205656188148feb0abc3fa4ab1956203ea640c4a103a634fc5854c7d990231f26a3c3db10d1351646682af111d02ce05985109a8714c45f24d4188ca14341394d3f892e131c0e74d3d8186008269dc77507a21dc269ac25d04be0082693c2611a691de602280791a4d0f3e3bc879d079e1e3269cc0d901f934de1af83809a6b098c0104cc786ba0e02646c4db09ed1bf637e86f907be23ca37ec3d907a21bf2644c41d06ca0d7427b486590fe2ae43ea481590ca0ae440a4977991a322466389769a2b0b1c14448d59a2a23521c9c5310726098c288411f951a047a699c531151534c606d828691b7031413d48ad96e614c428782888ff70abc15987fa8fe71fcc42048ab87a21fe23e1c7c3115a23341e788da8f871f0c1ea83d1115532fe157829297a32f4465f4d2f90aa0ae44054ac385660abc4024551855e0a4c5618550815702ac056851099eb145467a4d2d80e6052a09dc13b00fd34ae546811894e72ae41578a7297ab111424f8bd48ceb19d453c4d29855e2f6a693c043058e0a1a690c39707e52fde1578a448ddf2fdc5d243d79a4e34841eb83bd0ddd349e45f88a707961bb246ac8d51199) (ReplayFast.packedGroup 6 0xf4c44f4803894608ec6d24801918a0abc44347f58fea204415c885c8feb0acc15788008103020415982af10051d366b5874d05721d52269c4d3037d03c64e080f113cd1e7640a879d055e1fd415988aa8f3b34bc1e8880f0d730ae442d43ad8d721e720f7cd27164d053e041814e81af04941d680d6800f001c0f747ff89863132364c6c90d951fd615782b30ffd025604a802e8d4f0acc3fa469f91de100c470469b8806205a33dcb2d061119e64e5867b080619e234cc1a703791a16062866c8cb3196434f84010d0916662cc83bf07a21a9a2ccc699078a1a7a0cdc22311a5003e02d805d001e046200bc05b00be1662003c007002e36d20acc1590d360ff4342401583362f22007c00f00b6006400a8007002e35b40654db7801e016c00c8007002e35b26dac23b0325105e03b84169b67150c63f4db1893e28026d7c5090a1a11ca6d6c1c311a536ae56d849481d703ac4f1466b849e19aa5d7c4a1175d2f0e2848bc29b5301d41634a6780ee01d4030805f14cd364600c8d90999714142848cca9b4f069c11d81b6965f05fc46d442989462cba211c4230852298a115c05f00c208aa6d2c2a102fe07aa679c2af19e635426d1c30316f52d760488b5c8b67146c2d98c2e9b4314041354d9f828a10d26cecb790e092a5e54b84589b370e844b74097812e07c26ccc51b0ef1365e4b883df0e291cb61e883d90e591cbe1e883d90e5d365620089269b2704f40824d91800e0c32119c233034606f2343c68709e51c7e1ec871e9b1f0dec27d4d8d8996206a14cc24f03860a62668ccd11669362e24f8d898896124a57bc44109562bda60ec2a9147e0b340e08c1c9b0f086454e471d8e3a1c426c2c1831aff1294232446188c20082343c3650d0d161625084f2813b027409285849af70ae412982929adf0d944df4a59889629626a5c05f041e206a4cac9950e720f044c148138a5a113c66f80208103217c15c8812808f02040234abb841e0752469ca3f05522aea0cdc19b1435224e44988d2909306c46a544e79092139a4dfc21509ad03ce07989be9ac30a7c08e4d5f82be073a63cc35b18f1354e19783f0852b094c14a4d4b850a0b6a527ca4f0871352625284629a0b14ac29e40cf819e1042579c4a116492b4e24e8af285cf13841738d048ac7128c569438d8a8a13ea06ac5890ac60e3406a4d4381b6040a6a0c1351635348e294853c9a2b0ffc3bd4d13830e344c13985450a862caa689c5090a1a14ec683c54108c9339e0c38443199709cc2a284648f23145c25c854a8d731e4435c83d10d651e763c6879d07a61afa3c8c3df07b21e122f4c6b50f21104620881090b1a17a2663c4b30ced32361b482ff13d313844f48458991318bc31985fd0ada2dc41a184e494bf291452f8c7098eb12b42f78d050682138252fc2a714bd31860d38c538a5e3136225847498930d540998ce697e317e43194be185362b925eec18715c92f6619b83f0976704cc15d8b76975f090c2ae8c9909f613d4232835f088a136c10981b695472f6c5518b40975304f416d4b77810e0d541144a9d887e17cc3008a9d08b52cf62568d5f05c208646384b07853a08fc2ae82e095ff2fc42414647807e317a307c5210c1d0c4e290864714f50bae1ab82eb06252bce222849295a32b442ec42ab85560b32573ca751579065e0cb846c95a31724566c24f05291a0e34483ff08021a0a424c8490a6d2b261278566955b094c1548280953b33340b281c103d51a76251855d047e13d2344c68908061a7252fc21905b9296624d8d6e91b70a8c46d4a5785362c124eec4a517b105ee252817a81eb029c07a40898246022211ec1db13b908be11e822f00fd00be0178050921f0a8459e48ff88c6318c58b482d907a100c41648658542151a40dc09915591de657f85368d0f082454e466b99963542329cac909e5192648788f907b625ca313c06517c101e625080790546061c6a045e7855e29da278c05d00c20fda276c0dd175111866938d42882f017403085e70d510f5e1f38a88867708cc26584f6861708cc26384f680f3128403c82a5030608ec235846503e214342828ae685a30a7c0a28b0484cb35ec4588403118105661fd84030d0d05562358465088e0c2a08bc2af0f51044e2868505051504460cf816280f3128458a8afb0222321c6488b7708d6118c2868505088e045c03c81130ab613d427d837509b635540d1828882272bec250811119222ddc08b8113162a321c2358463088e01e40aa8d610a8605645e981b981b62ea20acc627051e01c46464113953601a463a40af83460b1a03cc1550a0a14340b281130ab613d427d8b8b06ea01a426d807500f2084c0ac8d03027e030408c80af01fd055614f855d163e358208bc4a10222118c282850d08d6090c11981ad1a2a0554121821909420444231844708d605945bb8c91190e2bec58a81130ab62c7c0dc80b90196029c08b881f086a10145d48d131a220f5c28a88ff171a1de469184b9108506e6250811108c62c5457d8c8719222ddc2358165088e08641218113163e156c0aa8245153608cc2828265026a06e468883d705a20b665ee85da837306e421783ae8373156c58381b90861099610c84351036101433589cb171a194a0dcc41709b50556250811108d606b4119824308c614142868d1509420444648846b0366)))) (q (q (ReplayFast.packedGroup 6 0x206a47fc00511fd32160028d808277001409d4c5f800a324a612c00518bd2f660028d6697af001469a4bbb800a349a58bc00519c52bf60028bba95ab001458b4a7b800a2bf22c3c0050b0d05f6002817c80ff001403f4371800a0dc2010c0050041276e1fd89da94d3100c45249d983861732341c68311f523b620188ec91cf23d420188e692172f5c48549158382124a07cc29b046e05fc07c490982ca236a475c24f0bde0e9454348e38ada361c27140f9854206fc07c82e490cf219c20188688d2f1a5c47183fb11bd1a5e1fe89d88d07100c475467991fa33c448a4637800a27445ec802086af001456a40cb800a05d4671845113e502c61ab890880df070453d4045893e151a021c005019234f2020c55b1849004e05380e0802302c407040058026001433c830d000a010c008806f019601140208187037501be31b829f19ca08dc0378005190a18dc0a286828cf31a5c33c42df8abe29a20a3c29b0abe051c16f4ce5808a01040de4aa78abe0a7c5534cc5880a2d9a5e7c49f09252d660838d8e96630d0c59846a3855235d451f469780820ca2348c51709562d4a344c405179118e629b861914862f2231bc6910c6e18e4021c0430d0518de348863707fe1a24021c043008204fc0814691808601040788bcf0d2e1a8c20186908d2f01bc073867900821a5c5ac8ae106551a5e1ec83cd0d2d2f3e52d86829457146c5a9420f8922125c1078d5e936f2d246d040b5816a022a1a0c34109c112065178a2b090228323c7cce50f1e0efc3c243e9936e24444ba42f387d20d841794af789460d424eac30316b5118666284608e3b275438e49f38a2227461cb89d093df04fc5e749d1872a00821a4c34913de27441a689f294ab0efc46549c386ee0c92332c51715ed114e24f8453039a124a075c0eb13850a861508664946f26bc4d94a31877e345a508ca5518190d061a08482922728dc50884811461211e1ea83d10ee91c0e06081188da300cc18645e3893613d21d3c335074d0f1e1e385e30db20efc36845e387820f6442343c78d9e20cc1e68840874f10541fa4357874e31f448983c70e050bae1ab85e305d5063e252818f02f62c5a484cc7d0e4e24241ee898c9b8b059455c4b79887a2de2088c1cd08a604422e3c2a90b8e363a6e1c2af08d52b4656882ce9b3f146c1298a86871b150c1c6446b85b20b3a0c7c4631606063c2354cbd82f632f20f7c0751a4e07ba108c173030200820f7c531042207ba6c7c2a905292d8e5218b629433286450984df143d34fe43883d110e92e864db83d313112c4e254821909e92b9e5738ba2957707cc0b84475855e2b320afc50d0a12143c0af815d157611d257ac51d1625035e07780d6903f0a7457a401b8036207a313c29f0c4d0d5e1ab8ba096cf157c6cf45638a5a2d9a277c09b09dd011e11f85628047008c0234cdf8a5a337a2f2c49d0bc9344624d8d3e903f002440f49558a86255230ac0090c29271e37d8d1089a7134c0de431f863e0c6c18c89c6848f157412384a11b1d370602b829288530a942144473888604ac23982131b7936fe0d48162840f157c14f820713d12d4e5a985369b7b0d9426b4cd38172334a604c52d181136ee2598a449b730a3c0f84bd1955a167c51f4b95842606f23f0cc8306be304a3e8c7e10fa126f6252829d046e30424ddc16b172926e64dc89bb097226f24dcc4ad096626e2589c441097211b24abcc93066a01fa480c4970922083c26c470f8abe2c4a079c4b301e51bee37d83c90e1d1bee37d83cd07b223ba37dc6f9077e1bea343c68709f516965e8890111e61c441e5895680af015c2d24db5876a029c6874bf189662f6c5f8846c8edf1dc4201876e9b432b3c07d4d97818a2c72456c49d11592f9e1538be69adb05ac1bc85b71b42116a6b5c43b09fa27f42494235846a15740ee4d3384820b9209cc1250271117e127845e9553145c55449ef869227ba685c7b906061eea648c4ad199900d608e80350235301e0568c068b9b12142e682928bff127c2ff4a8b8ab62cca06dc52d034e2a2c06d850f076920363fd880c98c7126c24f824891ff23fc6318b03162e324253acc2f14ea300265bc55d094608fc27d4ad7898e2b5a647c29b04f531362218cb695030a6c5f0803b15012c3612d8b0c97cf07041494bcf854a046a5b3c44d08e52d4612d8d3296130a840bf8ae493b7100c47149d9880623c249dc403127527565b38b0907b20f7c4ab472d8e5a365a0edc1db13b627540ec89d885bb15042a282dc96132d9c4c68b6707a6258238ec71d0e621c6c1dd87268e3b1c741e88bce8e131c1438483d10e1927a62af829f161103ce21e89e881e303cc0784b298542097c0618b28965b12ac2704a7b89522b4a1d5c283075629ea2c7cd7b1566071c2c78108940f2f9c1f949fb838635ea4f8c49f1b1607ac25489f093f3342c07d49e78012030c04546c98a1a14141444577894a060c5d542e186aa04cc2bb41df8d920acc15c86da83bb0a7c17041db83b6281c0ee89fa83b7077c0ed89f889df0824277824880d301a40068c1493970a6c54049c189a213641b1849692ef0f141e888be915b1114234446f893e07c21f6c36107da0ce2059c46f115902c605880b2915718445a8489f854a0194090485d92ee1bf637e8c8f07c20f6c388481187b20f7c4b7480f911e) (ReplayFast.packedGroup 6 0xf3448f478b930a1e2c4fd888c8e1f104c6e344a7954e08dc253870e947b042c59b41e98a1a097412f8ad508cd02360f4808c94630e3c2098bfc8e4b28c44af83d90e491b4654f832b0a5a28f436846d58daa0f441ef86ce9b930efc4c947e787a20efc3f34d81853a08dc1f34cb192f60efc4c848458a32146c4224cad820a029c0814c518a0e142c6414c2b86be135a432c04d00fd13ae251880302ba11dc275886492df08ec2518577030625ba51ec2ef1a1d25be0db8a3d03d52596628896490ef221c421c40310ed20de615896e8ca7145c421404186ee194c02046d58daa0f6441b481197163362395c8110e552eb62508bac8d9732c465646af8d5e1b2a676c80b08062022413cced104d2f5e5eb818502ea36026e3c38f1a420ee26d0c1451635365615188db1b0e09e40648d8d980e36d26c3c50f04be343a5ebc2a30b3609ec0648bd69b07010c13c4d818546010c5eb82749aeb06945084235987e0b2426581a508ed0506038807302820b2411a4a099aea1da236dc23d14111abe37986af13f61b6a6bac85513f623226b3c80302fe08ec51e81b69087146428d88429abf019c0aa42d185a21eea6a9c4c900fd352e26484f69a73061c46d49b7824226dc08d4d338a2a1532677c2b31669333e1b38432997b348460b4c9b87920f544ac40cd967e0a8c06280cc9873065423b4c33986620e240ec81d07aa20e2619c403105126a64bd83ff135130c629a8014983f0f841ea871295cf0a945cb479380e609223c1c7830f2500ee01b803b024111265bf8449190929361b8832a92eb157c5264971846e2a9a4a4cae712e123be47783ff12911cbe397897507be1c62095c1a70255305e0c4817700412f7e2028d52971b0b0414340ad815a360a5c4c4a519792d16038807d07090fa61ed83e88ca7156c5a2865296df0a8c58f4b4586ca10c2587c04f037d2bde47f8977803a006c4904393888a0e4a4adc3d1077e24ba262c4c51711233e44083c5110922d60608d388e4325dc46783bf118509161228ad68e3f22d438f89588e2b1c844ad83cd0e291c861ec83bf0e411f3e3e784030fbd2b9e1ff8d948e571cac1e8871292e325142018970956700f41864ab180122a6a534c03515363582508c37306f601fa4f2c0b309ed25be677896e9207096c07080a704e923d648183bf11e922561fd83ff1129276e1ea89da921b142c64d490b8d8a1b0c1e687d68d8b0efc1ec86c491fb08ec57b48f394f62c6a478c4c908ed23be4ba8401125523b620a807e8fa71f8c20187d291d3104c61c48b5879a0efc38947c195722d1456247b988061c2a3bac40311691dc620a83f116420ccc19a8c148cbb24944a145c784b6272c2e380a70519171e58b8be0842f069410b45b9872232820a4c1491a6510ae20188e8880f07741538a1081d329c43e8409d81d202721d5c16514e9033612f80cc86271a5c00ac01511c90b4620187b881470cbc5754015802a0b4405140cf866e1242066c13f02422e045678ab0802b1a6c35382c50146219c06783130f86033447983c511de0eac21580148757101421384070b8e305c47840cd87a221745e983ab0f8216e43178b0f019916e62db85c918622ae46bd877502ca10460e084a3054a307a1d5c0c507550336129851b0b82186c3178aad050630cc2a68195019a10444864313921623d2067c86701461a9c34d88e7019e29a4453412f886a104c13240cf819e156c2108253025e1eec2dc80e7027e10d42028313171a00545738ccf010605b404e45b98f761be45c0877102d6183c07785b8825f156c47e813f1ab210d2067c55b11da033c37583d9114d033e12988fd0df2033c18980ef0029033e1e6855b0842094c28d8405086a04d446f8cf30cba171c1fe8359025e033a476c2a311d923f61ec86f788061bda476c13f018a046c0838ab30b9e18d433e8a888d371a6c40c45f1895a163e0e18bde83bb157c0a281dc8147028c34b43e78abe2dba051c867014623b447a881911f61eec15c8a790be22e7c6328a850cee18ac30d812d07ce059c04f84b7095a17242c748ed90ce028c34d82530a2a100c1d08a870f71028e051869791da23f21d5c3a113c5028e15180a3040e352c42e813d018a048456781048147219c34b83e30d4e14544f28819114e094c6cc867714f218ac215812706b2186c30c85c9148616fc55983ab01460a0a4f2c6a7058a100c1ec83090dee03141d0839f13c9238e25688e29a97081c597885c998b18bc59a40f9965e0a840bf823701f203240df85410c4e0142103c1450cb6081c5b34a11998a18aa208c4a91421028e05184109a7b04fc08d810d01fd34d647d88a70ee2349e1118cfc900f1334267807e8d4f1a9c40386a7057221424ecc2a913b133360e18ccc847308b411c807e9a2f0d5c24c43eb87d62c82678ca8d1ac133963e084010f7104060728100812706ec0db8033012601424f9c2091729001600289f293a300144e84461800a1182108c0050421063e002818e83df00140f74cbd800a32f24abc00512ad081e00282068d0f00143434a91800a2a42603c005180d2c060028b00866300141984ca1800a328211ac00504692b5e0028ad69543001455048ab800a22aa323c0050c8d2b0e0028ac2960700145814813800a204a671c0051b19324e0028d4a845f0014117481b800a)) (q (ReplayFast.packedGroup 6 0xf6429b861914860acc59a8b81111915961ef82e987b22212050c51b09d614dc30c8a430b8e02844858bc91802101425484b918121b1a050c4eb0b8e146c29b86230bbe186c2e485b7054a09346178a7102ca00a405084a5183a0e8436f40a187421c4a014c0270a6e186c2fe843f00b217bc0b3861301420ba42b280288c4b100438845c78a3613ac29b86190b7e186c2db83d90be2171c3d645f18a3614dc30c85bf04a60aa414180ef1b31171e53880ed163113ae27582c503be2872233c24d08cd13ae1ef83d903ae146c063866f118623f44658537095a188463886ef148a15b4275458f856216421b5c87106d62212051c74f10521fdc41281c30146121a275cc4909c1132e4b9840309770ffc4a343cd879a222a255c8b908062322239c1651551119e12987a6889f186c2e48a0887d314246c343cf8d762edc37343cd880621ea1b9c7a3107231943a84205840a06aa150c4030d9905be20187c68007075c001816e84f3100c36e4235942213ea116c4030d81085e2508a5083d3199c594818e83ab12ac5b8834309c104ee09d879e834b11046204197888212ec0cb40cd978e03320d0c559103d058e04c8ae08037007400d40d589563222052c0a501a9056615189e682971c544ca40fb81f60f3a09dc6a3114103ee69d884707b61e12063c0c707b20f5437540c78dda0f84453403d807a0efc1ec86e0807b1b7c1e68880801f003c597800f16120a84487850f0a1236d4007803d121e0974063815f0a6a1c740bf80fb121e36bc5e18c2b1b7a0cac21881b10a82369207dc1a5045a06da063c80309d60cec0ea40938c222aca048ca7b0235014653c88e30c4100f60078b09121e14246c386fa801f003c69c800f030e2eac2a28bdd1932110c233805116462a3c2058ccb015600f4287825d03d230940498bbd08e606946158b210d19014600781871756151464c844308ce332c13d803d0122024c0d28bbd1696014412481be8123003c0c38c99175615145ee809100ba017c02d806100da01d40ac83f5049210140ed874d0c5502462218467060a061c5d5854503d209e40b18042805f13c40ac400f805e003c297825b034e0a2414680c717c2272c54082c10486295c0ba869901ea02444868cdf11e22b7c5ff865b190a2a645fe40c7801e00bc12d852f034e0a240d382c7158e132c1198c6b036d003e017814b001e00bc066802f001e14d406382a30d0a2f4c59f88db030a0314151804f011636bc5a484c9099604ec07d40c7805e003c16280c70a6a0b1441386e30f85031e2968cdb089e2a7c0e98d9114de0dcc0638b1d0276338c5488216818f29bc0638d751025003e017800f02970a6c11a40d19992100c414893101a21c2a00ac6ff183e0f541f0843f1b39003e017800f002a14d40a58377138d052e2ad853511aa0f1c21882b31ab100560a58535002a0c240d043b986020bfc43841a1858a307c1ea83e103be1c1417f8a2682970ddc3688324801f14d438e800f0a5a1b54395851b1b0e113c6ca8165030a291c21d843f000a267a007c06d0296003a017c02f178e06820a3c53507d100be01783b9108a32c40a38845077e0e7c2f789968773068401785350a2a0ee418983d5028f2abc0a343b99aae1f820d0c1a10771159e21f85ef073a159a1dcc02f0a2a14dc30d85c9028e0f641cf873b0bde1cd20a3c78b107d04061ea83e10e3100be0a38bc7028e096c29781a7051a0404017829b17c218541dc44a7866211f21dccbe102ca096c29781a705120a3414d89030a2a0a9c1dc84a707c218fc668863a87732f840ba8a811396301c1dc44a78d02334433f43b99502096c29781a705120cc45b98d6f181900be37d825b0a5e069c1448ac70c4a0b1c0178075036909de30f838f194106d612d852f034e0a3406e8b4d162d00be13b802f0369051e080853506260ee4253814707aa14542c7881d0ff21d4441e880b055e17c22c7c5150b1e23243c48abf1a4d163e28a84ad0b8e347c42a87691a5e163a2e3c7f51489051e14d83e71596051a253c1010a6a0c4c1ea83e10d62307c37f86cf0dbe070c28d82b919a90ee6080853506260ee415180c5094e04f4090837f06122b3c18f44a78a6a1ad21dcc1010df90e8e63f8bd68723061401e827a82030684080421584b614bc0d3828d0546240a0d0c25b0a5e069c1448ce117fe26fc10a80770b8e0b1a080c1010816129c5eb83910342013c06289f8834314d40d04391889a007429687e118260e446418365077104061d1804f018a2cfc286825f0fc2040235ac56119810e8e29a83a30d6a0f1a35bc22315891ad635a87230a2a14d467b88d4874714b43c1870f0d6e0e8c3a9872907f60f643694729994e202a35bc7830a5a1c3c22781d3058a1adc3f983d90e511fce46486e38566287235bc2c50fe60f641fd81df0dc61adc0e18a0c8fe71fcc5e6875a8fe7146c67b82648f0714d42b082a319810fe63c183f9189e070c44a43f99342070c44183f911091f8629687e114dd0686205871d0a5a113c5884163834226740b1433d867a0c92054c1450fe602a46b040b58a2202ac05a499d949611da49cc1a51b7a0ee214cc83d0f461d4414c87f88e6724e44ce46f18e6632ec37849f9853e04f44fc4b119b0e297458881851b19256e201895a92e732a44b94cb387fe100c65949fb8e0a) (q (ReplayFast.packedGroup 6 0x27a074ccff106902fe152841315d60e3c21a832f0a82156c6138bfd11c6213a015c0a1002a00ac20187a11046146447587f68057208441985190bde0bfc0158818814b0ddc19640538006014c21f8909148d027e3a8880b0f461fe414c8169049e2af40e18293013e02fc15681e8814300544134053801e194a00ac0a1002a1f44029845709560f3428d85370c3616dc61786230bbe172435180fc80a7014c050c003014203a4034837281131e6c1ff878880a7000c073801501d2014c3e885b30a3614dc31185df0c36172409d851b0a6e186c2e486190b7e093454385b3004e31940b386430ec20aa46c78a3f155a15ac141808903e6071c2cf85a7087a029456440fd8a3614dc31185df0c3617242d9824d150e009c1548a3f15760b32074c01501fa000c05080530a3614dc30d85b701d227bc2e481071b1e21ea07ec0530a3614dc30d8003014200542db80e913de146c29b861b0b92041c6c780150806222a074c0b9018a03a2050c0a1002a12ec20180a1802a25ca029c4ab002b014c00a812f00060284034c13f018a0a8c090811b159e03f40868aeb082601a4219412f825e0054029851b0006039c0f6839b0a6e186c30c85c91486100c1fd82b1197624fa0f6c01500a6000c0508265027e146c4aa8aeb0826119c2198069024202e45438d72825f00542ad80530006146c09f8435080a18e409740a183da146c10585370c46177c30c8a43002a108400180e70736100c1598c01179232ec67e846b097e12f434780a085632cdc5ac82b08737146c29b86230bbe18645218421056630045e48cbb19fa11ac25f84bd024e1a841e242b1997621f2050c083014107b6105801503da000a003c4a300be016c00341ed8ab6146c29b8619148604fc3448434800f001c0f6420b8416014c001801504ca2bac209843317ea31e46a4420b802a014c001851b025e14dc30d837904160ac2097c13f0ab604ba158c8cb11ba368c45d420b8c32290c310856d095a32bc0d2c405199e138200ac0150a36016429b861b0b92082c1588403034a1df2158c785176e2212105c51b0a6e186c2e483d108021dec0d2cbb71a7d00560018b2f0006014c28d80e700b214dc30d86190b6e0054158820b08061f2c2bb8a71128a0e6c0d2420b894a146c29b86230bbe186c2e482a50fb6248c2d983fd02ca258c60e820b10d50ac600180e700a600541ed83d10802237c1058920802b146c29b861b0b6e0ac436580151b3629c2158c6cb002a2492105c61f0036063a029c2b10006014c1b982b10a3612bc1054373827e031415189b68563000c597805282df05bc1ea83c90fad05be3de83bf0f75014e029820b0006146c29b861914860dcc1df816e823321a41e4888080a70f3c28d820b0a6e186c2db8a71017216cc0b282b10006039c1f084210232113c1d084b100a63462258c95f079223ea227c119027e12941528d5f02410f8628d85370c3617242278535094a2f4c2cc8af6879f146c10585370c3616dc53880b90562000c29a83e1079e146c257c5370c361724227c78f176e0f964ad88ce87c30a944b743cf823201e21e2c0830b210216692807880a7146c29b86230bbe18842b6861b0b5a014c5dc8cb90446290404284b1095e163c2b5439f88061df21ccc40110e10ac6105800305620e643f483bf0fb90e6628d85ef073e146c29b861914860dce3eb83c90f760bec6928cbb0fc50bee3f387d7078a1f6a158c51b0a6e186c2db80e7002a29c441b80b902320a8664d88f484f31f343ee425788061d1a069c2b101a60a0a12ac4ad0cad082e0018059041602e4062851b0a6e186c2db8a711ae5082e4548119827e082c5a4811b0232150c21c8b65001203920f4c58b0b0501666b288c3080622ca001c00300b22adc36b40598006016438b83d10a361bcc29b86230bbe1864521863d056630045e4835919fa366404181f90143049c2c8405987b2000c46485f11115000e001805905421b3a02cc3d9000614d440583c70daa016441d852d0e1e20d202cca790c32290c30d85fd0972309c6258a45065e0f945758c0e805729e441c85150bde18842b68373104223f41a58937107d000e01580030a36028429b861b0c32172452181e900b2095412b8bb704f1095e60084a90972328c35e42558d662edc36f4059800600ac050851b0a6e186c2e4837900b20e7c5bd83ce80b3000c01580a10a3614dc31185df0c3617f41bc86b30e2617bc02c867283d3000c05085350bd2146c29b861b0b922edc01e405980b21c12050c02b000629e430d85c90d5d00ae1ec83e10006146c29a85370c46177c050802b00f234d2015c02b07b2146c29b861914860f7c2f888850c46177c1598a1b166a350444640a180060f6401585f10eb6146c29b86230bbe186c2fe837910ee17bc339887100b30d1c24381d919f900ae1ec80030a36113c29b402982021c0200ac51b0a6e186c2db8a710b66093401440038a3614d405084eb0a6e186452185650006171c31d81e907aa33bc38040038a3614dc30d83790006005461840038c4a1594275851b0a6e186452180a111fa18ec00186f10e69000e28d85370c3617f4133843f00b217bc523802b05f60e64309825704aa000a31dccef0e3118962b2851b0a6a028437e81e90e5617bc38483030c49171e0f480788acb146c27585f10aca) (ReplayFast.packedGroup 6 0x126425344ab820a217425783248933114414d4467820a2174257832a820b217404c8049020a0fe40b28187035e2a7c18682ef0e3a343c66f846687f309ec13980c30a1e09262848d0f0e3908261048248820b0fe41924099805a0ca419581051a120d7c2778385037a06fc036809908e22f5c30882710241119e289894b078b0f1439643f986be12aa082c9f309b21e4c269404b80c22f5c00e800d07f22cfc59780c50a12012c2eb83b709a20cdc06f404b87f2031469c806117ae0bb41b184bf19b60e04301804b02090fe60308bd705da0d8c01684990b36061c27c846707f218141db84d9168a0c942d243f98a6612fc25384c307f20dfa25dc461104e0ffc15986b888cf122c0308bd7093200b423384ba897f0c9418c831289771254253c0031295119e1768466893301845eb82ed06c6126425384ab095f13a45d344ab870a013419444a780c22f5c1768324893314246c385a4891f123c0e94495866e248218dc80d05721fec42b41bd88ee13bc0de431986320c6c51944678a522e1a22ac33705ed0c76256898885fb115417e897c855b0c7415644619a5e0abc15987f8840b06fc10281ba85fb0bf4180894c88ab0bfc180892c889f1cfc39c8aa30e6d0f7630a80e2865f134419740818fea20546218080878b2ad4395423d941a08f450b4317862e289a1d8c1c30aa10cbe4dc8a1e862329642618d468537126c6888490808712cc4d6402d808600b409e8d96834b073c1884043840e010a07cc3d913f5010e02180f9053609d42848a7d0e3903e614d804304ea272c1f440df951a022a021c0df14fe1c74021861f1241010e07c80df005a069414d8c3f0aba090c1d882c102ea0cbc02143b186f6013407286991021069606f81a5073729fc38e41a5805a03e40ba818501be030c0d282c1073614c453f818704e20ec41e2850b08aa18445b98405064a0d9c22783db07ba26e42be444f8e5e2e4439643c5876203e40d28175030a037c06182c107360a9c53f8271030e059423083c507b60f7435686ab0a3a33421e2c72f0e5a2a8c39543b181f206940ba818501be030c160839b04e20ec41daca6708c10ec632c83568737306c0d38477089a112c03d84d6834b037c29880c3005a29fc07c8271030a061c0bf8289035a06bc52481a3034e0b740d280770c3e1364158832905f225041cd872e85531144158807b09b106960ba802d11560ca206fc3c50536037c61f82a7160a164c2ae80f9081606140c3817502ca301c0618b331a1e0ec428984050a9e18bc1bc82a9034a2492154c54f0c5e0de44a181a58ce6132a06fc0df01f2102c0ba8043089e0ed4138818512422744503810f05b60aa40d2853309f20fc220cc4510931037e07c8185081605d460380430186113c1da818702ca0a6c49080df092a294c6ab8d0f0762144c202841908ce26e41ee854b0c5e0de45a089ab0e6e0f4c4be449581f2113c0c38165079d119e19b89010ba6150408782e4816702cc4038463809a06f2227c9d701f206140ba82710816030c2c380b10e390fe61948325009a0e121f0c611193d02c660388130a5a02c449c856287bb1ce44c183d313610f6e5d0873e879f1cac621872c87970cd457643b5876a0f16529871c876b102c07c8587048208c4197c921065e317a1c5c969131103e652e850914fa03e438e42c98e1a100c38d40f997c20fa452e402d840e00b201bcb3900f100b60168bc714fe2172016c20701f20e2c14d802d027a031446d82db05ca281401b8cfb05910e2e1c58b3f005b00b45b5885c87170e2c1da40eb81d627aa1e1c84b113a269c5a18798871709c412f802d053606141c5813d011a04821dec2ff06021dea1ddc2ff0602248a1dac59b053600b446d827b01860e2a1cdc73307f2267c25685e0871714242878d0e8417082c4e642ad86120ab21c1c59307690d7629684a681ff0d741c140b1889602c2072c49b09f502c65f285b9004100b6529820701620e2c14d89cb04f609d40d9825f07360b9450280e501fe00b21cdc13d16b902c606280b08717294c4e380c51b250cbe199807e81630cbc05843739232245a197cc7d03d90cb628382f6863f1bdc37c431d87060d7c55080771a2d0c464e084928563124c24a806106ad0ab618f831285530a6c2ac82e4853324144cc8987077a2472141c60d0705082e18e8a388293157c0a441ed83da0f741e1872683db1cc41e5898c83d3143417b41c783861e320d2c41d02d301f4164414792f20eec4c7413b82760eec551899282772a8c4bf412f86020e2c54b411b93660ffc4c240fd8a4e14ea05fc911028e23ea051c3bf07aa100c4ed88e911c102862fb8536813f0ea46254085918a0efc468403594f600d2034c4030ed100ae3ae83fb0eb500566138bdf1895000e00180151059000e00a80a1000601a401580e9027e104c5758bf5086610d463c854108c501a601580a1002a000c29a808500d2100c1df882280d3000c00a80a1005633b4074801b00d220cc41f87510a32088c2568b5280d312941528b810caa145429b86210c3215b452180690806208c47f8577102e0c444154069907e014e25681a518ed00ae00180a10056014c597806880a700546198053005700ac00a8c328057000c00a80a1005610fc073813f0a2a29e4523861b0c4216dc2e485fd01d20f8c05f80a30806))))) (q (q (q (ReplayFast.packedGroup 6 0x345458003102a0b141848466803b00b400a800d1516033413d82730a1e14242eb801f138e00740588b1b021e0fdc17689c2803b0054006802d1516000c162827b04e62c7c2ad8a830a12175c40a801f019a271c025825d018603245eb820f0039012e1bb8b810a1e030c19d807b17c6012c20a84f100fe2a4402681be80f70ddc19d85090bae032408a814300f62f5c18682490d2901ee00c8d531b5d012e5f18b55151a2b8a00fc015001a09cc28485d7005a2a2c001850f009625b2006c02d001a000c00a8a5b102a0b1400f832e801b005452d800d04ea00b400f807b01022f5c533850b09e2037a040c0c30a66166c01681850032032c06f407b805a0b1403d8bd70c3e02ca03dc02d001a09d4061859b030a05d41628015003202cc2098636801b007c00a850d14ce2f5c006807b165e031446d813f011a048203dc01514b6007c07e825f030e09c40b2807b01c600b4162808113c6025422780ed13d502360468a9b159e0c5a07ec27b003e14345338bd7001a097c12e850f002a081407e8637066e0fdc20a810f12021504527810481fb00b406fc2c5016703a43718264812b052c6dd872480f7007c2868a6717ae0034284850f002a012c03d88db07d101ee138817f04be037a00fc02d003e2f5c1628a1d0c9e2da200fc02d002a315c04a800300f6166c487801f167e02cc40a82c511aa17a44cd8223142502ce0d684771696082204ac44d003201ec13a859b19ce2cfc00a8c5701fa06bc0d9847908ee141c05983130612025418c40fd80f6166c673890f002a315c016813b149203f41898309139103f622683e1065211c407e413b837a12fc195830881fb0bb420c407b802a007c03d8b2f018a04fc4db407b802a315c00f802d00f62f5c336827100ee01d4036806100b6017c28685091b5e320c56d8db118c6076c2f4407b9b5e2f0c109807b17e6143c6de83f1002a315c01680b1800625b203dcdaf1786084c00c801f002a315c26689c710ca007c5e1801518ae36bc1098019149a271a00fc015169e007c2cd8b3f04ea339c0ba8185018609dc0588bd700f62a3402d811d00ea01b402f852d0706142c6288479035e0c3419482ac81630064058401f8a5a0054287804b003e0fa2025c413075d007e0628d3c802b00b400a80fc803b018402f82c50d5a20542404015802a04ec025801d005a0b1400f81470bae149c50f815f929212e42654147805a012c00a813b003a129a08fc8bd10621dfc5db8950803f00b425d401d99b2003400e801f005a126c228849105620cdc08f890f02fe08ec0e58daf035606da09dc015009604ec0a3890f1006057c6b34147805a005430280790626012c09d8003102a007c16281d3028e0bb40ef8a2f038e12044da41df8ac636bc59f81ec828f007c0e9802d00060b1410b86050626205466e814717a6158c48d81c6827700b409d890f1b5e359a0e3c9870972260a0a3ca29141e0c0408d413b801a007400f849b09320ac419b81cf00e2047e54d811e808702641ff8a37135e010a08dc987038e223a04ccbe917d500561618099002a0aa448740158536012c16181e905e20264691801d003e006456a82ef05f20bd401682c503a614f4284859b167e05940ef801513520f0c2408146802b046c2f68a430bf6252426580151241046e22e8b57087a046c09d89ac83bf118418d83c103bd0bc616181e905e200b4001804b17da252a0f4c2f503d2243c02582c3003e074c5df84ca85370a6c6898d3910b90a6e184829a862f01c4269429b85ea0b0c00f804b005a07a4487859b03a6061c1bf82c5062e0a6c47243178fea118435383011226132a0f4c50f03d10bd6161804b05ea0bb418b8bed065a0c9c02682ed067a0c941998384864f0c9c1ad857b168a134a196c2ed06fe0c64472431781320b0e006801d0032007c025802d08a2125424884190a82127c0e7807100fa2a6c08f8637083a2b0400680190096007422884950922127c20c8a49003e073c03e802d00e22a6c08f8637083a0d741ca8b451ac62c2c16283f9036e29bc0b28d0f0a261e741e28a1907b5047e546811f1ab6047214dc317145909264f08a2d069a289a07ecbd70d0a31fa04cc02d094d012e025809901fa175c283852912420fc41b2841c841f2f5c03d807509b503f604c80fd05522cfa07ec0991a26012c14d824907220c3454f801f00320bbc17882c302fe03f4268853f0a820cb207ec17f005a03f429384790a822bf41098a49041e09c456d8b4b1b7a34b457483f11a550b0e04c82730553142429e4249805a0aa42cd827502ea061406182490586141c29d8541121e0bde17b847909a20cb6480807d03490bde5248213035e125c615832684931414124853b1b660cc2161c59b030a05d417b851117ae01ec293807513a61352154c02d0a1e1424286853b05ee36cc5eb429b8132344c0258309005a14fc6d98bd7003e007400683b70a7a0924196407380e201cc26c424989a20d5c246848900ea0aa2082c50f0a1a092204cc04b005a0b140828b3f1a722cbc062850d04ba026414d8003102a12ac0278d9715b229bc16184ef172a206a255c3090626119e17e8a26813304145978d3907f2013c04c43f986fe0c2425f424985ee299c5eb4105820a243c287825f04910416016804b020a2174233804909560fe40ba8187061a) (ReplayFast.packedGroup 6 0x1504182852f08860a7c32f878115862eec05680b500722a3456a8277002206a414840499782034402480f11379012606f80e3053e034402482a705822ebc053821905a609042d180f90e5a1cbc25984e30c0e290c5ed40f980fe03dc1b88b21082a02a2053c049178207440718535037e2a9c56781db075901265e080d113d2003406f80e30092086414f8c3f01f1012614f81bf05ba0124232878111fe044c00d80a7021a022a07cc5150e5a1cbc2598b528187105c18383051776030a071c0df01a2081c09e804f16da2c3c2cc80e3195a197c2a088fe81c70b4c0278103050a06ea06fc0e30a6a01e404d8bc101a20a7c29a80bf0c9221745e980df027a06c469882d51679026e16f809b16cd038e5e080d10a6a03e4252829d03d6101c42e80e3175103e65e080d10a6a101c324885d01f621ac06f8ba903862b3c0e889ce81532a3455880a881ef051414f8a688137026c07f40f584c236fa078c15d1afe05ec10686c881c70b040b040a9828a02a467840e185b603dc14340df90ba2f4c09e8d4281ab27ec07c83bf0e0d034606a80d1104d03760e086648017002c64340d581aa00340688bc10006006c20580dd11fe150406f40c98d2219940ea80c881bf2eb414f851b0a6e188430c88ef0d96132c2b68a4317622cd42568b3d0572138409e8cb306d503760688bc100062eb428d85370c4218642b68a430a3623bc26588e5166a12b412a82b9033221d206ac92101a32f04067c2070005032e31382a50796255c11781cb03d503260ec877c804301940338807004103162a38121027e1582014c02902020f6447d40c396fe111c22440af96060012049c10b02b100b62008d14803f0a8c062813d191e0b9456e812080270f7c645400f8a36094c320400d801a096c00781a7002614b4144802d1b52003c0da80de802700345e3800f042a0032007c00d1a0a00340078013129623a44b64013801e252c016800f00260034584825b05462f745e38b4715ca05d4049801f06ee2c6c07a832b035e06cc14385c509ed007e164801f003a17a44cd814b0782088c447892d130e03546944093938e25b4067894a80270a8c016801301260034057825b168e2b9406480c302ea0ed463f83568127004c151800f169e00340578b4715ca14c406480c3019625b2009c2a3001e00b4009800d1612096c5ee8bc7168e2b9406480c302ea03841ab8bd701262ce44a540938b4a252c2958b7d012613e42a082f70921004e151800f005a2a2c0068bc7168e2b9406480c302ea03845eb83570aae25b44e88637066e004c20a83f71202043c2a08115149e101421c80f106ce1ce45c9873e819b0bf433c406d833e068c0d2400f801e2c24006400f801e061c06f800f030e00b45e08002801f0414036800f001a14bc0d387fe80db003412d806d01c605940ba80cd178e034406780fc81a31cb4395892116822dfc2f684cb17ea290c2028790819f2dfc60c8aea819b01b400681050a6a00b45e380cd0ab6271c1bb853511aa17a40a5803d0e461c7c21882af0972070c2028a94819b14d438e406980d21d9a036c00d01c601b4066818502ea096c0168531076a0a34144845101ba36a458b40cd820a038c0ba8185019e033429a80d1138e126c1a8871c81a3271c0d9832880db0a8c0718185001a096c0ba813b076a06b40668105093600b40a380d106ae2c7c0368db31a6d034612d83b508a200b4068414781c60614006825b02ea04ec1da8451035a0334082849b005a0d441d1413b820a038c0ba8185019e06bc06685350652271a08fcad7092502be0168b0d015e2d4208ac9d108a9033e54f830d0c8e1262010c2b100be0d5c067802081c336a453380e102250416006825b005a041429781a7001e0a24225847d099e0b1a082c00d005a033403d825b0b3605941e788e901fb259462180b281d712c41df83d5120d038e00680df84b6166a068c00901ba2c9c0f782c680f714d401e88d50bd21c940a58d29096601ea066cbc70019032e12d802d019636a430f80e1051502ce4b383fb127502c62598cb8812b216c1ff8854811b100c442408185d21b9203dc387197101364c18403129d012e4be84031299007e46684031179007649a840312c10066392899a802b005415c82b310a500563fb82af10110036151801d030e05fc00a800d019a007c1ee8a8b1aba061401682c50006296c40a804d011a006416480eb035e06cc1e385e90db609fa00cc00d009600740c2817f009a023400f801514b614cc0c3802d1516000c40a8377019a0f740ba8165018609c468081b309ee12a410780190c2233d44b684f9072a00141f8843b080a154c31783790b9201ec1a4845b01a101ee08f887e809b00b400a800d1516000c0258a5b102a0ddc00e818702fe033400f83dd058a156c19d804d04ea19b41258daf178612a426481af160203ac20286e90e7a1bd41d886be809b003400a804b06ee0cec0168a8b0006296c40a801d02fe35740c28175058a09c4026807b021e0454040841511e60cac32281b30479020635489d107e501ee1bb833b030a05d46db8be313a21054548807f13ca118a026c00d009600541bb801f003a156c218832b083e06cc6a5404b802a0034066801f0c0a271a00fc015001a007c1bb855b0862104c5a7802d151602c200fc02d002a2d3c00e81870626)) (q (ReplayFast.packedGroup 6 0x2854041884913da049409b85950b12035a005cbd5093a11141158207001603845e088ff01ea013c0bb826301b2022c036400b801603d41c9810c8017037c24e800a81bf037c61b849d088a0694160820317510436115849d11fe29fc103885c820b28841a289de806300c44fb40a9897202a2081c0130b6503fe0c1801081ef0abc6e18a6b18ca2914315856b0106049c0fe84b31841011e61f8be7008d00fe27283430905004e0b280108013128407f8bfb00120cfc19c85e517820d8c02484f703ce00c2004c0ff0206041427b84a909422fec1878555091611940b2838d007e0184086810f002636140048c16802703dc29080130a9a18bc2db8c2f0d95043e2508465031a05640be403f821a128407f810509ee122c2328b99007e2fec1b1810300c22f64087841d07e5044608b87b0821b03fc08284f709422fec24581030836018469084a1182e1192082c10d020a040c20d84a117f6018465e410d81fe27dc2458c2d020600444a541058942041423284a117f601840868110820b12845fd850b088a32ac1f940f781ee1b5442083d31099004e15c8013101e0412088c3f3021f0e5c60b410d86c20184548410381fe0184250855b061e13cc1b18a9081ff128407f8102820b0ae43744103982a31e463440ff8bca111407f84a10cf503fe5e0844500c212841bd8a1115ae047c5ba8030812707d40a6407d800e000a018c09301fe01f401f80310651040600686ca81bb0ffc1cc409381ba2a9403e805f02ae35742f28ad5007e04046a785430aba064401580930012058c14740dd82ae2d8406e84f680fb01f42ad810080fb055c6ae81cf00e201f41c0830a8203055c0e78b611aba131c2f140ff82ae00340c9407f8a0201fc6b540fd826a354207dc16b049e078a07cc2a705b903de36a86d881eb081c1cd40f182a207ec02b40ed854a36e2075c40514c5039628e8bf081c712744ba404f8942091c12180e3187e0b6c5c7855d0486013c119823481c7157412182c1046903862f28bc107260c1460b406d80da2e340d240df986e090c2ae8af3061e0d7c57d84db171635540d1823301c2340a06eca4b091a123c64040d18a5604aa061c3770ab6030c58d409b84c2026a063c3010f89030e3438c0481830c0417f83bb123e0dbc2048b92817f1b2c0b5802c80e701cc10440b38a8a124a04dc1730221022e0d38c3a81130734015408186020bfc45740098012042c060808a805f16dc2e4800e800f0034003402b9a4200ba009c0130101003e55e8cd31599001e04d8089046e00ac14f800f027a0b9416d8541000e0a7c1538a45095229e430c8a430c4223bc4718bdb099625245788d8a801f1b5400783df07a2335a007ca790c3616dc5388cb30e222214076800e813700ac365408980561b2c632802d805a0e7c3c2402b805608dc203402b8112101c1208231002e03dc32d802b06e20faa044c0070136001c0ee82a71ab205a41418b20800f02cc0448cb70d3a12a422b829f000e128c11f8a79148a18841538a9d160e1f444168c9319c619dc126804708e6228a059c457053e0224003823f0aba2e0405980e501861a72059c1410aba08fc2518d36811302fc0638da10112209c36580b318ca00b43c240898fa2319404440c998ca1d6a063c0bf018e115c618851514f2209c30c85bf019219dc12982b90952057c61c8280819314541e683b90bdd031e1218406817f126c2ae8243017e2c9427d80c3898e102c50840bf848602fc2ae840b0282126c69b40bf853e2a2a059c51b17620e942f740af849e159a056c68b0b0102a65a08b630bd9029e2548d8a81471ed4632876880ff070465f407b8106027202ec1a719d5010607284f506fa0dd4263807e8073148c0cb402f8d5218da015c65b0ee201fa007c2b9001d00a62568340802f02a407b401181a230dc014802f054a004429a80170ac22e5a00bc02900562f04017801712ee063a017c029005e325445684d10a2a14dc47784cb0086252430d8621084617f42b680c913fd00be0158029002203440178bc11242010c0618a450e420abc1f2402f805200ac18389f7178235f428685051242006c20b80ae8057004429a802900f215845e08ae70a6a03ec05f87c300723292014c04117820044068800d0a6a00a401582a5005e1e0402e8723007a1c9446a84ad17ed01764ee83071afe13b4581402b80220104068802f00f623a413280b3170614542598b53148a088c157802a805f00445e080410052034409f80a70a2a14dc31086190ada290c02e8405086610d41b38541005e11a42858447182a0fc40598b8309c215245ed402f886604fc18380a3064622d4017405d8a2a14dc30c8a4300ba1bbc5f78c771b920262051c13f0145029e47480a7080a300a053c0b317f22e0a051cd07086900be285802f160500a600880411782034401485150a6e1864521890501d622a459a80a3055e0462014c01100822f04068803911d2029c25282a5015a1bfc0148c71043207ac06e80b2814f00e40538c03016b101437740ad837235fa053c6ff018e00a465386b080832f0429a84a1008201e202ecb8515122e8c52a88928093111424e8497098a2b4a01cc09907aa0dca008c0d1001a2f0406f829f0092110c64e8c4d175614bc6bf801103a203d401c805d00b619a43c04039860a2eec05a8ad48023) (q (ReplayFast.packedGroup 6 0x154035410180aa15e207cc0550afd03d602a819c81e701542d840eb80aa08a2045c0eb011605ac5c0876e81e310ac47c40eb801a0b4453c86750c3611ec05e886881cf186c53c40e59b120132063cd0b05fe031a070c7ed00121faa06ac7f10f2e31944d240cf802225b2050c00d18a9027e2908bca80c301540504039807233ca02ac06100aa14dc28a806080ab186c00685c9013e198c02a864c813f1724201864b00aa198203bc57115890186030807594b6006a030c6a508061a4a02fc00d0f69017600687c480b712a420281350432114c01dc2a5011200ec015405380be018403a80771b5500f655e8a710e95007e103801a803300f400c8403077e24cc67c89308033006c53c8619148618842b6861b06f200f400c813f003e059402e895d12b2247c0298d0d12be2c6c34f401f803629e430c8a430c4215b430d85b706f200f400c801f178e016c339805305423494658401f800601f441c855f003e16cc3ee405d8036033c00d8a790c32290c310856d00322f1c02e816f0fa2349402987e280bb0f2400d8a790c32290c00c853500ba035404f80e501c21a0a072c03d0036006409f8b1b054223dc6328da70ee5035614c8d251309017600d8a790c32290c310856d003214d426e80530532017404c80e4807b00440b2801b003234e40048a790c3616dc02d803d0fa62ae45c2405b8fa209bc55c83a1111500f600d8a790c32290c310856d00a6006600d85350e46035428a80190e3e002439284ad00b623545fb803c8033006c53c86210ada186c2fe85150a6a271c391843f0bde0d2c014801906ee288a072c3a90ddd038602e898081bf00343ef4045854a0112069c0d30db9037627f853681b3146c5e240d388061b7a05bc263016d008624f802081a3149406940cb855e01fa061c51b056615aa01bc69b11ce341400d8697006e03fc06580370d06030c53c40cb8d060a7c2af80e3186e0dcc52f40c38c3618842db856d009e21443ab8223197202542548c7310d903060098674817f020c07840ad8a6e186c31085ad0ada01be51d806f197102a615c804681432e741bc86090bda290c2598bdb01e62fbc5da8bb309c502562598c7080b70b7c5b3836701d5010629c801a8047006c004c0090ab6025421c400994b6010400484a10ab60284217868709f6017c02d806105ae06b40d9802300061a540828a22804709f451189c513be282c5018321004502862ad8431012b0ddc52d8078808312842ad8b2b00820ddc03c40418ab616142508c99001201040618078808301d403b84da801300242ad822b09420102004c00904560914585408f82660afa046c44b122901662f787d080a32b8c08e808f086d00ce11686c2805b145c050846c804715cc011401b805a016400d800d0d960144413808d11de088c62c8033001a02a2019c01b005a016404688ef0446014441384cb1b5a00ca046c00d0d9600b402c8051104e093400d80950006132c046894b0066070c2fa85cb0aaa234c32e8a650432128461784f502ca12a44fb843b13b102560288827001a1b2c0168059093602544a58555015231645898a748153006c0eb8165017e2f0432e4095801a1b2c0288827003631942d9865d02ca2f02046c02d00b2006c2658bb7006501ce29182b3096629da028c00d0d9600b402c801b00a2252c59c88ef044601cc32e8d6d0bb20b34157803280e7006c0168059001a1b2c028894b167223bc11181d7142a03444a480731449014600d853500a100b600d802d0a6a00343658051811a00cc632861b0cba16dc027cdc50021011e0e18042805b0404019802d1296093c5d6829f0036156459d849d11de132c0e1804305722df4413402d805a1972021c4ad052617342e784fd0c6a2cd2016c94b003605ac01685bb0be62d044eb8948805b00cc536801b803600b4021842911de17fc265829f0ab22e5c32e843f13ae068411b8949054e02a40728165032a06da021c00d011a186c2e485b700660a7c365824f15720594023894b0086023430d85b700661b2c55c8165046e004432e8921082e1864521829f11de0144265849f0196013c07a40518a2a2cd407c80508087001c021401b803600b4046861b00b2252c1528033055e370c09a802f0201023653c894a808703fc32e401b803600b201cc62f026a00ba00dc92101b2006a019c0dd011a21d200dc8ef01c2132c1db894908823414413800d0036010c20b83e3006623940c7865d01be02542f985f90c0215b45ce803909060b9c59684e303aa0d4c17585d5084a021c20780ac812b14843198b3505720acc04a4033862a0edc07084d10086341400684cb104e1b2c4a4837f0a4209342208d2312920c5406084a513ba060c0aa80330415030618a865d061203046468a3506de248c097892e81c334145ea83b7001a03840738089030205cc0154089893e0a940f8861700ce0222073c417001a086407383890cba23bc41386cb1292148412684b3087a140a073c3f1066a08e2070c40501bf197447788270d962524290824d087a2e4c5f7862f0c6a0de430985df173a0e741a58923115e10b450d40d9885200b204bc22318b1012602485e480cb15041528065012e227a06bc00d0fa1022e00682d080db2804403404f8016081c027800d0f1e20dc63282fa809f04f411b80e7059609f44fa81bf1816) (ReplayFast.packedGroup 6 0x12a462940cf802e00343db896d14f2188c2ef874904462b143d74025804a00343f6801711ae11fc4b6889701030abc0408a6a818725b40128b9f14f2186c2db8ab9112d01be0b28025001a25b428a806f0fda1f644ea87c880df2e7c4b24025802e09944b580cf02ca25b4061806f01de088c01287c10ff903be4b680ff0cea1d72037c0ff001a1d2453c861b0c4216b42b6801300dd030e4b680ff001a0acc08187f10f2e036406185db0c6208841678c011792049c1ac81130b2e004c30780ef084e04e2081c96d018625b407f800d0446040c3a4410f802e1edc55c8858811b29e430d85c90cee02346bd4017853e006c4b88149002d03de4398403110500c6222803081cb12a425980e481e30c0400540d18c46177c30d85c91aa22b140a78cbe8167226c0048896811b12a4046408b89360d42040c515148a2a1433a856b096e009c0ec817080ff0c744c340558bb20b3c15985c10bb218bc530865101a20b345e48c010402020c2068118806f12cc28e80368073088c2f3400b80ea002a01bc2af007234a2005c6970016003401b88e714f2186c1bc80550fa2031c5bd40558d2e002c01b88e7173e31943b7851502ca239c53c86210ada186c2fe837901e22dec02a88df18ea0d1c3418411090d015653c85150c32159c1278866806f1a5c005801b00aa115c081803680ab00343e880090d060154031c55f053e051459e4055801a03fc3a187d100121a0c65387b08017006c103869700fe29e431185df0d06003400587b1022229143158c7b08d60b3425484050e8604d410c845300761efa005c6970016239c53c861b18ca17242db808100c61d9402a8a6b17ee003c22581c1095202ca040c081054a29e430d85c90b6e219c007cdc3026a003a02ac00d11ce1a5c3a1877700c61d9428a805480ff1a5c005801b01ee29e430c8a430c36003424d88e701160c7c09f876f054a08ec1f388e710ce17242db837900fe003c040c8a50806020203fc0c70f62044403f8458801f0abc00740f794f2186c00688e71ada0b42005c697001a043c08e800b00f21a0a005ca790c4215b430d85ad01ee00440b2806f00150476087827d08ae00dc34b800d01fe1d0a005c00b0f61043e03c810f0d06047434b869b0446030a049cbb50125047634b800d0d3600440b281830b661d0a087c697001a1a6c087861b0b6e04740088165185e339208ec69b0022059461780e30f61043e53c8696821b148415c802f198904160c4801081bb19543c04049985e2ae43fb403180620122060c1310209024e6008bc906b20acc12685df0b7a15bc16682cf185e29840418127021d024604988c700be15dc040c01b118a22bc06088cd14f218842b6861b0bfa047c4658081117e1464006809118ea2322048c7b500be0a9408f88cb0182233453c86210ada186c2e485b70126231c3388c5b1182215433a8abd02ca02e44f881c103962be408383a70121020604988c714623172030c3550266037202fc0811a0a01844628769119a319402f40618182233453c861b0b6e2154006806100210306682808081270204060809281d707046084087810e0d5407c40dd81ba0afa060c85501d6231400680c10f6903ae040811f119600b4049cd05119900b6259843d04fa29e40168bf9012a310c5228621012615b42d08c6f06a6021c08640818036010408e40619b8a1ed2020c041114e0184463880b0a4614dc30d8379115e2de407588c480c3010445383b7119a0184462808102421da45cd805e8243047c4658061118a010445383b7119a202c28d88af06d2139c10c808116b6059429b86191486000c090840501120992030c05f076e2334081880a8083018409288cd025236142828040825300343b481291192047c465880b0f6a093442a8461008d04a608f88cb001a1ed40308125119a202c5e08165185e16d400d8a4318ae231c2308bda824b018440580eb8022059400685b30f6901860068061119a202c28d85370c32290c3da80eb0243118454440eb918a0184466807d023e232c6328769093e0484463880b0a3614dc310856d0c36172407584e1095215246c481c10c5a2152075c40500c22334462811f11963194405824d00fa0484463844b0a3614dc30c85bf115e006c1b3835506da10cc37680eb148a19442548c13117d03ae15d82bd0a9203ac5154121823e232c405851b0a6e186452186210ada31bc5f78bdb012a0d540438133057600340758c450f69018603083b7118d01860308d23117d018608f88cb1016231400687b5049a26ec03083a905f2319c5c9411f80362e0400480a3023b296c46640a3801a028c46241178a2a088c0568cc30fa103de012801081bb0b8c07c40c9811e221a031c0630ead023e06487ac80c7003443788e718ca1ea2012c16501ba16bc305806f011e07040f081e5043a089407b816501ba18c428a85370c3616dc137802500c503de005816501ba182c27084a918e6037430585150a6e186c2db8ab918de217a031c4df069e018c2ba8d33022e1bba047ca0b02ca03742d7860b00de2b4c25484e3043a11fc0b280dd0c6209f428a85370c3616dc55c826b04a207242d485d11a66023c37740dd94ca187406e826a80ab015407b411980aa164208bc05505c1045602a8b768227015465a410f80aa04a2086c05503fd041602a8a9280d7)))) (q (q (ReplayFast.packedGroup 6 0x340504029814629e430c8a430c4215b430d85fd007a075c014892b0a2a21c402e8929198633a449b84ad166a32440f98bf700c9017602e84a900e9017601480a3125600b4493803d10e229e430d85c91b16070404d862d00b9026e01e802910e20abc063809080eb00f401480a3125621c453c8619148618842b681d717ee29145d284e118e207dc032c133022900a601e82a5014629e430c8a430c4215b430d85fd0b9216dc0eb800d018614bc1fe8001003625c406e809100522e7c0b280af02ce003c03a888b0896026c059806508de02ac01040b394f218842b6821901de138a007ca790c3616dc2e4803d003625c40488029054a003a032c2a5008a27c40448065016500a601e8a790c36028c00d897101220ff4000800d0c46177c30c8a430c4215b43f187ad00522b145fb8ba31aa2016c3e840c3807a030c063c9710035030e01e82a514f2186c2e485b70122030c444800f01bd030e0068a790c36028c00d8619148617242db802d015d02ce0e588ec815f1f4c028888c814701bc01e40a194f2186c2e485b710f61f4400788b880d328c4000405987e2000201ec01f007a0164059403d98ca01a402c803d0165023e10f82aa807b016401e8b9f02ce29e430c8a430c4215b430d85fd0b9216dc00d80510ec600b43af80750ec2023c0778c70811f016400d803d14f2186c2db85c90c32290c5cf80510bfa18842b681670ec601d43b0802d0ebe145404780ef0a95023e02c801b007a29e430d85b70b9218645218b9f00a21d8c2fe86210ada059c03a8761005a1d7c04780ef1489023e02c801b007a29e430d85b70b92186452180510ec6087c113802d0ebe069c310856d04fa0adc2a484e106aa03d450140758a2a330c6748937166a3244113813306aa0712028cdc3001e2e8c09a85430cf900f628a8059016601f423f874d173e059c29b87790ad6186c30c8623010616dc2e48a43007a09a43158a45024e0d640fc80511b821d2a028c09300a21d8a02cc0751af201d4047801b14f2186400680a30142039c53c8619011e01d400680a306f20ddc0058059077a2dec06140a38eaa1d043b680910a2a02ba03ac0e7003635b403a408f811e006a050c2af0141023e24d8b6f08fe29e407380591ada028c0618d77011d030e2db84dd019d028e3b384570806028a03ac00d00b301d43d987ab0a2a030c06385ab00b20c443e740c3855e0ddc050407580ea0b6412b84dd14f2186c30c840306f2290c04782af17462b145fb8dc301420d64110821b024e0ddc07c800b0bd62de468684c0816729e431185df001a1f4c05984030122023c35b874681671d143d986b70f5502a60fc80f2814311ac611862a80a30acc028800101b2172c31883d70529014628d8bc504fa0b2c00182b30b96176c31882951af60b3c5448d33020e070409a840509520fcc00d850b179e124c2a0854500a101ee5b6813f003500fe25682cd14ee17642ee84fd0bfa15b401f407780ee11d2014c5fd06f210fc0148b7a80eb100c048406b856614546178a7102da2c642b5807b0ef1015e006827880631ee4389402587f6000200bc2530151000603a800080270864045400192da00940008c65014100060098023004a000401881c312da005c46b800d14d61fb2018c0131ae200244b24025802613740128031016635c2018c02500620a944b68a790c3617242db801700ae2ae40b28011001e235a02bc025001a03840094025801a00c4152800112da29e430d837901ee00943e48da30fb100c63ae80170ed625b46e18a790c46177c56280830c32290c5d18127002613745fb81f9000212f4079400192da29e431185df0c32290c30d85c9002e030c018876b0eba370c5628bf71746049c0fc808306b201ac08080570b1a00040a981091ad100c64b68a790186004c06a803101a2126c00d8c6516de315206ac0c312da29e431185df0c32290c30d85c90b6e005c46c88990f2a370c5628bf71746049c10d822106b2003403587d103b22ae2068c61b0b6e004c26e801711ae003444b87ed019f2ae412780d08187004c037cb81003501ae1578cbf052e0964084859d00d500964b68a790c3617242db8017001e0992009c96d002603fc0378025001a1fb2012c96d0a2a01bc53c86210ada186c2fe8025001a1fc463a87c8804b01bc01280d680df2e0c012893d002e25b403788591986089c4b2801312da330c28a8a790c32290c59a86210ada24dc63b813306aa075c30d85fd173e059c0e28c9080df25b428a801700260a940128a790c4215b430d85fd0b9216dc00788d711b231d4458401392da005c012806f0186004c067876b0f2a12b45fb875c819f25b400b8c6511ae329c4d1401380260094037896d14f2186c2db80c315722264661896d14f2186c2db80c31572099c037875d0446043a009c01312d9030e037896d002e009400687b70fa2329c3a4406f80de00343f8406f92da099c06a801312da29e430d85b71572226a012cb83002e09944b6802500de319423f80c302ce033c3ae8a790c46177c30c8a430c36172423a8a6b1b862e8c5628bf7025a07f4041835900ad033e4b6806f14f2186c2e485b7054a003c07b406f92da29e431185df0c361724037800d002e1edc06782a5093e040c3d28c1d0f5d040e012800d002e1edc4b6802d0f5e1fbc5fb80ef834e) (ReplayFast.packedGroup 6 0x17409f89ef005e041c2e085d90c5e015403b809f1632023c5e48227096a0302011c521054a075c55e866b0b6a04d452185bf155604346948bd08027012c0b280730042127401d40098036008c004806f00290026011800d004a0024025801302d6117c0054023801a01ac0208013004616ec2da85f314862aac04480090096100c5c0803502d603ec22e80210936032a011c0890012012c55c816b1702021a009c041001a00b4012806f002a004c03c805a8027002c0eb8023009605ac53987c10036004c02b402d810201bc01680870046012c00d830301e2018c02e80bd185216ec300808b04321f04008408b8116311c01084a9199a0042016c2f902ca325402583030059018e17c8009014a024a015c02b0b9e18d4031409b887e026c2708aff0c120d1c68e409b86962cc203dc4a50a1601ec5c48b14800b00046558004813300340384065880600aa01dcbab009900a6014802b0066019404b803a812b100c00a409381e2012a046c00b0113100c0084087880600d2042c4030075020e201802881030034035400187ee000203fc337000101f6209800080f70e5c0004075871e0002031cd2900c501c6012806b880600ca02ac2b300a9010601584030081003e127824d001d0196019802d82d600d2010c021080600b2031c5770099000e001838a80c3000c03f404b8006012a02fc00301c9017600182c8809b000c026405b8006033202bc00302350076001801c80a3000c40a404f80063512024c0030d29010600188cc807b000c496403b800620c201ac0030efd00ce00187d48063000c49a402d80062542015c003117900a60018952804b000c3f240218006261a00cc00310810056001878c8023000c43f400f80062012005c003111d001e0018988800b0fcc0004003800a03fc0014005800e001401883d90016000c007800501220a94443880114f2186c311802f0bbe03f2005c01b12e2000a003c00301fe00440038003001e00141ea83d1077e002c03d8019131611fc4b88029010a02044484011800e100c1d0800f000a21dc6cf8828800f000c07f8005002a231400884dd1002145400181d7148a18ac3bc856b06b2049c00340158006360400d4011800a25ec462880114f2186452180050a2a003c59a8081110d000e00d80150056038c0018025002a00ac0088405004100460168a790c3616dc00a802b0456000c007862b0dde12a46a68011182e059433a826f017a0e5c51e810b063602dc069402d877e000a015ca790c3616dc0018015001e00ac008816508060122015c003002a0024016802b080621ec0318b84805b09f400180150012100c015802d0eb22e1453c86210ada02c41118cb9198612a463988a2805b29e430c8a430c4215b428a875510c2218c6618ce9166a24dc10e822500c100ae53c861b0b6e0054027800e800700ac153862b080a000c5b380908057000c4f4809080070054004802b0596000c00a8c3701322fdc4468a45056e0ad43778a790c4215b42fc861b0bfa0b2c001827d0a2a32e45a984e10f0e1e24043844115ea15a4242402b802a002400a801102ca003c28a86750eb602b44464015803629e430c8a430c3617242db8015000a007c462800f001a014406440158036081c00a802b000a210a015c00f003629e430d85b70c32290c2e48050805300146928d1b132100560028774801f006c006801501fe00a43a3800f0fa600ac3e884ad1986291410c8223054e0774048402b801a003c3e9801501fe00a43a3849d01c6017c111809501be2eac0b281168053009400d8015001a003c3e98029080a104c67487d1005612a46a68b0b07da00541158d4d0022305c569810501fe00345af807115361b1409f87028057005400d80b500530034010801907b22d9c1c780330766000a010c105005605dc0084015801a001413c400f800a006c0048056800f020c0544005801e001401e807d00362e0423f800703ae005428a882f117614dc159861b0c32188c522862b0b9216fc2ef835910fa363c5568d51147e2b1409180be802b003c0028007002a202401e807d093e214c663808d116d005653c86230bbe18642df8a430c3617240078005007a01f400380151a6618ac254840508a600843fb8d51158a04d410c803b01d100860028007001e00546dd8515007a01f423f81d701262f4402d400f8806003c002801b0842001c20180410ff2146c29b861b0c3216dc2df806b001a1eb2002c02908060174051803d093e014c29a801f000a00a453c861b0b6e21f40168879054a00d4125825b04c2098c3d583fb04da02f400080b90dba00840624035804a21f40168879089614bc288803d054a127c0298a790c32290c29a83970a8e0e542b08065074e01d417980890952114c5e789d1039600d2044c03d18e20864108808880eb2bbc64b83f480cb112c297851107de2bbc2e28c3480b700343d54005807a017424f800502b6006a002c0290806028c02e803d093e014c0148a790c32290c310856d0c3617242db801b07f6000402d88bb054a00b445b852f089600144f880650382072c0e68ba509522bbc19b833514f601d43d98abd19a62be203ac25b1b0500160b28ab90f66096c0bc818b00090196202803d0166022202dc03d14f2188c2ef861914862e8c6a88ac500b62fda02ec029007a007c2018cf9054a)) (q (ReplayFast.packedGroup 4 0x112c157849f158a354410c8135001603b403e807500ce016403f8ac2800b00040108041001e00240018007007a00cc0088049006a0abc152849f008a15841fd8005026a00bc2ec862f158a34a410c804d0a5e112c00580db00fa01d407680590a22019c03f8bba80170074630851f13f900161578012800301040078003000200140198011006a0fec15782a50036002c009cad10cd6041c05c80bd13de0172005c2af026a00bc3178d29166a013428f80690061001620180018002012c00184ad013600f2000c041001e000c0008025001600f400a804f049e0a94252803f043203ac0214001800611fc020800f080600cc0088049006a00ac1fd8475020e129403d800517f60002007c0410006088c04c808d055e093c3e0804702ca05ac0108bc10095000e0048002800f0264004800f011a0144014800701220064290801b0842004c1528023002e08641138027038200b40108061021a04d46794027997e29cc2e585c9004e170c2ec8b19013a3542016c49f0c2e017c1d54017987a234c0398c6d00420704053804c8027005404b8017044618a400940298012020c0048099011a00b4042806504ce148420180350052005c0cd8039009600840e0849d00bd00b603280510012023404c800f01060214152801b07fe008c05c80bd0176) (q (ReplayFast.packedGroup 1 0xa9400280410006001c15783fd006e013400980110c5e036c0054011855e01c400985d90c5e0042009c49f054a1724017862d028607040368d8a8023) (ReplayFast.packedGroup 0 0x6c52d801f001a003c0028095011a00240008021008a158424f805300e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19449 : (runProg 6 (evenMask 217) (s19449,get4 s19449 0) p19449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h78 h79 h84 h92 h93 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R (R (R (R Z6562 u28 28) u52 52) u92 92) u116 116)
  have u125 := (R (R (R (R Z6564 u28 28) u52 52) u92 92) u116 116)
  have u35 := (R (R (R (R (R Z7752 u28 28) u52 52) u92 92) u99 99) u116 116)
  have u44 := (R (R (R (R (R Z7764 u28 28) u52 52) u92 92) u108 108) u116 116)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s19449 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5425 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1148 7),(R (R Z7578 u28 28) u92 92),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 (R u46 Z2362 46) 62),Z3806⟩,⟨⟨(R u7 Z335 7),(R (R Z5542 u93 93) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1363 u28 28),Z2735,Z4500⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z5673,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1726,(R u57 Z2946 57),Z4846⟩,⟨⟨(R u84 Z902 84),(R Z5780 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z2078 u102 102),Z3390,(R Z5268 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5454 u102 102) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1196,(R (R (R (R Z7757 u28 28) u52 52) u92 92) u116 116),Z1196,Z1196⟩,Z2454,Z3862⟩,⟨⟨(R u1 Z396 1),(R Z5573 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u126 Z1544 126),(R u126 Z2809 126),(R Z4579 u106 106)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5709 u102 102) u106 106),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,(R u44 Z1836 44),(R u63 (R u57 Z3031 57) 63),Z4871⟩,⟨⟨(R u84 Z947 84),Z5821,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u46 (R u44 Z2149 44) 46),Z3501,(R Z5316 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5471 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1225 84),(R u57 Z2518 57),Z4192⟩,⟨⟨(R u78 Z467 78),(R Z5609 u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,Z1584,Z2848,(R Z4788 u102 102)⟩,⟨⟨(R u78 Z798 78),(R Z5730 u102 102),(R u78 Z798 78),(R u78 Z798 78)⟩,Z1925,(R u126 Z3201 126),Z5195⟩,⟨⟨Z1023,(R (R Z6783 u28 28) u92 92),Z1023,Z1023⟩,(R u44 Z2246 44),Z3574,Z5356⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5517 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u121 Z1276 121),Z2596,(R (R Z4379 u93 93) u102 102)⟩,⟨⟨(R Z541 u79 79),(R Z5654 u102 102),(R Z541 u79 79),(R Z541 u79 79)⟩,Z1656,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4817 u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z5759 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2018 71),(R Z3315 u127 127),(R Z5231 u93 93)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R Z7007 u52 52) u116 116),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u44 Z2262 44),Z3620,(R Z5378 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5432 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1165 71),(R (R Z7643 u28 28) u92 92),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u63 Z2407 63),Z3827⟩,⟨⟨(R u71 Z361 71),(R (R Z5546 u93 93) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1389 u92 92),Z2746,(R Z4526 u102 102)⟩,⟨⟨(R Z621 u14 14),Z5678,(R Z621 u14 14),(R Z621 u14 14)⟩,(R (R Z1759 u102 102) u106 106),(R u121 Z2957 121),(R Z4852 u102 102)⟩,⟨⟨(R u84 Z906 84),(R Z5786 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,Z2083,Z3425,(R Z5273 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5458 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1203 u20 20),Z7775,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u46 (R u44 Z2465 44) 46),Z3875⟩,⟨⟨(R u65 Z418 65),Z5589,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1554,Z2825,Z4624⟩,⟨⟨(R u7 Z716 7),(R (R Z5713 u102 102) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z1868 u99 99) u108 108) u116 116),(R u121 Z3047 121),Z4879⟩,⟨⟨Z958,Z5840,Z958,Z958⟩,(R u44 (R u35 Z2194 35) 44),Z3522,(R Z5328 u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5484,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1232,(R u121 Z2542 121),Z4266⟩,⟨⟨(R u78 Z483 78),(R Z5613 u106 106),(R u78 Z483 78),(R u78 Z483 78)⟩,(R (R (R Z1605 u79 79) u93 93) u127 127),Z2857,(R Z4799 u93 93)⟩,⟨⟨Z804,(R Z5735 u102 102),Z804,Z804⟩,Z1931,(R u63 Z3231 63),Z5200⟩,⟨⟨Z1049,(R (R Z6861 u52 52) u116 116),Z1049,Z1049⟩,(R u44 Z2250 44),Z3591,(R Z5365 u102 102)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R Z5522 u93 93) u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,Z1296,(R Z2611 u122 122),(R Z4416 u93 93)⟩,⟨⟨Z547,(R Z5659 u102 102),Z547,Z547⟩,(R u1 Z1668 1),Z2907,(R Z4824 u93 93)⟩,⟨⟨Z881,(R Z5764 u106 106),Z881,Z881⟩,Z2042,Z3326,(R Z5237 u106 106)⟩,⟨⟨Z1114,(R (R Z7238 u28 28) u92 92),Z1114,Z1114⟩,Z2332,Z3752,Z5384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5437,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1172 71),(R (R Z7665 u52 52) u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2423,Z3833⟩,⟨⟨(R u71 Z365 71),(R Z5553 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1393,(R Z2766 u125 125),(R Z4546 u102 102)⟩,⟨⟨(R u78 Z681 78),Z5690,(R u78 Z681 78),(R u78 Z681 78)⟩,(R u35 Z1773 35),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4861 u106 106)⟩,⟨⟨Z910,Z5804,Z910,Z910⟩,(R u121 Z2123 121),Z3469,Z5283⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5462 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1213 84),(R (R Z7806 u52 52) u116 116),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2501 u108 108) u110 110),Z3883⟩,⟨⟨(R u65 Z427 65),(R Z5600 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1559,Z2829,Z4772⟩,⟨⟨(R u7 Z723 7),(R Z5719 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1893,(R u121 Z3060 121),Z4887⟩,⟨⟨(R u84 Z1002 84),Z5845,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R Z2237 u99 99) u108 108),Z3545,Z5340⟩⟩,⟨⟨⟨Z189,(R Z5509 u93 93),Z189,Z189⟩,(R u57 Z1244 57),(R u121 Z2550 121),Z4320⟩,⟨⟨Z503,Z5619,Z503,Z503⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2872 u127 127),Z4804⟩,⟨⟨(R u1 Z823 1),(R Z5748 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1981 7),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z5212 u106 106)⟩,⟨⟨(R Z1073 u93 93),Z6911,(R Z1073 u93 93),(R Z1073 u93 93)⟩,(R u44 Z2254 44),Z3610,(R Z5369 u102 102)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R Z5532 u93 93) u102 102) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1322,Z2657,(R Z4432 u106 106)⟩,⟨⟨(R u44 Z555 44),(R Z5664 u106 106),(R u44 Z555 44),(R u44 Z555 44)⟩,(R u65 Z1695 65),Z2924,Z4832⟩,⟨⟨(R Z887 u20 20),(R Z5769 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,Z2061,Z3341,(R Z5248 u106 106)⟩,⟨⟨Z1128,Z7267,Z1128,Z1128⟩,(R (R Z2342 u110 110) u125 125),Z3778,Z5394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5444 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,(R (R Z7736 u28 28) u92 92),Z1182,Z1182⟩,Z2438,Z3858⟩,⟨⟨(R u71 Z369 71),(R Z5562 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1472 u30 30) u61 61),(R Z2771 u125 125),(R Z4556 u106 106)⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5699,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,(R u44 (R u35 Z1820 35) 44),(R u57 Z3021 57),(R Z4865 u106 106)⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z5812,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u44 Z2138 44),Z3491,Z5292⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5467 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1220 84),(R (R Z7848 u52 52) u116 116),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2506 u108 108) u110 110),(R Z4010 u106 106)⟩,⟨⟨Z440,(R Z5604 u102 102),Z440,Z440⟩,(R u63 Z1566 63),(R u63 Z2836 63),Z4777⟩,⟨⟨(R Z780 u14 14),(R Z5726 u102 102),(R Z780 u14 14),(R Z780 u14 14)⟩,(R Z1919 u102 102),(R (R (R Z3118 u108 108) u116 116) u122 122),Z4896⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5864,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R Z2241 u99 99),Z3566,(R Z5352 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5513 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u57 Z1254 57),(R (R (R Z2581 u52 52) u54 54) u58 58),Z4340⟩,⟨⟨Z522,Z5628,Z522,Z522⟩,Z1652,(R Z2876 u127 127),Z4811⟩,⟨⟨(R u65 Z845 65),(R Z5755 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1997 7),(R u126 Z3303 126),(R (R Z5224 u93 93) u102 102)⟩,⟨⟨Z1077,(R (R Z6980 u52 52) u116 116),Z1077,Z1077⟩,(R u44 Z2258 44),Z3615,(R Z5374 u106 106)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5537 u93 93) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1339 u122 122),(R (R Z2663 u99 99) u116 116),(R Z4470 u102 102)⟩,⟨⟨Z583,(R Z5668 u106 106),Z583,Z583⟩,Z1712,(R Z2929 u116 116),(R Z4839 u106 106)⟩,⟨⟨Z895,(R Z5775 u106 106),Z895,Z895⟩,Z2074,Z3384,Z5256⟩,⟨⟨(R u7 Z1139 7),(R (R Z7510 u52 52) u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 (R u46 Z2351 46) 62),Z3789,(R (R Z5421 u93 93) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z5426 u93 93),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z7595 u28 28) u52 52) u92 92) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 (R u46 Z2365 46) 62),Z3823⟩,⟨⟨(R u7 Z342 7),(R (R Z5543 u93 93) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1364 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z4514 u102 102) u106 106)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z5674,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1729,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4847⟩,⟨⟨(R u84 Z903 84),(R Z5781 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z2079 u102 102),Z3412,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5455 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1197,(R (R (R (R Z7761 u28 28) u52 52) u92 92) u116 116),Z1197,Z1197⟩,(R u46 (R u44 Z2455 44) 46),Z3864⟩,⟨⟨(R u1 Z398 1),(R Z5577 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u126 (R u78 Z1545 78) 126),(R u126 Z2813 126),(R Z4582 u106 106)⟩,⟨⟨(R u7 Z707 7),(R (R Z5710 u102 102) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1857,(R u57 Z3033 57),Z4872⟩,⟨⟨(R u84 Z948 84),Z5824,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u44 Z2151 44),Z3505,(R Z5317 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5476,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1226 84),(R u121 Z2535 121),Z4239⟩,⟨⟨(R u78 Z472 78),(R Z5610 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,(R (R Z1600 u79 79) u93 93),Z2852,(R Z4789 u106 106)⟩,⟨⟨(R u78 Z799 78),(R Z5732 u102 102),(R u78 Z799 78),(R u78 Z799 78)⟩,(R u46 Z1926 46),(R u126 Z3203 126),Z5196⟩,⟨⟨Z1032,(R (R Z6839 u28 28) u92 92),Z1032,Z1032⟩,(R u44 Z2247 44),Z3575,Z5361⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5518 u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,(R u121 Z1277 121),(R (R Z2607 u116 116) u122 122),(R (R Z4383 u93 93) u106 106)⟩,⟨⟨Z543,(R Z5655 u102 102),Z543,Z543⟩,(R Z1657 u92 92),(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4818 u93 93)⟩,⟨⟨Z859,(R Z5761 u106 106),Z859,Z859⟩,(R u71 Z2019 71),Z3321,(R Z5232 u93 93)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z7128 u28 28) u92 92),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2295,Z3644,(R Z5379 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5433 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z7650 u28 28) u52 52) u92 92) u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u63 Z2413 63),Z3828⟩,⟨⟨(R u71 Z362 71),(R (R Z5547 u93 93) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1390 u92 92),Z2757,(R Z4527 u102 102)⟩,⟨⟨(R u78 Z632 78),Z5687,(R u78 Z632 78),(R u78 Z632 78)⟩,(R (R Z1760 u102 102) u106 106),(R u121 Z2961 121),(R Z4853 u102 102)⟩,⟨⟨Z907,Z5796,Z907,Z907⟩,(R u57 Z2086 57),Z3441,(R Z5274 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5459 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1205 u20 20),(R (R Z7785 u52 52) u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u46 (R u44 Z2467 44) 46),Z3880⟩,⟨⟨(R u65 Z421 65),Z5591,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1555,Z2826,Z4688⟩,⟨⟨(R u7 Z719 7),(R (R Z5714 u102 102) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R Z1869 u99 99) u108 108) u116 116),(R u121 Z3048 121),Z4883⟩,⟨⟨Z969,Z5841,Z969,Z969⟩,(R u44 Z2196 44),Z3524,(R (R Z5329 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5488,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1235,(R u121 Z2544 121),(R Z4271 u102 102)⟩,⟨⟨(R Z490 u106 106),(R Z5614 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,Z1606,Z2858,Z4800⟩,⟨⟨(R Z809 u79 79),(R Z5736 u102 102),(R Z809 u79 79),(R Z809 u79 79)⟩,(R u46 Z1935 46),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5208 u93 93)⟩,⟨⟨Z1053,(R (R Z6876 u52 52) u116 116),Z1053,Z1053⟩,(R u44 Z2251 44),Z3593,(R Z5366 u102 102)⟩⟩,⟨⟨⟨(R u7 (R Z317 u3 3) 7),(R Z5525 u93 93),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2612 u116 116) u122 122),Z4422⟩,⟨⟨Z548,(R Z5660 u102 102),Z548,Z548⟩,(R u35 (R u1 Z1672 1) 35),Z2912,Z4826⟩,⟨⟨Z882,(R Z5765 u106 106),Z882,Z882⟩,Z2044,Z3333,Z5239⟩,⟨⟨Z1124,(R (R Z7248 u28 28) u92 92),Z1124,Z1124⟩,Z2334,Z3756,Z5390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5438,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1174 71),(R (R Z7688 u28 28) u92 92),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2428,Z3835⟩,⟨⟨(R u71 Z366 71),(R Z5556 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1469 u30 30) u61 61),(R Z2767 u125 125),(R Z4547 u102 102)⟩,⟨⟨(R u78 Z684 78),Z5691,(R u78 Z684 78),(R u78 Z684 78)⟩,(R u35 (R Z1787 u3 3) 35),Z3018,(R Z4862 u106 106)⟩,⟨⟨Z915,Z5807,Z915,Z915⟩,(R u121 Z2125 121),Z3470,Z5285⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5464 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1215 84),(R (R Z7810 u52 52) u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R Z2502 u108 108) u110 110),Z3884⟩,⟨⟨(R u65 Z428 65),(R Z5601 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u63 Z1560 63),(R u63 Z2830 63),(R Z4774 u106 106)⟩,⟨⟨(R u7 Z725 7),(R Z5721 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1908,(R Z3069 u127 127),Z4890⟩,⟨⟨(R u84 Z1008 84),Z5847,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R Z2238 u108 108),Z3546,(R Z5341 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5510 u93 93) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u57 Z1248 57),(R u121 Z2551 121),Z4322⟩,⟨⟨Z512,Z5622,Z512,Z512⟩,Z1640,(R Z2873 u127 127),Z4805⟩,⟨⟨(R u1 Z828 1),(R Z5750 u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,(R u35 (R u7 Z1984 7) 35),(R u63 (R Z3237 u61 61) 63),Z5214⟩,⟨⟨(R Z1074 u93 93),Z6912,(R Z1074 u93 93),(R Z1074 u93 93)⟩,(R u44 Z2255 44),Z3611,(R Z5370 u102 102)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5534 u93 93) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2660 u99 99) u116 116),Z4440⟩,⟨⟨(R u44 Z564 44),(R Z5665 u106 106),(R u44 Z564 44),(R u44 Z564 44)⟩,(R u65 Z1703 65),(R Z2925 u116 116),Z4834⟩,⟨⟨(R u84 Z891 84),(R Z5770 u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,Z2062,Z3351,Z5249⟩,⟨⟨(R u7 Z1132 7),Z7278,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2344 u110 110) u125 125),Z3780,Z5401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5447,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1184,(R (R Z7738 u28 28) u92 92),Z1184,Z1184⟩,(R (R Z2451 u79 79) u127 127),Z3859⟩,⟨⟨(R u71 Z370 71),(R Z5563 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u126 Z1539 126),(R u126 Z2800 126),(R Z4560 u106 106)⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5702,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,(R u44 (R u35 Z1823 35) 44),(R u57 Z3022 57),(R Z4866 u106 106)⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z5814,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u44 Z2140 44),Z3495,Z5294⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5468 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1221 84),Z2507,Z4028⟩,⟨⟨Z450,(R Z5605 u102 102),Z450,Z450⟩,(R u63 Z1571 63),Z2838,Z4778⟩,⟨⟨(R u78 Z795 78),(R Z5727 u102 102),(R u78 Z795 78),(R u78 Z795 78)⟩,(R Z1920 u102 102),(R (R (R Z3120 u92 92) u108 108) u122 122),Z4898⟩,⟨⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5866,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,(R u44 Z2243 44),Z3568,(R Z5353 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5514 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u121 Z1265 121),(R (R (R Z2582 u52 52) u54 54) u58 58),Z4344⟩,⟨⟨Z529,Z5636,Z529,Z529⟩,(R Z1653 u92 92),(R Z2877 u127 127),(R Z4813 u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z5756 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2007 71),(R u126 Z3304 126),(R (R Z5225 u93 93) u106 106)⟩,⟨⟨Z1079,(R (R Z6990 u52 52) u116 116),Z1079,Z1079⟩,(R u44 Z2259 44),Z3616,(R Z5375 u106 106)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z5538 u93 93) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1340 u92 92) u122 122),(R (R Z2664 u99 99) u116 116),(R Z4474 u106 106)⟩,⟨⟨(R Z593 u92 92),(R Z5669 u106 106),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1720,(R Z2930 u116 116),Z4840⟩,⟨⟨Z897,(R Z5776 u106 106),Z897,Z897⟩,Z2075,Z3385,(R (R Z5258 u102 102) u106 106)⟩,⟨⟨(R u7 Z1141 7),(R (R Z7520 u52 52) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u62 (R u46 Z2354 46) 62),Z3801,(R Z5422 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5429 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1161 71),(R (R Z7633 u28 28) u92 92),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2401,Z3824⟩,⟨⟨(R u7 Z343 7),(R (R Z5544 u93 93) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1384,(R (R Z2741 u54 54) u61 61),(R (R Z4516 u102 102) u106 106)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z5676,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1741,(R u121 Z2955 121),(R (R Z4849 u102 102) u106 106)⟩,⟨⟨(R u84 Z904 84),(R Z5783 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z2080 u102 102),Z3413,(R Z5270 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5456 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1198,(R (R (R (R Z7768 u28 28) u52 52) u92 92) u116 116),Z1198,Z1198⟩,(R u46 Z2456 46),Z3866⟩,⟨⟨(R u1 Z402 1),(R Z5587 u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u126 (R u78 Z1546 78) 126),(R u126 Z2816 126),(R Z4583 u106 106)⟩,⟨⟨(R u7 Z710 7),(R (R Z5711 u102 102) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R Z1865 u99 99) u108 108) u116 116),(R u57 Z3034 57),Z4873⟩,⟨⟨(R u84 Z950 84),Z5825,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u46 Z2154 46),Z3519,Z5319⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5478,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1227 84),(R u121 Z2538 121),Z4248⟩,⟨⟨(R u78 Z478 78),(R Z5611 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,(R (R (R Z1602 u79 79) u93 93) u127 127),Z2854,Z4790⟩,⟨⟨(R u78 Z800 78),(R Z5733 u102 102),(R u78 Z800 78),(R u78 Z800 78)⟩,Z1928,(R u126 Z3208 126),(R Z5197 u102 102)⟩,⟨⟨Z1044,(R (R (R (R Z6846 u28 28) u52 52) u92 92) u116 116),Z1044,Z1044⟩,(R u44 Z2248 44),Z3579,(R (R Z5363 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z5519 u93 93),(R u78 Z287 78),(R u78 Z287 78)⟩,(R Z1282 u93 93),(R (R Z2608 u116 116) u122 122),(R (R Z4384 u93 93) u106 106)⟩,⟨⟨(R Z545 u79 79),(R Z5656 u102 102),(R Z545 u79 79),(R Z545 u79 79)⟩,(R Z1658 u92 92),(R (R Z2902 u54 54) u64 64),(R Z4819 u93 93)⟩,⟨⟨Z864,(R Z5762 u106 106),Z864,Z864⟩,(R u71 Z2023 71),Z3323,Z5235⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z7137,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u46 Z2297 46),Z3663,(R Z5380 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5434,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1169 71),(R (R Z7658 u52 52) u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u63 Z2418 63),Z3829⟩,⟨⟨(R u71 Z363 71),(R (R Z5548 u93 93) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1391 u92 92),Z2758,(R Z4528 u102 102)⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5688,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,(R (R Z1763 u102 102) u106 106),(R u121 Z2962 121),(R Z4857 u102 102)⟩,⟨⟨Z908,Z5800,Z908,Z908⟩,(R u57 Z2097 57),Z3443,(R Z5275 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5460 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1209 84),(R (R Z7789 u52 52) u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u46 Z2469 46),Z3881⟩,⟨⟨(R u65 Z422 65),Z5596,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1556,(R u63 Z2827 63),Z4716⟩,⟨⟨(R u7 Z720 7),(R (R Z5715 u102 102) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1870 u108 108) u116 116),(R u121 Z3058 121),Z4884⟩,⟨⟨(R u84 Z997 84),Z5843,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u44 (R u35 Z2198 35) 44),Z3528,(R (R Z5330 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5492,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u57 Z1239 57),(R u121 Z2547 121),(R Z4275 u106 106)⟩,⟨⟨Z493,(R Z5615 u106 106),Z493,Z493⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2863,(R Z4802 u102 102)⟩,⟨⟨(R u1 Z814 1),(R Z5741 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1937,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5209⟩,⟨⟨Z1056,(R (R Z6883 u52 52) u116 116),Z1056,Z1056⟩,(R u44 Z2252 44),Z3594,(R Z5367 u102 102)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5527 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2635 u52 52),(R Z4428 u102 102)⟩,⟨⟨(R u44 Z550 44),(R Z5661 u102 102),(R u44 Z550 44),(R u44 Z550 44)⟩,(R u65 Z1692 65),Z2913,(R Z4828 u106 106)⟩,⟨⟨Z884,(R Z5766 u106 106),Z884,Z884⟩,Z2046,Z3335,Z5243⟩,⟨⟨Z1126,(R (R (R (R Z7255 u28 28) u52 52) u92 92) u116 116),Z1126,Z1126⟩,Z2336,Z3775,Z5391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5441,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z7695 u28 28) u52 52) u92 92) u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2429,Z3839⟩,⟨⟨(R u71 Z367 71),(R Z5559 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1470 u30 30) u61 61),(R Z2769 u125 125),(R Z4548 u102 102)⟩,⟨⟨(R u78 Z689 78),Z5696,(R u78 Z689 78),(R u78 Z689 78)⟩,Z1818,(R u63 (R u57 Z3019 57) 63),(R Z4863 u106 106)⟩,⟨⟨Z917,Z5809,Z917,Z917⟩,(R u121 Z2126 121),Z3471,Z5288⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5465 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1217,Z7811,Z1217,Z1217⟩,(R (R Z2503 u108 108) u110 110),Z3886⟩,⟨⟨(R u65 Z431 65),(R Z5602 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u63 Z1562 63),(R u63 Z2833 63),Z4775⟩,⟨⟨Z758,(R Z5723 u102 102),Z758,Z758⟩,Z1911,Z3071,Z4891⟩,⟨⟨(R (R u84 Z1017 84) u92 92),Z5848,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R (R Z2239 u99 99) u108 108),Z3563,(R Z5342 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5511 u93 93) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u57 Z1250 57),Z2556,(R Z4328 u102 102)⟩,⟨⟨(R Z515 u3 3),Z5623,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1641,Z2874,Z4806⟩,⟨⟨(R u65 Z840 65),(R Z5753 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1986 7),(R u126 Z3301 126),(R Z5222 u93 93)⟩,⟨⟨(R Z1075 u93 93),(R (R Z6957 u52 52) u116 116),(R Z1075 u93 93),(R Z1075 u93 93)⟩,(R u44 Z2256 44),Z3613,(R Z5371 u102 102)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5535 u93 93) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R Z1337 u92 92) u122 122),(R Z2661 u116 116),Z4444⟩,⟨⟨Z573,(R Z5666 u106 106),Z573,Z573⟩,(R u65 Z1704 65),(R Z2926 u116 116),Z4836⟩,⟨⟨(R u84 Z892 84),(R Z5771 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,Z2064,Z3372,Z5251⟩,⟨⟨(R u7 Z1135 7),(R (R (R (R Z7451 u28 28) u52 52) u92 92) u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2345 u110 110) u125 125),Z3783,(R Z5419 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5448,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1186,(R (R (R (R Z7739 u28 28) u52 52) u92 92) u116 116),Z1186,Z1186⟩,(R (R Z2452 u79 79) u127 127),Z3860⟩,⟨⟨(R u1 Z389 1),(R Z5566 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u126 Z1541 126),(R u126 Z2803 126),(R Z4562 u106 106)⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5703,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,(R u35 Z1825 35),(R u63 (R u57 Z3029 57) 63),Z4869⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z5817,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u46 Z2141 46),Z3498,Z5296⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5469 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1222,(R u57 Z2509 57),Z4035⟩,⟨⟨Z456,(R Z5606 u102 102),Z456,Z456⟩,(R u63 Z1572 63),(R u63 Z2839 63),Z4779⟩,⟨⟨(R u78 Z796 78),(R Z5728 u102 102),(R u78 Z796 78),(R u78 Z796 78)⟩,(R Z1921 u102 102),(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),Z4899⟩,⟨⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5869,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,(R u44 Z2244 44),Z3570,Z5354⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5515 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u121 Z1270 121),(R (R Z2585 u54 54) u58 58),Z4364⟩,⟨⟨Z535,Z5640,Z535,Z535⟩,(R Z1654 u92 92),Z2878,(R (R Z4815 u93 93) u102 102)⟩,⟨⟨(R u65 Z849 65),(R Z5757 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2012 71),(R u126 Z3305 126),(R Z5227 u93 93)⟩,⟨⟨Z1082,(R (R Z6992 u28 28) u92 92),Z1082,Z1082⟩,(R u44 Z2260 44),Z3617,(R Z5376 u106 106)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5539 u93 93) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1341,(R Z2665 u99 99),Z4486⟩,⟨⟨(R Z594 u108 108),(R Z5670 u106 106),(R Z594 u108 108),(R Z594 u108 108)⟩,Z1723,(R u57 Z2939 57),Z4842⟩,⟨⟨Z899,(R Z5777 u106 106),Z899,Z899⟩,Z2076,Z3386,(R Z5261 u102 102)⟩,⟨⟨(R u7 Z1145 7),(R (R Z7522 u28 28) u92 92),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 (R u46 Z2356 46) 62),Z3803,(R Z5423 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5431,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1163 71),(R (R Z7641 u52 52) u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u63 Z2404 63),Z3826⟩,⟨⟨(R u7 Z344 7),(R (R Z5545 u93 93) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1388 u92 92),(R (R Z2744 u54 54) u61 61),(R Z4524 u102 102)⟩,⟨⟨Z599,Z5677,Z599,Z599⟩,Z1754,(R u121 Z2956 121),(R Z4850 u102 102)⟩,⟨⟨(R u84 Z905 84),(R Z5784 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z2082 u102 102),Z3417,(R Z5272 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5457 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1202,(R (R Z7774 u52 52) u116 116),Z1202,Z1202⟩,(R u44 Z2461 44),Z3868⟩,⟨⟨(R u65 Z415 65),(R Z5588 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1553,(R Z2821 u102 102),Z4596⟩,⟨⟨(R u7 Z714 7),(R (R Z5712 u102 102) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1867 u99 99) u116 116),(R u121 Z3046 121),Z4874⟩,⟨⟨(R u84 Z952 84),Z5839,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2189,Z3521,(R Z5327 u93 93)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5479,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1228,(R u121 Z2541 121),(R Z4260 u93 93)⟩,⟨⟨Z480,(R Z5612 u106 106),Z480,Z480⟩,(R (R (R Z1603 u79 79) u93 93) u127 127),Z2855,Z4794⟩,⟨⟨Z803,(R Z5734 u102 102),Z803,Z803⟩,(R u46 Z1929 46),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z5198 u106 106)⟩,⟨⟨Z1046,Z6858,Z1046,Z1046⟩,(R u44 Z2249 44),Z3589,(R Z5364 u102 102)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R (R Z5521 u93 93) u102 102),(R u78 Z290 78),(R u78 Z290 78)⟩,Z1288,(R (R Z2610 u116 116) u122 122),(R Z4396 u93 93)⟩,⟨⟨Z546,(R Z5657 u102 102),Z546,Z546⟩,(R u1 Z1666 1),(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4820 u93 93)⟩,⟨⟨Z873,(R Z5763 u106 106),Z873,Z873⟩,Z2030,Z3325,(R Z5236 u102 102)⟩,⟨⟨Z1103,(R (R Z7192 u28 28) u92 92),Z1103,Z1103⟩,(R u46 Z2299 46),Z3670,Z5383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5436,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1171 71),Z7659,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u63 Z2420 63),Z3830⟩,⟨⟨(R u71 Z364 71),(R (R Z5549 u93 93) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1392 u92 92),Z2761,(R Z4543 u102 102)⟩,⟨⟨(R u78 Z679 78),Z5689,(R u78 Z679 78),(R u78 Z679 78)⟩,(R (R Z1764 u102 102) u106 106),(R u121 Z2963 121),(R Z4859 u106 106)⟩,⟨⟨Z909,Z5803,Z909,Z909⟩,(R u121 Z2121 121),Z3446,Z5278⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5461 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1210,(R (R Z7796 u52 52) u116 116),Z1210,Z1210⟩,Z2489,Z3882⟩,⟨⟨(R u65 Z424 65),(R (R Z5598 u102 102) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u63 Z1557 63),Z2828,Z4771⟩,⟨⟨(R u7 Z722 7),(R Z5718 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1871,(R u121 Z3059 121),Z4886⟩,⟨⟨(R u84 Z999 84),Z5844,(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R Z2236 u99 99) u108 108),Z3530,(R Z5332 u93 93)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5500,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u57 Z1242 57),(R u121 Z2548 121),(R Z4316 u93 93)⟩,⟨⟨Z496,Z5618,Z496,Z496⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2864,(R Z4803 u106 106)⟩,⟨⟨(R u1 Z817 1),(R Z5745 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u46 Z1939 46),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5211 u102 102)⟩,⟨⟨(R Z1070 u93 93),Z6909,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u44 Z2253 44),Z3596,(R Z5368 u102 102)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5530 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2652,(R Z4431 u106 106)⟩,⟨⟨(R u44 Z553 44),(R Z5663 u106 106),(R u44 Z553 44),(R u44 Z553 44)⟩,(R u65 Z1694 65),Z2914,Z4829⟩,⟨⟨(R Z885 u20 20),(R Z5768 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,Z2047,Z3339,(R Z5247 u102 102)⟩,⟨⟨Z1127,Z7266,Z1127,Z1127⟩,Z2339,Z3776,Z5392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5443 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1177,(R (R Z7703 u52 52) u116 116),Z1177,Z1177⟩,Z2432,Z3854⟩,⟨⟨(R u71 Z368 71),(R Z5560 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1471 u30 30) u61 61),(R Z2770 u125 125),(R Z4554 u106 106)⟩,⟨⟨(R u78 Z690 78),Z5698,(R u78 Z690 78),(R u78 Z690 78)⟩,(R u35 Z1819 35),(R u57 Z3020 57),(R Z4864 u106 106)⟩,⟨⟨Z935,Z5811,Z935,Z935⟩,(R u121 Z2128 121),Z3472,Z5289⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5466 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1219 84),(R (R Z7817 u52 52) u116 116),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z2504 u110 110),(R Z4006 u102 102)⟩,⟨⟨Z436,(R Z5603 u102 102),Z436,Z436⟩,(R u63 Z1563 63),(R u63 Z2834 63),Z4776⟩,⟨⟨(R Z779 u14 14),(R Z5725 u102 102),(R Z779 u14 14),(R Z779 u14 14)⟩,Z1914,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4892⟩,⟨⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5850,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,(R (R Z2240 u99 99) u108 108),Z3564,Z5344⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5512 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u57 Z1251 57),Z2560,(R Z4332 u106 106)⟩,⟨⟨(R Z518 u3 3),Z5626,(R Z518 u3 3),(R Z518 u3 3)⟩,Z1646,(R Z2875 u127 127),Z4809⟩,⟨⟨(R u65 Z843 65),(R Z5754 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u35 (R u7 Z1990 7) 35),(R u126 Z3302 126),(R Z5223 u93 93)⟩,⟨⟨Z1076,(R (R Z6972 u28 28) u92 92),Z1076,Z1076⟩,(R u44 Z2257 44),Z3614,(R Z5373 u106 106)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5536 u93 93) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2662 u99 99) u116 116),Z4464⟩,⟨⟨Z577,(R Z5667 u106 106),Z577,Z577⟩,(R Z1706 u99 99),(R Z2927 u116 116),(R Z4838 u102 102)⟩,⟨⟨(R u84 Z894 84),(R Z5772 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,Z2073,Z3382,Z5253⟩,⟨⟨(R u7 Z1137 7),(R (R Z7502 u28 28) u92 92),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2346 u110 110) u125 125),Z3784,(R (R Z5420 u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5452,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1191,(R (R Z7740 u28 28) u92 92),Z1191,Z1191⟩,(R (R Z2453 u79 79) u127 127),Z3861⟩,⟨⟨(R u1 Z392 1),(R Z5570 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u126 (R u78 Z1542 78) 126),(R u126 Z2807 126),(R Z4564 u106 106)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5708 u102 102) u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,(R u44 (R u35 Z1827 35) 44),(R u63 (R u57 Z3030 57) 63),Z4870⟩,⟨⟨(R u84 Z945 84),Z5819,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u46 (R u44 Z2147 44) 46),Z3500,Z5299⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5470 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1223,(R u57 Z2512 57),Z4036⟩,⟨⟨(R Z462 u14 14),(R Z5608 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1574,(R u63 Z2840 63),Z4782⟩,⟨⟨(R u78 Z797 78),(R Z5729 u102 102),(R u78 Z797 78),(R u78 Z797 78)⟩,(R Z1922 u102 102),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),Z4901⟩,⟨⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R Z6754 u28 28) u92 92),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,(R u44 Z2245 44),Z3572,Z5355⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5516 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u121 Z1271 121),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4372 u93 93)⟩,⟨⟨(R Z540 u79 79),(R (R Z5653 u102 102) u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,(R Z1655 u92 92),Z2888,(R (R Z4816 u93 93) u106 106)⟩,⟨⟨(R u65 Z854 65),(R Z5758 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2013 71),(R u126 Z3306 126),(R Z5230 u93 93)⟩,⟨⟨Z1088,(R (R (R (R Z6999 u28 28) u52 52) u92 92) u116 116),Z1088,Z1088⟩,(R u44 Z2261 44),Z3619,(R Z5377 u106 106)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5540 u93 93) u102 102),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,Z1358,Z2719,Z4492⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z5672,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1724,(R u57 Z2941 57),Z4845⟩,⟨⟨(R u84 Z901 84),(R Z5779 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z2077 u102 102),Z3388,(R Z5266 u102 102)⟩,⟨⟨(R u7 Z1146 7),(R (R Z7566 u52 52) u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 (R u46 Z2360 46) 62),Z3805,(R Z5424 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19449 ok19449)
