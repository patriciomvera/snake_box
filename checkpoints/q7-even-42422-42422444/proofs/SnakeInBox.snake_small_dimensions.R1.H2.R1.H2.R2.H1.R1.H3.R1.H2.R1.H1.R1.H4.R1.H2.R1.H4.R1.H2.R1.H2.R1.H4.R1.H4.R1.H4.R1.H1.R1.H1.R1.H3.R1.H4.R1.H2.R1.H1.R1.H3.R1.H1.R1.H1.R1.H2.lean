import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s31729 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126452897759334) (lf 155653) (lf 155653)) (node (lf 3959857203) (lf 136351925076026) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 137999044821018) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141304358887615) (lf 7969714097152671875092) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1695903) (lf 117654858416156) (lf 1695903) (lf 1695903)) (node (lf 1564735) (lf 13422641224) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 138001460478000) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 765694403246637078) (lf 3227941) (lf 3227941))) (node (node (lf 1261056276323024904) (lf 9371909854331165917228) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 55530236715013) (lf 1144034160576118874) (lf 55530236715013) (lf 55530236715013)) (node (lf 1974501) (lf 972854491231649800) (lf 1974501) (lf 1974501)) (node (lf 3178845) (lf 7674728344649111994430) (lf 3178845) (lf 3178845))) (node (node (lf 2617548835) (lf 837769593363054646) (lf 2617548835) (lf 2617548835)) (node (lf 14027366541) (lf 1130496974353940492) (lf 14027366541) (lf 14027366541)) (node (lf 2007267) (lf 1071964470836232200) (lf 2007267) (lf 2007267)) (lf 819749699509993516))) (node (node (node (lf 1204363) (lf 1116987273641295900) (lf 1204363) (lf 1204363)) (node (lf 169328347856932) (lf 9150620990736868098106) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510288983) (lf 134700912590880) (lf 6510288983) (lf 6510288983)) (node (lf 9482770504547611443392) (lf 972858889278373908) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 12013707411) (lf 1117024657037197340) (lf 12013707411) (lf 12013707411)) (node (lf 106115691405487) (lf 123159664394326) (lf 106115691405487) (lf 106115691405487)) (node (lf 140752589553824) (lf 1130514569895690302) (lf 140752589553824) (lf 140752589553824)) (node (lf 3244337) (lf 972862188216320026) (lf 3244337) (lf 3244337))) (node (node (lf 981886983952621706) (lf 9371981911925203976236) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12027736550504451858498) (lf 9150666050922397696102) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1974509) (lf 693636807732150280) (lf 1974509) (lf 1974509)) (node (lf 3359083) (lf 936859779476357194) (lf 3359083) (lf 3359083))) (node (node (lf 10773348923200854310916) (lf 9371846809433940754486) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6375989319) (lf 134700106809364) (lf 6375989319) (lf 6375989319)) (node (lf 2007221) (lf 666609713215078412) (lf 2007221) (lf 2007221)) (lf 981884783385329718))) (node (node (node (lf 10000375941) (lf 963870381587218460) (lf 10000375941) (lf 10000375941)) (node (lf 12282388631) (lf 126456722931776) (lf 12282388631) (lf 12282388631)) (node (lf 1794139) (lf 134704670638116) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 7453367392674450538516) (lf 3383707) (lf 3383707))) (node (node (lf 12080816274) (lf 9371765739143089799212) (lf 12080816274) (lf 12080816274)) (node (lf 9371810785588751483038) (lf 15033253984) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 55531981545509) (lf 1130514570432561222) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244351) (lf 130849265991716) (lf 3244351) (lf 3244351))) (node (node (lf 4228128799) (lf 8043618184630142189620) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964745) (lf 16844619784) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584177088541573198) (lf 87963480621064) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3359091)) (node (node (lf 6862972516324592599178) (lf 981884781439172662) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448521) (lf 1130491477466808342) (lf 14027448521) (lf 14027448521)) (node (lf 17114783927) (lf 7674521151578461880332) (lf 17114783927) (lf 17114783927)) (lf 105562445267008))) (node (node (node (lf 11611021453) (lf 1080969471201902620) (lf 11611021453) (lf 11611021453)) (node (lf 105016045559963) (lf 9150611986836148224064) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034775) (lf 138003205521446) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277077) (lf 720658406301761558) (lf 3277077) (lf 3277077))) (node (node (lf 963857191810515078) (lf 9371810775139363586092) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 5033730115) (lf 136355548954736) (lf 5033730115) (lf 5033730115)) (node (lf 16040911047) (lf 138002668699728) (lf 16040911047) (lf 16040911047)) (node (lf 3342663) (lf 936857579513495590) (lf 3342663) (lf 3342663))) (node (node (lf 53328528793629) (lf 131953475846196) (lf 53328528793629) (lf 53328528793629)) (node (lf 1663051) (lf 138002668584968) (lf 1663051) (lf 1663051)) (node (lf 202317723713584) (lf 118753161691144) (lf 202317723713584) (lf 202317723713584)) (lf 3383707)) (node (node (lf 129753983303820) (lf 7379562422871689527354) (lf 129753983303820) (lf 129753983303820)) (node (lf 5839151171) (lf 1103500666028621846) (lf 5839151171) (lf 5839151171)) (node (lf 2056429) (lf 7305586274501646270484) (lf 2056429) (lf 2056429)) (lf 15033491552)))) (node (node (node (node (lf 548883) (lf 139647305891946) (lf 548883) (lf 548883)) (node (lf 3691405347) (lf 8265123232001670463546) (lf 3691405347) (lf 3691405347)) (node (lf 119311441649815) (lf 134700912132128) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153061709118554302) (lf 81367081975828) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 14026940557) (lf 1080983764853276700) (lf 14026940557) (lf 14026940557)) (node (lf 35738356211743) (lf 8265123239698251857992) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332689952801) (lf 138001997414448) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 7305766419586253045782) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 9150566939844758159404) (lf 50031738724379) (lf 50031738724379)) (node (lf 15369576645) (lf 9150612004428334268512) (lf 15369576645) (lf 15369576645)) (node (lf 16712081609) (lf 720657306387382280) (lf 16712081609) (lf 16712081609)) (node (lf 3342687) (lf 7969885257028256448574) (lf 3342687) (lf 3342687))) (node (node (lf 12013887651) (lf 105565330604086) (lf 12013887651) (lf 12013887651)) (node (lf 114362766885004) (lf 1103489670241091596) (lf 114362766885004) (lf 114362766885004)) (node (lf 2023651) (lf 108857959956488) (lf 2023651) (lf 2023651)) (lf 963864887586111532))) (node (node (node (lf 1597603) (lf 864790088797028380) (lf 1597603) (lf 1597603)) (node (lf 12148170901) (lf 1144016568390074426) (lf 12148170901) (lf 12148170901)) (node (lf 66526963769417) (lf 16844636196) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 7231889370199221420052) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 6862999537914772619308) (lf 14161207443) (lf 14161207443)) (node (lf 140200686117039) (lf 131955757547606) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181475939) (lf 138001460740158) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 972865486348140576) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236557) (lf 9150666019036560490540) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023044291) (lf 1144050653250650218) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941677) (lf 82466593488904) (lf 1941677) (lf 1941677)) (lf 3539307)) (node (node (lf 161631833481250) (lf 125356540198966) (lf 161631833481250) (lf 161631833481250)) (node (lf 14027448519) (lf 137998641790996) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 7231790286609372577804) (lf 8121147479) (lf 8121147479)) (lf 1080963975456096310))) (node (node (node (lf 1237127) (lf 1116992771199516700) (lf 1237127) (lf 1237127)) (node (lf 1499317) (lf 139650862661696) (lf 1499317) (lf 1499317)) (node (lf 6107586587) (lf 138000118136870) (lf 6107586587) (lf 6107586587)) (node (lf 3293449) (lf 7674737328758622568468) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 8043618180232095678508) (lf 1237015) (lf 1237015)) (node (lf 35738356162593) (lf 126459138850916) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676933) (lf 134703462727750) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 891820483057057828) (lf 3375425) (lf 3375425))) (node (node (lf 6375596059) (lf 105565196386356) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852041) (lf 138000118136840) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203907735727) (lf 909815090625380360) (lf 140203907735727) (lf 140203907735727)) (lf 3252619)) (node (node (lf 837765199679471754) (lf 9150593966940080570422) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 132506252353743) (lf 137998775926806) (lf 132506252353743) (lf 132506252353743)) (node (lf 2039929) (lf 7969849200743446724620) (lf 2039929) (lf 2039929)) (lf 13422911560))) (node (node (node (lf 18120032286) (lf 981894675969933340) (lf 18120032286) (lf 18120032286)) (node (lf 105015911211163) (lf 9150620994035402981440) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938767) (lf 134701583302698) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408153) (lf 7305631311597431685142) (lf 3408153) (lf 3408153))) (node (node (lf 2214780949) (lf 9371846803936382615596) (lf 2214780949) (lf 2214780949)) (node (lf 6644359235) (lf 1035945569153761366) (lf 6644359235) (lf 6644359235)) (node (lf 1108016365720846534) (lf 1103512765085892696) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3195211) (lf 972891874627551270) (lf 3195211) (lf 3195211))) (node (node (lf 53330676293661) (lf 9371927873127721943092) (lf 53330676293661) (lf 53330676293661)) (node (lf 1486246157188972619) (lf 16845094920) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16175194321) (lf 108856349163528) (lf 16175194321) (lf 16175194321)) (lf 3506559)) (node (node (lf 12819226795) (lf 864793390150582330) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 1130491477735243802) (lf 14430134467) (lf 14430134467)) (node (lf 2105533) (lf 675621314274443284) (lf 2105533) (lf 2105533)) (lf 1106026)))) (node (node (node (node (lf 1138821) (lf 864785690750451740) (lf 1138821) (lf 1138821)) (node (lf 12148170915) (lf 9150566947541339553850) (lf 12148170915) (lf 12148170915)) (node (lf 972895731106496662) (lf 137999447097376) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249067233) (lf 972858889278357524) (lf 17249067233) (lf 17249067233))) (node (node (lf 1543675923) (lf 1035953265466703900) (lf 1543675923) (lf 1543675923)) (node (lf 69823216705591) (lf 1035937872572366920) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738332016672) (lf 134704670638128) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195179) (lf 7969876227838769135638) (lf 3195179) (lf 3195179))) (node (node (lf 10404368998033204142098) (lf 9150593961442522431532) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1630279) (lf 8855473108646722584676) (lf 1630279) (lf 1630279)) (node (lf 1117024664420122824) (lf 855765297221763080) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3391845) (lf 7969885260326791331908) (lf 3391845) (lf 3391845))) (node (node (lf 55528357404707) (lf 8412580088802280210486) (lf 55528357404707) (lf 55528357404707)) (node (lf 1695823) (lf 1130514566540247052) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 972891874627551240) (lf 2056403) (lf 2056403)) (lf 94567328989228))) (node (node (node (lf 2483101701) (lf 1035926877187244060) (lf 2483101701) (lf 2483101701)) (node (lf 30239992635415) (lf 109964048269376) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509769) (lf 138001460477988) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293443) (lf 936830091722620948) (lf 3293443) (lf 3293443))) (node (node (lf 1946329107) (lf 8855247897879028072492) (lf 1946329107) (lf 1946329107)) (node (lf 140200551866551) (lf 125358956118106) (lf 140200551866551) (lf 140200551866551)) (node (lf 7181459523) (lf 1103496271069052996) (lf 7181459523) (lf 7181459523)) (node (lf 3424567) (lf 8781505950983259668512) (lf 3424567) (lf 3424567))) (node (node (lf 18143888187405) (lf 7379517383576880857140) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466157489772093574) (lf 134700106678280) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129856929871) (lf 936831191234035720) (lf 62129856929871) (lf 62129856929871)) (lf 3309935)) (node (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 1130514567077117972) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 7969660049559096819724) (lf 8523800631) (lf 8523800631)) (lf 981886982677020730))) (node (node (node (lf 1155211) (lf 981886979388424220) (lf 1155211) (lf 1155211)) (node (lf 2039989) (lf 9150548936441364922432) (lf 2039989) (lf 2039989)) (node (lf 137453652033738) (lf 134703328296998) (lf 137453652033738) (lf 137453652033738)) (node (lf 3244301) (lf 7674755343157132083220) (lf 3244301) (lf 3244301))) (node (node (lf 5838725143) (lf 9150422824656682041388) (lf 5838725143) (lf 5838725143)) (node (lf 175926222913568) (lf 139653278580836) (lf 175926222913568) (lf 175926222913568)) (node (lf 65428391780391) (lf 1130517869235929162) (lf 65428391780391) (lf 65428391780391)) (node (lf 3522881) (lf 972886377069330468) (lf 3522881) (lf 3522881))) (node (node (lf 10805829787) (lf 109963242962996) (lf 10805829787) (lf 10805829787)) (node (lf 119310502125765) (lf 138001460477960) (lf 119310502125765) (lf 119310502125765)) (node (lf 1144046262788341934) (lf 93461307228168) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3449251)) (node (node (lf 24741897609229) (lf 1035927976967716918) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079633) (lf 1130507970141470742) (lf 16175079633) (lf 16175079633)) (node (lf 25233924184) (lf 7969885229540465754124) (lf 25233924184) (lf 25233924184)) (lf 1026930675263766600))) (node (node (node (lf 1695889) (lf 15033171996) (lf 1695889) (lf 1695889)) (node (lf 9224218816401005428890) (lf 9150666030031676768320) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451359) (lf 1130512369530224682) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195163) (lf 765694402843934742) (lf 3195163) (lf 3195163))) (node (node (lf 5972959255) (lf 125355869110316) (lf 5972959255) (lf 5972959255)) (node (lf 14161584323) (lf 9150593986731289870426) (lf 14161584323) (lf 14161584323)) (node (lf 16712081639) (lf 666609712007053320) (lf 16712081639) (lf 16712081639)) (node (lf 3342667) (lf 972881979022753840) (lf 3342667) (lf 3342667))) (node (node (lf 123708011454609) (lf 1144013269855191092) (lf 123708011454609) (lf 123708011454609)) (node (lf 981897982089117834) (lf 1130484879725854732) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974947) (lf 891817184522125320) (lf 974947) (lf 974947)) (lf 1105948)) (node (node (lf 62126769446957) (lf 109963645616186) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 134700509560858) (lf 1761367) (lf 1761367)) (node (lf 1153058959936815292) (lf 7969687075554907602964) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 981902375571374166)))) (node (node (node (node (lf 1138823) (lf 981879282806915100) (lf 1138823) (lf 1138823)) (node (lf 12282388627) (lf 9371954898024021098554) (lf 12282388627) (lf 12282388627)) (node (lf 1108003719927611542) (lf 1103490771094913056) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249018049) (lf 882786895388786708) (lf 17249018049) (lf 17249018049))) (node (node (lf 3422773267) (lf 1117019159478976540) (lf 3422773267) (lf 3422773267)) (node (lf 11732696719620923932702) (lf 1144024264971468872) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 141302345375905) (lf 1103489673596534846) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440941) (lf 7969930271034297679894) (lf 3440941) (lf 3440941))) (node (node (lf 120409073901723) (lf 9150611975841031946284) (lf 120409073901723) (lf 120409073901723)) (node (lf 56630687883331) (lf 9372063007504822370404) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630363545429098538) (lf 936830091722391560) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359079) (lf 909835982688829510) (lf 3359079) (lf 3359079))) (node (node (lf 55528357404677) (lf 109963377180726) (lf 55528357404677) (lf 55528357404677)) (node (lf 7449747535) (lf 1103512759985618956) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 5534689831825006821388) (lf 1728691) (lf 1728691)) (lf 1116991672695062580))) (node (node (node (lf 4630618117) (lf 837769590141796380) (lf 4630618117) (lf 4630618117)) (node (lf 11437512784544503578662) (lf 117660629778496) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123159866687688) (lf 138001997414436) (lf 123159866687688) (lf 123159866687688)) (node (lf 3449251) (lf 7305766418486741418004) (lf 3449251) (lf 3449251))) (node (node (lf 3557007381) (lf 100067101294636) (lf 3557007381) (lf 3557007381)) (node (lf 140200551833759) (lf 136354072559706) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007363) (lf 138001863393348) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 7674737335355692335136) (lf 3440955) (lf 3440955))) (node (node (lf 10477894764999764770828) (lf 819754095341912116) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 48933166964805) (lf 137999044263944) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076833871) (lf 720660604922314760) (lf 61030076833871) (lf 61030076833871)) (lf 3441009)) (node (node (lf 1342130966025822242) (lf 8486466144289054965814) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1513262256791076936) (lf 137998642167828) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17114800375) (lf 675616912335618060) (lf 17114800375) (lf 17114800375)) (lf 900825487650652224))) (node (node (node (lf 1155085) (lf 1144016568389681180) (lf 1155085) (lf 1155085)) (node (lf 34638576050203) (lf 9371927879724791709760) (lf 34638576050203) (lf 34638576050203)) (node (lf 794715) (lf 138002265882662) (lf 794715) (lf 794715)) (node (lf 3244303) (lf 972858889681436692) (lf 3244303) (lf 3244303))) (node (node (lf 100615985488019) (lf 8412580083304722071596) (lf 100615985488019) (lf 100615985488019)) (node (lf 17248559265) (lf 139653412798566) (lf 17248559265) (lf 17248559265)) (node (lf 13208400238163494748198) (lf 1103512764146368586) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3227973) (lf 1071961172301299750) (lf 3227973) (lf 3227973))) (node (node (lf 12819095707) (lf 123157382692916) (lf 12819095707) (lf 12819095707)) (node (lf 14564270279) (lf 138001997414408) (lf 14564270279) (lf 14564270279)) (node (lf 1144045712428351662) (lf 114354578292744) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3187075)) (node (node (lf 103915460059277) (lf 1144014369366818870) (lf 103915460059277) (lf 103915460059277)) (node (lf 132506252353681) (lf 1130512368188047382) (lf 132506252353681) (lf 132506252353681)) (node (lf 2089211) (lf 675621310516346900) (lf 2089211) (lf 2089211)) (lf 1117002667811340360))) (node (node (node (lf 1302663) (lf 16107044892) (lf 1302663) (lf 1302663)) (node (lf 12685107373) (lf 119860189937736) (lf 12685107373) (lf 12685107373)) (node (lf 105785658228184424664186910) (lf 1130522265135022122) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3391773) (lf 972859988789985302) (lf 3391773) (lf 3391773))) (node (node (lf 5972860937) (lf 136350985551916) (lf 5972860937) (lf 5972860937)) (node (lf 15235342531) (lf 8855473103149164445786) (lf 15235342531) (lf 15235342531)) (node (lf 2040039) (lf 76968364179464) (lf 2040039) (lf 2040039)) (node (lf 3277139) (lf 936857579513495600) (lf 3277139) (lf 3277139))) (node (node (lf 1008911880453079184) (lf 7896044233139708969014) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15906463941) (lf 1130491476795719692) (lf 15906463941) (lf 15906463941)) (node (lf 679987) (lf 891820483057057800) (lf 679987) (lf 679987)) (lf 126452897726492)) (node (node (lf 1369155863667154988) (lf 125356808634426) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 52232641470487) (lf 1130512368456482842) (lf 52232641470487) (lf 52232641470487)) (node (lf 1720444884563640414) (lf 720657307461222420) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1117010364392734806))))) (node (node (node (node (node (lf 286725) (lf 1080990363466727526) (lf 286725) (lf 286725)) (node (lf 3557187619) (lf 139650460008506) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 1130534358689366042) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153061709118619886) (lf 720657310548230164) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1695919) (lf 1026940568519524380) (lf 1695919) (lf 1695919)) (node (lf 35738356244535) (lf 131954818023496) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338129) (lf 134703328297008) (lf 6510338129) (lf 6510338129)) (node (lf 3309861) (lf 891795194289455126) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 8412697176895033917484) (lf 1269787) (lf 1269787)) (node (lf 1459205866317692932) (lf 9150666044325327929434) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16711983305) (lf 76972122275848) (lf 16711983305) (lf 16711983305)) (node (lf 3342685) (lf 7969876249829001691198) (lf 3342685) (lf 3342685))) (node (node (lf 2885984291) (lf 9150422830154240180278) (lf 2885984291) (lf 2885984291)) (node (lf 15906513037) (lf 134699570036748) (lf 15906513037) (lf 15906513037)) (node (lf 2007251) (lf 909835981346619400) (lf 2007251) (lf 2007251)) (lf 900814492534374444))) (node (node (node (lf 1597579) (lf 1144008871808172060) (lf 1597579) (lf 1597579)) (node (lf 169328347856916) (lf 9371981919621785370682) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526426882121) (lf 137999447474208) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162371) (lf 1071938082556919828) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 1144046255204073500) (lf 14161191059) (lf 14161191059)) (node (lf 106115691405471) (lf 125358687682646) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214162190496) (lf 1103496270666399806) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3309873) (lf 8781623041275036631066) (lf 3309873) (lf 3309873))) (node (node (lf 981886983751221386) (lf 1080958476085968940) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12027736550504854519879) (lf 9372063008604333998182) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16175177901) (lf 720658405899026440) (lf 16175177901) (lf 16175177901)) (node (lf 3391851) (lf 8781623067663315697738) (lf 3391851) (lf 3391851))) (node (node (lf 10773348927598900822020) (lf 117659958689846) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449731143) (lf 134700106825748) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 6272559594774731063308) (lf 2023543) (lf 2023543)) (lf 981884783653765174))) (node (node (node (lf 13221601413) (lf 981884780365135900) (lf 13221601413) (lf 13221601413)) (node (lf 12819292311) (lf 12885770304) (lf 12819292311) (lf 12819292311)) (node (lf 6376087627) (lf 16845094948) (lf 6376087627) (lf 6376087627)) (node (lf 3178761) (lf 7674728321559367811092) (lf 3178761) (lf 3178761))) (node (node (lf 98966046916740) (lf 7084387488397454164012) (lf 98966046916740) (lf 98966046916740)) (node (lf 9371810785588483047582) (lf 131956428636256) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 195719848542276) (lf 1103496271203270726) (lf 195719848542276) (lf 195719848542276)) (node (lf 3277119) (lf 891806189405683748) (lf 3277119) (lf 3277119))) (node (node (lf 6375612447) (lf 8264979113515059462196) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852101) (lf 16441982984) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503584177088541540430) (lf 87964151709704) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 3391859)) (node (node (lf 783720904639398026) (lf 9150566945342316298294) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101206735) (lf 134700241027094) (lf 15101206735) (lf 15101206735)) (node (lf 16577781975) (lf 7969669056758351577100) (lf 16577781975) (lf 16577781975)) (lf 1080969472745799744))) (node (node (node (lf 11610988677) (lf 1116998268757737500) (lf 11610988677) (lf 11610988677)) (node (lf 103916399583387) (lf 9371972915721065496640) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701915) (lf 16845094950) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 720658406972850198) (lf 3227927) (lf 3227927))) (node (node (lf 963870385950048390) (lf 109962706092076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5570601027) (lf 139654083887216) (lf 5570601027) (lf 5570601027)) (node (lf 16577781959) (lf 1130534362313244752) (lf 16577781959) (lf 16577781959)) (node (lf 3424585) (lf 972886377069330470) (lf 3424585) (lf 3424585))) (node (node (lf 4362346527) (lf 136351522422836) (lf 4362346527) (lf 4362346527)) (node (lf 58829979607107) (lf 134704670638088) (lf 58829979607107) (lf 58829979607107)) (node (lf 1657386792661942320) (lf 130849265991688) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 3408255)) (node (node (lf 1062952877763674252) (lf 105565599039546) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839151123) (lf 134700241502230) (lf 5839151123) (lf 5839151123)) (node (lf 2056381) (lf 7453160227091591118868) (lf 2056381) (lf 2056381)) (lf 15033524320)))) (node (node (node (node (lf 548899) (lf 1117024658043895920) (lf 548899) (lf 548899)) (node (lf 3691405331) (lf 8486484160886587736122) (lf 3691405331) (lf 3691405331)) (node (lf 135804250415255) (lf 137999447015456) (lf 135804250415255) (lf 135804250415255)) (node (lf 1148555360443678910) (lf 882786895388770324) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14027071633) (lf 1117012562409111580) (lf 14027071633) (lf 14027071633)) (node (lf 69823350956087) (lf 8486484168583169130568) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288977) (lf 138002265882672) (lf 6510288977) (lf 6510288977)) (node (lf 3309863) (lf 7969849206241004863510) (lf 3309863) (lf 3309863))) (node (node (lf 50031738740763) (lf 9371927868729675431980) (lf 50031738740763) (lf 50031738740763)) (node (lf 13490495621) (lf 1080987063388291168) (lf 13490495621) (lf 13490495621)) (node (lf 2040049) (lf 81366276538376) (lf 2040049) (lf 2040049)) (node (lf 3490145) (lf 7969930293024530235454) (lf 3490145) (lf 3490145))) (node (node (lf 15235113123) (lf 7896071254737473241142) (lf 15235113123) (lf 15235113123)) (node (lf 129756332376204) (lf 1130511268005314572) (lf 129756332376204) (lf 129756332376204)) (node (lf 2023635) (lf 1071965570347876360) (lf 2023635) (lf 2023635)) (lf 981879286095626284))) (node (node (node (lf 7158066364012550996100) (lf 900818886352863260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12685058197) (lf 9150666026733141884986) (lf 12685058197) (lf 12685058197)) (node (lf 6510288969) (lf 138000118136868) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 7305676346494193844244) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 7379508371979579588652) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117023) (lf 136353804124246) (lf 140200686117023) (lf 140200686117023)) (node (lf 6778806339) (lf 1103512763341062206) (lf 6778806339) (lf 6778806339)) (node (lf 3473717) (lf 855771894291759136) (lf 3473717) (lf 3473717))) (node (node (lf 2214830107) (lf 9372026947921477763116) (lf 2214830107) (lf 2214830107)) (node (lf 7896134315035445444742) (lf 9372063014101892137072) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 882787994900283400) (lf 1957999) (lf 1957999)) (lf 3244399)) (node (node (lf 161635054706722) (lf 126456051843126) (lf 161635054706722) (lf 161635054706722)) (node (lf 16040730831) (lf 1103489670777962516) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 7305577262904345001996) (lf 8121147447) (lf 8121147447)) (lf 1116992772206690358))) (node (node (node (lf 1630343) (lf 1144014369366392860) (lf 1630343) (lf 1630343)) (node (lf 1581239) (lf 8043744292016778559552) (lf 1581239) (lf 1581239)) (node (lf 6107521051) (lf 16442064934) (lf 6107521051) (lf 6107521051)) (node (lf 3326217) (lf 7969885233938512265236) (lf 3326217) (lf 3326217))) (node (node (lf 3691175955) (lf 8486340038001930223660) (lf 3691175955) (lf 3691175955)) (node (lf 175926223028272) (lf 15301689444) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099008066820260036) (lf 138001997611078) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408193) (lf 972885277557686308) (lf 3408193) (lf 3408193))) (node (node (lf 4228112407) (lf 8265006135112823734324) (lf 4228112407) (lf 4228112407)) (node (lf 12101460473106039095304) (lf 16442064904) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 140203773452495) (lf 936836688792256520) (lf 140203773452495) (lf 140203773452495)) (lf 3375481)) (node (node (lf 1417261) (lf 9371954895824997842998) (lf 1417261) (lf 1417261)) (node (lf 15101206729) (lf 1130496975025029142) (lf 15101206729) (lf 15101206729)) (node (lf 206716307161176) (lf 7305793435686459179020) (lf 206716307161176) (lf 206716307161176)) (lf 963880280480464968))) (node (node (node (lf 1187975) (lf 109958276907036) (lf 1187975) (lf 1187975)) (node (lf 9224227824150620029098) (lf 1080969471202246720) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451415) (lf 138000118186026) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424537) (lf 7674566193072293806102) (lf 3424537) (lf 3424537))) (node (node (lf 1543675913) (lf 117659287601196) (lf 1543675913) (lf 1543675913)) (node (lf 5570650179) (lf 9371981935014948159574) (lf 5570650179) (lf 5570650179)) (node (lf 16175128805) (lf 1130534362850115672) (lf 16175128805) (lf 16175128805)) (node (lf 3244363) (lf 118753564753958) (lf 3244363) (lf 3244363))) (node (node (lf 6510092321) (lf 9150593965840568942644) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519692063694914) (lf 134706147213320) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177937) (lf 114354578391048) (lf 16175177937) (lf 16175177937)) (lf 3539327)) (node (node (lf 16040452267) (lf 8855301948771138011194) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 137999044345882) (lf 14430134419) (lf 14430134419)) (node (lf 2007277) (lf 8781325800401094754324) (lf 2007277) (lf 2007277)) (lf 1138794)))) (node (node (node (node (lf 1204357) (lf 900814488306286620) (lf 1204357) (lf 1204357)) (node (lf 12148170899) (lf 9371927876426256826426) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270019068054) (lf 1130507970812559392) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17249067201) (lf 1071938082556903444) (lf 17249067201) (lf 17249067201))) (node (node (lf 1812111379) (lf 1117018059967332380) (lf 1812111379) (lf 1812111379)) (node (lf 69823216705567) (lf 8855473093253559795784) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345441489) (lf 16442441776) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244331) (lf 7674737329858134196246) (lf 3244331) (lf 3244331))) (node (node (lf 10404369013426501156891) (lf 8486529189186280128556) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 56629748359235) (lf 9150621013826612281444) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076604459) (lf 882786895388639240) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 7969930296323065118788) (lf 3424613) (lf 3424613))) (node (node (lf 55528894275619) (lf 864791191127326774) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436465227) (lf 1103496267310956556) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 1071971067906097160) (lf 2056371) (lf 2056371)) (lf 900818890580885556))) (node (node (node (lf 4630585349) (lf 1080962874132037660) (lf 4630585349) (lf 4630585349)) (node (lf 34638307581975) (lf 8043681241621995257920) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930391) (lf 134703328296996) (lf 136904298930391) (lf 136904298930391)) (node (lf 3318163) (lf 972858889278455828) (lf 3318163) (lf 3318163))) (node (node (lf 3556941843) (lf 9371756731943835041836) (lf 3556941843) (lf 3556941843)) (node (lf 140200551866543) (lf 126458467762266) (lf 140200551866543) (lf 140200551866543)) (node (lf 15504023779) (lf 1130517868833275972) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 7305793446681575456800) (lf 3522871) (lf 3522871))) (node (node (lf 2214830101) (lf 100067638165556) (lf 2214830101) (lf 2214830101)) (node (lf 8486466157489704943750) (lf 137998641561608) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826572574823) (lf 972859988789870600) (lf 69826572574823) (lf 69826572574823)) (lf 3342703)) (node (node (lf 58827831877675) (lf 139650191573046) (lf 58827831877675) (lf 58827831877675)) (node (lf 1071971074416656582) (lf 1103496267847827476) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7986798679) (lf 666609716973174796) (lf 7986798679) (lf 7986798679)) (lf 102263641948218))) (node (node (node (lf 1269899) (lf 102261695397916) (lf 1269899) (lf 1269899)) (node (lf 2040001) (lf 8412697187890150195264) (lf 2040001) (lf 2040001)) (node (lf 137453652033690) (lf 138001863180326) (lf 137453652033690) (lf 137453652033690)) (node (lf 3293453) (lf 7969903248337021779988) (lf 3293453) (lf 3293453))) (node (node (lf 5838921751) (lf 9371783753541599313964) (lf 5838921751) (lf 5838921751)) (node (lf 106115691421857) (lf 15435907174) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808136231) (lf 1103500669518282826) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 972891874627551268) (lf 3547567) (lf 3547567))) (node (node (lf 10805829783) (lf 9371846808334429126708) (lf 10805829783) (lf 10805829783)) (node (lf 13490512069) (lf 134703328296968) (lf 13490512069) (lf 13490512069)) (node (lf 1080995317645164718) (lf 3221520392) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3473785)) (node (node (lf 26941055082509) (lf 8855473083357955145782) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 1103489670912180246) (lf 15101206673) (lf 15101206673)) (node (lf 2040055) (lf 7969930265536739541004) (lf 2040055) (lf 2040055)) (lf 1035937874518523976))) (node (node (node (lf 1302667) (lf 15301640220) (lf 1302667) (lf 1302667)) (node (lf 9224227823600260169882) (lf 9372026958916594040896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 1130514568553513002) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244315) (lf 82466593603606) (lf 3244315) (lf 3244315))) (node (node (lf 5972877321) (lf 126455380754476) (lf 5972877321) (lf 5972877321)) (node (lf 15235326147) (lf 1026940568922259546) (lf 15235326147) (lf 15235326147)) (node (lf 16175128777) (lf 675616911396012040) (lf 16175128777) (lf 16175128777)) (node (lf 3178833) (lf 891820483057057840) (lf 3178833) (lf 3178833))) (node (node (lf 105563922088080) (lf 9372026952319524274228) (lf 105563922088080) (lf 105563922088080)) (node (lf 14027415749) (lf 1103464381473275916) (lf 14027415749) (lf 14027415749)) (node (lf 974899) (lf 936853181466918920) (lf 974899) (lf 974899)) (lf 1138716)) (node (node (lf 167130062790700) (lf 117660227125306) (lf 167130062790700) (lf 167130062790700)) (node (lf 52232775721031) (lf 137999044444186) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089087) (lf 720657306655916052) (lf 2089087) (lf 2089087)) (lf 1008923973335646294)))) (node (node (node (node (lf 1204359) (lf 1035922479140667420) (lf 1204359) (lf 1204359)) (node (lf 12550824099) (lf 9371972912422530613306) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 1130512368859136032) (lf 1777753) (lf 1777753)) (node (lf 17248952545) (lf 891794094777745428) (lf 17248952545) (lf 17248952545))) (node (node (lf 5570256915) (lf 131948912394268) (lf 5570256915) (lf 5570256915)) (node (lf 11732696719620923899934) (lf 9372026963314640552008) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 140752589619408) (lf 1130511271360757822) (lf 140752589619408) (lf 140752589619408)) (node (lf 3457325) (lf 8781623039076013375510) (lf 3457325) (lf 3457325))) (node (node (lf 120409073868947) (lf 1035922479409578028) (lf 120409073868947) (lf 120409073868947)) (node (lf 56630687948871) (lf 1080990361923174502) (lf 56630687948871) (lf 56630687948871)) (node (lf 1630363545428901930) (lf 972858889278226440) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408231) (lf 7969930297422576746566) (lf 3408231) (lf 3408231))) (node (node (lf 55528894275589) (lf 8043681236124437119030) (lf 55528894275589) (lf 55528894275589)) (node (lf 5302214727) (lf 1130534357749841932) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 5682263784414951669772) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 900819990092513334))) (node (node (node (lf 2483200005) (lf 864791188308672540) (lf 2483200005) (lf 2483200005)) (node (lf 11437512784544503578646) (lf 119859653066816) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354476007638) (lf 138002265882660) (lf 136354476007638) (lf 136354476007638)) (node (lf 3482023) (lf 7674701299961603538964) (lf 3482023) (lf 3482023))) (node (node (lf 10182836931262867980292) (lf 8412535047308448284716) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7084410014100092207262) (lf 139652607492186) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504007331) (lf 1103512763743715396) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 7969885240535582031904) (lf 3473723) (lf 3473723))) (node (node (lf 1302559) (lf 8855256909476329340980) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 134700912082952) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324303) (lf 891797393312530440) (lf 69826438324303) (lf 69826438324303)) (lf 3457393)) (node (node (lf 1342130966965346338) (lf 8855401025763917086774) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1513271052884099144) (lf 1130534358286712852) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16712130775) (lf 6272568601973985820684) (lf 16712130775) (lf 16712130775)) (lf 12886007872))) (node (node (node (lf 1206988891270258692) (lf 12885426204) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1414164371814629418) (lf 1008911876761583680) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 745501) (lf 134704133701670) (lf 745501) (lf 745501)) (node (lf 3260687) (lf 8781623037976501747732) (lf 3260687) (lf 3260687))) (node (node (lf 118209782145171) (lf 864785693569187884) (lf 118209782145171) (lf 118209782145171)) (node (lf 1153027620231151776) (lf 16107044970) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911075) (lf 1130534361910591562) (lf 16040911075) (lf 16040911075)) (node (lf 3162439) (lf 891820483057057830) (lf 3162439) (lf 3162439))) (node (node (lf 12819095703) (lf 125356405981236) (lf 12819095703) (lf 12819095703)) (node (lf 14564270277) (lf 134703730999304) (lf 14564270277) (lf 14564270277)) (node (lf 1974385) (lf 118753161674760) (lf 1974385) (lf 1974385)) (lf 3219847)) (node (node (lf 130303739125901) (lf 9150666024534118629430) (lf 130303739125901) (lf 130303739125901)) (node (lf 8855446076609906933904) (lf 1130514567211335702) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056411) (lf 6272568606372032331796) (lf 2056411) (lf 2056411)) (lf 1144024265575612488))) (node (node (node (lf 1433735) (lf 16643981340) (lf 1433735) (lf 1433735)) (node (lf 12953559213) (lf 123158724870216) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424664121374) (lf 138000118562858) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277089) (lf 891795194289373206) (lf 3277089) (lf 3277089))) (node (node (lf 5972959241) (lf 139649520484396) (lf 5972959241) (lf 5972959241)) (node (lf 15235375299) (lf 9371981937213971415130) (lf 15235375299) (lf 15235375299)) (node (lf 1892553) (lf 765688905285599240) (lf 1892553) (lf 1892553)) (node (lf 3342675) (lf 972886377069330480) (lf 3342675) (lf 3342675))) (node (node (lf 1008911880453079184) (lf 8043618185729653817398) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13624713357) (lf 137998104821772) (lf 13624713357) (lf 13624713357)) (node (lf 1666396739890462770) (lf 936856480001851400) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 9060565020)) (node (node (lf 167133284139057) (lf 126456320278586) (lf 167133284139057) (lf 167133284139057)) (node (lf 65427317907527) (lf 1130514567479771162) (lf 65427317907527) (lf 65427317907527)) (node (lf 1720444884563640382) (lf 7231844334202947633172) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1144031962157006934))))) (node (node (node (node (node (lf 548869) (lf 1117019160485757030) (lf 548869) (lf 548869)) (node (lf 3557187603) (lf 8043744288718243676218) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748119) (lf 134700912115744) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445881521099734106302) (lf 8781370836397368541204) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7600842271574581133446) (lf 1035947767908483100) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35738356244511) (lf 136352864600136) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510338081) (lf 138001863180336) (lf 6510338081) (lf 6510338081)) (node (lf 3162407) (lf 936831191234248726) (lf 3162407) (lf 3162407))) (node (node (lf 32437673631771) (lf 8486484153190006341676) (lf 32437673631771) (lf 32437673631771)) (node (lf 11953940559313576148996) (lf 9372026973210245202010) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2040037) (lf 675621309442588680) (lf 2040037) (lf 2040037)) (node (lf 3277151) (lf 8781532989073698357310) (lf 3277151) (lf 3277151))) (node (node (lf 2886000675) (lf 9371783759039157452854) (lf 2886000675) (lf 2886000675)) (node (lf 15906414733) (lf 137998104920076) (lf 15906414733) (lf 15906414733)) (node (lf 2007219) (lf 936857579513495560) (lf 2007219) (lf 2007219)) (lf 11543830572))) (node (node (node (lf 1335443) (lf 819754091852234780) (lf 1335443) (lf 1335443)) (node (lf 169328347742228) (lf 1080966172667363386) (lf 169328347742228) (lf 169328347742228)) (node (lf 5973401673) (lf 1130534359092019232) (lf 5973401673) (lf 5973401673)) (node (lf 3187075) (lf 765693303735009300) (lf 3187075) (lf 3187075))) (node (node (lf 10403111059) (lf 1144050653250650140) (lf 10403111059) (lf 10403111059)) (node (lf 140200686117051) (lf 126458199326806) (lf 140200686117051) (lf 140200686117051)) (node (lf 1859683) (lf 1130517868430622782) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 972865486348124192) (lf 3375413) (lf 3375413))) (node (node (lf 8043618172539877081226) (lf 1116987273641803820) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12027736550504854511682) (lf 1117024657037197418) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941733) (lf 82465788182536) (lf 1941733) (lf 1941733)) (node (lf 3441003) (lf 8781623070961850581072) (lf 3441003) (lf 3441003))) (node (node (lf 10773348927599370608644) (lf 119858981978166) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 7449862223) (lf 1103475377126588436) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 666609713886167052) (lf 8523817079) (lf 8523817079)) (lf 1035927978913873974))) (node (node (node (lf 13221666949) (lf 100062672109596) (lf 13221666949) (lf 13221666949)) (node (lf 16577388695) (lf 131954281152576) (lf 16577388695) (lf 16577388695)) (node (lf 6376087579) (lf 134706147213348) (lf 6376087579) (lf 6376087579)) (node (lf 3211529) (lf 7969876226739257507860) (lf 3211529) (lf 3211529))) (node (node (lf 98966046916740) (lf 7379535393577343860780) (lf 98966046916740) (lf 98966046916740)) (node (lf 9371806279240076607646) (lf 136354475212896) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 195719848542244) (lf 1130517868967493702) (lf 195719848542244) (lf 195719848542244)) (node (lf 3309887) (lf 972881979022753828) (lf 3309887) (lf 3309887))) (node (node (lf 2080595991) (lf 8855274923874838855732) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 16844636168) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735783) (lf 882793492458504200) (lf 140203907735783) (lf 140203907735783)) (lf 3424627)) (node (node (lf 837765199746654346) (lf 9371927874227233570870) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16174948559) (lf 137998775910422) (lf 16174948559) (lf 16174948559)) (node (lf 16577781943) (lf 7969714092754625363980) (lf 16577781943) (lf 16577781943)) (lf 1080969473014235200))) (node (node (node (lf 774698310208405636) (lf 1144019866924613660) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015911276715) (lf 1035933474525855808) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701911) (lf 134706147213350) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 7010483406417541988374) (lf 3293463) (lf 3293463))) (node (node (lf 963870386419851398) (lf 8043681230626878980140) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 5033746499) (lf 139654620758136) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 134704670687320) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457353) (lf 1071965570347876390) (lf 3457353) (lf 3457353))) (node (node (lf 4362346525) (lf 139650057355316) (lf 4362346525) (lf 4362346525)) (node (lf 1486237360290619458) (lf 138003205521416) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 202317723467824) (lf 891806189405683720) (lf 202317723467824) (lf 202317723467824)) (lf 3441023)) (node (node (lf 1062952877763674252) (lf 8043645209526441345082) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12470404365078690807826) (lf 137998776385558) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105589) (lf 7674521155976508391444) (lf 2105589) (lf 2105589)) (lf 15301927012)))) (node (node (node (node (lf 1161964990027153412) (lf 819749693805658140) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 3959840803) (lf 981886980462428218) (lf 3959840803) (lf 3959840803)) (node (lf 118211661586583) (lf 1130496975696117792) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067257) (lf 891794094777729044) (lf 17249067257) (lf 17249067257))) (node (node (lf 114359947894924) (lf 123152416636956) (lf 114359947894924) (lf 114359947894924)) (node (lf 69823350956063) (lf 9150566955237920948296) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510288929) (lf 134704133701680) (lf 6510288929) (lf 6510288929)) (node (lf 3326247) (lf 7305793441184017317910) (lf 3326247) (lf 3326247))) (node (node (lf 50031738707987) (lf 8486511174787770613804) (lf 50031738707987) (lf 50031738707987)) (node (lf 15369543813) (lf 1117015860944126048) (lf 15369543813) (lf 15369543813)) (node (lf 1974473) (lf 81366410756104) (lf 1974473) (lf 1974473)) (node (lf 3514795) (lf 8781587032269226901566) (lf 3514795) (lf 3514795))) (node (node (lf 124256760709283) (lf 8043645207327418089526) (lf 124256760709283) (lf 124256760709283)) (node (lf 129755929673868) (lf 1103490769752735756) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023603) (lf 972888576092618760) (lf 2023603) (lf 2023603)) (lf 1035922481624170540))) (node (node (node (lf 872488965) (lf 12080021532) (lf 872488965) (lf 872488965)) (node (lf 1098981675319574676) (lf 9372026955618059157562) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120967257) (lf 16442064932) (lf 8120967257) (lf 8120967257)) (node (lf 3252619) (lf 882786895388868628) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 98967589650476) (lf 14161240211) (lf 14161240211)) (node (lf 105015911309487) (lf 139652339056726) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181492323) (lf 1130534361105285182) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 972865486348222496) (lf 3522869) (lf 3522869))) (node (node (lf 15944730714125) (lf 9372062976718496792620) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486430125394151096454) (lf 134699569741832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929895) (lf 891795194289242120) (lf 62129856929895) (lf 62129856929895)) (lf 3260783)) (node (node (lf 161635054829607) (lf 12214681654) (lf 161635054829607) (lf 161635054829607)) (node (lf 13893198023) (lf 1103490770289606676) (lf 13893198023) (lf 13893198023)) (node (lf 8523800679) (lf 7453151215494289850380) (lf 8523800679) (lf 8523800679)) (lf 900822189115768890))) (node (node (node (lf 4899020805) (lf 864793387331960860) (lf 4899020805) (lf 4899020805)) (node (lf 2039991) (lf 8486466149786613104704) (lf 2039991) (lf 2039991)) (node (lf 52232909840411) (lf 16844718118) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 891794096388620308) (lf 3178765) (lf 3178765))) (node (node (lf 5838659603) (lf 837764095804915756) (lf 5838659603) (lf 5838659603)) (node (lf 175926223028256) (lf 131956697071716) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 1071964470836232228) (lf 3440961) (lf 3440961))) (node (node (lf 6375596055) (lf 8486367063997741006900) (lf 6375596055) (lf 6375596055)) (node (lf 12101460473106039078920) (lf 16844718088) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 140203773452463) (lf 972865486348091400) (lf 140203773452463) (lf 140203773452463)) (lf 3408249)) (node (node (lf 26941055131685) (lf 9150611981338590085174) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948553) (lf 134700241125398) (lf 16174948553) (lf 16174948553)) (node (lf 25233924214) (lf 7969876222341210996748) (lf 25233924214) (lf 25233924214)) (lf 981894678989979720))) (node (node (node (lf 1302673) (lf 14362001436) (lf 1302673) (lf 1302673)) (node (lf 9224227824150620029082) (lf 1116998268758081600) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909938719) (lf 1130507971483648042) (lf 52232909938719) (lf 52232909938719)) (node (lf 3490073) (lf 7969714098252183502870) (lf 3490073) (lf 3490073))) (node (node (lf 5972877333) (lf 119858310889516) (lf 5972877333) (lf 5972877333)) (node (lf 13356277955) (lf 8412724223781565628506) (lf 13356277955) (lf 13356277955)) (node (lf 15504023753) (lf 134706147213406) (lf 15504023753) (lf 15504023753)) (node (lf 3260747) (lf 1071975465952673830) (lf 3260747) (lf 3260747))) (node (node (lf 10625756967207516225564) (lf 9371954894725486215220) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14698537163) (lf 138004682096648) (lf 14698537163) (lf 14698537163)) (node (lf 17248952529) (lf 118753161773064) (lf 17248952529) (lf 17248952529)) (lf 94567060045852)) (node (node (lf 16040583343) (lf 9150449853951027707962) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 137999044362266) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 693635709025861652) (lf 2007229) (lf 2007229)) (lf 16107233392)))) (node (node (node (node (lf 1335429) (lf 11543085084) (lf 1335429) (lf 1335429)) (node (lf 12550856883) (lf 1008908578226700346) (lf 12550856883) (lf 12550856883)) (node (lf 9076770979996205891734) (lf 1103489671583268896) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249018097) (lf 765693303332323348) (lf 17249018097) (lf 17249018097))) (node (node (lf 5570207763) (lf 126450951569436) (lf 5570207763) (lf 5570207763)) (node (lf 69823216672799) (lf 9371981927318366765128) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709622460577) (lf 16845094960) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260715) (lf 7969885235038023893014) (lf 3260715) (lf 3260715))) (node (node (lf 10404369013426501148690) (lf 1026915280154820652) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 56630151028807) (lf 1117018059967381604) (lf 56630151028807) (lf 56630151028807)) (node (lf 58830516477995) (lf 891794094777597960) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457381) (lf 7674755370644922777670) (lf 3457381) (lf 3457381))) (node (node (lf 29140078338053) (lf 8855301946572114755638) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436465223) (lf 1103500665357533196) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 118753564753928) (lf 1859795) (lf 1859795)) (lf 12080701492))) (node (node (node (lf 1409392645) (lf 1116991671687872540) (lf 1409392645) (lf 1409392645)) (node (lf 65424633159703) (lf 900825485704495168) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930377) (lf 138001863180324) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326211) (lf 1071938082557001748) (lf 3326211) (lf 3326211))) (node (node (lf 29139004465171) (lf 6863008545114027376684) (lf 29139004465171) (lf 29139004465171)) (node (lf 140200551866527) (lf 14630600794) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369789635) (lf 1103500669115629636) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 7969876233336327274528) (lf 3359035) (lf 3359035))) (node (node (lf 2214830093) (lf 8043600170231632674868) (lf 2214830093) (lf 2214830093)) (node (lf 1646665) (lf 134700240912392) (lf 1646665) (lf 1646665)) (node (lf 69826572574799) (lf 82469680496648) (lf 69826572574799) (lf 69826572574799)) (lf 3375473)) (node (node (lf 58827831861283) (lf 8043744286519220420662) (lf 58827831861283) (lf 58827831861283)) (node (lf 1712209) (lf 1130517865612050452) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 8781316788803793485836) (lf 7986798647) (lf 7986798647)) (lf 102263910383674))) (node (node (node (lf 1400971) (lf 1080966172666970140) (lf 1400971) (lf 1400971)) (node (lf 136352328237236) (lf 981890278997311552) (lf 136352328237236) (lf 136352328237236)) (node (lf 137453651968154) (lf 134703462531110) (lf 137453651968154) (lf 137453651968154)) (node (lf 3162383) (lf 8781559987581718446100) (lf 3162383) (lf 3162383))) (node (node (lf 47832447049751) (lf 7379562415175108132908) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953575585) (lf 131956831289446) (lf 12953575585) (lf 12953575585)) (node (lf 13208400242012121219142) (lf 1130522267282505802) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178821) (lf 1071975465952673828) (lf 3178821) (lf 3178821))) (node (node (lf 12819112095) (lf 117659824472116) (lf 12819112095) (lf 12819112095)) (node (lf 119311039013063) (lf 138001863180296) (lf 119311039013063) (lf 119311039013063)) (node (lf 1144046262788145326) (lf 107756703219720) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3506553)) (node (node (lf 1351106279510458404) (lf 9150620988537844842550) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16174948497) (lf 1130511268676403222) (lf 16174948497) (lf 16174948497)) (node (lf 2105593) (lf 5903633724897170210836) (lf 2105593) (lf 2105593)) (lf 109960223342664))) (node (node (node (lf 1433739) (lf 15435874332) (lf 1433739) (lf 1433739)) (node (lf 12953559227) (lf 9372062987713613070400) (lf 12953559227) (lf 12953559227)) (node (lf 69825364418591) (lf 1130517867088445482) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277083) (lf 891795194289356822) (lf 3277083) (lf 3277083))) (node (node (lf 2214764553) (lf 11543593004) (lf 2214764553) (lf 2214764553)) (node (lf 13624729795) (lf 9150612001129799385178) (lf 13624729795) (lf 13624729795)) (node (lf 1974503) (lf 720652908340805640) (lf 1974503) (lf 1974503)) (node (lf 3244369) (lf 972885277557686320) (lf 3244369) (lf 3244369))) (node (node (lf 123156108132496) (lf 7379535399074901999670) (lf 123156108132496) (lf 123156108132496)) (node (lf 15906513099) (lf 1130488178260787212) (lf 15906513099) (lf 15906513099)) (node (lf 811091) (lf 972881979022753800) (lf 811091) (lf 811091)) (lf 123154362794012)) (node (node (lf 1369155863667154988) (lf 119859250413626) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 52232775720983) (lf 1130507970409906202) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826975096895) (lf 720657306790133780) (lf 69826975096895) (lf 69826975096895)) (lf 1035945571099918422)))) (node (node (node (node (lf 1335431) (lf 94565113888796) (lf 1335431) (lf 1335431)) (node (lf 12550824083) (lf 1035930175990972474) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 1130514567882424352) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248952513) (lf 909808493555662868) (lf 17248952513) (lf 17248952513))) (node (node (lf 10134659219) (lf 136347495776284) (lf 10134659219) (lf 10134659219)) (node (lf 11732696719070832541726) (lf 9372062992111659581512) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 123709555343520) (lf 1103490773108179006) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178801) (lf 720660605325017114) (lf 3178801) (lf 3178801))) (node (node (lf 837756402512576650) (lf 8855473077860397006892) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12027664488512367419458) (lf 1117019159479009382) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1630361895557480490) (lf 81370168852488) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3424615) (lf 972886377472131142) (lf 3424615) (lf 3424615))) (node (node (lf 10773132750418740527108) (lf 8486403093894271664182) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6375989323) (lf 1130488178797658132) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 5903624713299868942348) (lf 2040053) (lf 2040053)) (lf 12214919222))) (node (node (node (lf 4630683653) (lf 900819985864507420) (lf 4630683653) (lf 4630683653)) (node (lf 11437512780695877238806) (lf 123158187999296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354006221000) (lf 134704133701668) (lf 136354006221000) (lf 136354006221000)) (node (lf 3514795) (lf 7969849205141493235732) (lf 3514795) (lf 3514795))) (node (node (lf 98966046916740) (lf 819749697295401004) (lf 98966046916740) (lf 98966046916740)) (node (lf 9371810785588751548590) (lf 125359358771296) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1035953273856082082) (lf 1130534361507938372) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522875) (lf 7969930276531855818784) (lf 3522875) (lf 3522875))) (node (node (lf 2214846491) (lf 7379535397975390371892) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852103) (lf 137999446966280) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438291535) (lf 972862187813158920) (lf 69826438291535) (lf 69826438291535)) (lf 3482023)) (node (node (lf 102816082665643) (lf 9371909859828724056118) (lf 102816082665643) (lf 102816082665643)) (node (lf 1513271053890756686) (lf 1130488178931875862) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 17114783975) (lf 675616913140924428) (lf 17114783975) (lf 17114783975)) (lf 12886040640))) (node (node (node (lf 147336437276676) (lf 981890277923356700) (lf 147336437276676) (lf 147336437276676)) (node (lf 1414164371814629402) (lf 9371954901322555981888) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794653) (lf 138002668584998) (lf 794653) (lf 794653)) (node (lf 3293455) (lf 5903651740395191353366) (lf 3293455) (lf 3293455))) (node (node (lf 118209782210711) (lf 8855301941074556616748) (lf 118209782210711) (lf 118209782210711)) (node (lf 1597507) (lf 16643981418) (lf 1597507) (lf 1597507)) (node (lf 15504007367) (lf 1103500669920936016) (lf 15504007367) (lf 15504007367)) (node (lf 3227975) (lf 972885277557686310) (lf 3227975) (lf 3227975))) (node (node (lf 855771900802187414) (lf 126455917625396) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14564335817) (lf 138002265882632) (lf 14564335817) (lf 14564335817)) (node (lf 62129856716849) (lf 130849265975304) (lf 62129856716849) (lf 62129856716849)) (lf 3416479)) (node (node (lf 103365704237196) (lf 9372026953419035902006) (lf 103365704237196) (lf 103365704237196)) (node (lf 1728595) (lf 1103496267982045206) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 675621311187435540) (lf 2056379) (lf 2056379)) (lf 14362402902))) (node (node (node (lf 1695879) (lf 17046683676) (lf 1695879) (lf 1695879)) (node (lf 12685058221) (lf 125357748158536) (lf 12685058221) (lf 12685058221)) (node (lf 105785658228184424395685918) (lf 1130534359763107882) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178789) (lf 936831191234166806) (lf 3178789) (lf 3178789))) (node (node (lf 1261056276323024916) (lf 8043744281021662281772) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1613893) (lf 1080983764853407834) (lf 1613893) (lf 1613893)) (node (lf 16712081637) (lf 882782497342062600) (lf 16712081637) (lf 16712081637)) (node (lf 3359063) (lf 972891874627551280) (lf 3359063) (lf 3359063))) (node (node (lf 123158188531856) (lf 8264979114614571089974) (lf 123158188531856) (lf 123158188531856)) (node (lf 15906463885) (lf 134699569954828) (lf 15906463885) (lf 15906463885)) (node (lf 2023669) (lf 972885277557686280) (lf 2023669) (lf 2023669)) (lf 131950455947292)) (node (node (lf 1466419) (lf 12483117114) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1130517866014703642) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563509310) (lf 7305631310497920057364) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1144034161448697946))))) (node (node (node (node (node (lf 286739) (lf 139647037456490) (lf 286739) (lf 286739)) (node (lf 3959873587) (lf 9371909862027747311674) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 137999446999072) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153061709118619838) (lf 765693303332306964) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10805715085) (lf 119853881704476) (lf 10805715085) (lf 10805715085)) (node (lf 69823350956091) (lf 139651399532616) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018385) (lf 134703462531120) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211559) (lf 972859988790083606) (lf 3211559) (lf 3211559))) (node (node (lf 32437539397651) (lf 981879283881033772) (lf 32437539397651) (lf 32437539397651)) (node (lf 15369543875) (lf 9372063002007264231514) (lf 15369543875) (lf 15369543875)) (node (lf 1876169) (lf 693635708220506120) (lf 1876169) (lf 1876169)) (node (lf 3318163) (lf 7674737351848366751806) (lf 3318163) (lf 3318163))) (node (node (lf 6644097059) (lf 7379562420672666271798) (lf 6644097059) (lf 6644097059)) (node (lf 129756332376260) (lf 1130507969470382092) (lf 129756332376260) (lf 129756332376260)) (node (lf 2056439) (lf 972886377069330440) (lf 2056439) (lf 2056439)) (lf 963864887317676076))) (node (node (node (lf 1597587) (lf 837768490630152220) (lf 1597587) (lf 1597587)) (node (lf 12685058227) (lf 1116994970223198266) (lf 12685058227) (lf 12685058227)) (node (lf 8120901719) (lf 16441983012) (lf 8120901719) (lf 8120901719)) (node (lf 3195139) (lf 7010528441314304147476) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 6715425585324827770924) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117047) (lf 14362165334) (lf 140200686117047) (lf 140200686117047)) (node (lf 6913040483) (lf 1103500668712976446) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 891800691847512096) (lf 3391797) (lf 3391797))) (node (node (lf 18143888236565) (lf 1144008871808679980) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023060679) (lf 1144046255204073578) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676909) (lf 82465922400264) (lf 15906676909) (lf 15906676909)) (lf 3457387)) (node (node (lf 56628540137507) (lf 123157516910646) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448523) (lf 134700106907668) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 7010429357724455305228) (lf 8121147495) (lf 8121147495)) (lf 1080963975187660854))) (node (node (node (lf 107762072780933) (lf 1080963973643681820) (lf 107762072780933) (lf 107762072780933)) (node (lf 1107989974220161174) (lf 136352327729216) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6107586635) (lf 138004682096676) (lf 6107586635) (lf 6107586635)) (node (lf 3227913) (lf 8781532965983954173972) (lf 3227913) (lf 3227913))) (node (node (lf 12080816260) (lf 102266124582956) (lf 12080816260) (lf 12080816260)) (node (lf 1581121) (lf 139653010145376) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 1103500669249847366) (lf 15369789637) (lf 15369789637)) (node (lf 3350935) (lf 1071961172301299748) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 7379562419573154644020) (lf 4228112411) (lf 4228112411)) (node (lf 48933166948361) (lf 134701583253512) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203907735759) (lf 891800691847462920) (lf 140203907735759) (lf 140203907735759)) (lf 3473779)) (node (node (lf 837764100167843978) (lf 1008906379203444790) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085573321) (lf 134700241043478) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577650871) (lf 7010528436916257636364) (lf 16577650871) (lf 16577650871)) (lf 13422878792))) (node (node (node (lf 647199) (lf 13422362652) (lf 647199) (lf 647199)) (node (lf 105015911276699) (lf 8855473088855513284672) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701903) (lf 138004682096678) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326231) (lf 7231844335302459260950) (lf 3326231) (lf 3326231))) (node (node (lf 7896026205551422750854) (lf 9150485875051465343020) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5570617411) (lf 981902373625217110) (lf 5570617411) (lf 5570617411)) (node (lf 135805726941383) (lf 138003205570648) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162443) (lf 1071967769371164710) (lf 3162443) (lf 3162443))) (node (node (lf 6509830173) (lf 9150566944242804670516) (lf 6509830173) (lf 6509830173)) (node (lf 1486246156383641666) (lf 16442441736) (lf 1486246156383641666) (lf 1486246156383641666)) (node (lf 16175194349) (lf 107756703318024) (lf 16175194349) (lf 16175194349)) (lf 3473791)) (node (node (lf 129754989961356) (lf 8412580091001303466042) (lf 129754989961356) (lf 129754989961356)) (node (lf 14698602707) (lf 1130534358420930582) (lf 14698602707) (lf 14698602707)) (node (lf 2105581) (lf 7969669061156398088212) (lf 2105581) (lf 2105581)) (lf 15436144742)))) (node (node (node (node (lf 1106053) (lf 837764092583575580) (lf 1106053) (lf 1106053)) (node (lf 12550840499) (lf 8855419042361449857082) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270019068102) (lf 134700912214048) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17249067249) (lf 936830091722522644) (lf 17249067249) (lf 17249067249))) (node (node (lf 1204243) (lf 1117015860944044060) (lf 1204243) (lf 1204243)) (node (lf 34638576148511) (lf 9371927884122838220872) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510223393) (lf 138002668585008) (lf 6510223393) (lf 6510223393)) (node (lf 3162411) (lf 7674728322658879438870) (lf 3162411) (lf 3162411))) (node (node (lf 10404224882845128286226) (lf 1008900881645305900) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1026930679425286276) (lf 9372063005305799114848) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2040009) (lf 81367081844744) (lf 2040009) (lf 2040009)) (node (lf 3375461) (lf 7674737355146901635140) (lf 3375461) (lf 3375461))) (node (node (lf 29140078338083) (lf 8265006136212335362102) (lf 29140078338083) (lf 29140078338083)) (node (lf 129756332327052) (lf 1130512367516958732) (lf 129756332327052) (lf 129756332327052)) (node (lf 2056419) (lf 1071967769371164680) (lf 2056419) (lf 2056419)) (lf 94567060553772))) (node (node (node (lf 1409359877) (lf 963869282075574300) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 9372062984415078187066) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 16844718116) (lf 8120901705) (lf 8120901705)) (node (lf 3260675) (lf 891794094777827348) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 810742498040643628) (lf 1220629) (lf 1220629)) (node (lf 105015911309471) (lf 123159932829786) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913024067) (lf 1103490773510832196) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 7674701306558673305632) (lf 3359031) (lf 3359031))) (node (node (lf 1946378261) (lf 7084369478396991160372) (lf 1946378261) (lf 1946378261)) (node (lf 8486466154191170060422) (lf 137998104625160) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574827) (lf 909809593067159560) (lf 69826572574827) (lf 69826572574827)) (lf 3285391)) (node (node (lf 1324114369164140578) (lf 131953610063926) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 16040714443) (lf 1130512368053829652) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 7674512144379207122956) (lf 8523800663) (lf 8523800663)) (lf 981886982408585274))) (node (node (node (lf 145140366778372) (lf 12482723868) (lf 145140366778372) (lf 145140366778372)) (node (lf 1581237) (lf 8855401031261475225664) (lf 1581237) (lf 1581237)) (node (lf 120410684874907) (lf 138001460477990) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 8781541973183208931348) (lf 3195149) (lf 3195149))) (node (node (lf 3691241495) (lf 8855274919476792344620) (lf 3691241495) (lf 3691241495)) (node (lf 1441187619047604256) (lf 136354743648356) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808365607) (lf 1103496271471706186) (lf 61029808365607) (lf 61029808365607)) (node (lf 3473729) (lf 936857579513495588) (lf 3473729) (lf 3473729))) (node (node (lf 6375858207) (lf 864790091615698996) (lf 6375858207) (lf 6375858207)) (node (lf 114912455614661) (lf 134702925594632) (lf 114912455614661) (lf 114912455614661)) (node (lf 1144046262788341966) (lf 87967238717448) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3424633)) (node (node (lf 26941055131661) (lf 9371972910223507357750) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399313) (lf 137998776008726) (lf 14027399313) (lf 14027399313)) (node (lf 206716307161176) (lf 7674737324360576057356) (lf 206716307161176) (lf 206716307161176)) (lf 1008916276754251848))) (node (node (node (lf 1433745) (lf 14630469660) (lf 1433745) (lf 1433745)) (node (lf 9224227824150619963546) (lf 1144019866924957760) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451407) (lf 1130511270018580522) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162395) (lf 720658410059857942) (lf 3162395) (lf 3162395))) (node (node (lf 2214780937) (lf 123156845821996) (lf 2214780937) (lf 2214780937)) (node (lf 13624713411) (lf 8855446081551400173658) (lf 13624713411) (lf 13624713411)) (node (lf 1892581) (lf 138004682096734) (lf 1892581) (lf 1892581)) (node (lf 3293515) (lf 7969885246033140170794) (lf 3293515) (lf 3293515))) (node (node (lf 123708011454623) (lf 9371981916323250487348) (lf 123708011454623) (lf 123708011454623)) (node (lf 14698504387) (lf 1103463281961631756) (lf 14698504387) (lf 14698504387)) (node (lf 1153054011731837136) (lf 882809985133166600) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 109960223064092)) (node (node (lf 130854635823274) (lf 9371810782835944980538) (lf 130854635823274) (lf 130854635823274)) (node (lf 14698569875) (lf 1130496975293464602) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 693635709696950292) (lf 1941693) (lf 1941693)) (lf 16644104312)))) (node (node (node (node (lf 1597573) (lf 963864884028997660) (lf 1597573) (lf 1597573)) (node (lf 12282388643) (lf 9150593969139103825978) (lf 12282388643) (lf 12282388643)) (node (lf 1108004270018969750) (lf 1130511269347491872) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17249018081) (lf 81367081992212) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812127763) (lf 1080990361923141660) (lf 1812127763) (lf 1812127763)) (node (lf 11732417495893935570974) (lf 1080973869248757832) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 141302345441441) (lf 138004682096688) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309867) (lf 891795195900248086) (lf 3309867) (lf 3309867))) (node (node (lf 102815008776339) (lf 8855464070661142249516) (lf 102815008776339) (lf 102815008776339)) (node (lf 56630687899719) (lf 9150666049822886068324) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098570) (lf 909808493555515400) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539301) (lf 7969903275824812474438) (lf 3539301) (lf 3539301))) (node (node (lf 55528894341157) (lf 9150449851752004452406) (lf 55528894341157) (lf 55528894341157)) (node (lf 6376005711) (lf 137998105296908) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 1071975465952673800) (lf 1859763) (lf 1859763)) (lf 12080734260))) (node (node (node (lf 2483134469) (lf 1144013269854748700) (lf 2483134469) (lf 2483134469)) (node (lf 11437260579116744491030) (lf 9371846814931498893376) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1117015867454570696) (lf 134703462531108) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3350935) (lf 7231979442191768993812) (lf 3350935) (lf 3350935))) (node (node (lf 1946329093) (lf 7084369473998944649260) (lf 1946329093) (lf 1946329093)) (node (lf 140200551833775) (lf 131956025983066) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789603) (lf 134703328510020) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 7453376406470775062560) (lf 3391803) (lf 3391803))) (node (node (lf 1946329101) (lf 8264961099116549947444) (lf 1946329101) (lf 1946329101)) (node (lf 44535120453701) (lf 137998775795720) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324327) (lf 1071939182068416520) (lf 69826438324327) (lf 69826438324327)) (lf 3408241)) (node (node (lf 1342104577746755618) (lf 8265105215404137693238) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 62128917192777) (lf 134700107284500) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986667575) (lf 5903633720499123699724) (lf 7986667575) (lf 7986667575)) (lf 1080966174210916410))) (node (node (node (lf 1663115) (lf 1116994970222805020) (lf 1663115) (lf 1663115)) (node (lf 1531963) (lf 9150566950839874437184) (lf 1531963) (lf 1531963)) (node (lf 1126020317460381850) (lf 138001997414438) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211535) (lf 936830092662407188) (lf 3211535) (lf 3211535))) (node (node (lf 10256777044239291965458) (lf 105564659515436) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12953559201) (lf 136354877866086) (lf 12953559201) (lf 12953559201)) (node (lf 13208400242012121219110) (lf 138002266046538) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195205) (lf 972881979022753830) (lf 3195205) (lf 3195205))) (node (node (lf 10671579287) (lf 119858847760436) (lf 10671579287) (lf 10671579287)) (node (lf 14027399367) (lf 134703462531080) (lf 14027399367) (lf 14027399367)) (node (lf 9372026984762097385646) (lf 108856349065224) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3539321)) (node (node (lf 1351106279510409228) (lf 1116992771199942710) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085524113) (lf 1103490770423824406) (lf 123709085524113) (lf 123709085524113)) (node (lf 2040025) (lf 675621310382129172) (lf 2040025) (lf 2040025)) (lf 1080973870792310856))) (node (node (node (lf 1695883) (lf 868380) (lf 1695883) (lf 1695883)) (node (lf 12685107381) (lf 117661166649416) (lf 12685107381) (lf 12685107381)) (node (lf 105784551419033653416149022) (lf 1103500667370799146) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293467) (lf 936831191234150422) (lf 3293467) (lf 3293467))) (node (node (lf 5972959253) (lf 131952938975276) (lf 5972959253) (lf 5972959253)) (node (lf 14161600707) (lf 1035947768177016922) (lf 14161600707) (lf 14161600707)) (node (lf 16711999689) (lf 76968229961736) (lf 16711999689) (lf 16711999689)) (node (lf 3342673) (lf 909835981346619440) (lf 3342673) (lf 3342673))) (node (node (lf 123158188531870) (lf 102266795671606) (lf 123158188531870) (lf 123158188531870)) (node (lf 14027415693) (lf 1103469879031496716) (lf 14027415693) (lf 14027415693)) (node (lf 811059) (lf 1071961172301299720) (lf 811059) (lf 811059)) (lf 125353386082332)) (node (node (lf 167133284016172) (lf 123157785346106) (lf 167133284016172) (lf 167133284016172)) (node (lf 48934106488855) (lf 1130511268944838682) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826438225983) (lf 6272613642368306118676) (lf 69826438225983) (lf 69826438225983)) (lf 1080981567373705302)))) (node (node (node (node (lf 1597575) (lf 1080958476085461020) (lf 1597575) (lf 1597575)) (node (lf 1482805) (lf 8855473085556978401338) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 1130517866417356832) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248821441) (lf 936830091722539028) (lf 17248821441) (lf 17248821441))) (node (node (lf 10403094675) (lf 139646433312796) (lf 10403094675) (lf 10403094675)) (node (lf 106115691405495) (lf 119861129461846) (lf 106115691405495) (lf 106115691405495)) (node (lf 140752589619360) (lf 1130512370872401982) (lf 140752589619360) (lf 140752589619360)) (node (lf 3211569) (lf 7969849208440028119066) (lf 3211569) (lf 3211569))) (node (node (lf 981871590588432522) (lf 9150620983040286703660) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12027736546106405347394) (lf 1144040757645885542) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16175177957) (lf 1071938082556772360) (lf 16175177957) (lf 16175177957)) (node (lf 3457383) (lf 8781623065464292442182) (lf 3457383) (lf 3457383))) (node (node (lf 10773348927599370608674) (lf 9150485880549023481910) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7449731147) (lf 1130491477332590612) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 666609713080860684) (lf 2007269) (lf 2007269)) (lf 12214951990))) (node (node (node (lf 4630814725) (lf 12214255644) (lf 4630814725) (lf 4630814725)) (node (lf 11437512784544503480342) (lf 125357211287616) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136354476007624) (lf 138002668584996) (lf 136354476007624) (lf 136354476007624)) (node (lf 3547567) (lf 7305793440084505690132) (lf 3547567) (lf 3547567))) (node (node (lf 10000416900) (lf 9150404810258172526636) (lf 10000416900) (lf 10000416900)) (node (lf 9371810785588751548574) (lf 126458870415456) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1876069) (lf 1103492972668338246) (lf 1876069) (lf 1876069)) (node (lf 3211583) (lf 8781623044573571514400) (lf 3211583) (lf 3211583))) (node (node (lf 2214846487) (lf 102266661453876) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 16441966600) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503521126143666995278) (lf 87963346403336) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3539313)) (node (node (lf 102815948431523) (lf 8265123229802647207990) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396716473473078771784) (lf 1103469879702585366) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 17114783959) (lf 7305586270103599759372) (lf 17114783959) (lf 17114783959)) (lf 963875882433953856))) (node (node (node (lf 147337511018500) (lf 105560230330396) (lf 147337511018500) (lf 147337511018500)) (node (lf 1414162721943142426) (lf 1026926275271098432) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 191321466421276) (lf 134704670638118) (lf 191321466421276) (lf 191321466421276)) (node (lf 3326223) (lf 720658406167543830) (lf 3326223) (lf 3326223))) (node (node (lf 819742003734659206) (lf 9150449846254446313516) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4765294659) (lf 17046683754) (lf 4765294659) (lf 4765294659)) (node (lf 16577847527) (lf 134704133816400) (lf 16577847527) (lf 16577847527)) (node (lf 3293511) (lf 1071964470836232230) (lf 3293511) (lf 3293511))) (node (node (lf 1318945) (lf 12080463924) (lf 1318945) (lf 1318945)) (node (lf 972891882211819716) (lf 134704133701640) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 202317723713616) (lf 108856349081608) (lf 202317723713616) (lf 202317723713616)) (lf 3359103)) (node (node (lf 129754989961386) (lf 9372062982216054931510) (lf 129754989961386) (lf 129754989961386)) (node (lf 6107619411) (lf 1130517865746268182) (lf 6107619411) (lf 6107619411)) (node (lf 2105595) (lf 7231799298206673846292) (lf 2105595) (lf 2105595)) (lf 14630871130))) (node (node (node (lf 1433759) (lf 1026938369496236060) (lf 1433759) (lf 1433759)) (node (lf 864795044787683500) (lf 126457259802696) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 105785658223678075989245982) (lf 134702925594672) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195173) (lf 972859988790001686) (lf 3195173) (lf 3195173))) (node (node (lf 1261056275651919880) (lf 9150548925446248644652) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 55530236715075) (lf 1117012562409242714) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175112393) (lf 891789696731021320) (lf 16175112393) (lf 16175112393)) (node (lf 3490135) (lf 7305793463174249873470) (lf 3490135) (lf 3490135))) (node (node (lf 1335331) (lf 8412553067204515938358) (lf 1335331) (lf 1335331)) (node (lf 15906513093) (lf 137998104838156) (lf 15906513093) (lf 15906513093)) (node (lf 2056437) (lf 107758448312328) (lf 2056437) (lf 2056437)) (lf 136348502523932)) (node (node (lf 3691421747) (lf 131953878499386) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1130522264061280282) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884026638398) (lf 7453205263087864905748) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 1035953267681312868))))))
set_option maxRecDepth 524288 in
private def p31729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eba495c0751fea31347e38b851f6e31ac7fc8ff7125601a27fcc1850bb6195c32c86290c5a1a4434481ab09a632247b28c8b0a2606e40e88c2e9fef04ec0344ff58bb60e7c1d18ff399163d94644492b92563fc67d58bf31fdf052464a4fab80a63eaa7ebc2e506cd24ae09d89239f523f5a48ec5d9123a248c29b892a9fdb30445a680ef179d3fae7b28cca9fd32fe47b28bfa83f307e40344fe780b607cc7f2c64f1fc71d6c34f4fe18e92198a539c5d914e629ac29b8a669fbf198c7eec7490cb107e632e81f90d4718cc3514fdb828a05245f24fd9800a0c7a7e9cfd31faa07347ebcbf3028a2f3a7eacbef028a2f2a7e9cbc5028a2faa39dc0510e753cd63748366988f1cbc33a4c35986a2d0419d8c3880eb311c633818100ea072c2f185e10bba176479a813b192e077c0f482c505823f4611782c71f993cd664b8c4718ce060403a81cb1e6a3f3e2ee85d900d23e9c32c82c70c5a0af4344822f03510f5e1eb86849f9b07cc7b181a89f971d643424fc98eb619c27e3c5e30bc2079a7e2c7590db511861ca814900d2195432c86250c5a1bcc36e83b908c20c727ddc75b0cad3e7e08889298ce218a4480c65700d11bb633a872f0dd923fe7dd865c91cf239c0948051173523f62ee85d902aa0b5416048b382b23e6a03ac0751f6e31f464b81cd188d18e604e80de87af1d6432140758bba17641eb82bd048617642ed8075121622cc1eb85dd057a18e47db8c7d05022f9c7cf824d0b5e24242fd8f331e5d22ce2ed878b0b22161c036815b02b205546778be711fe336c7b28ccd08320ff447e43d7858e18e41eb40758c7201d416383d79f42325a03ac5dd0bb20af412185dd1f6e31f449489010bb20af449388d30c7201d44788be71f3e093412483df125a22cc2d48f2f04020f5c3a58fc18ec21d02480c5db0bb216442c3815b02b233bc5f38c03089a336c7b28ccd08320ff44804fb78bba3eb602a8fac925324a46774f9f9f82023c04b8f9e92533edc494844d1f52300a7e1c24b05893f062ee85d9057a08bc06b8c671f7f19947dec1851f7706a47dcc6330d1524a67db85dd0bb6336c02b844512513ede2ed85910b0e01b4039815b02b205546778c03184a11ac22688e719b63d9420c88169f6b1d8c391c75d0e453ece34580690c6619727d5c5dd0bb63eaa7d6c1e9038918e631c8c251f5a300c0a28be71f6317742ec82431f5f0b5415e4fad82763ea62ee85db1033014c0904639827617742ed813d027e300c5f380531f550afe0c281a880eb17742ed85d9057e0af4163863900ea01fc0f48c67192e31f40c28fa903e61a74312868f036e3eb4601810b020a20627d6c5dd0bb604827d5c0a502493ea61638fa09f4f07cc7d2c0691f471a743ac86549f4307cc34e86250caa01a479ac64119dd24a60908c028c730afc31c85dd0bb217842ed858f0afe0b14039808102b2055467788ff19b60dc417784ca91ff300c61288e70bb6113440c48e7824e04a45dd8b9b0e77010403246418bb60e841ce863b999a3d9466d46398bba1764036806f05890afe2828507057d17fe31d873a857f0afc2ec892d124a0a044738b6d0a0213bc494891f095a16b42fd875f0eca190431c87350e3a157c19f84d4857f0afc20d85d90502140c2ff85a711fd17fe14082bf0836140c2ec85ff0a0224aa2ffc2bf0836172c3a786390e721d2c32082810a061764283855f0bfe23fe27789208bff1c642ec88e9124e12b426a833f16d9140e2d28f890bf50afe79a8505124a3cd415f850112510afe2ed8f351212176449682810a0616442c382bf0abe1cd432087210ebe17fc2fd846b0ae223fc28b8413089a056c06d8f9f9f36300a15fc8e719d60cf41a183b7199a32f448884ef057d140e28188f89f3b0ed41c34f9b8bba176c7ccc05302493cd614086b30bb223ea359c5a51e690afe2ef8f4109350af615f807f057918fe31f86b29eff3dfc35a4f979f0a3e267c4875e9f2b169c2e54f938b4a17f27bccf790d693e462e78f8f84463e363a686a78eba1a9a7c5c74f0c721b341654f898c821d2c2e74f878b4a173a364c6410d913e162d885fc9f07190436482cc9f030b3411d86c90d5f1d8435746a98d520b3431c86cc9eff1d843524f7d83fe088a7bdc0d304751d163a2857a8cdb17642dc86048c7b18f43364f798ec21d2a7bbc6390d6208ea37ec7610df93dd63a886a89ee7009401384bc9ee3062c0f581c29edf034c1ff46d58606003436a87590c453db62fc855f1ed71d7c3b087349ed337340e98ef49ecf0a941364f6580ae0eb417a83709ec71a143ac869c84e3177413c82709ec317741384f5f8bb2184c7aec27b0be13d6e038808102e93d66025832d0b860caa7abc04b075a3d5619684dd09c6166a208c5c30822012c1d6832c9ea7012c1d6832a9ea3175c21f49178a4214a448b4f4f8b121654209417d80d601e40bc417782fa01b40bb4f4d8bb217745144f4b87723d2636d8f478eb21bca20bc4170b1610427a2c4990be13d0e5ae844d16d13d061d4804b069e0bb41964f3f8b9a131479ec74d0e231d743884f3b8b22160c79cc5290be10f5e254857a878f0f1c1eb80849e6f1694274852b1e6b17342fd8f338e963cc63b0875e9e5f16a421385ce9e5b16ac2e74f2b8b9e15cc1104f2983e21592793c2070506096a0eac1f103a9) (ReplayFast.packedGroup 6 0x3edc8068c0d01de2d22806c15511fa0b540378172a00b05647d44fc78bc617840ef8fc700a2072c7d288af00ea0e7c49185dd03d2072447e802502fe22cc7e7813f028a2fa27d2c8af00ea0e7c0b089230bba3e945e5805503d207140e488fd039600940bf8bc111662ef409e8fce9f4b178c2f085d90362144c0c28bc503be073458d81b9124e14cc3488fe303ed24960e68b7a915f01d449181611f4a31242898bc90bc617842ee85d9200a302c16a82bd049a09245a281df185207344938925119a22bc2d280eb04023e3e7c785cca00b05843958bc89f4b2f240f488fd1037302c395c0ef168905862ee85d902b640140b041f598b2134c660416182c2056c7d58075124617842ef85db0e5607d47e0881b18b23d9462b83a3099e14b429b8fa50ade0ddc1b98b7f18a6073c01c8fe583ee3f9402f464f8eb6193a7d2c5dd0bb617645828a2d0366042c579cfa503ed133e491807515e6248c80481f70d3a18942675009839a30a2579c5d90aba14cc62e83771f8e2dfc0e78926903701d40ad8fab02c207d47e0872b1246176c5798f6510363f760e68c3a95e701d42698185124617742ec8cc11fba242c5795007998a0ddc5c7490b80ea248c2ee85db0bb214e4296853720120ddc7e3890b200e234a804c9230bc2177c2ee85db0bb215bc5828a2d200f042c7e74fdd80ea134c49181cd18713f5e11782be9f83176c5f68bfb09a63d945fc41f58e56056c7d5892300ea144c0fa8bed170a31e60e68bea970b06142ee85d915e706e434786910c4a18a434e8687057e08bc15e82c703e507d603a872b03ea144c5c28c62899f1a3c0dc8183185107d603a872b0a2605844918281099e31e40fa81cd0896176c2ec8b010a662bf4285850115fe2bcc2628f931f633cc438741f5830a144c2f185e10bba17640dc868f0d221894314869d0d0e0afc11782bd058e07d429981df124d3cd62bd8fc10e1d31e603a872b0a262e1622685db15691cae0ad8fab02c201d449185dd0bb617646248bef09a631c47b28c7318f60e7c0a4844d00d2195432b86590c4a18a4316869d0dd21a2439581a9045e0af416381fb16f314cc2968b008e57176c2698c711eca31cc1cf890682c3056c7d580750bb605847b2872b200e312463d8bef18e60e9463d844d029201a432b86590c5218b437486890356241e00583648e57056c0b08fab00ea248c395881b0a262c6c5f6890718c52c6e0c28fef124306e4343890d8eb61a42483c075124605840ad872b1036144c0d885e30bc2176c22681df120d206e0ad85db1eca3eac5fd8c5919ae05240c283a51f9d1cae2ed8f651f5607340e7872b0aba206c5fd8c5919ae05247f783a51f6524167ee868890370e7c289881b120a18b43448fef1851241632c806902922faa40dcb9718c633847f783810d0e32e431482e11e691cae7d5881b073e144c29f872b0c5a1a244828fef18c524162ed890d09ea241457b490d8bb62bf4482cfef089a2fb240dc1cd0bb63d9461d4471811201920b0c15b1f5601d449185e10bbe163c2c384e918f2058440d81cd08e224142b78377121a144c61d490da01e176c57b853f0e5618b43448fef17da112c62c44718bb617642ae901103662c7c57b890d0a6a0ddc4908069021611c460049218cae1964314862d0dd21a247f78c571fae3162486cc5d198a2ff47f783a3201a1a22482c5dd170a2c6a40dc5e30bc231e40d881df1035232e2978afa9037058463c85870b1e13a40ad8fab00ea17842ef85dd0bb62414465891b1242144c2b7837717f6042440d416198f2161c2c784e902b63eac03a89230bc2177c2ee85db1f8e3ec48048b79039e2414465891b1242206c0da856f021240645f68be9121a05847e74b7996fe2dd45bc8fef027a3eca80cc3d1124140261d283a3199524862ec891b124214bc48e4c7982b63eac03a9007189231c45a483a320122e0401686db067e0d0463a8c792036022c80c501b97022fbc80b8c0ca033056c24a8174a02f04f4094901580d20174809c6550eb21932804d007169231c4804833f067631d41c08c6e9123206c4188197112140462ee85d9144614bc50e46db805a18cc02781ab0c86002c31286db063d403e1cf83a319814036316810b20153f66370863780d218dc32f46338d0a1a2c31286330c861b7c7ec5009a00e161c2c784e902b63eac03a8923189231c45a483a320120ddc63982e5063e1b6c36f86250c66190c345804f000606aa805c65900d140262f085df0ade287a803c15b0bba1764802c1e92007090c1624a1f8bba176c5f78c7118ea2d241d1855d15f2287c085900180d2195432c86250c5a190c36e8fd99fb2013a7ffc7490db93ff634587070dbd3fee2ee8b1b143e06cc0fb4ff983563fd60bf81c89fe33ec46114fef830a06aa7f6c2d502e52e160d98a1e92570b941fe83249247248c0ad81551fd9248e4958051189a01d47fc8c6b1f8601ec0418fef12462e127f7c1851fea176c2ec8fab17e63fbc0d584cd09a632247b28ff1191601a428986570c521ba464a844d16020dac29982dd15fa14341964fef9f562fcc7fa8fef0d113f0e2ee85d91f853fbe31686591fde01a27fcc5dd0bb207a47e1cfc305813fde269831e970b3fd403486590c5a1a247d78b851fd93ebe2ee81a9057e05fc63581e903912e162ee85d9045e)) (q (ReplayFast.packedGroup 6 0x3f3c636820d0d6a1d8435281cd19aa3fee10082209fbb0a4c7ee822f1ff6072c7e78c6d186207346404fcf80a617747e74ffb8bb21774659815905893f7611782930bb217745fa8cb3058a056c0aa894f977a2fa40778b388527072c2ec85dd1fba0a4c11782911012201c4a78bef038e0714012807f17da08cc06f8bbc929f176440481cb0bba3dfc4a78fcf838e0714012807f1f35253e5e5823318910a4e10686b50ec21d2c1498287129d0a4e7ee8281039617642ee88091f9e3dfc5f782931f8f05fc0e3494f8bb2253c125824d14de24e4536494f8bb227644c9825313ae24e62d285cc841b3f1c1408fdd04be0834103820105263dfc7e782871272253c12489928527072c2ed85d90bbe17842ee8bef00aa071c0e28029010607ac1b88beb17da2fcc6018bfb03a606a41cf8b750d161c1c32e86ef06ce0b845fb838117fa15bc2ae806905262c9a7eecfdd17d607345f94fdd8502178c2ec85df1fba0a441418fd514dd3f767bf82811f9e0a1c7ee4fdf85b604860a881209fbb3dfc2f185df1fa6264c7eacfab05b53f4e2c98587048d3f3e2c985870bb2091c4ec4fc784ba081c1008cd599aa2d448028b3899ab33547d2cbf51f4a304c7d5c1511f513e967bf80ef17a13dfe0ab8faa9e87014c2ed85dd0247027c0914cd58bb21774659900512720b040ad8155177a03bc5f449398496093c49c4cb383da058261cc2070522097239dc0870e7530d62ec81ed075630ae2b485548ebf1d843af8f92980f080412e86b50ec21d2c2e64bc597de144c5fd4b8b9e862ce25c2c4e10ab12dee2ec8b1096c30eac0424b5585ca0032312c3a1073a1892597c5d90bba056c8014b1b82c207b42ec8fc301022c462ac84f50aa92496024815b12492ba62ec85510ab2156c1c881f8924b090c06f468f8eb21a3a331c663124a2e02532c5db18e63d94638492380aa07a42ee81c50392072c0bf8fce923b29cc459c02d00b922be15f81ad09a631c240dc0690e57241415f46db8e921a22331c1d3039e30aa323c7490c8d18b62898c588c4b31647b28c56830f01a47ef80d682c301d42ee85db0bb20584457818718b22f2402b8f6518ae0e8c31282bd045e1cac60588fd01060dc401388b317da051404b80690cb218b433180d707fa318a312c18702c22f2416a881a89a33dfc12e44cf8ec21ad20c3c8af02c201d449185db030e3d945ed8c3b16ba060426784d10c4a07cc16380ef01e6307466a8155123518962ee85d90d3a189434281a9045e03bc15e82d51839134666883990aba07dc34e86250caa1a140d480cf00d1133e0e581cd1f6e31ca0c3c8af02c201d449185e10bbe163c2c384e909a2133c61d8c3916820e8c26986db0ade30fc2ae833f152618cc283850f035606b45888b21030e08d479f46db968230e41bb837316f630d436d44cf80ea058445784d10302133c5ae81f5201e33040d58633067e0d046688cd501de30740aa82d51237022c485c49502f5133e0c080751246058445784d10b0e163c27484cf0bc2177c2ed80571236134c2968b59123a15bc1da83a714e60dc40e98027121622cc7e0491d8bc617840778c1b11fa07a40ef8c71039a247248dc1810b0e163c27481ab12362d64077900d18352746177838e923701d41d186850c4a1a743268923123627441bb8373165e2d540e9803900bd274603a89230bc2177c2b78b610aba07dc7fd81cb1f6e2d2248dc6850c4a193402b85db006218cc19f833b01de246c60f8cb311fa0bbc041837092370ddc1b98b8b0c53074c02f44d197b62f1459b8bd903020e8c26981ab0c660cfc19d8bdf06e62f52267c8af02c201d449185db13a22ba42678bc917b63d945ec8bc509a6073458d44cf9246058445789d115d206c42c385dd0bb20af411785e30bc2176c2c78b851eca13a426881df18520734267891a89a3176c03a8923115e17742ec89d1057a08bc0b08ae9170a3d940d88185057e1a1c314869103720734532815518723ea41d18fd309a12e1662c8185057e1a1c31486911fba06e2574c0750bba17645c28ae918e6316402a81e9038a072416081cb02fe04ec6034ae98bba176415e822f00ea176c2c7858700ae3d942748ae9010607a41b88c4918e2009c1d184d3116606b47ea8fb295d3176c7b280570bba17642c88587058202041b88419005207245748c48970b17742ed85d917b62f2c02b81e903920b04014808106e1274645781610bba176c2ec8b8513a22f6c5e580571f8d27465c288af02c2248c03a85dd0bb617642c785871f4a015c7b284e913a231247e3c1e9039200a41b8824b01020b124e8c5db1eca015c12582d51f8e020c0f4837118e2303416e83a309a604fc4e880d31fb20c927e3c5db1eca015c2ee85d90b22161c162808106e2106401481c915d331c463d84d307fa2ba27d2c5dd18e6316402a81e9038a072447e81cb02fe307409f8c079f9e0e9466b4b8585aa2992539c5db1eca401a532c16114ca206c5e44a65924622bc0b080750bb62e140e68bc51876301c7b2813f18720e8c26848af80ea3f1c2898fa5115e0e7c49184d1027605145c281cd1f522faa4b8c5d914ca29cc2998a6e89a306142ee85d91f9e01a40e686550cb21894316869d0d123fbc15f84d1045e08c415e82c704a6093c0fd853312e22ca411090119f1a17327e3cfa51f8e) (ReplayFast.packedGroup 6 0x3bc1499013058e07e47df87b30276020403f80790bb617648118ca5072e01a432a86570cb21d643ad87490c861ba434481ab099a156465684d3193e3d94650844d06ca0b740029029865a0cd4027502398261ecc064902903561a2c38386df205632841ce9022a057020403985db1eca0dc464f82dd07fa0e841925029810201fc03c85870bb216442668559195a134c64f83570662104c813c4951ea1408e09d86fea0371d743a1c7430af53f7e3d980970276176c0d4868b0e0e19743328fdf01ad3efe0fc80ef00fe17642ee88fd057a08bc04b8fbf183a0e7409d8fb320353efe09d808100fe01cc2ed85dd1eca0dc460d802907fa072406b8fbf1819404e654846991fa308a149c1f90192048c2c985870bb217741408233048e404c1498469180225e4811898492f304ec040807f12f206b434587070cba01a429d8b7b19dd25e6040807f0bb2133429b855919dd194e329868a88d308cc80980c90246020403f85870bb217742c8902708d217dc143846b180625e42ac84e1083111a6091813b00fe01cc814846900d219643a48689201940a62ec80c9024604ec2ed85870b2226f420c8f6517f60e7403481870cb2001c7eec7491fb9409e80985d9140e0a1c811c1091095281e04b813b0bb217744c2846f08d6061a0fcc0ef0192048c040807f00e6176c2c985870bb217742c88bed181623f41238c4f18c607e4810844d18b23d941b88c57083200a41fe81c9189209644bc828b140d40862ed85d90bba404c141828b142507e6631862500fe04ec04080730bb217748108c670aaa156c8118c49038a072c0fc8c4ca04b176c2ec85dd131a296414889e4a04701fc04085d92042319c2aa855b18c61894626813b201207e2810c0ef1816318c03f80c911fa313c2c98587048e048c5f685db0bb217742c885f72042312412c89851426113462c80d31eca1064503502198c601fc312813b00e617740e281cb1f4e313280fc259052d407632386a08f6701fc03985dd02fe06143d94b9f899a1562312c5db0c49202616481fa8ed30cec18f41239efe05640918151020604842f185df05b61da45e7412382a23dfc03985db0bba20240778123173d406e03f80730bba0afc0d48ff59fea303280cc3a50c81241648281aca027176c2ec85dd138a0a1c4bd5007983a3d9460d4fcf80d20a6c4f7c65b0e5e1b0a3b4cf7f02a22f040ac8bd105922f94801813b00fe17642ee80691f4e19540e587591f9e1a745e581fb0366156c3b489eea007176c1ce83a117b63d945ec4fdf87fa327c7b28ca1073a01a27eacc8104662f3a7e9cfe10ce53eee00680691f76189a34bc7070d2d3e0e601825918f91b663a486d89e9b027449246e18d8e1b8233bc7070ced3d1e809806896eb01a41dc8f470ca92c6e6358259190127a640382d0901303ac40449c7850e0b2a490c7630d6f1d7435b48cd8e5e1a52404c0f51781194e3838652900f1d3c36646378c6e1bda3e0c95f0f6b02e443b47918e0e18c23b4cf7f0bb202042aa8be50bee2f9a35acf830d691d3e3a8874e8dff197403444638dfe1c343b4428581d2088a106c201044504861068b1b050a3dfc2318bd10242304c0778b5082431e442ed85dd02411ece0e48c6c88c73dfc2f185df08c63f4c7ea87b288c7164c2c3824705270b1c2ee87b505263d32142c20d16362fd423188070bc617840ef8b1b17ea0a142ec81eb18061f0456f47b38bba2022231c28516362fd4106822f17da092c23181eb1806176446687b30f8229ba466cc030f823d323d9c5d9050e2b7a231cbef030a248415f428596362fd42f185df17da0a143d982db0496118a404c7b513d1201e2ec85dd16ea23323d9c20d0f220a14163824b0f651e462f185e100aa01440f1879088c7176c2ec815302de2ef4600823313b2270423189c68f672fcc10687b3201a1a143ac869d03e51f062fb8c008f671ecc58d8bf5041a178c2ec85e10bba0a441198927100e1f023d9cb1b17ea08342f185e10bba23343d9898104661f065de80df004a07240ef4285841a178c2f085dd1fbe401c5f48285119a079c0438172850b401c5f48fdf1636400c0248bed17e62fd410687b5045e17643e08287050a2024806868b0d0a1c1c3ac865d0d3a07dc2ad80690bb20e4404285550116300c1cc8bfca01b177480647c18bba1f040f986a10e921a24806c2bf03523fd45f7500796362fb45f98bf5041a17642ee8141059227a453781f31f4e0a4435083910e921a240d68b7b0a7a300a7efcb1b20063f7c0a98be8a0072fb45fa85930b0e17745de824704661ed44c04fdf82762fcc58d8bf5041a176c2ec82c914aa29bc7d3846f18013f7634481a896eb249c14888bc8f6b17643da8283052229ba3dac5d913b20a1c4c946c985961b2435a429385162602106c20d1e9a164c2c385dd05262dd47bf87b519023f7480189e89fbb178c2ef8fd48f6b17743da85e30bb6177c7ee8fdf13d140167c682209fbb3dfc7a685930b0e17747ee90038516091c4c04fdd83963f3c63ccc6d186307346184b7597e608342ee87b5039631e40378beb039a074c5f78b75038e00540324fc387a215ba66ac1fb0ab6153a63cc5dd041a1ed40e581c518f22fba659c55b0aa1253e2d784650bf90836106829399663f0c47e8b2f02b2253a106c29319023f741498bf50396))) (q (q (ReplayFast.packedGroup 6 0x11346504bf594ca113463d4bd580d22f2e32a87591793190c0274bc582422f146014bc18a260daa5c7c0330676013a5bfc37118e529663ac8a238de60eea1b1c2590012002c08a8363037525c61fe8186923b403c666839b19b507e632a806882bb0ddc65041298592096446141138ed201a2039c13b010201fc2ec815d02b6054c08985550ab601cc6058c4f18c6189403486550eb21a744048c4c80e701fc089815d02a601cc2ee812903f2308c64a82c9205605fc0c281c918f5239e5f787b3830a1992320c5db073a0e847f441f9810201fc2ec81130ab213340ae81530276176c0fc86410cca0e741d090068c8301fc03985dd02fe061481141f9825202042ec807f022615542ad813b0c8207e403482c90ed33e8c0fd4641810201fc2ec855900e617741ce83a105320b24815817f030a0724532429989c232220fcc15d02a6304409d86370102176403f81130aaa156c2ac84e10ad232246478489067e0efa094c08100fe17640898559099a05740ad813b0f6632a433281238bb60e741d08ca11eca327a089c15d02a6056c091813b010201fc03985e30bb6177c2ee812918ce300c6128cad19de190403486590e921a240898c7d039200a40bf837119b611340d4822f20420b6c81241138246300c09d864100d2195c3ad86910ce2020403680730bb609640c281b70396239c0878113001200042268cdb1eca0dc466682ef202e32f45cd833b06ee1184671412982ba056c09185db0252318c6548c0103f231ec12c8299073e0e8c361cfeb19ad0a660fc8c7b030a04ec04080730bb601a432b86590eb61d2434886dd0376144c66b8f6506e2332c16e82ef09a61da465c41f98276020403f807900e6176c2ee81c9005205fc1b88c4319ae00c41cf866500d21334269865519961d6414c412982ba054c0ad813b0bc6176c2ec85df074a0b6c09486c300d219643a486dd03f224746058c4f18b231342fb8970937f0b2452c491d923a177c2f1815b02a60b6c03f80730bb617642ee817f03021ecc0e48c2f0bee303463989718592113452c491d874a04ec034865b0e5e1c1432c87490d1219543ac869d0bbe178c0ad815305b619940d484d3045e26fc2fb891d12e230742269020937f13341d2813b010201fc03c80730bba328464f8c6d190211340e481c50052072c19981f707e214cc23f491d8bee25c4164891d204125c61d285db0bb229644b8891d889a322a361c5df0bc605740ad815305b60e94091813b00fe01cc2ee8bed17ea2fa45f98bef059207240bf89708253177c2f1815d02b6054c16d83a5024604ec0948bed17ea2fa45f98185059225c214cc643205107e6040807f00e6176c2ee836106e200a416e82ef039231bc62486c314c904a61d2813b00d219643a486890dba195c3ad86e90ce219543ac864d02ba054c0ad808100e6176c2c7858703f23d941b884e905ba0a6417783b506ee26fc5118a07171e04a448e4a2398a62dfc019812900b9281e2698fee937f302c60d8c170d87134c3b4429980e602042ed815d02b6054c1d2813b00d2195c3ad86710dd207e41b882dd1eca19643a486dd0532302c60f8c1b067e3fda14cc15d02a6177c25085db02b60e9409d80690cae1d6c33886e90cb61cbc36181f91eca19543ac86f30c9a17642ee89bf0bee096414c8a23143205a4244891d09a631724dfcca5193e122414dc33f077107e61d2813b03f226fc650844d0a260a6a4dfc5db0bb217742fb8259088a284a0fcc5db0bba07e460942938a2628320fccc1d04b2144c2268a0c82bb057409d807f00e617745e48be503f2400c1498bcb039200a44df8be70cca020403c85870b2213342698bd906660cb41ac8412937f05745f2808100fe2f2480181f9027617644c2429382ba2f948018bc903f204ec040807f0bb20a4c5f389858ab225e626686659f6606aa149c15d17922f948018123177a04ec03f85db0bb20a4c5ed844d0a262c042fb8bd111fa2f0403486570eb619c4374829b86d600240958110852704ec04080730bb63d941b88bd905ba0bbc2698bd506763f6418f41f980fe01cc2ee817f030a07245e5415d8b26161c06481f9052631e41408233048e3efc4bc82810192048c0ae8c95012e08cc14d81a9030230ba14dc13b0bb61a2c34487070e92199436080d705361194235902502de26fa4bcc1f9052631e411980c90b26161c14082471f7e3f7c5038cef0bb217747d08c7b04b226144bc89809f4304ec040807f00e6176c2ee81c9038a00a40e583711f4e0e7c66b4a0784663f7c7df8123027601fc0398a071f4217dc1d28fce93df27bc0344fa18bba3e847c181cb03893f7e040807f0bb215642aa84cd0ab63f567fa81ac9f7f048c09d808100fe01cc2ec8c01201a1a1434487590e921a74360829b0bee300c2aa855b03f62fca503c5db0bba281c4bd4c7982463efc5fa80ef03f2032403f9013052631e47ef497180d2195432c87590e921a7434481fb0356156c29684cd12e131e63d9813b00fe01cc2ee8fd5205632b41d28fa70396071463c502b810201fc2ec85590aaa13342ad81ab1feb3d8c0fd4fbf80fe03bc14981f911fa020403f80730bb217746088fbf184a15642aa84cd0ab607ec35087490d1206ac7f78ff4a04707246064fbf8a560582149c0ef024601fc1498fbf17ea23f45f44fbf80fe) (ReplayFast.packedGroup 6 0x401c64b4a1f8bc2178c04180770bba040c1da833f06d6287c0e281e7062201a432a87590c861bcc57483b3067e0c441bd83bb0aba2e3a50fc3110b0e163c27485df0bc215bc50f8c7c95d331346178c97030228b21b5c083067e01cc2ec85dd06d605247ea8c63192a0b0416282c7045e11945aa8c7a88cb020c03b85dd039207141dfc17f03963f321b5c08300e617642ee9001058a08bc1b58c6300d21cac232436b979601cc2ec80830bba4004162822f05820b1c1d7833f00d219643a486dd0d122cbc1b582bf18b10dae03486590e921b7432b875b0dd219543ac86f3067e00642ec82e517020dac18e84cd07e21544574855b03660efc2408fea965f020c64582e5063a0ff45978bce979711948004985899a32ca232c08300ee177419f80730bb20b041638465038a072c03486590e921a247d3850980e6176404185dd058a08bc03b8faf189911962ec8c6b189201a47d089850ca90fee295833f076a00642ed85d9179601a417286550cae3f3c65c87590eb613341fd83f30de61ba42a8836b0ab612b41df851908ca1c8454787610a121d2c2e58b06a0030ebc041833f0bb201a432a8fcf0eb2133437985510ab60eea7fccff71ff2400480690070525403665283a9193d401e2ed85d90bba09642fb8a12a0033fdc67183a919993fe663a83a918e13fde1d583b119893fd61d58ce09e9301a47a486568527176c2ee8ccb18f633bc7b282590526335a7f8c05100ae0e2a7f5c5db0bb217745098a0908ca28127f4c2e506c93f7e08a8001009d3f6e02280be9fab051c0a48ca89f9f19643a486dd0cae1d6c3388b8116fe32b46504fa3872a3e8a482c90500d131862fb8f6315f60fcc18b8c6106ba2a3a1b1c36306c93efe3ad86e883eb0cfc0fa4c3b98760d927d1c5db072e0e4c3614fa180d219543ac8643009e000c3324f638bee11fa0fac311063a0c8c16e82e518e607d466d4f498eb61ba41b24cb98cae19643ad87490ce21b7418e8cad828e006400482e5022a09645fa429980e617642ee81ed05820b142aa8559058e08bc2ad84cd09c20a647ea8c5698f301a432a86590eb21d2432186dd18760c72639c5db18a7015c1b84c438de60ee250fcc6b1892134c50f4a25828e289261dc005009d30ae6158cc118e20e4c60f8cc498570e6c1ca8c73183e33425c2c5d903d62e1260ec5dd18ae31c402a81eb1ff12fd66398c1f1795289604b8233030d00662ed8019088a2fd47b28ccb185628946548c1d1fb604f47f84c1d99de318c1d18185145b134c3324a25828e09646778c3b0bb63d9466583a300d219543ac864d192a40045128ce106ee30745cb4a258bb2177c2f085dd076a15742b78a2d0a6e2892615c019088a33bc2ed8bf51eca332c1d18c7b18c6134c6158ca9028e30ec2ed8f652002332a61dc5db1eca332c19d833f19720dcc6704c2b80e617642ee805503d23edc63181c9058a0b040e5817f045e0b1c0d486850eb21a740f98c94983b073c6054c1180ea32b25c7cccd171e32f2605c02d00bd00662ed8019088a2fd402b8f65075e305c1b88ccb18f60b741778cb900660cec6058ce106ee2e5c64a8c63039e06140db804f0c8e1a4a605c395181607b4654814717a9302e1ca85d90aaa15642ad84cd07763d245bf4bf5888a112c66b4b9183f63d8c15f4b8187260b945bfc33f063d2d5615f86850c6626163ac84cd0d3a11842a844698bba01540e4801d08d104a66458c730502178c2ef85e10bba022c0448c1d05b62e440f181cf025111a62f185e10bba015461581c482bb0fc40704019821604345c0815d003201ec0f68b55195100665f28019195203bc23444618ab607ea00cc5dd04b22d5463d801d003207220aec1090216261423083b517ea07b40f5815d18da048c640802d039e3d1c02d4461930a176c2f08b7f00ae0ebc1b882dd05de0e3c02c8bf503da05742308c0a97eb2dfc1d78b7a96ff26142268b81182232840f680ef11fa30724c2c44d0bb6177412c8985003a006400f807b00fa07245bf4b81821a042c0248bf516aa2e046544b5580e6178c2f085dd04b231ec02a81eb038a305c0e48c6319ae05fc621803116aa33841d58c2a96ab17641c9866500d2133432b85590eb60ec43138b5519952fd6024898517ea2e046054bf580922614084810b07422fd41da8c35187605725fac44d009226142ed85e117ea015c1d7837105ba0bbc1c7805918a607b4230815c98a711345fa80570bb60ebc1b882dd08c22cbc6524bf59702328247fc8ff00d12e060f68b2e930b113408580730bc617842ee825917022fd402a81eb038a07240bf8c17198226141d48c2b810a02240f34c178bba01540f581c90052176c1d78370930b17646608cd118b20ec41cb898497030964084810b0742305c61583b5183e2e0461dc02d202930ae1d0844d00e6176c2f08bcb00ae0ebc1b882dd05de0e3c0438461010a07ac63a4c178742305c1da8c1f181a2e04612c02d202d307e1d585d903d630aa60bc3a1089a176c2f085dd1796015c1d7837100520b74177838f00b211845c081eb0391118619f84609797334419f8c3b00d200c45e54b8799de0ff45f3415d995232945c3844d02b92e0663d8b8118ea11341bb8c7298272f9c656809704b2045232fc65f00d130465f2844d17b518ee2ed863a9817176c64f8ca91eca)) (q (ReplayFast.packedGroup 6 0x163c18884e91faa01a432c87490d1219543ac869d02ba177428a805506d6156c57981fb039640840e3822f02fe06a21b5c5870b1e0c4427480190bb6176445784d306d62cba457c01900ea118418880690cae1d6c37486550eb2190c5c783731fd2336a28ac3110bb617642ee8c7d115e134c505829115f50a660e48299038911862c3858f062213a42ed85d90bbe178462e856f19c6134c1b58af8800301d47ea85d900023fdc28a84611246313c0c28979141d248e03486570eb61a4433880751fee057400c85db0bb2177412c8a13022a001c0db81cd1852241e03486590e921a2432a87590d3a176415f897905163352230c0751faa145403486590e921a2432a87590d3a00047fb815d0032176462e8ca5030a0afc4bc822f0a9e40842304515924601d47ea80011fee01a432c87490d1214545328c490ad201a432b875b0dd201d47fb80190bb2153c395c90712f10006000872b02ba006403486570eb619c43488a1f189e096408a8007201206da50fc6590e921a241d585d91fde1334507c5690a9d1cae0ae807518ba32940c281470e56073461f400182ba006449183ab183e31b40a380690002195c19d875b18de19c43748373195a0d945fa492382ba01d42ee8c5d18ea329402a81eb039207140a3829982fe072c395415d82ba05840ae8075186a323a0aec075191e32040a3815d00d2196c32e872f0e0e1c14398829919120ea40258c81192e051c00c8073192a2ba47b185f718d60fc423d8469090201bc36ec6dd0ab6150c1ab84cd06611b761d4835707b50a660ae8019143d057603a8c8f075632040a3801900d2195c3ad86710d221ba40ae8c8901322e141b18c6a82bb32040a38075191e006460f8c6b1636057408a833b011e024c6428fdb175101d67d1807483eb0964119897a8133176c7f94075813205847ea809903ea0ed42ef85e10ade01d400c85dd0532304462786dd0aba2e7c02a84cd15e619940e58fc68533026403486550eb21a740fa83b50bbe17842b780190bb617642ee82990aba2c1450783fb850e07ea14cc09900d219543ac8643003201d41da85df0bc215bc0fa829900960fec31d8c670e86013c19a8349068a33ac65e82ed0656232e1f88409144a2f9a3a1c0690cae1d6c3748019000a0d9236ec5db1822327c636855d1eca2d521fdcfd50bb6006403a8099076a177c2f0856f03ea0a647b2808300ee17741fd8c111942157457e8af30a26072c0e28c6c87f7006404c83b50bbe17842b7808300ee177436e81c9038a05fc0e5872b18ce0fec631472b80d219643a4868900323e9c0d4822f20411b7603486570eb61ba43488671076a177c2f080990ade01d400c829307f618ec1b18c7c87f7176c2ec855d0bee2c1214cc58f0b0e33342748b9e83eb0ed42ef85e1013215bc03a80190bb617646408c89192e3d946458c950bee07d40a380690cba1c1c398865b0e5e1c1432b875b0dd219543ac8643003217dc23d8543076e30ea0facb010a5a2c1204cc075013207d414c80730bb217740f682c5045e0ec462b8ccb0292248c034872b18e107d664483b1053102667ea807503ea0fec2ec8099193e313c5c28c6d030a25e42a7855b18622bca04cc0750a5600642ed85d90bba01a432b875b0ce21b7412c8a0d14260454003809b01321d0c50584ad0b5a135480d871a8e8713844bc8c568dbb01d40fa80690cb21d2434483fb0a2a31c4000804b09c20cd41a2832d05da31ba28ac5d903d62e142ac84cd18390fee00c85d90bba01dc04183b11faa315c64f80690caa19643ac87490d3a1a241fd84cd0aa2156c57981fb039640840e2822f057e31c21fdcc571fde30720fac52b0032176c2ec85dd190232240a38f6507622e146458c6b163631340c28a0d142625e403485151416195c2d6875b09aa19c438d81150eba026c04c874280eb0ed400c85db0b1e161c2ec85df0bc20c441fd856f03ea01d42748b9f165e3134269836b91962bda0fac3b50bbe17841fd856f06d60c4400c858f0b0e13a40fa8069028e30445cf8c8083eb0c442c3858f09d20ed42ef85e10ade0cfc32a86590eb21d2432186dd0d1207d450f8b9f170e01245474b9f8aba2cba547c3f100e6319c5c3804f000606a411780e4943f0c442c3858f09d2176c2ec8c81189a325c64a85f709a62bea1fdc36b067e00642ed85d90a560fec14081ed0aaa156427984f1151e1acc54643fb9faa0dac19f80730bb20fec03486550cae19643ac875b0e92190c33886dd0d12287c12c8c4f1f420afc02784cd045e00142ac831d00f60fc406980e517a1057603486590e921b7432b875b0ce206c400c80730bb6177458d87af022a023c0048097063a05745e743fb87f60dac19f85d900d2000460b81eb173e3f3a000c0690cb21d2434486570eb619c432a87590d3a190c00c85d9189231b47d0804f099a0004001854f022a06a42ad828303f50fee6408c6b182e07ac1fd8c9496ab32842898afc943f00647ef450985ca3d221b5c33f06220ed400c858f0b0e177c2f0836b0ade13a450f814718222cbc2ae850919012cbe2ed85d9160a2bf429b8af88a13313428484d30c65287e1b5816106d6287c0d8833f16aa2cbc6314b55836200645978c4f200e319a597c0690cae1d6c33886550eb2190c00c81031f42013c269800118223e0c08a4ae99902) (ReplayFast.packedGroup 6 0x57404c805700ea000403985db0bb217745f68bf3024a2fbc0f482c1058a0724163822f005211941b8412580022fcc5f6809900ea058403a80730bb217740f683af05820b142aa82c7045e156c5c8409982ba0262090c72f0cc1026603a800100e617642ee8bed17e6026402a8fb703d207240e582c1058a05fc7e8409980022fec03a80730bb217740f78bef03da0b0416282c7045e2e4415f855b0d1615542a8870707560ec426686df17fa2e045fc407580023e9400080990bb601d47b28057000201cc2ee812117f23dfc092809f07f5048603a815d02420d840008c0317da3f041d188e706d631cc1778bf706763e821b5c00118060e8c1b08fc106d62fb2090c5db1eca000403985d9075e305c639802705de3e6c5fb8bf917da2fbc019833b009e190c3ac86550d0a01a47f78395099a283c5fe407580ea0eec0ae8001180607bc5f98bfb17f22fb41cf809900aa000409085dd00d2195432c865b0eb21d2439786430d3a1a243828467177a08cc48281a90a5a05fc28a446780aa000403985dd180217dc2338025013a071c0e48b9d039601bc0fb81f301ea03e42ae82c717d22ffc4858bfc88cf00040398c010096037c070822f07e210240d4847d17fe000c215804e877701d40ae8311123a00046018bed0132134c000866503022faa1b5c0550002177404181c902fe0264332407586d601d40398fa900022fec5f6800117f22e145f7818502422fcc2ed85d90bba0264600864112f2241c2a7855b15e606cc2218a1286d7057403a800117f600045f68b7b03d62fbc0c2839b0bb2026403486650caa13343ac854f0de6156c2b48bfd067e0eea03ac0730bb6177403b83b106d63dfc092809f00ea0fee5ec80eb175d01d62ee80770bb601cc1b58125013e3dfc1d583fb00ea2f6c0758bb087f72f7c0758bb480eb0e440008099010601d21b5c00101320eac1d8839101062fec5fe807517f107be0008bc482bb01cc7d4412980d2296432a41239f8a190a04cc14b029e2f947bf8c0080eb0cfc2ec807500d2133432a85510eb2156c51140759fb22e0200cc73f0da61b4416840018032058400080190bb20e440f68b108033000400c81231951006603a85dd0bb600640ae82590f5e0dac0f7809900e6318c665812912f608cc5f280e501be102404e8ce701f22ee2094c2590bba00642ed8073049627941648c23011605ca03ac01900ea057404c81ef06d6096409481b10bc6176c2f085dd14e60ddc0e781e3119104a60ae82590bba00642ed85d9142600042338a0908e628141ce86250f5e06c4039812919820fec4bd82930466093c80188511282037c05c809d17610fee03985930b0e177c123840904960efe0b9849e86d707bc04c815d00020e84654800107420e6c00c82590362178c2ed85e10bba335c1bb81e3172e073c46441ef800201d42ed81ef198a3d94668839d19c107be00080750742338204cc00103de02641ce8c948527408481241ef80020e8464a415d8002057480c8cef07460e7c2ed86c282bb0004089815d14ca0e7463d415d874231ea089c391182e2e146154001800205842ec800103da01d403985dd02ba07bc62e83ab0aaa156c16082c718c6052408941ef82ba07bc03985d9000217740f682c5045e0b041638075057e1a2c34287070eb2197434e806903f605242ad8ff50aa907be00081ed02ba01d461a80730bb21774162822f05820b1c63a80551f6e07241df8c5c800301d47ea815d0032176c00080690caa195c32c87590eb61d2434e86710d221ba4344836b03de0a4c6528c9f189e30447b28ca11fde2f0426682e11e82326a149c01900ea3f542ed85dd04b2283408a8007036e073c53982930c5a319a149cfd50032096408a808f0bba176c3d785d9142601cc15f8fef045e0fec06f8c1283df0dac03a8fd500d2195c3ad86e90032176c0f78ca5193e313c7b28ca105263d0464d829985c20d92149c0690cae1d6c374872a83df0dac03a8fd5000201a432e87070e62196c3978705003201cc0f78c6718ae312462e804b0752318c2348f630bee11ec03783f109021b720f7c36b00ea3f5400080690caa1d6434e815d0032176c2ec85dd08e207bc02a829908c201ec0378083099a0a4c31d83fb160214b45828af30a1a072c1968029038d0fee2ed85dd0a6e14cc1fd8a0c8c77196c39787050caa1d6434e80730bb6176466585f7160211ec296848103f62024163817b18350a4e03486550eb2190c31d8ccd0e863d040278cbd066a0d1c19888cb19d507be1b5800102ba01d400c80730bc6176c2ec85df03de31f46388ff900960a4c2fb87fd010a022c16d89bf181911c62ed85d90bbe178463a856f19c611842668b79165d118602a80690caa1d6434e85dd120a1994117817f2042071c0e581f2853301540ae85dd05310dae03a8fd5000201a432c87490d12195c3ad86910ce219543ac864302ba0064188846106d611c412c8c4f140e3042238c5870b1e13a400c85db0bb217745068a130f6204545058007012614dc0db8bbb171e072c0e7804508e22e6a1b5c5870002163c18884e91faa057400c85db0bb217741b58c4f18da304402a84d315ee199457d817f0a5e14560e381cb15e50dae00c8075000211842c3858f062213a47ea80690cb61cbc38285db0bb20dac6338c6118c50dae00c80010b0e)))) (q (q (q (ReplayFast.packedGroup 6 0x6260c4818b0b35188e0c086228ffb0bb43fe4bf7873e0b94269832497eb031c6294bf3873a07e25f7c14f20152fb60c0819c97d7121c23e4be98b5a17ea5f3c15501090de61bc85f097cb0ec41984bdf812e0514480900b030e189c36d8319035d1d7e3af874a97b73cf42e64bbb80922eea5eccb9f010a014c7b04bd1944614625e7c561179717fc3a94bc595ee3cb25e0c5250a212ef66d880f31b312eee025841697730ec4301423f8116021c6d74237846e15cc11f42f985f2180c272832c976b11341b24bb186920d147484baf8a260d9a087c145012e043a5d4c55d006e2e125cfc05503d202125cec3731b592e6e3138644972f18443014b9189722e3e2e2859a971701840f1451583e614540db4b878a4a132a5c2c1d31fc92e060ab80a501cd2d361d68b4c96ff14645bdc28116f306c41354b6d9eea1b325b4c2911f2d2d9625384c496bb18642f840c787ce114a060c0c7002603025acc52f0bf52d560f482c296a3167430a8768969b0bd41964b498dce1c925a2c6150be12d063568220967b083c7b04b398b8e106259bc61b0be12cce0ff828b04752cbe184838e963707a41604b118b3e196a580cb0104452c1625b84b500552c062b985ce95fb162c2284afb84f217c257cc54901092bde40382cc95d3057c2504a8f83da154a539c2610be1299614082cc94b3080412f4a238e9e1c9250fc74f0b9d1476254851c94270ebc2a94a0f873e07e2506c051010e0212505c5ef070d27464e88c5282470c7c091804e87f71bfc1fd8296941300e40924a07940a3bec1a38ef2940b0cec1a08ef493df006c08f49bf82ae029408e49858a520e324a0c0ab041e0472495c3e708a1248e04f881982a20472056c11d103202b4228491d86c606aa47fc14711fd245e24b85f09217242c1cb83a11e29242e79083951e31241e27284e70b35239e03f8172919b170430142f785f20bdc2cd48cb8dc20c72457c3a9065921462a386028ffb0d4c19647b18092056c04247af8b7e1e4630886068e8b061480586ff0db61a5c3a2415d80920572151c2a301091da629085f08e3f060c0dc871f03411d8616f831c85e30bc4187475d8402096a3adc3a906551d6611086a70d960b2a32ac751010e19523a8c56d0ad617c23a4c33f18f11d1e2eb843c8e631cc415d4745835206ec117825705751d0e323804e8e8305547f6473d8b42167412a4733857a0aec2df873183da180a0f0c15b0c7107760f085ef03b91cbe1768353061d0bce36882cc85e30bcc178859a8e57072c03247278c221c862df86028e3f1a04349471d806e074c7f3471988121c561ac83308cab19541ed464180821902389cffd063d1c362d58c068e17012c7aa44118822104a384c2f51ead1c1e1ce892a8e0b0e545bf47038bba3d9a380c7510e891bee3a8871c8dc71d4437146b18ea21ac2335c7510cd51b9e3a887128cf31d7433c462b8e9218aa340c7490d0107e63ac81f88c471d6431146d38eb21b9a368c6d30da11af636986bc8d5b1b4c35646f98e1a1c2a37bc73d0e4d1bc639e871e8dcb1cf437246e98e7a1c5234ac7610d291b763b087208d8f1d8438c46918d8e1a421f2c6c707c91b5e36387328d8b1b1c38446c38d8e1bda360c7070e611a0e38386828c6b1cbc31a46bf8e5e1c1233dc72f0cf5189e3ad86268d371d6c36b467f8eb619fa2bdc7470af51a563a0857a88bf1c0422f46918e06117a1f2c6fb07c918d637c83e4801b18d400646318c620032317c62f001918ae315800c8c4f189c00646238c460032345c0551ee11a262928916845b168411641c980aa07220e0c0550381070e02a81c2838f01540e3460b8bb2182a304c5d90c1118162ec860484db177413646038bb2180a303c5d90c0d114e2ed845288ab176c22a44518bb61142196c04b0659037e02480de81cb012407240e78092039a032c05100c9038e02480e281c3012407044cb8b3e132a139c5dd04e509be2ee826e84d71774135411f80a6047a08ec0530239115e2ed8456865f012c197433180960cc2195c04b06551a1617a8f528cef00045b2467580022d62338c001167919be0008b368cc30004599465d8c2217c232dc5250be11966024815301bd18e602486388caf1cf434d465587063d12320c08700a201940b985290c7709ec0ef462d84fa189629481de8a2b3f8c348447b8c3e09ec79c44718a520e1a14ec9ef0539119e2b48465892a0f6a199c04b06651186466867487f71c1c362437186e20afa1ddc6770d150dc634487490d810dae36386f085271d643374073852601ca1b1c00d0f221a2a149cfab1efe000459b8b3d1e8603a459941c580022e2a0aec1530109044e176830e80e701cc0008b3880e701cc03a409983d6156203ac00116a101a6034855d0ed101ce039807500022e2c5b485f70bb2176c55d407580022db2039c0730362051c08981f50bba07ac02a81c5039600042ec8b45171611844c28af280e701cc04085d900fe2c42039c00116ba01cc0fa814700022d1404c8b8b16d206141ce80750eb61a1c35f815d1fae0a4a0aec04904b2051c00082c7203e08bc06f808f022a19d4397869502b907d60008b4c83df196c034415d836e07345a041259e8e017a04cc5930b0e091c00085db0bba2d1459b8b51171607d203ac6e90d2219c4226800106c62d42039cb490003) (ReplayFast.packedGroup 6 0x10bc3fc466397760fcc3ee4469876a01f403d80790a7e0dfc1c081e70f0e382c2f884690cc607d2705c5d50c3e18443fc87bf0ff63ca45e5893899ab08c45dd8335009601243308d0f1a2a2cc46828d1b074205341fe83391a260dfc70587bf19aa0f443fb838103e233c409280371a15335619a807d00d60f6c3f9855b085233543fc4e0b97761084702c61f0be20b5c24f4dff998e0d1c6574df799860d146574def977601246a68d911a6612241fe87f29bdb006c007827d017937ae29f8cb48fdb1eec0f887ec9bd309e408e4cfb867235a202fc18103a6017a18ac06b001e019202fc12500be0c5432886db0355070603d801d039607046598cf7039a33ea6f1c5ab1bb740447be4d5184560312659c1cf03a63542062c01b001e031229fc01f001e167c18742e9845602f2173c3950a4a148478a4231998208c211ac74d0d4e3df2118c04b1c9a347419d833f066a08c472b853f0cc2098a118cd1d06820cfc0248e591cae37a424a8cb28013134c8058fff064a002417482e7030e08d41188d7f8b96339e34a874a984b13d43f34c0b8dfe3ee406581a8975703bc743478f8c3a31d234fc6a7044914fe00f800f0b3e0c3c5d5426380fa01ac1ed856d0ab6312461f82631c8e38b41d1878f0a7e39041bb8c751b5205f434f81d31c1514fe70c84d3074601f403583db0ab630fc03d801d05ca14fc2898e2915f6070a3c7ce191c8e134c1d1855b00f600743c78e4105ca14fc28981c91c511e3e70c8e2d0ab601ec00e83770ea236a461281c11c52073c7f786531815098e2ad837307021d44131878f1afe39541d18ce69aff098c1cd8ce7984a32f46734c2580f201ac00d81cb04f604740bc869f1bf236946128dee8d3f012457981f70d3e193c6058d9d027e36623c7c07900d6012400d8e171bb238746d0839b005a1e3c0e5827b024a04740bc8145027e3a723c7ce231c3a01ec00e81c11c2a073c289878e84c701e4035804904f209d40bc8ce71bea385c6ec8e1d1b4204fc1cd802d024a405c0e78ded04c63852673c04919ce37ac0778e0499cf01246738dff01de378a673c4d3074601ec024801d05ca14fc28981c31bb603bc6fb47b99afe0d2419a87b9197a10fc6734f398096012473480eb1bf93c862d285f89aff35fc0258d889aff0edc6bf87ec9e330b540bd4f158a2213346aa8ef38302199275ec2871f2535fe19b833f1d7a35fa4f7c07913dd3af600f800f066a14041874e3f894e130a617cc2f0ba11ee62eb87b89c071aa410641238016000c0914cef868a3a32675c04b19d60cfc1a28e3e99d7012c68a83371a251f3622c87cc99ab142c3fb40cb819e032c7dd4ccb803e003c264830e8f73332c66a87b90096365419f8f1c99cf012c024833f1d2a338e0778eba8f73143c665807900d6012400d800f04a609440bd87b91cda353407580c31c01332e2878cca8eb307fc3ac4ce196822d9266dc04b1b2e134c6c34cd7a03a07da66ac5d704a601f403c806b009205ec287850b07b6332c6c88e9901de3af2668ce791ab603bc7524ccd8092358473f80ef1d511f3e02487cf1a4e03e46ec47cf81e603b4686442188421fcc21587ca8843108421287ce99971f8421587c689ef01f403584f109ee0f6a662c5ad0a663db2660c01b001e02fa61fc07d00d630fa65ec07900d605d265cc75107b532ce07580ef1c0532b61458f8519530b2c652c6d10ed51ee63e7816b0f71328607780f51bc9327e13b85f0989301f40358c488c6718cc0d54c9b828a051c7c04c978b2a16640c64c95842a323e13c826c8e8706040d546d987721d0c37a430387260d9418186d90dd5322e1d8832c90a3183c42846ef8b82181229fc3670a7e1b043774c89889a045206bc145012e035a642c14d0dfd29ae043806493d70fa417d859a93a72bdc2e847a98f5227fc4e985ab0f5e0ac44d74995932a0aea3d4c9d30f5e0a0430885a70b5216ac2b9857114ce031c081825d0d761adc37b86cb0f5227ac57482cc93d7274c2d18c1107ce031c393892b075e1ebc0ac81ed14d6106402589ea94d7274c39383af0f5e07b41e987b094cf2adc22d887893d70f4c04249d38b522aa23e1c5730ae2114c228810306c209745ff85168f531ea44dd8bf9149d1ea63d7872703da1f0c5fc82ab13a61ea43d3854b132b02143e2c17107a612823e1c7af0e4e07b429587c314ce1f144ca854b05720ac40428a6b13d6145c28c8361036623741e980610a520e2a640c95b017221ca63ec77101721e5263dc74d0e22130a63ac5dd04ea17c2638c54518df16f43014c6d8b8e166a635c61f1eb9319e25484c297f317041538bf898c70f9c2288b4d083131860aa8b9e98bb14b4256851698b30a2c1664c578dce1ce2627c4a9098a2d065a08716989b0a043024c498ad20f6a61fc56b07b51f7e3b9845b18221f7a61dcf310bf530d629586089863147c2f84c2f8e9a1a9c1064c138a42304a615c4c518531ba43554c238e9a1732600c27b00a201546004c1f83fe02e41114c1d873e150c36086fe98370a443594c178e9a1a9c7fd4c1380ae01441e8838a9823015c0298454981b1dcc05c87968b6f16dc7bd44db89b6166a603c27d03c9300e13d805100aa078a600c52303c52ffe37b86ba97fb12a4262418b8b56062a5fdcf770ec92fe63098606831708ec2e7863f0ead)) (q (ReplayFast.packedGroup 6 0x17c42498cc10ccf33ac68c41c580fa01e40258049003e006c2c885870bb619bc6398f9b08320ff40e287f08c6f006c00785a1017a2cc2174cbcb0abd07d600485d7009a00041be8231028613dc1d081f51aaa060401b82e883eb08c4004804d00020df419b814308d213dc1fe83a102be0cd431b8b4b03ea35ac6a98493030217c44bc85d48c6f0b7c19b83a10286057c240833500fa01ec32f86e10d8a0c9423e84cd09a617cc2ea81e70f0a074c6ac8d5d0ad2155a2eac5e10bce17ac2508751178113de0248d2b19e600e4692805f1a5111a6024846919823412234c3fd0742120423484f71aa2050c6858d0f0baa2bca27bc06b001e1caa234c4691aa2343a234c1c1018a330468940c580f2006c16f878504f209f4062811d1a16341c0c0803f01962f7a0e0c1c104ee031468581d319e10df60008cc11a19000600483350096012431b8667068a000473d8ee11ea212540778ea6800318dc004800108d212541be804b198237f21bec04b0092330427b400186fa199c1a28637009a002419a804b1c9237dc2eb843f0092012c74980010dca03bc75c46e59aa2245a1bec63706fa06140c0807b0096007429481c31d850df600485d70cce00cc31b8231066a012c024837d0dca15ac1ba85250706144426687f71d063bdc0a6839d0cc91fde025804903561a1c7dc864f0fee39d43148dbe8fef3214077839d1d6d1b962f384a1087d0df633383450c6e002419a804b0dca3b3c77c8667068a012431b804b066a00243728e93006608c42908bc1099a06ac3438fb90c9e32141ce890b06fa18a46e746e5892a30fa333c637009a08c4035804b00923a3476d814d0cce3c3c1cb86e51d661fdc7d981a904661d0477f47f780963b6c0c08ec88dcb012c02480ef1d19199e00483350cce3d4231bc33f0676013431b84690676199e0268009009212546608ddf01de37ea330c3351ea118de6608e42869b1b14333404d99820132131c0490286053469141a3829a017a026c2310346002431b82630cc20ff424083a105fa106c2eb804d1a320d341e886e50ea6174440585d51a1501360048231034618dc131866107fa05341d087f70ff20e041bd804d1c3d1fe66d7849501de36723fbc661029a1fe424a87f701de37e23fbc02d01de37d402f8df28cc301246f28381092a36646ea81431bba0124682802d1bb2017c6eb42638c6e19840d183350a7e0bf411880490fee0ff468282631bc91fde31b86610462068c1d083350a7e0bf402487f704c6379470f814d0ff636bc1bd804d9ca20b94805804d1ffe302c1928007034e061a3fdc661066a14fc17e82630ff338c40168e1f00be383a3fbc3a1009234646828373029a345c6868c491a3e3f645fb46378462068c1d08009066a012419f8d0507fa18dc2408f508c6f342c0248d05029a175431b83bc8bab34340c080491a0a053432f86c508fa19942f9855b00fa01ec26685330aae347a0d1c0090462012c2ea8cc11c92068c2408489197a37f20d1c04b1a2a175c0248de1029a0e5c70d83352016197c34086db0d86068c1de855b0a2213340d581811c19068e25f8e0d006206040d180ef0352087c6fe822f0466095416a8e388fe706040d447bf83663c9a3c3c53309a9198e02580490b2a162420c46558a660a2c5f445d5801211a4660804b092a37f40258d15009213de0778de088d30cd47a880098462012400484690caa0e842ea8d331ac232146ad8fb9030206a411782331aea198c27b849a8cc701e40358f191bdd175632a8bbb066a0fcc2108bbb0ba919560258bbb009236146c38d2d090e0fd43f985d59c16126a234c04b009211a42ea834901e63a4a2eac04b00923a542ea8cbd19c5175603c806b0936127430f817288d301241d08341067e3ba474c814d1da601340c082e98cca0c4c605400984620cd4024800900020ba42ea833b068237ac33184691bce3a1c7488d5106fe3d1473c8e6d00620e040a1805f1b8511a611885d5066a002400082e906760d043318deb00f201ac2348e4506fe03bc70281731c0111a61fe814d066a0d0419d8deb00022eec03e8d510ea21fdc2348a05009a03bc75a8ecb0caa017c6e646639bd62eec0248e211cfe3b746a883fd0ea2198a2eac00905d2000402580490baa2f5c74a8de1068e3544746837f1e8a03ec73445d584620024174800117760cd402585d51c5e281c77d8c871aa20dfc1fa85f10ada198e23487f68bab08c40a6800905d2000419a807d00f6012c00e80f301de392c6638ebb1aa23d141bf8f110caa0dd44c28dd11e2e0e740e18a09039e3bba27bc07b00f2187c30882c285d300045dd833500fa01ac02583db09ee0ba47258cc71aa21d42174c335177613dc03e806b07b6000400d800f067637ac3a882e904c513de19a8420801308c45dd83350baa108419a8bbb009601246c38d33074205341fe8d61009234cc0258d871892365c66d87f509ee00243fc45d599aa08c45dd807b0096012400e8d510cc635b46c38d33074205341fe85d50a520e0c3c381c3196634022eacbbb16c619dc6b080491a66012c6c385f11c0a3d142ea86110f7e35343fc87fb0592002428146638462198c66a48fd80fa01ec00f8c7311fa01ca331cd51177601ec0258049003a198c33a8b571ad234b41fa8e0b0be214a41c18787038632cc67f4e0b8baa) (ReplayFast.packedGroup 6 0xdf201ac01d009a00240008335009232f401a82fd067600f43958d23189234dc1d1805f0ace0ddc6908d2f0126049c09e8f9f089a34d202fc0491a4633cc098809104c634d201ac01d197a012402680090002017c6918d2b00f634c41c0837319e634bc01a839b05ca108432686d306ca11044f790171a4101ee0268049000210e403d8cf30ace3484093877480f711a4000405f997a0124057833f018a00bc024833500fa01ac1ed87070ab6017c1c080f51b6e398c5c28e5e80bf01243838230803b01340048001066a017c03d833b003a016c2498495009219bc2f8837f046303d4733405b809214fc5e9401d892a016c07a804900f2006c7378149029e397400e8e6480b70cec0178495009203d47338e611cde0e041d08db71cc62404327867f1cbe06040e9805b0172067203dc05f092a0124026866f0012000459a8d231a6a098c03d856d05ce08c467942e7874201241c085671a560ddc69082df1a5e024c093844d06ca1bb408842318092013402f8009092a34d413183a11a46000401a81310123012469489010c9e016c692407b892a012469a82631a4e0dfc1c184f680bf0134004833500be332c024804d012234c419a866f0012017c29f80011a4e34940c0807b0be208c413e8c7c8463013404883350012017c02480011a52349c69281810076007c007831519e6074c1878629097e07d63288681034101ee1ca80491a4e125c30d86111a6a098c4bc80491a4e01f403d8557145a34da048c3350012013402f8049000202bc017833f012203166508e6a8123175c0248e7d0a7e125c73b81811d0a024429084c90a220e142668dc10356194c3144091809219bc173405f80921cac19d833f1d1d013600080eb00be0314000809100120cd407485d70cc207d402684951a9e351433182df007a17541e884cb06f1013606281f50096012402680cb8b0615f420c404d8002031402f80e90cc207d402686630bae19c419a807d00f6012c06585210a4a14442e184e90aaa15ac3d740cb892e0b9a02fc00101d20cd433880c50a7e017c2eb807900d610fc24b8ccb0461017e0658009000203ac6a08d4b070233d46a1803500bd1c762298c528ce323f433841a39f1217e2065c00101d20cd40628f510346002419f8335018a00040658497072a14fc2eb871d0a420e14264851119f2340c67b84cd0e8f0534779471d91fa0b9a118c2310be1032e19f80cb007634fa065c33f19ea0dec6a482e51a820e540488d3f0302189c06586e58d0e06a21bccd410a2213343728d3e8347002406281a30001017e69f81810c52017c32880cf1fb9068e01a8059067e0cd429f871d0cc20de46a08d3f1a9e068c6a14379803e01f4639807900d6125c11883788e3b0ed419a8ccb07151b960c0891c8adb124c2f843f7836e1a5c37f40c5800203ac2b6800907ee031233ac60f0be115b6000807900d603a46a6856d02e518de2c58599048d05f640385d0801305f4000800901d6012c02480f91d2905f619a817d0a7e00040048637009619d402487070bae03ac7498e831cea15ac744871d0dca36fa38ec049009603ac73d802f03a61c7405c8bed1d2e1a041cb8bee8e3b074c0c0871d00b60b1c32886810db62fb40d4821f045e0952372c07900d6003c0b9817500ca0e14635405b83a6016a2b5c07900d63fb2173c2e70be105f631b8009000205f4075856a8ccf07c4168456b809601246778e9282fb012c3838a0702fa15ac294856d0fda1e122b6c24f18f905f62b6804b0cea1b943838e0502f915b602586e5066a01f40358c3f07b605f42b682d70ccd1c1e24a8cbc8dcb0cd48138dfe8ccf012c33a85f082fb012c024817d01f203ac74a417d892a05f2320c07900d605ca31bc0010c6e02bc79c80088c6f000407a80088873120421c4469887211a22b3c07900d6006c0078de900c911a6098877486fb0cd403e806b1971076e2c184508013012c00080491a5a00241be81da887312243dc4421826201721bec04b0382361c0248d2d0122012c6af80491a5a01e4035817302ea362416a8495029a35c46c28233038b0e5c0c341c1883603160258049082e1f72004c04b009234b400480c4803b098408e4009809607146c28009000201246968b570cea034c07480d11a8e125c6c482e70be214a41cb804b1abe01ec00e900b0db60afc0e042e780f201ac118c2d702e507d619a8746838b000402580491a5a00240e281db81d2351a0e2c04b009234b424a80c59b120fd46c34009866a0fc402584210872361a000c335001200047a8404d809635146a583371a8d0006000804d001208c403d80790096012400e837d03ea18dc06286751af2351c6968d15092a1b940a68d8503b60e5c67f80391ad204940e581cf0383070c6b240c58c6e0cd402481c5018a344c6958d45029a12543728d7b0bae0b9a062c567092a350c0248567092a348c68485d7092607141d08637066a17542f88469038203122eac0491a46098c1d085ef0baa0dd42668d491fb21c1a2b3c2df066e07141d08637090201f403d86670e56352c0a683fd0dca197c37086c5064a11f426684d30be6364c2b3855683b71cec0ed864083eb000402581f519823452234cded062907d60af800108d2179c2508cc1070607d4678472b809234ac19b8d3088d308c40268001001218dc0e2837d08d2))) (q (q (ReplayFast.packedGroup 6 0x1c8c39584eb10e913c638b809906c220b4369887d102a21dc4398197095213c42628d1710e91b4e38b887701321c5c416881510fa21cc369887a8e2f140438b478588ba2b1238bc36d013234ac285861b07a2126c20d892100ae0d8438b8d2d0f0a34bc0cb8d350fd234345214d358c360f441b08d349a5f0f44490861b0fca343451f478587a2248430d87851a1a235a696c3d11242186c3ca8d0d12911c5e38b8d2d1a5e23d45658add032e16942e78d378e9a1a9c11085771e7d34be0af8d2f0a362b3c0cb8d3589522ff438786dd1a63145c5e5c52b0add146e2d285cf0e9a1d5c39186d105a215bc29585170a3615dc0e68bca9a5f23e42d285cf0e9a1c8c39584f511e534b638b895f12c63e1c3a687230e5613d44ae471792ca2b7c47d8ad115ca065c5fe87170dd21ab43a98f2a9a5702641b08d251a56349c22e8ac1157a23bc0cb84a909e2131468b8abe9a5702646928d2708ba2b0455e8ac511de1b4e0cb84a90da5349e22e89589a4b11745634d19995231c268bc70f0dba1caa689cb6d0449343613a878f0f8a16140b7808503820a846864d0f87a21282686c1eb04d5342e1e8849a9a07170c193840e99eb16e43014cf38b4e17325b4c197121707fc11048cd84ea23323e3c19704491cae25685370a2d194e13a8215053e09b204cc5dd06c209e44c280990c1e33e448e89ef15f6160c2be859f08a6180c134852b19e61f943f487ef0f3a12a42d58b690a2d0266675836d0bba09e44c28057037a1c0c04c845d10fa21ec3b880850ca633d40638281055e21b43e3883e8133015c13c836f0e060db42ee89850e56242c68183d10c3631ac04c8f3b0382126c2be8431018e04c4329804908311cae2ee8279130a1fbc3958ac49a0709e4381890b07a2186c79d892108a604640b9490b837e06f40d8836d06de340c02b8361158e1f844ac8ac10b4a0214015865319ea114c15783dd0b2a269c3dc81ff157a12a43c3851c8e570f44395890a8d530a2c3544d07874e0ebc2b74d0387de046c229454f8b1a153a67cc2b10b82181a67bc5dd042a2e4267ac4530b32323a679c057075e07b45c542f385e61daa24bc4970c0d33be4d2828b157533ae13c81de97172e2c0424afb8bba2bea673c5d90b7e166a671c5c309d1336e13d81e68d3f1a7c2e74cd598a60e9c1c74ccb82ca328250fc6b90b4a287a660c27b119932f639286e718cd2f161418bc4997318343304cb380021f62650c28b17890f5600087d484cb09e40de801f10a2181c6298265056a0bbc5ec806107a90f3e0138017018501f61e78084803f007c03e4c898b3a185c2f84c7b87d200aa4f4c9e90b9531c62d8828b0bf501f603e8c528c170ac43054c498c2231ba61fc3d10c3615ba605c3b50abd2f0630f8bc0803b12b42d3801c8c1717043054bed841a3e3449c43858b4e0e1462e4beb96ba1e4e3c9876497c316542c4840e97bf055c052811e979740142e846a98d523df2336c2a50cd92f061e5849a970b16945b4c4930e4927ae4f58c5296bb16b429985f8968b2b6c2998ad2952714bc29b8a92952f14bc29b8ad4883f107c2148a7682fb05f4168469f8d3e1d32516c02b043a28261f5859a940b2144307891687ab0f541c749ef8bba0ad448e490b84f2177430d89210be2318448549858b3a2d124a7c3d113a1248630d84a0923b183c30389178afa17c2485c585191d23f614385fa8cdb184c33648cd8b3a2d723fdc60f0c111fe62968ad88ebf1d7c2e747f7862e1352160c2c1152d1fc629785028f8f107c3e34235846a3cb23f6c6f70ece17ea3e3c94f1e663cb23dcc30d09951e4e3a789388e5709e439547878e021c9204cc3d10936026421e47758a662fa23b7c15101091cae329870380c2079a376c0010f251b4e2d28f3e8ce300043b7466f80021f1a336c6090c0e16f41be466380de01b40e48025023919862dc8606813315bc27980988ca706f408c80848ca30a4461c864d924217ea17cc40705f119062d88b688c6716b43c3430385c20c0a314c39717d5175601b86288ad70524644456780622fb22abc611093d0a661c982988aa30a2c7c2454f84ea1c0a153c613054d11a610784688a7f183c63844f78c1a19b2264c4d30245125e2c6826a89271d3c2e642a7854e1bba234c27704d510e60098027061d108617b88ae870b288c2e743838aca2f2c2e8437f841e09dc136437d875e0de60f585528247048c31943658b7e0f9c20743158b6616a42d78b2285cf0b0454a852d15310b06299852f1521098e25d802a834716940d1423185da1d6a0e0c61d0add04c62708c8a818b0b0446682ba81230294492407b8a9e020c2a8405f8a6617ec3b286b10df608e42bb84d6809b010c032403d82ea31ac0b940358b4e129c63d85cc803b339c2e6400989a606aa000c049066a0004004804d003a00d41a0802f06760cfc73f8e911d320e046e18e87007a312474d84d31cf218a43298742807b007402680090002012401a8341007a016e07a8e6c807b00d41a08049067e3a6419d8e9106fe2f843378e050c8100d60248d331a6a0fcc02481c11a650076024804d001201e4035801d006a00f402d81751a45016e19a833b00b60124337807d00d632e419f804900f201ac0ba8e6a807b000407a804d009200d400e8001007a34c421c81330ee900f60248b350cde) (ReplayFast.packedGroup 6 0x7c41674f6d84022be605c8f908a8f151c57c4f6985560aa404246698cd23d0a7b3cea51c2203a473c4f6380fe02042aa4f5780a2015c1c64f5580a6015c22b4f53969a22bc1c342178ce63f8406b418d842e0632061c04501853d1610c8f989d6f3d1453a4315862a3ada7a8c2450b3528262e18a0885df015c1774e018bb6380245ac28b050e22d27a4c28704b9380678a8c6d87ce31b202ec15701c100e601c805c9a9b055c05280de85df0bbc015405b80b6380468d80ef1bcd016e6a6805b1a65353607480eb1a993d1e0f481c898e731cc0394f2b9e5624b2599c5b116653d16517828313bd3d0e14382cc9e7b0dbc1c34ef78b8a3c542cd498393063bda79cc28314513cce054859a9e572ca40d98a2e9e430844109802a9e2b085c78a4f198482166a2acc06f00e2156278ac21900553be62168a7a9def27b41488996885710ac5624ee1944e14dc5104e979d2e291a76dc9e3052226224c1c28b050e260a050c0a10146166a765c071010205ea60bcc1712713b0e05384149d730a1c3ba4eb78b4e2baa4b7c5cd127225ba759c7931e410a8e145850285430a841514ea7955a10945434e9d947210945184b7b96f62d6274bc42714713a4e2138a9e9d2310bc4714e8f884e23aa746c427154d3a265408423154d3a16518842314713a0e5558425150927762d285ab13b939f6176832e9cf712a428b4e6f87960d7a235c46b1cdd2dee5bd8e1e9cef0a2c1654e758a5e2f3c7c34e6f87be3dba735c2fd00691fde29687f69ccf0a943d74e658c22126a731cf691d9539761e5843c9abf07c46af4e55994a17ea728c28b05e631c2574ce4315d135ae1598d6b04d5390e1e983c30109390620c8327087d2d065a084c48973170c2cd82638972098a231c46307fd38e63c98d648ebf16943af4e3183e23ca424782d08e0307fc2d887009c5f14841c74cbd997a387a714ce290ba1125e2d584969c5b172c714cf3d17f930ee30787688e6b30ec39a4d19851614bc68c447783de1afc23b4ca983e232a23f6c7ed1c3f12a428c4e1d921630a66148bfc96db07fc2b2c197189d006600c85648cd32db411143c18d4e19a203ec3c100f9386602080c2883f16a420f442b88562a1270bc5ff0d9d385605480e29c1f16f430244f78a560a0427b4469850206c42344e0d86c23e726a5c52f1aa113f66a584fc9c170d8417e83869bff14bc6384b559ec22d541364dfb83e215826fcc6c70e6937ce29781f11aa137be3a986f109ad37b60c1862b0d2606da6f5c16b05a137a62df86749bbf311c3174ddd8a5e157a5c7c59f09662e3a5e8cbd10b9937662d885fa9baf116453c4dcf885a2b1a02fc5b100bd37360ff85ab047125be2d3896e883f12b42968260883b373420f841c8437086c1354dcd95422b142118a7a883b2aac20e8a849b830ebc3364dbf895a14b428c4db784da09bc02a821a843b014c02a826e8437086c10e802a9b2712dc0c6498b8b5616a44c5454f8a9e19d266accd5071935fe0f882ca9ad707ac30249b78b5216ac4db46758c260a94303451f8b3e147c33a4d698b4a3e426b2c52f1e412dfe256853716fe2fa26afcca90bf5354e14f821501c2091a6a8cbcf1271353e299855e96f308545bc4d4b92721d2c798844309e135260e685609a8f0854158826c9a8b0854158826a9a872b0422e887699eb065c2d28d428cdb183467a442984ea19b430984288eb307c40cb87589a8734dc49c4b418ae62d026a0cc1f117934fe2918afa9a6b117441b4d3181720594354488f9a622bc422d888e9a63116422e888a9a5f3d8413681e9038534b620d85d09a2f3cf42e54d0d8b86166a4b5c96b08ba20d204cc28b1e5a32843a584851e623e1200fc01f0132341e55a845b10ed007e285801e9857116c4ab4bdb8a6e1cac7da8be8930b14840e042658a46070200fc9850132007c307852104ca24725c5cf8b0b9926162808984970b28ec5a4c45b10b5261604c8985140b2ae422d887a930b2814254898507a2186c1b085210936106c5a485a50b9e1d343918d3096930264532cabb08b621f2502c09913df2ac422d8872930b026448e4921842a09ca48ec91d08b61164438491d955e117443745f997b6319a132c3d10bf1007e290860f0132007c2ee805704f22bec502891d13de15f41598265171517e64908d0718a6274400b8a6a89fb2e1439544f18a6e16b42fc449783fe35fa04cc521013110a615284968133140404c4261862e108c53240998852183c6158cf90a7e026413088f515962b4c38b89ac84c3183c278852b19f214fc2ee83611a1a19844c2826108a60f7468b81ff1a5a2d2456484ad09f934b647888f3095213f62da84fc9a2f0d8445c8b49135134361b08d0d1a2d34ae08c82b508a6162c3034d0d96922b246868ace969312a40cb851716922ff2686c4ad1a19345e47888f911e612a4686ccf31446145a615c42909e214ac29f836112be257425685170e4a1d3c29f895d19e6142c4b14a6594ca173a539c6c70e9529963a987e98de213523c3c0c704c2181a38bc197094e30ac48546d382be299228dc4a70b4e3cfa27ec7870a2d13c630785dd0ff6180c2c5857d14e6114a214c09906c21c5c278859f09fe1e3c433887d102a21dc416885b09fa21ec214887107a2186c24d89210836057c28d442986c2169421485cf0e9a)) (q (ReplayFast.packedGroup 6 0x1c646d5813b20161b6c7ff86d7206e0fc421e833506b641ac18f5037a06e0c9238cc3590e2b102421e46d7899a134c38c8daa8a8717dc09d80810cbe289436b83f107fa150c6d584cd0e2941ee040806d0ab636942ae8daf08cb0d74232472d87620cca193cdb50aba0e64266808307e20c9c3968d991b4206be0a582332016061c36d8007035d1cb6194872ca0f30e946d94f33814e3cca1ebc3d7009d41de06f8d9886ab36bc11f83551b3a33c483ac0fb1b6141ce11f839507260e646d58dad1b6a13847ef507186ae1d6a837c3971b653ebe8338031009e190c7e28fcb1b42060483181a91b6a08bc1d78db31b5a2fcc7d7814d02920fc46cc8b811b3541b61d08db289bf137c26986df1f721d0a835c2df1b5141a61fe8db291ff061447f5067867e33c2832c00b0011418e19f84c8a0c30dcc6d44fd39de6367a75bceb71b3a1964789c0a51df3366c0a48db29d6f050c6d9472d87320cac19683f1081213346d98db10bee053c2a186290d7e1cb226fc4d305be0e8c192410f81ae3f4c08744db89be136a739c353026136e642880849b2336446be833f1e25364619b833b1b2110ae2158a1b885e3be24e7c523207525fe6798a731b71234e4e78a630506286a461c8c313220a444f348c385160a1c4bf48c1880e100c2cd48b7916a22dc461829111c122d645a88c10506234a4c1c9831d6d36f679689ce9b73129c26c41d181e603e407d8dd4839f073c0e881cd1b79073e6dc81cf1ce5417e0a88452a0bb205405c88ac92df25bc66e505b892a10fa816c04320594166143904c92fb0a1c145897ca0af02ac08e505590da109443350539366280c1418a489baf375c5444dcd85023732364c1f10d9141467968f791e4d301e0288055180d1f8e3b9845d18261f8a7f9cff30aa1079602880550bce17a40f24e0983a2073c70446698a522bea083c2010cd1041608281071f7509c602a8053042a09c2137c05500a609e41374b3d80aa014c13b8b3c80af015c02883cb0715413e5a688af07154136427845d13ed412e1f68450a09328f422e885a9a2f345c63350478a5e16942e58f830ea5411622e8872a08727d422d884e8cbb176432e504184f241040df821aa08300ac08d8db6a07f0db4228503b84fa077a72ac2871caa3d0a815c205016a088a7d1c2871f463d0a814c59d15c1409619f8c3696c313a4288496f867e331a1e3c181035d0d8e2bb822081ef1ebc3938e650aae07b48158b60816f409420d859f0afa16842c18c8118fa40ec07b9029085e10b405b80b910ce21c427d83c70a1a21d443e8879094e33cc3a986f10c660c4420740b7a05208bc2d08c7d0b3e3204812882d12a2256405b80b109f60f1c4ae896512de169c253874d0ea61c44378850d12c214cc5b28633006a135c16f8362878f1ebc73282b9056e0f1a1f2c3e500193cd679a84c281ef40ec2d09029207e02e4076842d01ee03e44ac859d0b42095449985850bda2cd459d8d4d05aa1ebc1368b4f12ca0a4449f503fa05203b421680f701f221c441f85850bda16742d08255166a2cec6a681710e821ebc1368b4f10fa0a44427503d832e338281dc5a110da02e44aa5039868e0d246585037801606aa807d00f0e8540d61ca83b89e970e547a58faea0673b3c47750319d9e2052817c5ab15ed40b62cf8112a05715f42c18153082540a62ce85a1204f258c05c887aa04b168460644158afa160c024804b0829408e2e2824697a312b42968bd08a9f05442a75021854a32e27c0cf811e4d407e22b89bf083140760c481c2a03307c42e687530eae17fc3688561059631362958c4c9d9f065c2b84d599ab20d047674ef5868a3bd280bc5bf0c0d40560a2813d1a45118e2d784630bf9404e148820704b540462978518a01f1a1c32785d4a01b027c0518452a0130f441c3500780aa07ac5b044c987461322802c1410cbd400e303807aa00307ac0e44ffd87520cc2364cf2705061b227fcc6131ed2181a7fbc57908013fce6528c589a53126c045849e83eb00dc0e981f50ba92eae69480fb175534a67f98d289feb3f240884ff381e235b27f6c09702213fae36183b89fcf0d84228425d840e09727f2c8b1041a233a7f1c183039a14527d3c1cd1f4d3f86266874280bb029402e4fdf875a0bd41994fdd8016199231dc5230c7534de04e80e29683056c07245719a6e15c45a04d379a6e173266bccd7009d3f6e1f186269fb309dc1164fd78b3216342094c578abe315c2614fd58de21d9a7e8cfc10ac13f3e2978f829f9b15847e3c14f1f813ec63ba8fb116c906560ca8ffa9f830e5c7d34f838dee3e0a7dbc27b0c3a0b6a5fdc5b117f63e127d7c39b05ca0c727d5c093027a04427d1cfa30d953ea602580491cda0ff475d47a589f61e927d2c2831f351c4e1d181810e253e8e35b8f9a9f3f1f847cec45d0ee110a629084289f37080412e4f97820630e27c9c6b714b13e462df804b00920f9c20c4f8d81d20b325e4c0310c462f225cdcb9b009d3e2e30786ee9f13081c14182389f07387c7c0c1b103bd253e290894e86c706041b187f28a3f176428f47b98a521ee2330c60d0cc1326e09e8c9a97ef134c5fb8ffd03591c4e269871300113dfe30884a08cc316e430181ed0cc13dee0b288449eef16f42a686049ee309f42f84b6181162d827b7c1711ed12bde57b85cc859f) (q (ReplayFast.packedGroup 6 0xff40e284d31b6a01f46cc814d029236ac1fe80091b3602ac047816d030e03bc5de822f046636742eb8da705aa09540f68fd9057500260a48dab00fa36640a28da1001213346d983fd05b30e840e2c65f0dc21b5a004c0091b6a01f46cc8145029236ac16c865f0dc207141d783ab1b5a36cc6d782e507fa419c18e41c5829236ac03e8d9902da00246da81c51b660ff4010801b010a051416c865f0d8a009c2ac85f308fe11042268bf485b305248368daa838b00246da8da100fa36640a48dab03da369c119906d038900260a48dab07463684269807d1b32051437f865f1f721b8416c80090016034c19242d9829236ac1d1807d1b3205146d084d3120907160a48dab00fa36640a2808f20d2061a0a4cda100fa366413981c502920b262668fd2838b33c41c88149038a08bc03e8d99004e004c00d8021004a05b45b88b6f01de41e46ce8db509ce13946d082331b4e07b416a8085057628b483942c59b4e2e7c6d14149804e0b140a4832c858b071403e8d9900e236841198da70e8228920e2c07d1b32023c01381c5072236cc0a6818707e20fd46d882c506b20cba162c1c51b6601f46cc8391029a1bfc7dc84cd035a36820e2ccf1038a36bc0a4807d1b3205b45b88b6f058a03bc6ce823f092a246c1ed82d705b21da2162c02702920cac1f58f5900fa104a0e2cdb3004e052419583f100fa3664047814d03890a660278003035109ce0a68db2829301f467883591779051e1d68db3089a36b203ec08f004e02946cd807d1e2605246da81ed03d6369c6d18259028e09cc6d58db3091236b42b5839d125109ce03e81491b6a368414c81eb1b4601bc6d281ed1b4e0afc11780a51b360964053827302da03946cf81dd039a3f8c45a82c705921ebc0bd8d9c853301f40a48db5014a366c0f68da703d6368c12c8f130106023c01386870db63f24629900a828f01f40a48db51b4207ac6d1818503da369c04180a51b3602a40538b7116de13344838dab028e0eec0d541499b4236cc1d28cf11e26402c7ff86ff1f7205b40a48dab09a60024482800b045e0c941f880e482933c4c03e80830152029c0138b7116de04f419a870a827b3e845ea84cd006641aa03ec07d1b5a0d5405280a9004e1c7203ec5091b6a008400d816d06aa02146d080a51b36023c012839f00fa36ac26981491b3a04f40f787b3188e36cc14c8da2829308fc83384c919e101f603e83550152029c0138b7116de052419985bd09ba166a0a4c07d0be614246da839f014a366c1f88db3029211340f786bf08fd01f62848db5073e05b403e8da7014a366c047854301b60b146d98257029224a42b545438e0a36ac2848db5073e05b41aa807d1b4e36840528d9b011e009c19984cd0a851c162848db51b42134c0b6807d1b4e36840528d9b011e0e6c2a1cdb3029224140f7822f188e0b1412b856a8a1305b41aa807d1b4e36840528d9b0152023c01380251b66052438e8dad073a2fcc0f786ff0d3a311c7dc856b04ae07246d187b3057e133411785530576156c16381fb1b490d561aa8da3072202946cd85091b560eb41d88db31b5a36d40a4844d0a26197c1b5872c8a1336841aa8da3072202946cd85431b6a0ebc6d98dad029211342844543872202946cd8db309a605243d9435580fa369c1aa82431d6d0d561c88da1014a366c0f786ff2016311c7dc8fff0a8636d41aa83ad074e36ac6d784d320ca1c146784355814a366c1c881ef188e023c01283548e5b0e441b44543811e00941d783559b6636b414cc5430ad501f60528d9b014e023c012828100fa0d54623872d075e0a646d94147828e023c01382590f66314e08a839b08822fd66298dac8e5b02946cd8027014e02a41aa8c470502023c0128db30e3a0a666d6856b04b20a62244c4890e590d5603e80a51b36051c05480a7004e006c010816d03de0e440428db316e22dbc1cb83a11b56241c1aa8c8a853319ec6d1407d9b6a02946cd81471b422fd483c81ef20161afc7ff829907e201f46d584d30daf3f74192407d87e202946cd8147004e006c010816d081236cc6d885f70c5236bc03e88ae853302946cd81471b4241e432f836b004e36cc36b84d31b563f7c19790711b5a0d4c6d7844d053236a25facdb5099a1b5e0528d9b028e0a046d080a7004a19ec6d190790f6519ee0e48c8f0385150e12b81c889130ebc5fa429b829e3adc1218da6843308640548f5082db33c4244816d1b5e0a6c6d58081068a36a43fe84e10a8636d2244c16d1b5e41bc2448da102763e84678448999e2133414d8dab0276020433d832d05da12246d4467b8cf61b5a835c7fd1b5119ee14d83591b5512260198bd4853705b46d7867b1b32054c6ce8395027607e43798db309120a6c6784761866e1d8233dc67b144b367438cc0ef19e119ee0b68daf072a36840a881551b3636cc6d383fd1449119e1d084671b5505b6678816d20d6369a233c3a5073a36d46d682f5026105b62338d9902a636740ab8d9b1b6604ec040806d0a861b5c6da835d0ad20f6c2eb84810e3236ac1d081ef0cf63694164816c88cf020403685430dae03bc6da835d08ce3672835c15502b6367481bc0ef1b3105b6095816c8a87150c36bcdb1177a03ec0a98d9c8a8741e436b8d9d02a605440aa8d991b3636cc6d38da120f6150a36bcda1010241e40778d990bae) (ReplayFast.packedGroup 6 0xb3e0f882cf1c2e1582164c52b0b460b241da855f0e721cfc3a786d10f221b4c6968556859318442d1879109361284140841b058b057c4e942c38b4e2aca14dc7a915dd0a6643c80b912c109ce43780b912ad09a61e5838e84b308547a2423f9b220d146c341fb894e315a0ddc10304b2115c1b08bda837307fc57c41af8bb6061e2d08f7082db14b42af414b8a4e132a0a4d013187206e42308110828f06cc80941238f0a21ea07dc39701cf053c0fc408d83da2f9a03ec09f023d00261708bae800f0ff472b4005800e0024002906f047d00166ce80050e323662034c20f1fb100266d08d9f030200243218fcb0352048c0fc40099b3e06046788031000a3664003807101de367411f813d080a36a46d5806912f21ff2002c07d000a36ac2048db119e202341a480091b5d023603e80051b5636cc2048db119e236841bc86f5001236bc1cb84870771002603e80051b5610246d88cf1000e022c07d8d9c800b368403e83f1000a190c7e28fcb01ce002423381ab00160c82004c07d07e200143218fc501ce36840038fcb001236bc0468395063a002c0d4822f0cb1039e00286431b4201f41f88cf1067e36bc23380e71b650016004816d01be368403e83f1045e36cc67880070742051c0a18d9d047e419c2028299000a232c346414799e2071423387491b5d039e1d08fc5000e33c4191833f047e0e440fc407d801205b40704007800e01a614d8db280cf0bb4195400781ce36bc03e8cf1000e36a4019834517a9001e03e80671b560bb480580691b4601540738daf00ce36ac0258da502da0524003832d173e02141958da703d60c9a003c1490db601f40338dab1b42001c164832e800f369403e8da100ce36ac1d68dad12023f246d98bf30d3a039c6d783b11b6a15740fd82c7010601a46d1816d07e2052c6d381870be60b0c58d822f04ae09a40d48d9b000e051c08a418787e2369403e80671b56197c36280e71b5e0ec46da855d15e6072c6d9808300d2368c5b88b6f0c5236c420184072039052e6d2807d00ce36ac1d68dad0cbe1b146d98bf30d3a039c6d783b11b6a15740fd82c70bee202423e8d9d09023b2a034c0e71b5e01f40338dab1b4a3684678816d030a1ecc37f900b099a1a5c3608647027a36a41768149169a322c1968dad1b6a020c289855d00d206ec2a082c7050e1d146d3414999e236840738daf0c8e04f46d480671b560cd41a88378827b00cc1a2804e81cf05240338dab0752012c6d0816d027a06bc5cf8da301ce1bac36d8123057d039e0a580671b560ea40c384cd065a0b740738dad1b6a05b4025813d035e2e7c6d1851300fa0d9a0c3c0e71b5a36d40338dab075205b4025813d035e2e7c6d185131b42061403e80091fde1a1c4868fbf0376095c1b484410216061a09ec0671b560ea403e804b1b4205b409e87b304e60b1209ecda51b42039c6d68cf100fa197c1b58db5141e1a740338dab075204f40a5816d099a0cb47fe835505ba36c42048d9901de102c6ce427380fa3684004816d120a08bc1199076835f369c0a78db28297019c1ab8daa81cf019c6d580e700ce36ac26683570296369c0338dab0d0a01f46d083f1035e366420682f507522dc45b7870b001205b412080de8297019c6d582f5075201f40258cf11b4205b45cf8da306ae41c45a684cd06e63fbc3d98da91f9600cc321804f068e36c4204847e81cf0d5c5a640d189c22f9203ecdb3072e0e941dd8dae80cf00240b680d100ce0e8c03e83f101c10346004816d01a208bc83b827301cd048e117800902da033c83b40d181ce052c6d78cf11b42119c0a48db502460cec6d480d117ee2e72068c00902da0fc4068846488ff09cc6cc40e79b42052c6d78467001205b41d1807d07e2039c117890488cf134c1dd407d80fa0e6c2338dac80fb052c6d78da100fa0eea233c14b1b5e33c4233833b20c1119e0a58daf1b4233c426483ba8747052c6d783a3077705246da43a39b4236641d1906900f9052e1888da119e205b483183bb067e0e546da814b1b4601540f5808500923664139900b17aa31e436d800301a606a20a5cda119e2418c6da83110776052c6d381ed08ce09cc6cc87b100a63be2233cda1030a0e54678833f001205b48058c790db60fc40d480d308c9052e6d08185072a33c419f800902da052c8058c790db60fc40d4823308cb03846cc414b872a33c419f8da1001205b40a58d9908ca06a43468fcb0c86013c00280e107e2232a232c14b1b3208bc75b440b92360b1c0fd852d06cd0a6e14d814d1b31101619f804e87eb1a0c32443c7878e00c41eb43bb9b56367c7d78cf08723050c6ce4379801205b432386db05322ef411780de86ab0d041a38dab1e8236a20aec0e101be10142058f18829336840ae8d9d19e241d40ae8d9d206e15a41d5800902da2dc45b780df01c2052412084051b46136c1bc415d877636c42b483ab02ba0e446d1864306aa36821ddc08b0ad20eac232439199e20eac1c8804f0062367a1c8c347068236a46d584e10ff90d560048fcb1fde0afc266822f0cb236641198a8f1b4d0576678808b075605b402a81eb200e05743838bbc829300240b680df1b6608bc0a4814310350cce1768e72830f3e646cd4149874236ac1ab8466801305246d5906d1b6636840048cf080fb134c0e2400980fa36640a681491b56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c13e85e901d20b7424282810f5e116c55d448582ca02e4242845b1571121616686cb0d9a1a9c3a78b0085bb25944b185bf0c0e059437a40e984fa20b421984310ce211fc13c85e910fa213c43d87730b7e180c303820103da0a0461782dd0b9e1d343ab86b70da2096c16681b102be03a4250818b03ba0eac41f80890572021216ec28103da1dcc2d5883f05720b7223fc433008e09f413c827b08fe216c2f48949147629244f180b90b7e181c1008109041a0a04268447f84f609f413c809988fe216a023c27d04f209ec2a8811d0132031c02380ab083612144328863109a20a410084651ad1121620d811d149211fe4a489e3111a291a055c5ed0bc617a42f78d29093e054401e4047813211fc20d8279018e040c240827b023a11041f8827d008e02ac24480b90909122635488e705f221f2055c047013211fc20d827d04f2031c4df848104f6047422083f101561224354c837104e0a1c46986d30a060e940b18476891309e413e827b023a031c081847f0836011c4df80ab091230bc42c448985f2213a055c0ab090b25940b282f58da624fa055c16501563e1c36986a91ad21d5c4bb81fd0da2171c1668281048d02ae6178a02808f154413c809908fe09f42188cb3018e26fc495827b07ce17b42f1825516721c2404c827d07ce09e406389bf12562ce417a85e901823d540558f15116a0ddc1b9804688ff17a413c890d0133154413d827904fa026408e88cb08fe1174091884f0912216a23fc45d1059026613e895904f227dc04c85c704f6154413c811d119628f456289a712fa031c081870c81330f9c22983e704f226fc20c841306b202621d6c5a712fd026604c83e708a209e44df841905ea0eb402584130836040c13d811d1eaa09f42f685e30e1607f478a883b0ba21d34242847f209a0be4824447f883609ec13c811d08fe17443a686b714b206c403181dc890b1adc480848512863d244a5483b8aa2048a23fca1908ba216223ec45d10ad026613d8279023a0f9c4df84130836040c2a8827d013225ac23e896d126e246c4a1447d84f609e408e827d1a6a09f413c827b0909026613d82790aa2047420d8099158a11f450c8a5d13963e947bc8f2c88fb413417c891b131d026608e845d0132215c4248863114a11fc23e409988ba20ec2d585cf0e9a1adc04c88591f4a219204cc45d18720264426483b9072212c17c883a92f30a0c12e448588ba209c2428828920334d44b6411d8bd2031c2df8607023a2402494cd271059241682c90489197349443e455184f2143c42f85bb09f2318a27fc3e70aa113960b2810685f7290429b8a4285f3287c404411d8b8e0f9c2f685e90e42031c30388cb056e0ae44828451075e26fc17d811d1672009417c84e5097a13fc2a946d38da63e1a48dc5b10b9e1d3406386b71f2d239e05c884e8aa3239c228447d8506081c23e8550921b0dbc495849b0796239a482c3e7018e16fc4df8412920305641d8488d8b4a3db20b3c16714b6059444648e787ce031c4df8410824f049c7a148d3850e1d7a465c3e7018e16fc3038ce702b2415a461c85f18c522d606388190941217e4df80c69037230c4694809850e3e6a3fec81909391bae2d585a5137918a604586ea882b16b431440f7882a03da1b7c36f20951f162928b2e8f630e6c7f44761872a1d8214dc481053506be29481ae8f47148480447a1824e3eaa18ac5c906291e162918cda881b184420647698b520982235c5af08d51d262ed8c6c862b169418a47458a963a0a39fc61f0f8908c63428231071508fe11f8d9106820cf419c8d7a847f08fc39f83470686361239fcf0f069235e211fc23f1e211cd630b849a861314941e58309070d1cc630d8d0a82cf059c0b5885e8e5b0a0c38c42c981a60b2238ec59f18611c6610385b68e0f2f3c2e646c1866e1b02382c5330b5a156237ac28113a51bae1d5808c8daf1ebc04687268da7201c7a146c58c36343a360c4a709a908fe11f8f1a8d7f2c1c08488a48d3b1a74590853716491a7629785331639197e5918b2b0a5a2ca2314c4ad0a6e135a2b5c14302821d7a2b4c4a716ba3f5431945598e6a157a0fdc53303f5152e217842714ed073e022830e80b301640e78dba8a8b092406045438a661dd47ea84d686d3034c1b4454188b62392284c5331aa1139e22e8814890f081c80d4363832e1c443538363098912161438f870ebe1d5c242848689130a1c2d2847f0bfa1d7c3b5848d090f1b447a1447d97f61d8c3b586a70da211f4106447f890a031c0818fa288fb03a47a1447b800232cc35987da88cf03bc0788d0088cb02e442d44618c3e185c12a440d8b7a152c3014009873e00221e7c045079e0c3a02cc059039e39c40e98e8088170bdc1954015802a009405f440780de239a202c04505e1100e43a80b912b90f0630f8c74877714bc70f43b98b7a181a1d8c7310c0d0e8e1ce8bb4872306cc6df4379814631ea1b5c51917fe096a1b4c0b901fa0f047be43558afa161c23d43518a422cda193c28302ca40ba191c29b155d0b0e0b289d2853716a4161829b0e4e2a7a164c5d101fa18f43aa429b85360b0e2d28aba85370b0c2a2829b05922aba190c529030d0b7657489d2859318442a5854d0b560b2416e87af06421e8c3d0898d0556399c4ca432197f228ea16ec2c90b5216ac4da8bf91495) (ReplayFast.packedGroup 6 0x1e403581730036003c05f8f9d0fc210d43dd82f70002012c02481650fce1fbc3ee83c71cc2348c7348dd5063202c45e48e5e878f0bdc3f385a70036003c05f807900d605cc0bd841b0002012c06980cd0f3a09243ca8c7d0d3e34246fa8dfd06322f2218fc37508a10bde00082f709210a160ff85b1051631c43b187651ca21a9c358828504750bde266817b083600043dd83c709ea0c7c35f85310ba21d4c2ff82f70a5637ec27d800107aa1f443c180470a523e0a17bc001078e14c417b8f910e4e1f8427d87cc85ef000426684f50d7e192c17b852f09f61f5217bc4fb05ed0f1e27d817b07e2172421e42f78b9205ec20d80010f760124325847b05460a0414387ad0f360854811417b800205ec26f86bf09921f4c24882f7076a2eec1e387ca899300040bd84df0d7e143c27d880505ee0ed45dd87f5078f3cbc21387530bfe157c3db804b00920f1c6c383fd1a650f1e025804909923b8c74a8ed101a60f1a264c04909920ff473f47b78096365477584c91e391afe3eb84fb1005124627c84fb0fb10bde000817b063e0bdc2488bbb0a61192e27d87da8a6313ec3e5449197761fd218fc4ef0a0e1f4a17bc2f707aa05ec27d880085ef16a42e6874d0e2205ec000804b0f6e1f442138bfd0bf20bdc29886bf05be0c7c38986e11ac23ba4325813c85ef17343ab86d109220bda3dbc04b06be0bf42fc84fb0ffd0bde2e6874d0e4600043e887831c3e06c431682f689bf30940bdc17b09be1fba3d3cd2301da342226fc50f02f632cc12882f78dda1eec03c806b0092006c00782f682f719bc283817b0fc912463dd804903e22eac333417b8b4e1eec2538cf30e9a1d4c3a586b70de21abc41c849102f6135426b824909be1e9c0d380351e7e0b7c01f88370f6e0a0c1038979090e16dc1f2c09b08920f9241bc01b001e02fc03446f9884e059416444df8a1a19ba248ce6b0f7601e403580490036003c41b86ed05ef05cc33880bd01720bdc02d417b8f7633cc3aa86f900f201ac0258e6b0cde0d7c1da83cb0fc205ec216816b092233347528ebb1d6a3ea426f48398ab612fc2e484cd0a2233cc3a68711094e130c17e88379f3e012c73748358b4e14b438348298a52079a403cea9046639b23b9c6111c1d1dbe30d81868e13359c67d8d6c830f148c0c346f5894e37ba375c9bf014a2e040ab8d5289ef13dc165405380a61dba371c5e509351b4e13c826a8d7f3c6c2ae8efa8d5316a437543df87be28ea352c6111eed1a761f783ed005509a629482688cbf085c20942f58c220bd2061c0c3099518a62e6874d0e461c1c0e685188bef169c29685f50a363f8c38345f58b4e2f42268c427185d133e1ec856e8913405469c813f1a41099e0ac826720ad01b6036808107b511367ca8a231b7d0d2e21188ea865b0f9c20942f39346109c4d842dd9c12001212ec69d0cbd04561798774821f0e2c026c04d070d04262958c0a820f17043c840e9856e3dda06ec40b09d1035e1968418815716fc1768bb9065902660aa9016808f0264023891c8133011c13e827904f6026420d810f01ba045405580e90506035c08384890d6e0974084886f0506106c24486b704ba0b742228ff285bb106c2f482dc820f17a420d85cf020e21f42f4841b0b9e16ac14184d1184504260848272820f17a420d85cf06962b9416e8fa31fe61134222888a81af02ac08780e90506081c2f4827b04f2026420d80dd0b9e0454023827d01ae0d2c11186a50d5e133c12e86bf020e03c459940d78156043c07485e90132106c06b44898bd21b2c16e82cc81af0a0c16e902e8157043c13e80dd04f209ec023809901ae17a420d85cf015617a420d849f02be122441f89a502123e8a2e7c5bf0c0e155c2a8c1550761134635b825d02122aea08ac099083609ec2f685e30bd20452244c93508b62092242c283205d11fe02881dc88f317a41d4849a889b042455c43bf859a201c49c434d90fa02e44b240dd8b8e026420d827b0bd2127c17c80dd02aa3f5c123434b92ce116c41a4115822a126a17bc16503a2342208ac5bb042e105c7eb8114842f127c0a982f8822b0bdc1ab84f9115d043e13d8047147609ec5a440e9808e09e482140d792f6116c41c40ab938a116c425409984fa035c08780e9008e09e413d80ab0bd2127c17c815502be030404c8ea11d3e37c42fa85f701720d3472a8948813317a424f82f902a6105c0aa813b01820fc408a810904e638f41438291131a093404c4115869a38f46f3834b012e279408a828b042d0d3605c893e869739642268f651ca5035e08780e90902011c1f8827d04f209ec2f4834b0156127c17c813b02a6055480b80b9018229246f88e3d1bce396482182830212035c1a684788697043c074804704fa09ec2f4849f05f2055480b845b12d1043e13e810f10590be669483be821f17a42f185ed04f609e413e80e905f217bc055849b1a52127c0af803d02a6055420b83f10182043c42d8311076a3d0c14381070d9a3a2c37180eb06ae0d2c433410f909a239c6f38e3d1be20a2c08742f99a52127c0b98155202e21f217ac6071cca18a42ab42dd82be127a074c04704fa09e4219847f01d20b74416887b208616942e7874d0d4e083417c88d3088a09ca16ec0e908fe10cc13e804704f20b740b282f512c50b760b280b9020e410a074c47f0866)) (q (ReplayFast.packedGroup 6 0x28fa4a2c5a71289043e1d7810e9297083c5bf43c791ae278c0a38a42842308441e349458b5216ac4dc42af855e2afa3d4c7a913b9099e13387909163257c4588945028e25ca46cc8d914be051c4f349438b3e149432e493785162d6249ac0c10009246e3d7873f0f05239e4d3845d107d1d7e14588e70ebd243614587ec920306cc828466f8bba19bc16248e79e5a1d5c36882a3074a328473b88d382862bca12cc05d04b2091a457c7ad0939223605080be90cb17043e84863856e15247c548598d3a1142426c21516fd212e7f3872a848b0f0c25040d98a4e079a025c24501b2012a41dc7ad094120e67b980a0906f1704402480b884e2a8a402c2b90c0d0abe22e8874855b0ab415780849007109c4aa4801884e2ab23ffcac308ba21e217ac61105e91fde02e82468feb411455e47ef979631c23f2c5dd0cdd12e61bc8d0c88d30fa425c43bf8fca1f6c1df8a7d11c633d44a843bb8e963cc43a68723077611a45ac47d9813e02fa1dfca8300a61f6c3ec875314fa1c341df82750a523f3c54047e5849e0efe51889990fb62a0c14586b30a5e1f941df45418a82204a3f2c16510d51c3654285318e1a1f9443385310fcf106c39847e58fb626644f88f870e9a1adc61c81030b560a4453e810d018e1154229868507ba162c2ca84871e6e129c2548a908823031c1f3841112551f861b0892a882310fc6a6841708220ca45a6474f83660eea386ca850e9e014c4f88a871332219c4a882910e1a04bc5f647dd8a5e39ea3a7ca85021a014c54385a513e22664541886705221d3c3ee86bd0ed62d6454047dd90ce404c22e8a7b0c3e2a040d781b311c51d3e4cc8291146240bc095874f18711f6e0298a8684730a4410385a505463cb45e2874d0e9619040a186b70d5e0e9480987b304711d3e35c874f0fb3173449c85ab13411f5e5438a831462238c0e3c1f11ced06260c481c68fab2f7c12347d38366387a225c44b0a391f4680186048dbb1c3c36e8e1e8f9f184469582f885eb0bd430147cd82ca199a3e5c52b172d1f0e41e845b13351eee304815501891ede2f4860482a7054c07247ad80e202040b947ab8fbe1e0a352c5530c11168e5d58eac89230adc35242938b720bd433640dd8b2a166406e40538526014c810829300a637a453b8745150a16a40298a85049e2fe44a88867037226621e3c0150459014e029850b0b450da60b2836880a70b1414985a310ce12443078d2b0a7e33e41e340018002014a34ec0010d390bd600082f48daf000436b437980020de2131c00104c512e600084b8811b000404647a5800236e23cec00120811e6e0008ef68f330004582479580023fe210dc00104351e0e0008f688eff00047b745478002151a177c00105dd1df60008e0085430004150477b80023c823bcc0011c851dde0008f148ee300046db476d80023182389c001173d1bb60008bd88d7f0004506408580020212015c001005519c615887ae8cdf09dc2d083508b470b145418a7d14620a4c2d1859d10ce1844541816504a2254405c866911c6065c68986668b4728c42d1864b8c2233e412a45a3950a18442d08669150233e4471899903e216ac41a870714fe14ac62444858a521972214c0010b7210cc21442938526142c086829310ce1214298c45d14f5121629f8731087a16fc46142cf95fa2e5a149c10d05260b3c24282c4859f0b3c16244df8606157a167ca8314620a4c30689f1021a16e433687910a560a044338165099225440d782cf11c513260b280b91c05121660884c885270a4c542445f8a523d7a149ca8305260b1653d845d10cd0a4e0008a7d021a184460882930e7e134c22f83c3058a3fe47b487370e72162c2d185bf0c121c8c3a784510a56172c1b08e7b1d11117e5fc861102f6126a162c0010e7e18441da83c30abe3da461a42938c2204344f88a31058a0a4c20d831d093e17040af848513310b162d185a9172e1e4453b852b05020f9c3e18a808527000460884810882172c3a687570d6e1b440c589990b822e5c3c8828103da0ae472182c51efd062e10389790506062c64d82cd012e04ac088829308bd134e00085bd081a3fe2264c0010b7232e439f82ab1ff23704056c0ad08a9124622d8a78830f183c2ec818688f70d843d144358a523302086ca7908b6219a085c10b021a3eea214c2f50e4d0f5639b8dfa878f18440bd82f8863b000460882f5172d0c663338e171bf50b2633a857d0b1609d422884290cb905ee21e85bf02a3031c6a68c6281e714941c7406b82a205ca025cf3301c10006337850f0001012625687f680370b7c389400f884e0b22000c319001e0d7420d83c700d6000465986ed0ce21744125874d0f361a9c60f400f878e0c641da806b0096012400d800f063a1dfc3cc80bd0172092c0008cb302f61eac248850d183e201440586ab0bfe157c2698d151c9603cc6f0431d878e01ac63e866f04960c743ca806b049617343a686a71efa1e7218cc319078f093c035431d8b56169c3d243198f2a0c64035824b0f390c6633787ef0b5617343a686a7183e141c18c841b0b5617343a686a700d61ddc2868b690efa1db413d852909f61de40ef81b1089a1dea18cc04b06be0bf428384fb0eee00d43bc42f781723e3a0bdc7cf1c4102c62968dfa80f30e5418e406b8cde05ec03584311f3d01ae3b8866f02f6) (ReplayFast.packedGroup 6 0xa240e6851d183a387a381c165058608cc08046c18a5a1b040b646a98c220c8208bc5bf10c1008601081168a631724298458d8b7e0bd2267c61b099d02ae0558e7c84cf1634133464187a238ba31cc5bf177109be3088836837316ac0dc421d84de1e7210dc21d043501262d98048816700ec0ff80b289570bfc25584c28aa324bc49d88a70f9a209225ccd41103912c630d8d3e823b10bc5184109884e27ca06ec58b01b9025e27a8109012e07a408e43bf8a521c0a0f4c27d0a52168432e8069123a0efc11c411d821209f4108809700d2093c12484ef0b9207a408e43df9c823d3a0f4c5c30a52083c59e85dd04fa1684190862103d20f7c00b846b80c6011466a43df8b86177405f84b9004e027c04e8b55010227ac7a784310ada073c1c341e98a5217741f380c70472166c6a68063008a3d3c2b6838e823b1aa42e6874b1e6212c437e8069015e09f408e89b9077e02fc11c809f143e07a41bf899505020b0c43e43bf8a520caa11cd00d017d07a611c81e9113d08e622d8ae71382003c0b28a5483d32114440846b110d028e0b28c58812f093c27d84f50212092413e84ef0b4213342948c070c5a079c10881c92002018c03f808303d2025c2e180a3045a18e405f8379004e31cc38584188147170c2cb82390ef5025e294824904fa1684051865d012d0cae03181e6814717241248529077e09f431681e7042206c40e4807f0106101c07280630b921d1435485cb0e9a1adc21e852904fa154411680bf004e028c187832b047e0ddc2289043143e3e04809820714c60f7c53745518452016a274c89f13b229bc1938a2884cf1664133845289631aa42e4897b10020bcc74689371d2d128e49c8fcf0ea5042627784f50492042222ac4fb087904764bd840514890426127811d0212172452284fb077e10bc202c879135e0eee161828b15c5062e01f84b0823b093c084811d0ffe062c13b8b3d081a083c2de86111ad6269c04283d312f61dc42e587570da217241dc8281148a0b3427d815f087a128a0c5c97b03150d2e4b98e5d0aa1062e52289af15b623dc48089fe823b04242e484fb077e10bc3ff81090f52172c3ab86d10e9a1adc3d78611090216f408e83bb041e0d2a08ec6b704ee04740c543bb82121adc3d786110f5212042de85d90b4208b42028a1906970ec40ac80c70317215450f904308b6062c5224109849204220e3c1c7150d08e619484e8838f108c5564109847213ec2e483bf021213341a5842f08aa093c35485cb038e1d5c36883bb132622f47bd866687771d4c2ff852f077626446fd88ba88ab17241df842f049e19021a5c5c9077e0d2c12786a9085e172c3ab86d110361154217881b13b90d2e217824f0695206e7c3874d0e4616943f8852f1cea206c45b8e1f1c5a07c40d98fe2847313ec2e483bf0212133411c824f085e190446c81c79f0e16940e383bb1f0e1d5c36887530bfe290c151c8f505463ca20e3cf870eae1b444f38915038e297a320c9b30b56172c3ab86d10dda292211cc42f049e08e222ac981138e22f21a5c9b30b56172c3a6875708aa1b4449389e514dd08e62e8874d0472031c081834b0c8223664d689bd1171190635b8c3913fa115635b89ca86970d2c4d942398ba21d3435b8a1f20860d2c11c88d90c8230e44dd844514a90d2e35b898e8213092408442e990da116c54f4109849e13ec17481090696103410785bd04ee18446b58b3d134e17642d0840b00a617243bc843d141e08fa1dbc43d12e50d2e1a585a90b56243c4db434b8696014c2e587530bfe412422a845d076e3ca440a44558b961d5c36888ef0f9a21c21a5c5c90839042617485bd09f62834308834b021226b450f8b970aa21e441d8852b076a05642af84550e6e0d8435b87231cf625a250fc9a508b620fa084c5ab0b961d4c2ff8b97021215421efc5cb0e9a12a41ef901a869718440298423134616ac74290190695243e22e88409193243c22e881c8823203c22d88c885d3093c2de84fb0bb20ba42088a0f1433103413b820f0c22269c59e85bd1ad61c9c2ec85a10ef2128435f838913d60f9c26d4a0f841e1684202806888231724208891c85d313ec50686110f5e1ccc04c87270a561844029842f094217441da82e8941b133404b49e7932a28fa4e3c99303e2271a4f2c1f1059639dc79c49dd95be27f411c8a429397263c4ca83c6938b0a1c3f849bd931237cc4d9444b840e1efc0d9825f089628ea2e7c6110862173a4ddc5ab0b961d343918e2d09521fc473a901105223f8a4dcca3f136b290c1dd8a488ddb21f43e688fa854739dc2ae82a2856b034c7fb85b685670ad415986ec934f0ad41dc43df87be28e22a8c6111efe15443c8409791ce2474824904d0b56110414182070b9a40bc3a6874b0d6e1abc7938979012e3e22095c90112f20a0c5e2812b0e32205a34ac1b1192d02ce05984b18d5e034c11e818103561a1c31384b107c21a524bec43112f9265629782a2931f2b7c5018a490f7e23ea4c6c5e70bd2077a4bfc5370545218621882f490ab211c44d881f10c21efc42a43c7878e29224bec3e71a0525ee2138aa892e716f418e496d885a269a4b5c7af151e1c9a3b8c5a90b5626ea04bcfef0476051409580971fea1a1a2aac3ab0aa9045e13c80270026086c3b881bd022e02124b4c9f912cf26a456588f10f7e))) (q (q (ReplayFast.packedGroup 6 0xf1c4a58a40847b235c5228a410722278a0ccca49148a290473a87f11aca0a540c8cfc102d904862778a4081ff140403b40bb807e14b42fa816d09aa060c090876080ef003c07f85a1012e02ec0c88f2d0e9a1d4c35b85ff00ee23c44b38ac913f225fc05885dd04ee2b4461d8acc80ef003c07f80970176064479687570da21d3439185ab0b9238b468b803f00ee08f413081990b5638b479687570da21d3439186b70ab60ad44bf88f30e1621d215ac7e5131d0986157897f119508f60da87af0e4e0a0429582cb059a387c0e68165102906d621f891d06ca2d3449540779e5a1d5c36887530bfe025c00780770a1a066620289950dd901de19a850d00ee0abc0cc87fe80ef10c403b419981620e140b688ef08b20c0a0c8ca3f148216ac2e5874d0b42061c12b85dd04ee17dc52283512091061e39186b711ae278c0d9851d0fc2112a05dc0ff012e16ac00783f1036a3cb43a687530e221bc42ff82b5095238b468b8261007e06642558191030e02ec20289950d822b6205dc27d0396156c29181e70ebe280c03185dd0175061e13e85a1030e121411e42b590e60c9c0b289f9194207a456842619e5a1d4c13e8097001e143411e843100ee101429489950ff23e0a11ec7ff055e14a40b141b581fe025c2d58a3f1482216c2e5874d0ea61c4437885ff18ce06d4518823d0d82291211ec52904fa16847c1852b05f629242ec860f0ea215ba0dac74d0e222ff4633803f0ea617fc52083350a1a29141c2816d08b60c0a0ccca7f12fe1f6a03bc58d00ee25aa0c8cf2d0e9a1adc2d5897920a206d41f284868317228c4bf889681ff16ac00785cb0e9a1a9c07f823d031616ac2e5874d0e461adc353871107e2319c5fe8191105a0594161845d194206620c8cb69032108f651f88d716d2252207fc5ab0b961d34353800f01fe062c0e585ab0b961d5c368874d0e461adc353871107e2319c5fe8191105a05941618c5908ba066614089650f5e25620c8c03f09523df40c9849705c60254318862f0d2e18d422384490a3a25e40db418b92b632047be40ff8b56172c3a686a71292307c42d400f801e26b407f8097128a003c2e5874b0d5e290c553872d13fa01a443b80af0df104ae1e5849c81ff003c4d6800f0ba202ce3a686a712be00763da8f7c801f02cc3ce8097001e007428080fe819b06c481d40b38f3a025c4a285cb0ea6003c00e80ff016626644a285cb0e961bf43a986f10e9a1c444d189a9135622e471684a909560c5c0cc819109b206a4343862707c6033420040b384fa16842e4843d0cee148c4d489ab1f0614ac29b8751016626ca07fc999134626ac20f89ae81cb24cc4d48ecf117102ce307856e801f0ad479687570da21d2c35787530bfe16ac2e4801d087a1e7404b812b0202034c39680ff0a22039400780b315aa23cc4fd866703e201a469b8baa816712b405987690ffe2a5c4a18ae2801f29fc0078a8281cb087c0e58527207606c40c580e301ca2e045a080a7004a01fc33d418b9cf23a1c73f8d330302159c33e86811f961a840d585f503ed04ae28082b503161e7404b8f2d0e961abc3a686b70b560074095823d04c225a43f287f484c3172421e8d1705fa1cc429085a1209a24742ee82770ea208fc79e832e847b19bc298418b8f3a0ad4796874d0d6e172400e843d04fa148c7c081e70cee018c05dc5a104fa0d44826891d047201a2059c4ad016214b4471826111d5007615a879d012e25142e587530bfe00744d5850d135e02c42fa80b31171007600e82b51e5a1d4c2ff80bb012e143408041638a5a3e0a090c19d0d061b7a080caa9154a02c42fa80b311d502ee00e8f2d0e9a1a9c4aa8c1f10d902ce0d8862c803b0ad40598097066a14342838f2d0ea617fc3a586af0e5a03fc05d801c81ff09f413b88c713fe02c44fd401d9e5a1d2c357872d0e9a16ac00e89fb1592083c71684a91a2e406c01f822d04160824057877a803b16ac0698f2d0e961bf41ff840107421d5431e800f003a2b340fe8e2d1a2e00fc11680af01fd02ee10f8f2d0e9616ac2bc83e301762b24716818b1a2d02ee2d580d31e5a1d2c3578579047a0f841f187550c7a003c0d380bb159a1c0c7168031173502ee0078acd0b56034c796874b0d5e15e411e81a70ea61bc418d83e107c61d5431e8e2d1a2e00fc07f862f024202ea059c4fb056a0cd42868f2d0e9a1a9c2d5843b001e02cc4ae400f81a63cb43a586af0e5a1d5431e87530bfe1bc42d584ad063602c42fa852d09ae069c1fb81b702c61a4c00781010c8e00bc027443b92c20c4614c8f7c856b26242e482b5012e095215aca391316172c18887530de20ad45208a45009228c215ac5010b961d2c37e86af147e290451884a9062e098415a852b0a6e0a043fd8a488623262427d83351316172c3a985ff0de21d34391850d0622120421d8a4d149e12b42968c5d02da3d2c26a443b8a1a262c2838a41148a28fc2e587530de220d42fa831b0e961abc71685f71f4e0a3c38c43118a1a290425685070b9210ec4c585cb0ea617fc378874d0e222914296816d09aa0ed4188853906bd1e762e482548a730bf46338a3e81ff034c00780ff02c62f5218dc4ad0a720c6c26a477b8b961d5431e874b0dfa034c20080ff05be2e6a059c74d0d4e1d2c48580b31ef91dc609986668e17059416182d11942) (ReplayFast.packedGroup 6 0x67e71d8d11068a38da001c19f00060692233cae30ff22b7a22ccd771e0a0d14786444d95c214bc572444ba0a6112676d8287051625da21dc00f04ba2c8c5348c7113a910c62f3849a885b003c091441f8c2e127a202c3891eca0c6a200cf0b1aea0cfc78443c7878e35d206bcb550102035a08fc11f16a907866a681e104d90ffe6ba833b1e110fde7558eb10aba3aba1facb190a5e2c521f2c41306b21062151c2a31ba50f1e78583451e050de626e88c0817f170c05f8379111a027426e841886370f1c18d833b068a3c1a1e3cf011ade0cfc77f43bb941211a401543a39d2223e21bfce99176234ca1b2cd6d1dfa0cfc77d43279b86119c6e2405981a6016218dcd71066e35ca151c349067e374211ec2a304790c261fa85668607356c769833f1da10bee0b8854685ef38840758e7e82eb05d46b042e79ac23b8c19f8ee8802f009c00b80be82eb3b7419d8ee280df01bc03f8174805b00bc016800485470b9c15142f385e60ce416f8d3d1b1a0e8c6ca42f39b06362469d82e107450b0e297855885832f9433642b58a0a014a151ca931535098e0d988f884c301140e78027017d08f61608a988473170418e41e994e617320dac4ad0a6e13c41f984d4835f30ac41641998b822e5a0c5c7110e46319c7058e7a830f16940bbc52f0c51059e1b7877682572e44131879a824f014c4a941099012049c10641019d9e2032078c2910ee903b66f6851c81ab27c421189f28177117455040978512035411d400f812e26b405d800f085a10bc04b841b14862a043f58ac1022e2b7c145902f02be04aa05dc00f084e2a9c04bc097001e106c2e4842f05e626244b689990f3e287c2c683e71366340c4d589390e963cc43a687230a6e1cac27886b306c2110c4958cee812f025c2d5800f083610bc05d80f10b9a1d5c3688101021203b40b387c913e216343f287d682cf16ac2e687570da21d2c798874d0316059c1458c5916b20594398887882cf1adc15a811d8dda2b8a084c5ab0b9a1d5c368842d11de286c43881650cce143456141018b5617343ab86d101e210b42138aa110da059462c845b021102ee007842d012e16ac20d85c9023a3a5c51e87bd0b9a02ec3a68a3f0e46163418484ed14920d843958a408177235c5b689490f7a16ac2e6874d030e16343f28166812f06bc05d81b5001e10bc21385ab0b9a1d4c3a585ff1e6205dc04b85010202141c53f8a830caa06645434177801e141c08e40bb801e10bc2d585cd0eae1b440bb80bb10ce028c3ed40bb801e05dc07885ab0b9a1d5c36881b5084e06bc05d8165205e316414081e910161ebc56841e98b5617e417e845b02121ebc5018abb04d201a403182388213106c0848e930f9e200205dc5cd0ea617fc378821f039621cc25485f91e7e025c2868875017621e20bbc1b5001e06bc20d85c9023a3a5c3de8a3f022e05da0dac00f085a06bc51e842d10e20594817828b158e0c9c0f489f6835f003c0da823d01db109c0d785ab0b9a1d5c368841b01da20b43cb81650b1a31644b240ed884e06bc2d585cd0e961abc3a686a7083607fc7c78c1f01da3034599858d10f906be2d58955035e21b211ec5ab129206bc42d41b5801e10b42d5887112b206be0ff82f68317163459e85ce82ef16ac2e6874d149212a40bb89e3090e306c1ee8d0305f505de2d084b102cf26d452240f18b5617343a586af040e0a0c11d80f1205d043e2ed876e81cb14941838f3c819b241c20c40779fd64012007c077135a03342778077001e059a066c077001e043c066809701ca17443a985ff135622e405889ae81cb01dc4c440cd8ba21d343ab86d10aa226a41b188b8801f140403b810f019a186c00780e50ba21d3438889a9143e1f941e88c67116a0bf4362801314d61902072c07701ca043e03b810f0f3a025c0b3c00f135626bc1818a1e821f1e7406680770c3606bc50f40cd80ee239a059c52f1cea1fc46b28fc70abd01de00785ab00ee172c3a686a7021e0334059801d12be025c0bb836502cd05de2d585cb0eae1b443a985ff02ee0a8c49387cd113d05de44d8ccb164d059e2d585cb0eae1b440b3818b0cce2322059c0cd00ee043c00780470166025c0bb81b48333011c4a141778b42011c2d585cb0e963cc43a686b715b606642948f810cba05da0ccc5ab0b961d2c7988adb0eae1b440f48adf0caa06620dac167178a14a482685ab0b961d5c3688069059a0a040f3837f00821f620ccc89501462c7a0c5cb0b08ba226a0bbca1d0caa28a2087c077001e02cc066810f0b56172c3a58f310fca186c29083d10fde13a43d78f7f01321cca087c077019a02cc2d585cb0eae1b442e4816702ee2f141668281021e0dfc6a6850d087e201a087c85308ba2852059c5ab00ee02cc2e540ff907202fa066ca4300ef16ac00780770f3a025c07f85cb0ea617fc0668199021e062c4ca82c2833303342d580ff0b961d2c798874d0e461adc3ce809700ee003c087823d04ee0982066c0ff0f3a025c03b800f0b92149c0cc81b50316265456c80cd0899062e1dd818a8333072c2d580ff0b961d2c79887530bfe1e7404b8077001e17240da8198821f043c18d83658e4e25ac1d587ad1efd0c6e157891d06071f841c2410f8ffe1c9c4b5852500e20eac08741b5808e13bc293859f0cba141c0da42c391f602c456c42619492)) (q (ReplayFast.packedGroup 6 0x3a03ec24f04a201e400789830006028404b8b0f00fa06c44e78f2a812f093c1288079001e260c0018097161a285c4e48b090b62081c0578911139e06c40519012815f081c2d881470366028e35c86bb0d7a1fb435886f70ed614ec2db823b0a3a3e14067844308ed025e050824f04a201e400789830006025c05189cf0362003c0b582cd0d961adc809845d1091028e04b80a1049e094403c800f1306003c22e889d109220840b586b5028d025e127825100f2003c23e407d945e277c0b586b51e4d01e600187e50a6101d6697807d00fe070c05f4003812e0944127800f000629c459589db04ba0c6a001c24f04a2003c572821f00ea12fc12780af057a09440078983012e01ec12e8ec700f2072c001867d1f96149c11680a30eea1d8c35b872320763b640d88dbf0fe63c9c5134079801e260c08f80d901ae1dd43b586d1059607c403c40d9801e29b44cb81890a5e16c432640d7801e275421d891f051632a2057c0d901420944127800f01ae22940b28b2913be01a40578097153a097459184ad0b6a0c64496862d0362146439287290e4619ac37d86d10e6e135c26a82cd02da08cc19e80fc81af035c06cc50700e9035e0508069041e09dc1278251012e035c02280d88147003c21d8ca513aa028c44c40d9801e1f641368f61050206c40ce87750ec61dac39186d11b7e275c051889c81af093c007825101420cb403a8069002e09dc108824f001e094404b825d00f6083c0ad80f3029603642ca858900821f645aa826d01ae055421e87451d7e365c0778e9a81e7003c12e8d2f0fb201040ce85ad0ab20ed4079419d801e2b5a050c24f001e0944523409789de01d203cc91f104214cc1794075849e0944109800f04ba01e44c18075164a2c8458b8a7113b62cac51584ad17b616b45f487ed0ec61adc243897907ba111c0dd8b0280eb084c127800f04a2097403c82bd130601ec03a80971d8e072c19a821f1db235dc0188309009d025e007898304ba028408f8229044e08ac48f8b1d03660c9a03cc213049e003c128825d04d618b40d88079164a2c8458b8a7113b62cac2d6890c80f3093c1288075042609ac31681b10396003c12e8335043e067c5948b23163229d44ef84ad1c3e32f42da87250e461b9c35886fb0e6e2d9426a84d702da00fc16f83950302067433e8fc50c4607e403c820b012d067e1278251042609ac31681b10396083c13b800f04ba0a5418f8327033e0cb614589b0833f16b43f6819f02290c9e4ea8b1d0b62243218fcb15162627342568dff1f6a404214ac257001e29b45348a61132e0a543b187670e221c8c2ff8b651b7e3f8c2b0429596fe1dd45ae8723052a1cdc7e8816c84d7003c12e826b14e2276c595831b9ca20594450426b801e0974135892d14ea0c640b288a484d7003c12e826b04590bce1798261117d0bce1458165022909ae0078ad704d6227442488211bfe3dac058426b91f209860b28318845b003c523422b9442234429987751ed637ea114ca6914c2265c46f89ed0a661dd47d882070ec61d9c35b85ff1a92096a113c7750a661d9c2ff8561148e07c447c415b9a9a2d540ad826c842713ec03a419f82ca22720c4c00f14da265c46f814713d9047e007892d145e2cac53a89df1e561b22050c00f0456028458b8919139a2c645308ca918e102fe13581591ec101d612880750a21028653089cd05162c6203ac24f04a202fc03482bd014214c42258075001e08a42cc82270312168408f84e88313093c12880a1017e003c1148597087a06246718a05018e3d8c4a04189849e094405080bf001e08a411382130b3201a415e844b00ea10f42e185a109c2067c397804310520af40c484f0833f1c3422582bd08b2067c57082bd09d2031c40c83f7045a04cc452422d87ee14bc099889c84570fd458b422980d20af42258075087a16841bc8229064e136a114c5c319c6165424e417593a62e1205fc0a10a62093c12880be823f0c7c2b640bf845608a42d08261087a02fc15e870d089601d41bc831b0ada003c1ba892b140902fe21e8015045608a42d085dd167a07841bc811f002602fa08fc5c3023e165420c411f8bba170c2cd8ce307ce3d8c08f40a18a62093c12880a100d213340ba8599001e1c3422582bd05e60ffc274836f08a213fc342417580d20af4386844b099a1684116800f02ea0bce502836f061e010c27f87451dae3bc4762900f1b9105d603a83ff09ba138c23c840b064e166a050c53104a2093c11485a102ea003c15e870d089601d413083ff09ba138c44680410142166c00b82f30eb60c9e1f38a0485e71c3422582bd04c20f1c3fe8405018e1d120bac22b042208a42d0821f167a003c54281e10bba098400b84cd07760f4c19381cb0cd214a424c81e700820ddc05f87d90e8a41c46688175030206ac3438fbf0cfe159c1798d7c864f078469787d900d6010419387450b860cb4502432799a20c9c2d181d311f10eee2ee823f09ba10c41c7823f070e01041dd86848a630944127842c878f0af422583c685470a8c6804485801e24b40078b29145e29d43df89de87ff14c424283fe8a633bfc6b783411e0513c6131887b1c4e04dc6e344e9801e281224ec41910be2812242c347067235c2234c50d087901664cb88df00b22942233cee1145d098e56e8263140106962338a971689) (ReplayFast.packedGroup 6 0x21f442786130b9a077c3a687530362117c35b8f8304b615f46264101803a239a05ac929003b0054294821106aa007408081c1044e06640ff8c4f0326066c2d5861f04f612a46f185cd0bf202d43a687530e96406c37885ff0d5e0b8c36a86311f720a647c186c10a561d0c6e68604844f00740808015038200040edc34d1bc5070629480011366300c4bb80b9045a30bc11389a2820300541aa827b0a520844000883f0b5621f42e687530f963e0a00ec01504f6187c79d83550a52076c60181af207e1cfc3ca40158422005400e8095812a3b3c13b4095820207fc2b28814803b24a400ac7df042212a425f861f0452005400e8ecf0382174471480970e9a1d4c0cd81930e221bc439f84d3117208d424b8c6711ee01d4171809511d61b5402488f2802b08a430f87df042212a425f801d038217440d7874d0e461cfc2698015015a0d841b685170f0630d200ec7df04520f4400e8294845300040bbc17712c908464af82111359089e20d858c833314a460186c50332089a108c5ab0f6a376a0edc00112c9070620d858d045105de76788fa803b06647bf4001800600740bb827b12721d4c2948fcf04221d340e08001135e1a9c60f89608383084400e817704f624e43a985291f9e1d3435b86a7038227fc4b089af187204bc10641c192721d3400e817704f614a439187530c7607047c181b10a5614741328361123a09ec2ed81db0ea1084649c801d02ee09ec3a985291f9e094400082110ffd00062ee827b0a52300431d87851f0606f4030852b04ca0f143a882a10b0a3edc000826c84a305dc13d89390ea614a400e8fcf0e9a1adc41f88790c7606c4809884e842300740bb827b12721d4c2948fcf0e9a1a9c13581c184f614a41e88210803b000c4af89390e9a1a9c00e89ac82ef000c16381c102ee094412b82a9055624e43a6871117fa12a4391826311ed0aae47a82a9838224e43a6871119ea257c2548bfd030e2582128c9390e963cc43a686b70d4e169412888f5055222e41488c3916b204bc7f242a992721d343888bfd09521c8c46788a91a9640440c9851484a324e43a686b70e2217cc67a895f09522ff40c388b1127505de16381c104a2095c00189390e9a1c8c3888177103a207c2548bfd04c7352c7f1901082ef24e43a687110b4a33d44af8833095205dc5fe4251800624e43a58f310b4a09441318291055220745ac881e8383000c0e082ab08ba40cc49442ab838240c449442a992721d3435b8cf512be051c41241c18a420f44154852b03810aa61e8852112721d34353818b12be3b3c25c429587a2261213bc45d11dd09ae4198311108d098e4078cf5104d09464068cf5104909263a687570d4e1adc36881088467011c13f422d817213420b6c9491d9e235a06fc16d01bd08ae767809684533a3c4058ecf1005089e60085230c3e099426783c90f061822109c95b1efa26a20c6c4bb03190846132852b1f05083e26f8e7a84170bbc42c4207842a1fdc13641e18b8e230a0e1c6eb2045036e06d8c62833f0b5c2f8419d836217d20ccc16f05f5062630982a505b63d6c2a786be82db0fac2df8ec319cd05ae1ad843682b72b5455483171505047e3ea8c8e820f10bc54340ff8b820ae43e840cd8ef20adc3c8407f8dba2ff203cc61305523dda03ac5bf07ce1c8430381ed0aa618e41d7901e802f139c47740158c2601fc04082ab0d49000e124801709f205ac00a80c7000600542d080ff041e0f9c67380170b7a17746a683df0b7a0334393401580f2000c00a8123002e01a627d83b6802b01e444780ff041e09dc03480150bba000c354807480d301a407fc01709f2092403c800301fe041c12781230f5e184406381590e65041e08380030c22093c00b853f00f21764190816c81ff005c27c80790246005c12480030b7a093c1a5816a81e70abc2968d42802f094400b40d9861e3d5a00bc249002d01663bc838a802f036413b85dd0b42000c61d800300b216fc0ad80d9041e09dc2ee85a101e614a40348211002e03fc25e8ce707ce11aa079c15b00b2000c06c820f04ee16840348211002e047c07940598006036413b80790b420164294865d0245016603c812300061844127807901b2083c13b818903c200540798d2f0f9e1f6421e804500820f2c1c48f7f06c20db40af84070aa6070c304805905022b5c16686cb0e462b7462e8ae0831301a406c415b81b209dc001894302b505b650089b1148e23e457082630d91036606c8249000505ae03c8a0482b701e4091411f87ce12f467340d9849e01e412480d9023e048c39387af0a920aec0aa86c481b301e4091811f0492093c06c411f849e092403c8123023e11a4398411f8c22281408f817b07963dfc3d684070aa61eea08fc611063a155c2c5905f05f1043e3308552820f01e444740d98c220362079c01500e903664b587af01021cca06bc9250c0d033e16e8e06817f0f2c28840af82da38341c240a38abe02861da818a812f205422d88ec80fb041c1378199056e284c0564079849e0924007400380061404127807d00f2112a03ec07d0006094404b80a1021e2812050c0970142028c1288079049e22940b286b50909028e1288097136202841288079012e000c03e8481014602fc44e8821015e224a05fc165059a1b2c35b82632025028e42b81651ca213d42334097849e)))) (q (q (q (ReplayFast.packedGroup 6 0x12b429b86b30a320a045bc89048097092c12681230ffe00d482480b103e2012c00b87f50c4a06c403682af0bea350a036c529049a048c3ff8035123a13ec21585d10e9a1d4c38887231a86411c6338f830a3a232c17e852b06c211c4036860b015902c6824824d02461ffc01a891d0bb6000c2a2892901861fd40588ecf055e005c2e284fb0a52079c02a82c5085610fc03183831ada32440b382f11de9030e126812309de141c157842b087e169c4f48e3301ea35b2025c24d02461ffc01a81f1002e13bc3128d43033a0aba01ac035007b000c49440358096005c01e82af0bd2030c06280250a161fd401a8122818b012c00b85e9018a00943fa40c5818600f4157804b002e011c05d85b304f24134100822f094e1434162831706020bfc28581230b9a146c1d6874d032606a480d8fdb0d0d030e01e82af0096005c02380bb0b6609e482682010bd200943fa84a719c2066c0c980c3066a143c09185cd006a1d3480d83e107c61b52061c04b002e17a43ff80250fea09e48268201007a0abc67081930336129c02380bb045e0b1418b80c305fa350c07980490e361bec39187390311030e25385b31c7e3cd438783e107c61b1c31386e509b102ee05d886c816320d46a1404b80960934091404b809600f415785a70b9a3b3c3a987f50bfe020c046c5010ffd020e0588d42807b00f4025c24b209100f601e801704f241342f4804709de13e43fa812309ea13ec3ff841d0ba21d343a987110e4617fc6a184a9138a319c46582fd031214ac637403d800613e449481231d9e13bc3fa40258a0a13bc01e8025098e12d428380730a4e167c32d8f53008e000c0609027150a10f43a28e451c960cec68d403d8a4e00f402380730b3e17c201ec5070a0a10f42778507004a12d419785890b2e141428080730a4e167c01e804b1eba0c5403d800f0b9a1d2c79880831d6617ec140822f00061514123874500ba396c78f8eed1d46016c1d088fe8107000c11a8545069a396a025c4ef004a131c25b85010096003c43280ff05620adc7a380c50c4a154c1d783ab1415012e2cf845e807b00942c4852b0c0613bc28081a4804b1414283850109de01cc293859f0f72052c18380550be2011c13d82791cfa009401e81d906f601841c0804b001e1ddc6c9802b011e020c06181a50119030e07f85c1010a166c15b80a90c6d023603d83150b9a1d2c798808d038e3a1447e80d4811b3c9476a8f1f1e460b946cb8eed067e2f22041c5f1008e10f2025c14b007a0e04030837b0b3e149c03985f103b2141c01284ef008e39f428284bf009610f4023808309361072041cad7008e01540e58a8515560c5c78b8ed11e363bbc1c981831b0e0b9c018871f0342144c33e8f1f0d1e3f2c0fc808d036e0afc14784008097052c282803d07021284091403d8b3e149c03985f104f6141400182550a0e167c29380730be2011c282843d0b3e149c03985f1008e141428385010e8a07740d8814b09de015418387b90a0a000c2cf84bf0a8a00f402d800502d6384201ec17f0056012c01e81811ab639e40758e10807b0bdc6b040258b3e149c03985f104f209ec02380550a0a141c28084ef000612fc041803d03ba06c40e4802502fe030c21e808100e2000c0b08179083a038402d8f67000a05ae0fa8e3282c3020404187790935016e14c9027080617d43e0403d810201c40a585070b3e149c03985f1008e09ec02a83070f7214140ec816102d615143bb8d93007a00ac025805a82d709e413d800f0102062c502416182960e041bd859f0a4e01cc2f88507010213bc0238e7d04f21414280841b02d6062c1d984a102be09ec0b0828102ea28120b0c07b04f6400c2e084e880e7149c2c885d90b0e163c2c985e309de140403d82a902c201cc1bd81e6855703ec62142a98b3e132c2f0859a854b32040009026852f03ec37942958a5218442c185ed0afa114c5cb860702b207b404a80610cc6078a13bc00312bd054e11780d30bae0a5413b81531a6e361c75d80f51c950a5619a8e7d065e3ff401380e306fd09de2eb8e948333169c37a8cf2819f0664067426b86c60f52134cd4505621eda132c3031ab20d2419e8d5684c7103413784910109042636886ad0d7a042212dc39b201502d61e8861b0a4202d42b742518c3e2c420c4c55f0312145a11ac1c715c908c60aa8cb8845b206422941d186623ff4457405b80b63a740e8905502ca1e9a115c43d093d08a614c834d0a66100a087c10f0cd9089e2d685428147028c7bf4211882a36fc1b88210815f172c3a985ff015d08461c8829683b709e46a341c180a628da0ccc00505ba074c712418b86da02b20c4c3b506c211c2080c68504620e3206cc5af0fd900861568020819b111475e40a384de170406640a180c60c2c13440238a5e028a008c0110046036204acf55207e021202ac05508fd01be2978b59058602843b1401d8b0e245a00ac36f178213fa000c00f0006005400e8001012a14a4152861304ea336c16d806f0311025600e8211012a0402000c01d0002232a080c929003b005400e8101002a062c00ec01d0002076c4d9418b859208ac00ec015000200744b2410186aa19d205ac52b0315007616481ae802b084400080150a5209ec00e80b50202066422e89f703be06c42d58de30b9a04bc7c9874c833307fc2d5827b0a52) (ReplayFast.packedGroup 6 0x3b9a005c0cf1d9a00cc005804e819f00c41eb87f2815b2e1c53e400b8c8619147e5869b0352002c18240838b5217343a58f310ea617fc53f8b5d0eea020c6a740a38a0a005c5438a8509de140449c87530bfe1204541810d03c208f453b86b31d66157c041c473055502060f8801880fb17d454a407194fa2684280850509de2a0c4cf899d107a01ae49c87530bfe14cc3598beb1a9e11740984069894e14cc3b187650ece1c4437d85ff1c7e18cc19b855e805b16d4299828b1abd007e3a7895e803b00740cb81f103ae007c09b8224803f1a9c36581350ccd00760cb86990cae3dd436787710449004e71f87110e6e1c3c79885330eea07ec5ae86551f99001e0018611003e0ee41408973083600746088007001e028c0af89d3002611944a44013803e01ac4b98013018e1152009c007003a184400f800f12e6106c1dc82811822028c0af89d304de1034624854d0d7e098c67c80ad04ce01c42ed844f0cc6004c14a84da8027033c46b400780e201ac001801f1892153430883b9081a3044034845302b21de47bf86bf204e001c0098fad019e23e2009c01d00d6000c325400780d6000c00e864b00d2184400f8c490a9a30441dc845302b21de42068f7f0d7e14a41c7806b0006409c00e808504ce01c42de84cd0902176c11689bf0762198c14a8013171e078c48382f101060cd45558007005a39346f08e2b1c360e5c0a687b2805b0e5406e802d0db1001e72480071bc901a61f3806b00d2007a038c003018101ae27c801f803e1b14038801f1efe01ac0874071803e3044051801f1efe155c1ae817a80d70e9c1d582ce80cb154c5cb401f8c22007c11c8cf900ca01ac0f0843c80d7184400f8cf90a1a01f2032c01f0c2233e4285807c803f00743088065010216e4118801f0761019603280710f22162c00e806b08a50196032807180e2043c040c01d00f3000c12a406582aa05cc00ecc110c220b245fc814b010205440b7877f00f205c436b80ad010a32e43c8860906c207ac001858b08a6248c40c801300ca054c24d843d0f8a106c16b82a5003a033c47c8001122a1a241c2891282a702040a882c902de02b4608877f0f2215f42ed849506ea38120a8c73f1efe155c0408bf91822134c3d58cb9079605ea040c0810592062a0a5c2c9052a117a0a3c7d315fd04c61cb82aa824737e42af411f8c2e005a07fc24b000102a613c884c804f02a40138131081d03ce20b8fd709c21082071c2a1055a003a06ecd1d07fa341206ac24101c5031618b81528187085408f4043896a132a014c0bb003f1404290801f017a0e2c1c380431fe2143418784390052082a00fc5db0a42007c2d08c9e817b0f4400b40bb8c36005a058c27903ce263403181bf005501e60b8816f00f21034042409fa04e24d2020c041013e02f2046c5a703d2135a03ac2b1040d01b614386b280970ec415b860680930e4c5ba40478796005a01ec4f91355006600c848f091605f200cc383091a006201ac201050e16b429b84ad17d20dac3b186b7203620241ee81ba802f005c02587fe802f005c02488cb0a5e350a00bc03500da1fd40008123002e094c824401780da1fd46a184a90092232c01a88e718e21d8c3b2803d0d6e005c046827d04f2011c494904d017607fc3808f49020601d2046c049119600d44738c71007a005c2d8806d0fea350c14587ed0362189201ec7630d4e01b43fa803511ce2da401e406d806a239c02488cb0b6224742ed859f0a4a01b40588123086a186400b8c75209a0a4404685fb0ec61adc0a38d42811b01244658d430a5e0232058c5250092232c48e8d43016224e43a684cb0e461654259884b055d02c602488cb006a239c0588291209a167c292806d0f1e1ffc6a1827505020c1c186821b036217d427782ae8163023401a88e70092232c2d880b116b2350a058c0490f26232a036c0350a0a10b2024c035123a176c024806d0fea167c29285f10c261834216406d800624a401a80010246167448e85db009218342f88529002e065c6a18e1d11cd0126036804880eb24741ee857507c20f8c22b8d4306c2145c39287291eea1b4435e8074810717a43c38232809300d43fa8001024616e40018929123a143c27c804902a202ea024c2af094e00d447385b503fe012435586bb0d9e15ec1f083e300ea2da400b4075806a239c48e844104f609e4824904d0506242c4bc8f7d059a066c0c98ddf0f410126162804b0ffe1bc40248d4280db17a4001892900961ffc01a88e7123a009400b84ef0a0e141415782c5024616d46f185cd0ea617fc041904904ea0dbc03a832f017610dc20e831705ae3aec07a8d86809702c401a80010a16048a01ac91d0bb600d40258b51024601b400b80c31196147c3fa8ecf0079030e48e85db006a012c5a8812300da005c001892919ea02c628087f480db02c403688ca816300d402587e30c1e170443183bf100a1e92036cd43006a012c290806d065602c2036c06d0fea24742ed803500962d4409185a50bf20bf449c874d0e4612a406182af0a6e212c34a8518818712a429085db031a06c428e851906c214ac1c38451079a0f142c183e701b902c648e804b0fc6176c01a8b51024624e43a687230d3a212c15784f5009501b60258d4300da13ac157406d923a176c01a804b16a2048c28f88cb12721d34391871d0c3a)) (q (ReplayFast.packedGroup 6 0x2360708a45011a14b4521408d811a04d45234105872e1bfa046c1891492045c11780e1148a05d435987530bfe023412b8beb029e353c1cb83fa811b062408b81750ea617fc3a686b70d4e292435980e1148a2fac0a7822f13c6063446b85091a9e0e5c00186ff03de25247dc8c47182e2fb410081950fe6063c0e6808d04be12bc0498105021604420c6c11702ea1d4c2ff80e1148a29245f581cb1486064441a4135826a141451f4135826a06245244135822e0384522817d148e04d42878a30831716b429984a70dd21bc45b287f309ad05f629985f3094e08bc0ba808d17d6146c35987530fe61bc42ff86db0c66353c1ca8bee826b038452285f3022e000c034813512922d740a7816d148e05d42848cf50ea617fc7e08d4e82db093408bc989022e29040078a470b3a062c51f80170c2e05b433488d700061c5c4a4416d801e291c00b818b147e045c520816d14620384522818d02fa29220c6c4490269062e0078505148d062600b80071709045e27c8a4709de045a0b6c5070a1e291c08bc001147d038600b8501147e142c52380e1022e1d343888bfd148503862858a470a0228fc0008501147e000c4a48193033605b42868a3109ea29042858a470b4e148c253822f022e1d343a986a70de230fc295885b03321354815831301c105b6280816d0a16291a0b6c00302da28fa062c3f1018905f63de8429147209344c4850f14623a7427c80c5148102ce27d817d0b9200a42e280b3204610f410385e9042e005a059c4ef00e21724083874d099a1d5c36882810562151421e818920ba02cc710418980e206246bf818b06c625220c5ca630fe2297a0c4c96102ff3b3c56640b3820e1d5c368874b1e621d4c2ff822f01660b2c4e981ad0db61a840fb88fb0d6615ac29a900a8167237447080b311b5017602e902282fb1714329829f038505e655a852f156d041e2e8810700e105d62e88939020e071c2e685a90b4e13ec5754107802e041c308826f0496174420d82f8820f17342d3893915b224e408385d11272373a083ca650ba224e44be810682d317342d3893915b1051e0a083990539045e00b87e70ba1038631386e4810316042cf8b6080fb17cc285804994ce2994001895700fa0124306859d0cd221bc4fa84c9050609344d2404994ca000c4ab804911d901f61298b84809307c41b1826b0d9613da00cca6500320124029850d156d012628085071505006653280190092141c6eb80758c220092024ca65009205e400b8ab100ea184467c800080eb000c14d85cd0e9a1a9c4fa8273041901265328175157100665328175028e0064546850702ea242452b81f102fa05e457a8075138607fc5b48759207a1aac353828105122b5c37b85ff0d96199c03e852b0ac62bfc2548517091e012203ec77315e205a444540759212065c0f882b100ea01f437781b10c22075457886570d9e37aa03ac9090a5609aa00cca65028e05f40bc80751d9e0064040852b0a0e03845294081801e0ac437785070c223b3c529808115d9006651981f100a605e4070852b022e17345c5875705021b4400c86671336378c0998868822f169c0bf40e183e2062438340198b8218143088019151101d647280750a0e240a03aca6502fa0004472878b0bb2170410a82b1002e184408b826f0dde091c03a825901c217b4490868b043105f60ba817914f2062c283890915ea28440cb820102f9062e0bc8a790a0e23b47678ab083130064191417f89de2a2a0a3ca6502f205d453c850714ca2ac40a38001138607fc484819702fb338427d8ad6828f0a9c29585c10cea05f44848a11032e3fec35586f7028d05f676788ec82f7000c4ab4179800606ba0bac50f056905c62f285ed05b61cf20aec4e10a21055e6e881d31da1029e39e80a6814b02940ab815d00ba1024643416f8af2118a0b5c50f00f1059e2d8865080e709ec039825081bf0f64291806101bd058603c8461033d057e30885bf0b720f2c1154159800625220aac5211f85029e70a80a70b350356001896080e301c421382e880e3152c00b8007100205540388159066a057c0b08873159203542798acc82c30cd428084ed15aa035443a415f8a6e12b42d489391d661d4c1f987e882b30cd456588770a0213b456d806b15a501c60aa8335002e106c038887709f62b4c035873115b501c649c874b1e621d4c2ff86f10e9a1c8c38880170b520cd4220841b0bf22ff4038803f0e620564297820e82b313ec56a4155866a005c003850715462ab42d289390e9a1c8c55385f902aa0bf455487a309e60d843958aa482ab035443640df929e0e2a04cc7af0e4e180404c8be1082e1b8c06f4153940e1c220a8c3630d961cdc718414b800e005a09ac0690ee9043e644801681bb142c54140d5927214bc3a9845d0d663acc2ff81310abd02b61488dd8814f029c06a40a38bba2332041c1451fd901f62e0826880e316b40da402b866a0e8a005c07114fa028c282800b0f922a141868307042a167c2808a83002e043424080ad0f3213bc015877d1b2629dc0d8808300f902b6240810d042a177408d83ef018e2e3c53b8083150d01f603e8a98801729f42808a7d015a12cc11e807b14fa12cc0058d5d1b02358c3f9803f0d0e1a6c18282df05c2362c5a68d8e8017002c76f8ec1007e013c322869b060a0b7c1708ee5169a) (ReplayFast.packedGroup 6 0x2f8a02bc03f16762d9c0a1859f0b3a14442668b3f16962d0c8078ef3165a0e741bb8b5a807f167482d40378b3a00dc1ae905b00ae2cfc5a78b4b007e133459d81411686403c7798b2d06ee2d6c1ce8b6680af00dc1ae803700ae04342ce808b092a0f6c21b83a9019504362be8585048e05c2078c59d019610f202bc5a1018200dc2ce843d081210fc24a800b00ae0cec60c80f51759015e01b859d087a10241f8843f092a00fc266857d0102015c6578c99182a32dc628814105b1015e29585ed0bca0b6c2cf85eb0b420dcc1c0892b03ce015a029c59d0e2900de01f84fb00a600fc266800b00ee00dc5b180e99922331c19d8cb507022e548078c5e806f002c0158b4b169e2d5c19c8b5306e60e045ad8b2d073600dc0e98125029e2d9a015c00b0bda16742f58347068232bc643838103ce2e340e9802a80ef2cfc61b83411881014e2cf83a906ae002c0298b3f18820d1c619806705da073c1f8801e80a700fc1ab84e100ee014a06ecb4b068e320a03bc00b0b3e01dc5a5834719060bb40e780f9174d01de01f800b099a167c2f5807702020fc419480b70136073c041834701472d0c8078b2c81372e8c8078004810731448078b8880ef002c1bb902d005a01dc6288347168501de2be85e50c0a13342d0818103561a1c7df805f16a62dac5ad82e1073e189c1b3808f00ee108c05b8e19166101de2ce844c80bf16741a38cbb085e113456e4053807e13842668c91194e33a462f8743201e1b6c5ca837719a60e7c5f78ce480372d4c5ab8b3f00362d0a023c59f0bd6004201fc59f0b3a011c288402d805a2d4c01f8b3e8077167c1a781128067167c2ce835702b900b601980311865007e05b8ba08027005c2f284a0801705b453f813500160ad4543400b8026002c09a8003049a24c2009c013001600b400188ab00ee24f2009c15914fa057c2538291005a16b4541853301e23ec402f81670ec6069c243801305c6026c01f86d4801704d4285800b003e0a440ff802d0b5a2a0c29980f102ce1d8c3b286a70d6e1c8c358890b041a1d7411d803b025e024c0c18145021a110404181490ce612b462e862b05d6121a00fc00b03fe00b400f813501ba2314051805311aa2a0c1458655022a1d8c35382230266204a06ec9f100ef007c09a82790bba043a005c14b005a238c005801f026a167400b80e912ea20f43e1818f0bb631ac4c3400b805a007c09a859d0146014c541800b11aa047c57d4053826a167430a8d3f00521502005c5f30a66002c0298077051a03746708b6504061c3c38881a91e621cdc7dc8b5d020a157a06ec0dd051a3ecc3f940dd894e14cc2d680dd0ad213541cb812281bb0e541d08cc480ef129c2998be9022a1c143b287670316123c37d868d0c661b0c81a4053894e14cc2d6822709ae1bc437d87670e722d742af8483026100b62f9802d02be2a0c299805300ee007c09a80dd014600b44c380e9849a04d206ec053005a17cc09a800b207a0804126897480ef09ac005405380062542016c02d02b229f400181350e2e094c4a3402d826a00b406e401f826a007c54185e10bde2d4200fc00300a6007c0c48077128e14a44af88ab105614bc130401f803e01dc0a8895280a701dc4af817500ee24c40c48077128e12fc0938d1903e214a4455401f8a52056453e8053031201dc0018947127a22ac4a9828701d22a0c0f882cb0d961c8c00f407780ee05d20a8c5e719f103a62f785e116a204d203bc13501ba14a425f805301d223a40c481c103e205441b1826b0d961cdc33382cb1e520e6403b40e98a5206242f7818d11aa065c2908a35150614bc2b28bfd03fa15cc10086e701d227820c6c5e1026a17bc0c68b5115050636294818d11c5063e75c81090ed50636135801d0a5e21aa0c4c253026905d62928a7c82db13e409a415f8a1604d20acc5050269052e06e8135800625445428017026a29f43ed80011d9e041c3a985ff0e9a238c5408529004602d45414135950a005c09a8a810a0224e43a985ff1506120429786b31d6604c46ee4135950a012c54341178a5e03a6392876516f5037e0a68970817f074c0f94097884a0312025c04b002d02160018075812e06bc76789ee80cb20546fd88788097019409086110216012c00185d9162233e413f4065800e27bc0258121020e1d34001800700b306bc1b1809680af025c0d78b8513de09ac533404b8c22009402b861100ea14a40088059022e042c137808500ca037c02540658c2220ec032405780ea14a40088059010a172405f401180ae004202cc40d0c2203a4294826f000e098c3bc806113a2016206fc08500ea184408b8671056208540ed860500ba400a042cc1300ea218c08b885104de001c06f808480eb0004003807513dd0486085800e822f16e40908117002d048608585c1001d045e0038a048217045c08587df002e184c2ec8b1112361ebc1698244822f042c28380170fbe045c2e4843d05e9045e08586130bb22c4416b801702be045a02dc1b100b5045e30984a082172fe40a5800113dd038620685bd07a61e52046c003011a042c51f408d92920444294811702da291c08387530bfe1d34070808d148229143de80170242278c13c83bf04c629240118a428243045c0b68a47020e1d343538465041904460468a4109f2042c51f88d7148e3b3c0ac410b8242))) (q (q (ReplayFast.packedGroup 6 0x169400f855b002e287c292849307821d9482181790159007e1298a05003e00ae0008ab0803f140455b401b8b8e030a009c22f001d00260aa8016800b001405e801f0056006c59a801316c610245ab8b5f000a00b45a98337001100b6009801f16c6006c59a8b5f16ce0e5c002855b0b3e16741ad843f0872120449283bd169e039c379401f8056006c00980050bca17ac2b7855b0b3e15f42ce8583005a00bc0048335067e0d1400f84390666103c664843f124a0e5c2408c9d052e0ef2017ccdd0812330c0048cdf0742167c2f2859d066a0cec21f8cb1094210e4492865918b6328c1178bef0db61fcc61e401f996a102400f402d8afa160c5ee83e50196002c199834517a500ae002850d002600142f285eb0ade1674068802b00161674017401b802600142f285eb0ade1674286800b00360344016802f887a25ba016c01b000a1434009859d005710f45b1401f995e32c419f8b52803717ac002850d09ea03240658b4d0bca15bc19983868027106c01d40098a1a002a002c009002600242d08005007200240028c5b0036007c2cf859d0b4230f4067822f0549001600f800b09f600ac016855d0012006c00f859d005e013c321800518ca3114067822f00f20b5465580fb19d9001600280310b3e16742d08c81204e06642014005809e1924351859f0b3a16840198037000a2e8464090270a36100a002c59d019e08bc03c82c703e6072c0e6859f0b3a17ac2d082a5000a2e94043837d009900de02786490d461914327859d006e033c05f822f058e01e201bcba1026e22ca018c5a101822e8a016c01b003e00ac0168cd7005f1684017803101822e82016d0290b4225842cf817e803700b40048b5f003e00fc20d902900962b8c02083970036140c0a78128803700fc01b801f0036002a020c02d2052012c571803f083600dc00f800b0346006e1ac801a807f002401dc6e3002d00b601b80090bd60e1c00f800b09f616840168b5706b23f7c5b183f1007500b62f5803700120e3c00f800b00562d7c27d855d16d60df45a38b3f039a17b40ef85a1005a1cec82e8b30805b00dc5a982df00122d7c1ca85eb071e007c005802b09f615745b5837d168e2cfc0e685ed03be00b45a181850b4200fc5988e190082023c04e84891f7500fe2d0905c806f007c005835b06a62d8c5ab803716c6168401dc0b701822cc201bc3f316cd007e01580090b3e167419a801f16be2d0c01b8b53167e14440c084cd0356403c343868d0db62cb47df86e1205a0dec5ab8b5b072a0b9412d87b1064a11b45b340378012007c5af833716ae167c2ce83350a2213845b58399099a0d0c5b18b43167e014c7798b35029a2d9a00fc3350012168400f8037196240e419d8cdd1986014c5ee80eb007303045d940378012007c19a803719860d0466e859f0b3a002428884cd006e330c62d802b187a1d0c807868d17261b841bd8ccf05ca0e6c21e83f1064900de0048c5b005617ac176902d209e2e4c61e84cd201d007e19a802b068a0cfc00f8c5118aa40b41998b7d184e2ea4632401f80560d241a283350012167c2ce8511006e007c6198c4105da014c0e78bc301d62e8201bc4cd067e0d241a283350e861a1c36d8fb90c9e00dc6fb8cb509c2014c65d8bd30732321465b40378b3e168421c83cf0baa00dc5d68b8d01d60dec5eb8cbf124a0e4c6648bef193900de2d0859f079e17ac8168101000a2e5420480eb16e500ae004859f0b3a32345a58c4b0056190c7e58037066a14447f08c2c806f00246468b4b001600ac322864f0c8e190c0198ba701f203d40758c91181e2f3401b8039010e1d0463f80fb192500e65f88ba7170604b401c835b190500de2c0857f0122029463f839517de324a019c5a1018100ae2d0802b009e00bc0608ba6805704f4641859f0bd60cd41a4833f1922321c176902d039e04045d3840901d62f3200fd0251879002600b83cb006e167c2f2859d001600cc28884cd003e2d2c5b18b3f00562d4c19c8b57075213845b58b430e86005c8078687165a3efc044837716b600245a3876d093d00ae59f8b4b0702028a00fc59f0b3a00cc28884cd001600ac1d4803f18820d1c619806700760fc4022801e807f167c2ce80330a22133401584e1075200dc01f804700ce00ec81683f1008a02dc04d8ba6808f002c01b80330b3e167428884cd0056138401f8347002e0374041805100be012c07b8425155500fe1d48c9119d2317c3a1900f0d0e1b6c5ca8fbf01120ddc8168cd3196a00241cf8c77201604ec389402b801601dc01580e88067167c2ce85110066043402b84cd007e02040298047181e03bc5e64047808e30140778bc2808f011c1d2839d18ca336480783771731011e0238c090e8e2efa023c1431de603bc5e34033806600dc0f68554806700dc2be85e50c06011c019824301e1011e086857d0bca180c1d58057007e002c01b859f0b0a17b42ce85eb0a2200cc266843f008e321c6078c4b06760e840a18c830f6631a41e983810566079c7d640478afa167421f8047099a00fc2c0857f021e301461b8c2702860e840e283f107fa03840538bc2821f15f42f286030756012c08780890f2a1cf2087c5ed0bd6079c08781d316fa2ddc5c6818102860e84332410f8b3a23e2086c037021a015a040c57d0b3a0202086c03f184203d40778bb71e9a) (ReplayFast.packedGroup 6 0x1b40178019007e27fc56a8adb042a12b401c84d50a0e056a01fc6b3051a3acc49c87530bfe1bc43a68723058e003c1178dfb0abe23cc47a8105095a10547de8518805f116c032402d808e008e010800f020e00040108a3f00962b444788003001a01d40148acd03e2352c56540218002092c4d48001003e000c6408de2803f000c000895b0006007c2808961004a17a4277852712be077c0d885f512b9007e001895f008e041c3a58f310ea617fc378874d0e4608bc00f85a5115a14044b0852f1c722d646fd814f0422000c277824b1299007e025804c801b0004568808d12b621cc12489f8800300b400680210002085413c82710a52008c0df81bd03ce018c0308d070d3a40fc04a80e3003d008e2948cea80430004006802d04f2041c3a687230e2214a463382fd0096077c00b80410a5200cc10a82710bba06c40df81bd0a3a387c1b081a508e20e341e183d300c60ab4010867b008a02c41f4805c801b00340278001020e1d34391802d005e15c43888c6705fa00fc005819b09561d4c2ff86a70a52072c0258017109e280c815802301da11ec4ff400d8002041c3a6802d005e15c4388803f0016064c0cd84ab0092176c22086b70d4e012c00b8027011a0034106902b0126202443e400d802e12043a686a7041a003405c8690809f00bc00081070e9a087c35389fd0f820832024c001020e1d3401680190ea617fc294845b10ee012c53284fd004621d427a8878807f00fc2868017079600b40508001020e1d34353802f044615dc106802d0a5212fc00b80110e22130c17e838f08e20184024804b14ca013c5014049805a005c2948001020e1d3438886a7005e088c2bb84c305fa0e3c0308471041a12fc00887530bfe0124027801914ce116c0118876809f14a479e821d06da038a024c001020e1d4c2ff874d005a14a44fe802313fd00fe01685290a1a012c017821f0002041c3a985ff0e9a0a641a680230f8100be02580030002041c3a6895f005a1d4c2ff8529005e25840118964805f000c4af8001020e1d3405a8016805b03fc00b802d000609fc00081070e9a1d2c798802f0092065c025804f0bb600fc02888c711f6092404640519022208c407881d103e14bc036404f8d6e0064208845b0402204441180cd1e9100be0018001020e1d34388802f18ce257a017c049005a000c13f8001020e1d3439184c112be06bc2ed8007007e00ba024c0030002041c3a686a70e222ff426285770442257a016c017009600b425f8084805b00b400081070e9a1c8c3888215125600e41b084a500521314024804f104620743ee881e809f0004083874d06c6035413b8187009b000c4b240498002041c3a6808d0eae1b44391816505a2012402688f706c60352026c1f10fba23d2024c001020e1d5c368811c805b0124001802c80930004083874d0fca00a402c402d8002085425f802d00923b3c4b0807502fa02cc4ae4049800200b410a84bf11ee05f403a80b311e500b60258176804f14a40164015820e0052002c5d70092013428787270b72176430b8735000a009c06b404d80a6013c02683cb0016093427c805105261e043c680970f11014602a80510525014e029804f8a1e013a02ac15300aa015c6aa81d319f9015e02b81d31a020ce467f40579aae0ce46ad405580aa0d1c19d815680ab398c1a08ec903a6372a029c23f06be002a027c4f9058101362eb804c80930934024404d80aa0a4a024c2530b72185c20f82310762185c20f825302d6000c27c80ab046205cc0458099001609943d684070d7e141400380190056012422d8891009a109406283650546074c406404d90fe210438b88168093116c4178825012e20c2023c5070029001600280f2808b00140954041800a12c201fc00506a100ee00283c0807300143a44037800a33da019c00515f500c6002856c805b0014635401f823219ea00ac0050242003c00f8525005a13bc0d281690e963cc4018841b002e01c41e08015143e00dc5324031800600c44af89ad037221da018c005000600b400f84ef006604840b4874b1e621d4c2ff874d0e46069400785250abe005c1da8073078200c456c88fb0722280a018c031143e00de05690428067258443c81b9135d00c600285db002e187c00f8525000617240b084a0805f25844b288ad127e06cc808402d8a02007e007800b049e0004217810b003e1d343538c810425007e7c38dbc803300bc00f800b0032141c4414019805e00b400f801900162ac428084ed156e01ac559402f800606bc437802d0002007c00c8cf5020e1d5c017800b021223b44fa85290a1a09e455b84a3156900b655c801f0a1e002a00fc003035e21bc0018273002e120400f803105fa00b4191842f009629946b48f8703723db434f857704061d343ab87110cf21b4404689a513ea059416882cd0502130c55881f50a0204e455b81030cce3254476402d805a2812018c02d140a0014437801709020c8c217804b14ca3e1c7b6874d0ea600c41b189f511da14a413c84b1156a05e47c14031885e005c2408323156214042778525156a2adc0578ab2805b007c018885d09f22214282888300fa2994285824d111200b4421403182f6007c046824d0a1614144d28ab11a620122017c01f170900b6034865480570014334401f8496007c1298a04803f0014015810b14ca)) (q (ReplayFast.packedGroup 5 0xc5c005400d87ce0062003c03d0041000600780170062176c0118027001a02342948011000200a400980070a5e00b400d8033002a007c01085b1051601ba00fc279042a00bc00f80c704da3d84012828103620362017c3ed006d007e08d8040802b001c00b80310bb6008c013800d011a14a40008029002600e42d6806f05160a04016801b04f2058c3b386ab095214bc00f8015004240ac10a80a90da6045c39181b10df61cdc03f8cbd0c66066c0c986c105be1b52016c0070052004c29780170062176c0118027003e00040468287002a0424394876b1cf617ec1b085af12560092014c0170062176c0118027003e001c014808d001e13d400d80350071008e00f8003001a000401f800f005e010a00fc00300450036280801309de0032003c0170062001c00f400d8a0e156c00b8031000e12fc00180c1005e0034016807b1c26388c71a818103ea00ec1bd892b087a1d1472d400d80161494016807b1c8e347c006833b1ea6393a021c19718521f1a020c529016100060008ace807f000447c403b8002027a01cc00115ad00c60008a04805f0004813402d80020972012c0011555008e0008962804300044d8401f80022b9200dc00114010056000887a80270004570400f80022b72006c525060e010a000c001008e092c0008507001610bc00a87550c7a1d4c378874d0d4e011c117850109de007c025808d001a00640098c2f044615dc102800f13fe280c42789fb02ca2fac31980fd08de037a007c01f001e000428380150e9a1a9c0468013044615cc006800b085e1d2c79880030182140402384ef0096172403d81a514ca17ec72d8281003610f2009c00f0002140402384ef003e012c00185c9069a08a405c86b300da213c140821500b61b4a006c08d001e0004012804b0b9214043108507002a1d2c798874d0e46011c277801f00060694006834d0f8202e4201806d0152213a006c00f0002140402584ef004a07940d2807b0a0e002c21785e90bbe000c06080470a4e172472d843d006207842e380db01ca02c2000c0230b4a00840008003011a003c00f804b1902004c43989a902ca041c57b8f8f0e9a1d5c0068281040619e435386d1192a0894168810303ea04e2011c04b00022b42007c01700461404025800f11f62b8c0178a03005a041c3a6872309de2b641c88ade805f012c00788fb0046140457182570a4a00ec0888047045e041c3a987570bfe1b446fd8f290cce051c6bf400f8046011c007824b0119003e02580230a0224e43a687530e4617fc00785950966069401f802f15aa2b6c4258018801f008c27789390ea617fc378804b058e003c2d28023034a) (q (ReplayFast.packedGroup 4 0x8c2f9802b001e00640138c70800f006c0084001802e00040034009803e00242998013135d002600480030a66004c4b040098a7a14cc2d681ff0012129c0198021004a008c145802916660324018802d0d96406c1ee83f9082600ba019c7170013006c2958533159a02ec004402d859a00b416540319fe600b4656402f8a66004c554402d827e2bca014c63f0d621dac36685fd059a234c165402783fe1d8c3b2876b0d4e1ac436882231f1a2cca003c00710f9002e0138016800b002c43a4001800a000200cc0190895009e30b8000804b174c000402380320232010c5d70001007600588788023002c439400f801620fa006c82d0017005c003c001003e0034003850f000200140018965136600641f8808d1d4e0da2003c0010a1e00042858019000600342d7808d003e007400389330516034c0b2800b0022316408a847308ea1b34358823b046e082433240078002006400f8003018200341f8808d1a62002c05c800709f2175c00781d11c95007600c808d00422582006c01b002e116c0068aa3003200040028aad0c2e02340018955017213944f9802b11d600742858aa8801b000400c84330b76185c006865e804334c44d7401f849a000200dc505000100661298000802b13e400040138a160002008c16f17f5002e212800a801f) (ReplayFast.packedGroup 1 0x6000400a800480030004009801c80030004005801f001a001c004802304d6003c14288b8801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31729 : (runProg 6 (evenMask 217) (s31729,get4 s31729 0) p31729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h12 h23 h28 h30 h42 h46 h64 h78 h84 h92 h102 h106 h111 h116 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s31729 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4694 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 Z1242 57),(R (R Z5549 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,(R Z6284 u111 111),Z2213,Z2213⟩,⟨Z3246,Z7078,Z3246,Z3246⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5025 u78 78) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1553,(R (R (R Z5668 u42 42) u106 106) u117 117),Z1553,Z1553⟩,⟨Z2454,(R Z6500 u88 88),Z2454,Z2454⟩,⟨Z3491,(R Z7227 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z5284,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1728,(R Z5834 u117 117),Z1728,Z1728⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6727 u68 68),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3742,Z7771,Z3742,Z3742⟩⟩,⟨⟨(R u1 Z814 1),(R Z5427 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1963 102),Z6056,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2951 121),(R Z6862 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4935 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5579,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2249 12),(R Z6338 u111 111),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3315,(R Z7103 u83 83),Z3315,Z3315⟩⟩,⟨⟨(R u65 Z421 65),(R Z5054 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1581,(R (R Z5754 u42 42) u106 106),Z1581,Z1581⟩,⟨(R (R Z2504 u110 110) u111 111),Z6580,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3547,(R Z7392 u111 111),Z3547,Z3547⟩⟩,⟨⟨(R Z649 u78 78),Z5306,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1789 u3 3),Z5866,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6748 u68 68),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3801,(R Z7834 u111 111),Z3801,Z3801⟩⟩,⟨⟨(R Z887 u20 20),Z5453,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1995 7),(R Z6114 u82 82),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6888 u83 83),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4338⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4957 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1370 92),(R (R Z5612 u42 42) u106 106),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2295,(R Z6386 u82 82),Z2295,Z2295⟩,⟨Z3341,Z7146,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),Z5221,(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,⟨Z1603,(R (R (R Z5770 u42 42) u106 106) u117 117),Z1603,Z1603⟩,⟨Z2570,Z6632,Z2570,Z2570⟩,⟨Z3609,(R (R Z7500 u82 82) u83 83),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z713 7),Z5332,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1827,(R (R Z5976 u68 68) u82 82),Z1827,Z1827⟩,⟨(R Z2849 u23 23),(R (R Z6780 u68 68) u83 83),(R Z2849 u23 23),(R Z2849 u23 23)⟩,Z3833⟩,⟨⟨Z1070,(R Z5484 u117 117),Z1070,Z1070⟩,⟨(R u102 Z2057 102),Z6176,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u121 Z3057 121),Z6912,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z4988 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1476,Z5641,Z1476,Z1476⟩,⟨Z2402,(R Z6436 u83 83),Z2402,Z2402⟩,⟨Z3417,(R Z7189 u83 83),Z3417,Z3417⟩⟩,⟨⟨(R Z541 u76 76),Z5246,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1666 1),(R (R Z5786 u42 42) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2645 116),(R Z6680 u111 111),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3651,(R Z7613 u83 83),Z3651,Z3651⟩⟩,⟨⟨Z762,(R (R Z5379 u42 42) u106 106),Z762,Z762⟩,⟨Z1871,(R Z6012 u68 68),Z1871,Z1871⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6814 u68 68) u83 83),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z3881⟩,⟨⟨(R (R Z1125 u82 82) u88 88),Z5509,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u57 Z2097 57),Z6218,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3197 126),Z7046,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4562 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4720 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1250 57),Z5559,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2224,(R Z6298 u83 83),Z2224,Z2224⟩,⟨(R Z3261 u111 111),(R (R Z7084 u82 82) u88 88),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u71 Z364 71),(R Z5033 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1559,Z5680,Z1559,Z1559⟩,⟨Z2463,(R Z6508 u88 88),Z2463,Z2463⟩,⟨Z3501,Z7258,Z3501,Z3501⟩⟩,⟨⟨Z609,Z5290,Z609,Z609⟩,⟨(R u102 Z1750 102),Z5841,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u116 Z2709 116),(R Z6733 u68 68),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3757,Z7778,Z3757,Z3757⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5433 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6070,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2955 121),(R (R Z6866 u68 68) u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4939 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u92 Z1317 92),(R Z5583 u117 117),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2259,(R (R Z6352 u82 82) u83 83),Z2259,Z2259⟩,⟨Z3320,Z7110,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z428 65),Z5194,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1588,(R (R Z5758 u42 42) u106 106),Z1588,Z1588⟩,⟨(R u57 Z2512 57),(R Z6592 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,(R Z7419 u83 83),Z3566,Z3566⟩⟩,⟨⟨Z654,Z5310,Z654,Z654⟩,⟨Z1805,(R Z5871 u117 117),Z1805,Z1805⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z6753 u68 68) u88 88),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3809⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5467 u42 42) u106 106),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u71 Z2010 71),(R Z6128 u88 88),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),Z6893,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4360⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4964 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5616 u42 42) u106 106),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u46 Z2302 46),(R Z6404 u83 83),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3357,Z7153,Z3357,Z3357⟩⟩,⟨⟨Z493,Z5227,Z493,Z493⟩,⟨Z1614,(R (R Z5774 u42 42) u106 106),Z1614,Z1614⟩,⟨(R u116 Z2598 116),(R Z6642 u111 111),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3614,(R Z7539 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5342 u42 42) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1836,(R Z5984 u68 68),Z1836,Z1836⟩,⟨Z2860,(R Z6787 u68 68),Z2860,Z2860⟩,Z3854⟩,⟨⟨(R Z1075 u117 117),Z5492,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2064,(R Z6184 u83 83),Z2064,Z2064⟩,⟨Z3071,Z7005,Z3071,Z3071⟩,(R (R Z4476 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u23 23),(R Z4994 u78 78),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u23 23),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u23 23)⟩,⟨Z1487,Z5645,Z1487,Z1487⟩,⟨Z2412,(R Z6450 u88 88),Z2412,Z2412⟩,⟨Z3433,Z7195,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z547 12),Z5257,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1675 1),(R Z5807 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2665 u83 83),Z6698,(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3663,(R Z7623 u83 83),Z3663,Z3663⟩⟩,⟨⟨Z774,Z5396,Z774,Z774⟩,⟨(R (R Z1895 u5 5) u38 38),(R (R Z6020 u68 68) u111 111),(R (R Z1895 u5 5) u38 38),(R (R Z1895 u5 5) u38 38)⟩,⟨(R u116 Z2910 116),(R (R Z6832 u68 68) u88 88),(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z3885⟩,⟨⟨(R u71 Z1169 71),(R Z5517 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z6236,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3203 126),(R Z7050 u111 111),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R (R Z4574 u42 42) u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4924 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1270 121),Z5564,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2237 u111 111),(R Z6308 u88 88),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u126 Z3293 126),(R Z7091 u82 82),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5042 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1566,(R Z5698 u117 117),Z1566,Z1566⟩,⟨(R Z2479 u64 64),(R Z6518 u88 88),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3519,Z7268,Z3519,Z3519⟩⟩,⟨⟨(R Z621 u5 5),Z5296,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1765,Z5854,Z1765,Z1765⟩,⟨(R u116 Z2713 116),(R Z6739 u68 68),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3776,Z7799,Z3776,Z3776⟩⟩,⟨⟨Z871,Z5437,Z871,Z871⟩,⟨Z1977,Z6080,Z1977,Z1977⟩,⟨(R u121 Z2959 121),(R Z6874 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4947 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1355,(R (R Z5588 u42 42) u106 106),Z1355,Z1355⟩,⟨Z2273,(R Z6368 u82 82),Z2273,Z2273⟩,⟨Z3325,(R Z7123 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u12 Z441 12),Z5205,(R u12 Z441 12),(R u12 Z441 12)⟩,⟨Z1592,(R (R Z5762 u42 42) u106 106),Z1592,Z1592⟩,⟨(R u57 Z2524 57),Z6610,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3575,Z7460,Z3575,Z3575⟩⟩,⟨⟨Z663,Z5315,Z663,Z663⟩,⟨Z1816,(R Z5958 u68 68),Z1816,Z1816⟩,⟨Z2828,(R Z6759 u68 68),Z2828,Z2828⟩,Z3824⟩,⟨⟨Z1023,(R (R Z5471 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u71 Z2022 71),Z6148,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),Z6897,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4392⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4971 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5623,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6418 u83 83),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3375,Z7158,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z500 12),Z5233,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5778 u42 42) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2631,Z6656,Z2631,Z2631⟩,⟨Z3619,(R Z7548 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5353 u42 42) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1846,(R Z5996 u68 68),Z1846,Z1846⟩,⟨(R Z2873 u117 117),(R (R Z6794 u68 68) u82 82),(R Z2873 u117 117),(R Z2873 u117 117)⟩,Z3861⟩,⟨⟨Z1082,(R Z5499 u117 117),Z1082,Z1082⟩,⟨(R u102 Z2070 102),Z6200,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7018,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4490⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R (R Z5014 u42 42) u78 78) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1498,Z5650,Z1498,Z1498⟩,⟨Z2417,Z6468,Z2417,Z2417⟩,⟨Z3443,(R Z7203 u82 82),Z3443,Z3443⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5271 u42 42) u106 106),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1694 65),Z5821,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2697 116),(R Z6713 u68 68),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3670,(R Z7701 u88 88),Z3670,Z3670⟩⟩,⟨⟨Z804,(R Z5414 u117 117),Z804,Z804⟩,⟨(R Z1923 u117 117),Z6032,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2939 57),(R Z6849 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4082 u42 42) u78 78) u106 106)⟩,⟨⟨Z1197,(R (R Z5522 u42 42) u106 106),Z1197,Z1197⟩,⟨Z2189,(R Z6250 u88 88),Z2189,Z2189⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7064,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,Z4590⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4929 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 Z1277 121),Z5571,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2241 u111 111),Z6322,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u126 Z3303 126),(R Z7099 u83 83),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z5049 u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1577 u23 23),(R Z5704 u117 117),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2500,Z6570,Z2500,Z2500⟩,⟨Z3530,Z7283,Z3530,Z3530⟩⟩,⟨⟨Z641,Z5301,Z641,Z641⟩,⟨Z1779,Z5862,Z1779,Z1779⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6743 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3784,(R Z7820 u111 111),Z3784,Z3784⟩⟩,⟨⟨Z883,(R (R Z5444 u42 42) u106 106),Z883,Z883⟩,⟨(R u7 Z1987 7),Z6098,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z6884,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4952 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1363 u28 28),(R (R Z5608 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6376 u82 82),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3333,Z7138,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5212 u42 42) u106 106),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1598,(R (R Z5766 u42 42) u106 106),Z1598,Z1598⟩,⟨(R u121 Z2547 121),(R Z6620 u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,Z7469,Z3593,Z3593⟩⟩,⟨⟨(R Z673 u30 30),(R Z5323 u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1820,(R Z5968 u68 68),Z1820,Z1820⟩,⟨Z2837,(R Z6764 u68 68),Z2837,Z2837⟩,Z3828⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5476,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R (R Z2052 u8 8) u38 38),(R Z6160 u111 111),(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,⟨(R u121 Z3045 121),(R Z6903 u82 82),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4422⟩⟩,⟨⟨⟨Z247,(R Z4978 u78 78),Z247,Z247⟩,⟨Z1461,Z5631,Z1461,Z1461⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6428 u83 83),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3385,(R Z7167 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z531,Z5241,Z531,Z531⟩,⟨(R u92 Z1651 92),(R (R Z5782 u42 42) u106 106),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R Z2637 u52 52),Z6670,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3635,(R Z7604 u83 83),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5375 u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 Z1852 116),(R Z6004 u68 68),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2877 u117 117),(R (R Z6801 u68 68) u82 82),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3866⟩,⟨⟨Z1110,(R Z5505 u117 117),Z1110,Z1110⟩,⟨Z2076,Z6208,Z2076,Z2076⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7040 u83 83),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4506⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R (R Z5018 u42 42) u78 78) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u126 Z1535 126),(R (R Z5664 u42 42) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2424,Z6480,Z2424,Z2424⟩,⟨Z3452,(R Z7211 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5275 u42 42) u106 106),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1701 65),Z5829,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z6718 u68 68) u83 83),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3703,(R Z7713 u88 88),Z3703,Z3703⟩⟩,⟨⟨(R Z808 u78 78),Z5422,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u102 Z1956 102),Z6044,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u57 Z2947 57),(R Z6856 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4102 u78 78)⟩,⟨⟨(R (R Z1206 u8 8) u23 23),(R (R Z5545 u42 42) u106 106),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨Z2202,Z6268,Z2202,Z2202⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7071 u88 88),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4698,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 Z1244 57),(R (R Z5550 u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,Z6292,Z2217,Z2217⟩,⟨(R Z3258 u111 111),(R Z7079 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5030 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1554,(R (R Z5669 u42 42) u106 106),Z1554,Z1554⟩,⟨(R u46 Z2456 46),(R Z6502 u88 88),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3495,(R Z7241 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z599,Z5286,Z599,Z599⟩,⟨(R (R Z1734 u38 38) u42 42),Z5835,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u116 Z2706 116),(R (R Z6728 u68 68) u111 111),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3749,Z7772,Z3749,Z3749⟩⟩,⟨⟨(R u1 Z817 1),Z5429,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1966 102),(R Z6058 u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2952 121),(R Z6863 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4936 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5580,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2250,(R Z6340 u111 111),Z2250,Z2250⟩,⟨Z3317,(R Z7106 u83 83),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z422 65),(R Z5055 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1582,(R (R Z5755 u42 42) u106 106),Z1582,Z1582⟩,⟨(R Z2506 u110 110),Z6582,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3550,Z7394,Z3550,Z3550⟩⟩,⟨⟨(R Z650 u78 78),(R Z5307 u117 117),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1790 u3 3),Z5868,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u126 Z2813 126),(R Z6749 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3803,Z7839,Z3803,Z3803⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5464 u42 42) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1996 7),(R Z6118 u83 83),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z6889,Z3018,Z3018⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4958 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1373 92),(R (R (R Z5613 u42 42) u106 106) u117 117),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u46 Z2297 46),(R (R Z6392 u82 82) u111 111),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3351,Z7147,Z3351,Z3351⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z5222,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1604,(R (R Z5771 u42 42) u106 106),Z1604,Z1604⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6634,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3610,(R Z7505 u82 82),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z714 7),Z5333,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1829,(R (R Z5978 u68 68) u83 83),Z1829,Z1829⟩,⟨(R Z2850 u23 23),(R (R Z6782 u68 68) u88 88),(R Z2850 u23 23),(R Z2850 u23 23)⟩,Z3835⟩,⟨⟨(R Z1072 u117 117),Z5486,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u102 Z2058 102),(R Z6178 u82 82),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z3058 121),Z6913,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4458⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z4989 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1481,Z5642,Z1481,Z1481⟩,⟨Z2404,(R (R Z6440 u83 83) u111 111),Z2404,Z2404⟩,⟨Z3425,(R Z7191 u88 88),Z3425,Z3425⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z5248 u42 42) u106 106),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u1 Z1668 1),(R (R Z5787 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2647 116),Z6688,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3654,(R Z7614 u83 83),Z3654,Z3654⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z5380 u42 42) u106 106),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1888,(R Z6014 u68 68),Z1888,Z1888⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z6817 u68 68) u83 83),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z3882⟩,⟨⟨(R Z1126 u88 88),(R (R Z5511 u42 42) u106 106),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u57 Z2099 57),(R Z6222 u111 111),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3199 126),Z7047,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4564 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4722,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1251 57),Z5561,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2225,(R Z6300 u83 83),Z2225,Z2225⟩,⟨(R Z3263 u111 111),(R Z7087 u82 82),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u71 Z369 71),(R Z5034 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1560,Z5682,Z1560,Z1560⟩,⟨(R u46 Z2465 46),(R Z6512 u88 88),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3505,Z7261,Z3505,Z3505⟩⟩,⟨⟨Z615,Z5291,Z615,Z615⟩,⟨(R u102 Z1751 102),(R Z5847 u117 117),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z6734 u68 68) u82 82),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3762,Z7787,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z856 65),Z5434,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6072,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z2956 121),(R Z6868 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4940 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 Z1326 92),Z5584,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u12 Z2260 12),(R Z6356 u82 82),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3321,Z7111,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),Z5196,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1589,(R (R Z5759 u42 42) u106 106),Z1589,Z1589⟩,⟨(R u57 Z2515 57),Z6598,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3568,(R Z7435 u88 88),Z3568,Z3568⟩⟩,⟨⟨(R u46 Z656 46),Z5311,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1813,Z5872,Z1813,Z1813⟩,⟨Z2825,(R Z6756 u68 68),Z2825,Z2825⟩,Z3821⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5468 u42 42) u106 106),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u71 Z2013 71),Z6138,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),Z6894,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4362⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4965 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5617,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u46 Z2304 46),(R (R Z6406 u83 83) u88 88),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3359,Z7154,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z496 12),Z5230,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5775 u42 42) u106 106) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u82 82),(R Z6644 u111 111),(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3615,(R Z7542 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z722 7),Z5345,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1843 u52 52),(R (R Z5986 u68 68) u88 88),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2868,(R Z6788 u68 68),Z2868,Z2868⟩,Z3858⟩,⟨⟨Z1076,Z5493,Z1076,Z1076⟩,⟨(R u102 Z2067 102),Z6188,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7009,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4478⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z4998 u78 78) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1495,(R Z5647 u117 117),Z1495,Z1495⟩,⟨Z2413,(R Z6452 u88 88),Z2413,Z2413⟩,⟨Z3434,Z7197,Z3434,Z3434⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5268 u42 42) u106 106),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1677 1),Z5810,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2693 116),Z6700,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3665,(R (R Z7627 u83 83) u111 111),Z3665,Z3665⟩⟩,⟨⟨(R u12 Z777 12),Z5401,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1897 u5 5),(R Z6026 u68 68),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u116 Z2916 116),(R (R Z6834 u68 68) u88 88),(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z3886⟩,⟨⟨(R u71 Z1171 71),Z5518,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),(R Z6240 u82 82),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3204 126),Z7052,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R (R Z4576 u42 42) u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4925 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1271 121),Z5565,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2238 u111 111),Z6316,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u126 Z3294 126),(R Z7094 u82 82),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5045 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1569,Z5699,Z1569,Z1569⟩,⟨Z2497,(R (R Z6522 u88 88) u111 111),Z2497,Z2497⟩,⟨Z3521,Z7273,Z3521,Z3521⟩⟩,⟨⟨(R Z623 u5 5),Z5298,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1768,Z5855,Z1768,Z1768⟩,⟨Z2735,(R Z6740 u68 68),Z2735,Z2735⟩,⟨Z3778,Z7808,Z3778,Z3778⟩⟩,⟨⟨Z873,(R Z5439 u117 117),Z873,Z873⟩,⟨(R u7 Z1981 7),Z6082,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),(R Z6877 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4949 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1358,Z5590,Z1358,Z1358⟩,⟨Z2274,(R Z6370 u82 82),Z2274,Z2274⟩,⟨Z3326,(R Z7124 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z443 12),Z5207,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1594,(R (R Z5763 u42 42) u106 106),Z1594,Z1594⟩,⟨(R u121 Z2535 121),Z6612,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,Z7461,Z3579,Z3579⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z5317 u42 42) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1817,(R Z5960 u68 68),Z1817,Z1817⟩,⟨Z2830,(R Z6760 u68 68),Z2830,Z2830⟩,Z3825⟩,⟨⟨Z1032,(R (R Z5472 u42 42) u106 106),Z1032,Z1032⟩,⟨(R Z2024 u111 111),Z6150,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z3032 57),(R Z6898 u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4975 u78 78) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5626,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6420 u83 83),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3378,Z7159,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z503 12),Z5234,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1635,(R (R (R Z5779 u42 42) u106 106) u117 117),Z1635,Z1635⟩,⟨Z2632,Z6658,Z2632,Z2632⟩,⟨Z3620,(R Z7557 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z736 71),Z5362,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u116 Z1847 116),(R Z5998 u68 68),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2874 u117 117),(R (R (R Z6795 u68 68) u82 82) u88 88),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z3862⟩,⟨⟨Z1088,Z5500,Z1088,Z1088⟩,⟨(R u102 Z2071 102),Z6202,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u116 (R u92 Z3106 92) 116),Z7027,(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩,Z4494⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R (R Z5015 u42 42) u78 78) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1499,Z5651,Z1499,Z1499⟩,⟨Z2418,Z6472,Z2418,Z2418⟩,⟨Z3445,(R (R Z7204 u82 82) u88 88),Z3445,Z3445⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5272 u42 42) u106 106),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1695 65),(R Z5824 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2698 116),(R Z6714 u68 68),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3689,(R Z7705 u88 88),Z3689,Z3689⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z5416,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u102 Z1951 102),Z6034,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2941 57),(R Z6851 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4084 u42 42) u78 78) u106 106)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R Z5542 u42 42) u106 106),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2194,(R Z6252 u88 88),Z2194,Z2194⟩,⟨Z3211,(R Z7068 u82 82),Z3211,Z3211⟩,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4932 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1279 121),Z5576,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z6324,Z2242,Z2242⟩,⟨(R u126 Z3304 126),(R Z7100 u83 83),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5051 u78 78) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1578 u23 23),Z5706,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6572,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3531,Z7289,Z3531,Z3531⟩⟩,⟨⟨Z644,(R Z5303 u117 117),Z644,Z644⟩,⟨Z1782,(R Z5863 u117 117),Z1782,Z1782⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6744 u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3786,Z7823,Z3786,Z3786⟩⟩,⟨⟨Z884,Z5446,Z884,Z884⟩,⟨(R u7 Z1990 7),Z6100,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),Z6885,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4953 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1364 u28 28),(R (R Z5609 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6380 u82 82),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3335,Z7140,Z3335,Z3335⟩⟩,⟨⟨(R Z465 u42 42),Z5216,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1600,(R (R Z5767 u42 42) u106 106),Z1600,Z1600⟩,⟨(R u121 Z2548 121),Z6626,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,Z7470,Z3594,Z3594⟩⟩,⟨⟨Z705,Z5324,Z705,Z705⟩,⟨Z1822,(R Z5970 u68 68),Z1822,Z1822⟩,⟨Z2839,(R Z6772 u68 68),Z2839,Z2839⟩,Z3829⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5478,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R (R Z2053 u8 8) u38 38),Z6168,(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨(R u121 Z3047 121),Z6905,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4430 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R (R Z4981 u42 42) u78 78) u106 106),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5634 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6430 u83 83),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3386,Z7169,Z3386,Z3386⟩⟩,⟨⟨Z535,(R Z5243 u117 117),Z535,Z535⟩,⟨(R Z1656 u88 88),(R (R (R Z5783 u42 42) u106 106) u117 117),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 Z2640 116),Z6672,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3642,(R Z7605 u83 83),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5376 u42 42) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 Z1858 116),(R Z6006 u68 68),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2878,(R (R Z6802 u68 68) u82 82),Z2878,Z2878⟩,Z3868⟩,⟨⟨Z1112,Z5506,Z1112,Z1112⟩,⟨Z2081,Z6212,Z2081,Z2081⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7041,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4510⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R (R Z5019 u42 42) u78 78) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u126 Z1541 126),(R (R Z5665 u42 42) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2425,(R Z6484 u111 111),Z2425,Z2425⟩,⟨Z3472,(R Z7220 u83 83),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5276 u42 42) u106 106),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1704 65),Z5831,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6719 u68 68),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3706,(R Z7714 u88 88),Z3706,Z3706⟩⟩,⟨⟨(R Z809 u76 76),Z5423,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u102 Z1957 102),(R Z6048 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6858 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4106 u78 78) u117 117)⟩,⟨⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R Z5546 u42 42) u106 106),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨Z2206,Z6272,Z2206,Z2206⟩,⟨(R (R Z3233 u61 61) u64 64),Z7074,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4702,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1245 57),Z5551,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2219,(R Z6294 u82 82),Z2219,Z2219⟩,⟨Z3259,Z7081,Z3259,Z3259⟩⟩,⟨⟨(R u71 Z333 71),(R Z5031 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1556,(R (R Z5670 u42 42) u106 106),Z1556,Z1556⟩,⟨(R u46 Z2458 46),(R Z6504 u88 88),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3498,(R Z7243 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z602,Z5287,Z602,Z602⟩,⟨(R Z1735 u38 38),Z5836,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6731 u68 68),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3754,Z7775,Z3754,Z3754⟩⟩,⟨⟨(R u1 Z823 1),Z5430,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1969 102),(R Z6060 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2953 121),(R Z6864 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4214 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4937 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5581 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2251 12),Z6348,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3318,(R Z7107 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z424 65),(R Z5056 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1583,(R (R Z5756 u42 42) u106 106),Z1583,Z1583⟩,⟨Z2507,Z6584,Z2507,Z2507⟩,⟨Z3563,(R Z7407 u82 82),Z3563,Z3563⟩⟩,⟨⟨Z651,(R Z5308 u117 117),Z651,Z651⟩,⟨(R Z1791 u3 3),(R Z5869 u117 117),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6750 u68 68) u82 82),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3805,Z7845,Z3805,Z3805⟩⟩,⟨⟨(R Z890 u20 20),(R (R Z5465 u42 42) u106 106),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u7 Z1997 7),Z6122,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),(R Z6890 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4962 u78 78) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1377 92),(R (R Z5614 u42 42) u106 106),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u46 Z2299 46),(R Z6398 u82 82),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3352,Z7148,Z3352,Z3352⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5223,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1605,(R (R Z5772 u42 42) u106 106),Z1605,Z1605⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6636,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3611,(R Z7535 u82 82),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z716 7),Z5337,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,(R (R Z5980 u68 68) u83 83),Z1831,Z1831⟩,⟨Z2856,(R Z6785 u68 68),Z2856,Z2856⟩,Z3837⟩,⟨⟨(R Z1073 u117 117),Z5487,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u102 Z2059 102),(R Z6180 u82 82),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z3059 121),Z6942,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4460⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z4990 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1484,(R Z5643 u117 117),Z1484,Z1484⟩,⟨Z2407,(R Z6446 u83 83),Z2407,Z2407⟩,⟨Z3428,Z7193,Z3428,Z3428⟩⟩,⟨⟨(R Z544 u76 76),Z5250,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1672 1),(R (R Z5788 u42 42) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,(R Z6690 u111 111),Z2651,Z2651⟩,⟨Z3656,(R Z7617 u83 83),Z3656,Z3656⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5381 u42 42) u106 106),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1893 u5 5) u38 38),(R Z6016 u68 68),(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6822 u68 68),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z3883⟩,⟨⟨(R Z1127 u82 82),Z5513,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R Z2105 u42 42),(R Z6224 u111 111),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3200 126),Z7048,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4566 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4922 u78 78),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u57 Z1253 57),(R Z5562 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2230,Z6304,Z2230,Z2230⟩,⟨(R u126 Z3291 126),(R Z7088 u82 82),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R (R Z5038 u78 78) u117 117),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨Z1563,Z5685,Z1563,Z1563⟩,⟨(R u46 Z2467 46),(R Z6514 u88 88),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3506,Z7265,Z3506,Z3506⟩⟩,⟨⟨Z618,Z5293,Z618,Z618⟩,⟨(R u102 Z1757 102),(R Z5848 u117 117),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z6735 u68 68) u83 83),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3763,Z7790,Z3763,Z3763⟩⟩,⟨⟨(R (R Z859 u82 82) u83 83),Z5435,(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6074,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2957 121),(R Z6870 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4942 u42 42) u78 78) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1339 u82 82),Z5585,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u12 Z2261 12),(R (R Z6358 u82 82) u88 88),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3322,(R Z7120 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5198 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1590,(R (R Z5760 u42 42) u106 106),Z1590,Z1590⟩,⟨(R u57 Z2518 57),Z6600,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,(R Z7440 u88 88),Z3570,Z3570⟩⟩,⟨⟨Z657,Z5312,Z657,Z657⟩,⟨Z1814,(R Z5954 u68 68),Z1814,Z1814⟩,⟨Z2826,(R Z6757 u68 68),Z2826,Z2826⟩,Z3822⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z5469 u42 42) u106 106) u117 117),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u71 Z2016 71),Z6142,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3029 57),Z6895,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4374⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4966 u78 78),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5620,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2310,(R (R Z6408 u83 83) u88 88),Z2310,Z2310⟩,⟨Z3372,(R Z7155 u111 111),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z497 12),(R Z5231 u117 117),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5776 u42 42) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6652,Z2613,Z2613⟩,⟨Z3616,(R Z7545 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z723 7),Z5347,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1844 u52 52),(R (R Z5988 u68 68) u88 88),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2869,(R Z6789 u68 68),Z2869,Z2869⟩,Z3859⟩,⟨⟨Z1077,Z5497,Z1077,Z1077⟩,⟨(R u102 Z2068 102),(R Z6190 u88 88),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7012,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4482⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R (R Z5012 u42 42) u78 78) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1496,(R Z5648 u117 117),Z1496,Z1496⟩,⟨Z2414,Z6460,Z2414,Z2414⟩,⟨Z3437,Z7198,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5269 u42 42) u106 106),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1689 65),Z5817,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2695 116),(R Z6706 u111 111),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3666,(R Z7629 u83 83),Z3666,Z3666⟩⟩,⟨⟨(R Z782 u8 8),Z5402,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u102 Z1899 102),(R Z6028 u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u116 Z2921 116),(R (R Z6835 u68 68) u88 88),(R u116 Z2921 116),(R u116 Z2921 116)⟩,(R Z4054 u78 78)⟩,⟨⟨(R u71 Z1175 71),Z5519,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R Z6244 u83 83),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),(R Z7055 u83 83),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4578 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4927 u42 42) u78 78) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1274 121),(R Z5568 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2239,Z6318,Z2239,Z2239⟩,⟨(R u126 Z3301 126),(R Z7095 u83 83),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5047 u78 78) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1572,Z5701,Z1572,Z1572⟩,⟨Z2498,(R (R Z6524 u88 88) u111 111),Z2498,Z2498⟩,⟨Z3522,Z7274,Z3522,Z3522⟩⟩,⟨⟨(R Z625 u5 5),(R Z5299 u117 117),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1771,(R Z5858 u117 117),Z1771,Z1771⟩,⟨Z2738,(R Z6741 u68 68),Z2738,Z2738⟩,⟨Z3780,Z7818,Z3780,Z3780⟩⟩,⟨⟨Z881,Z5440,Z881,Z881⟩,⟨(R u7 Z1984 7),Z6086,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R (R Z6878 u68 68) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4274 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4950 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1361,(R Z5594 u117 117),Z1361,Z1361⟩,⟨Z2285,(R Z6372 u82 82),Z2285,Z2285⟩,⟨Z3327,(R Z7127 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z446,Z5208,Z446,Z446⟩,⟨Z1595,(R (R (R Z5764 u42 42) u106 106) u117 117),Z1595,Z1595⟩,⟨(R u121 Z2541 121),Z6614,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,Z7464,Z3589,Z3589⟩⟩,⟨⟨(R u46 Z667 46),Z5319,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1818,(R Z5962 u68 68),Z1818,Z1818⟩,⟨Z2833,(R (R Z6761 u68 68) u111 111),Z2833,Z2833⟩,Z3826⟩,⟨⟨Z1041,Z5473,Z1041,Z1041⟩,⟨Z2030,Z6152,Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z6900,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4976 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R Z1443 u76 76) 92),(R Z5628 u117 117),(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6422 u83 83),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3382,Z7162,Z3382,Z3382⟩⟩,⟨⟨Z512,Z5235,Z512,Z512⟩,⟨(R u92 Z1638 92),(R (R Z5780 u42 42) u106 106),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2634 u52 52),Z6660,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3632,(R Z7563 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5373 u42 42) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1849,(R Z6000 u68 68),Z1849,Z1849⟩,⟨(R Z2875 u117 117),(R (R Z6798 u68 68) u82 82),(R Z2875 u117 117),(R Z2875 u117 117)⟩,Z3863⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5501,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z2072 102),Z6204,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u116 (R u92 Z3115 92) 116),Z7038,(R u116 (R u92 Z3115 92) 116),(R u116 (R u92 Z3115 92) 116)⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R (R Z5016 u42 42) u78 78) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 Z1530 126),Z5652,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2420,Z6476,Z2420,Z2420⟩,⟨Z3446,(R Z7208 u82 82),Z3446,Z3446⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5273 u42 42) u106 106) u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1698 65),Z5826,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6716 u68 68),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3691,(R Z7708 u88 88),Z3691,Z3691⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z5419,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u102 Z1953 102),Z6040,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u57 Z2945 57),(R Z6852 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4094 u78 78)⟩,⟨⟨(R (R Z1204 u20 20) u23 23),(R (R Z5543 u42 42) u106 106),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨Z2196,Z6260,Z2196,Z2196⟩,⟨Z3230,(R Z7069 u83 83),Z3230,Z3230⟩,Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4933 u78 78) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1280 121),(R Z5577 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,Z6328,Z2247,Z2247⟩,⟨(R u126 Z3305 126),(R Z7101 u83 83),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5052 u78 78) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1579 u23 23),Z5707,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6574,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3545,(R Z7294 u83 83),Z3545,Z3545⟩⟩,⟨⟨(R Z646 u78 78),Z5304,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1787 u3 3),(R Z5864 u117 117),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6745 u68 68) u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3787,(R Z7827 u111 111),Z3787,Z3787⟩⟩,⟨⟨(R Z885 u20 20),Z5449,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1992 7),Z6108,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6886,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4330 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4954 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1365 u28 28),(R (R Z5610 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6382 u82 82),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3337,Z7141,Z3337,Z3337⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z5218 u117 117),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1601,(R (R Z5768 u42 42) u106 106),Z1601,Z1601⟩,⟨(R Z2556 u117 117),Z6628,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3596,Z7479,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z707 7),Z5328,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1823,(R Z5972 u68 68),Z1823,Z1823⟩,⟨Z2842,(R Z6775 u68 68),Z2842,Z2842⟩,Z3830⟩,⟨⟨Z1051,Z5480,Z1051,Z1051⟩,⟨(R (R Z2054 u8 8) u38 38),Z6172,(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨(R u121 Z3055 121),(R Z6906 u88 88),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4432 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4983 u78 78),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5637,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6432 u83 83),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3388,Z7173,Z3388,Z3388⟩⟩,⟨⟨Z538,Z5244,Z538,Z538⟩,⟨Z1659,(R (R (R Z5784 u42 42) u106 106) u117 117),Z1659,Z1659⟩,⟨(R u116 Z2642 116),Z6674,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3645,(R Z7608 u83 83),Z3645,Z3645⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z5377 u42 42) u106 106),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u116 Z1861 116),(R Z6008 u68 68),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2888,(R (R Z6805 u68 68) u82 82),Z2888,Z2888⟩,Z3875⟩,⟨⟨(R (R Z1123 u82 82) u88 88),Z5507,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2083,Z6214,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7042 u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4554 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R (R Z5020 u42 42) u78 78) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u126 Z1544 126),(R (R Z5666 u42 42) u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2426,Z6492,Z2426,Z2426⟩,⟨Z3488,(R Z7222 u83 83),Z3488,Z3488⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5277,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1712,(R Z5832 u117 117),Z1712,Z1712⟩,⟨(R u116 Z2703 116),(R Z6723 u68 68),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3716,(R Z7723 u88 88),Z3716,Z3716⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z5424,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u102 Z1960 102),(R Z6050 u83 83),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2949 121),(R Z6859 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4110 u78 78)⟩,⟨⟨Z1235,(R (R (R Z5547 u42 42) u106 106) u117 117),Z1235,Z1235⟩,⟨Z2207,Z6276,Z2207,Z2207⟩,⟨(R (R Z3234 u61 61) u64 64),Z7075,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4648⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4718 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1248 57),Z5558,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,(R Z6296 u82 82),Z2223,Z2223⟩,⟨(R Z3260 u111 111),(R Z7083 u82 82),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5032 u78 78) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1557,(R (R Z5671 u42 42) u106 106),Z1557,Z1557⟩,⟨Z2459,(R Z6506 u88 88),Z2459,Z2459⟩,⟨Z3500,(R Z7244 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z605,(R Z5288 u117 117),Z605,Z605⟩,⟨(R u102 Z1744 102),Z5837,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6732 u68 68),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3756,Z7777,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z827 1),Z5431,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6068,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u121 Z2954 121),(R Z6865 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4218⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4938 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1315 92),(R Z5582 u117 117),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u12 Z2252 12),(R (R Z6350 u82 82) u83 83),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3319,Z7109,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),Z5193,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1586,(R (R (R Z5757 u42 42) u106 106) u117 117),Z1586,Z1586⟩,⟨(R u57 Z2509 57),Z6586,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R Z7416 u83 83),Z3564,Z3564⟩⟩,⟨⟨Z653,(R Z5309 u117 117),Z653,Z653⟩,⟨Z1799,(R Z5870 u117 117),Z1799,Z1799⟩,⟨(R u126 Z2816 126),(R (R Z6751 u68 68) u83 83),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3806⟩,⟨⟨Z932,(R (R Z5466 u42 42) u106 106),Z932,Z932⟩,⟨(R u71 Z2007 71),(R Z6126 u88 88),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),Z6892,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4358⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4963 u78 78),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1393 u83 83),(R (R Z5615 u42 42) u106 106),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u46 Z2300 46),(R Z6400 u82 82),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3353,Z7151,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R (R Z5225 u42 42) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨Z1606,(R (R Z5773 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u116 Z2589 116),Z6638,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3613,(R Z7538 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z719 7),Z5340,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1833,(R Z5982 u68 68),Z1833,Z1833⟩,⟨Z2859,(R Z6786 u68 68),Z2859,Z2859⟩,Z3839⟩,⟨⟨(R Z1074 u117 117),(R Z5490 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2061,(R Z6182 u83 83),Z2061,Z2061⟩,⟨(R u121 Z3060 121),Z6973,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4474 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R (R Z4992 u42 42) u78 78) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1485,Z5644,Z1485,Z1485⟩,⟨Z2409,(R Z6448 u83 83),Z2409,Z2409⟩,⟨Z3430,Z7194,Z3430,Z3430⟩⟩,⟨⟨Z545,Z5256,Z545,Z545⟩,⟨(R u1 Z1674 1),(R Z5792 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2656,(R Z6692 u111 111),Z2656,Z2656⟩,⟨Z3661,(R Z7622 u83 83),Z3661,Z3661⟩⟩,⟨⟨(R u12 Z771 12),Z5395,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1894 u5 5) u38 38),(R (R Z6018 u68 68) u111 111),(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,⟨(R u116 Z2905 116),(R (R Z6831 u68 68) u88 88),(R u116 Z2905 116),(R u116 Z2905 116)⟩,Z3884⟩,⟨⟨(R (R Z1128 u82 82) u88 88),Z5515,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u121 Z2121 121),Z6232,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3201 126),Z7049,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4570 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4923 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 Z1268 121),Z5563,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2236 u111 111),(R Z6306 u88 88),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u126 Z3292 126),(R Z7090 u82 82),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z387,(R Z5040 u78 78),Z387,Z387⟩,⟨Z1565,Z5686,Z1565,Z1565⟩,⟨(R u46 Z2469 46),(R Z6516 u88 88),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3517,Z7267,Z3517,Z3517⟩⟩,⟨⟨(R Z620 u5 5),(R Z5294 u117 117),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1762 u106 106),Z5852,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z6737 u68 68) u88 88),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3775,Z7798,Z3775,Z3775⟩⟩,⟨⟨Z869,Z5436,Z869,Z869⟩,⟨(R (R u102 Z1976 102) u110 110),Z6076,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z2958 121),(R Z6873 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4238 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4943 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1341,Z5586,Z1341,Z1341⟩,⟨(R u12 Z2262 12),(R (R Z6360 u82 82) u88 88),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3323,(R Z7121 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z440,(R Z5204 u117 117),Z440,Z440⟩,⟨Z1591,(R (R Z5761 u42 42) u106 106),Z1591,Z1591⟩,⟨(R u57 Z2521 57),Z6602,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,Z7456,Z3572,Z3572⟩⟩,⟨⟨(R u46 Z659 46),Z5314,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1815,(R Z5956 u68 68),Z1815,Z1815⟩,⟨Z2827,(R Z6758 u68 68),Z2827,Z2827⟩,Z3823⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5470 u42 42) u106 106),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u71 Z2019 71),Z6144,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z6896,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4390⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z4969 u42 42) u78 78) u106 106),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5622,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2339,(R Z6416 u83 83),Z2339,Z2339⟩,⟨Z3373,Z7157,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z499 12),Z5232,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5777 u42 42) u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2626,Z6654,Z2626,Z2626⟩,⟨Z3617,(R Z7547 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z725 7),(R Z5348 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1845,(R Z5994 u68 68),Z1845,Z1845⟩,⟨(R Z2872 u117 117),(R (R Z6790 u68 68) u111 111),(R Z2872 u117 117),(R Z2872 u117 117)⟩,Z3860⟩,⟨⟨Z1079,Z5498,Z1079,Z1079⟩,⟨(R u102 Z2069 102),(R Z6192 u88 88),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7017,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4486⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R Z5013 u42 42) u78 78) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1497,(R Z5649 u117 117),Z1497,Z1497⟩,⟨Z2415,Z6464,Z2415,Z2415⟩,⟨Z3441,(R Z7199 u111 111),Z3441,Z3441⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5270 u42 42) u106 106),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1692 65),Z5820,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6708 u111 111),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3668,Z7669,Z3668,Z3668⟩⟩,⟨⟨Z794,Z5411,Z794,Z794⟩,⟨(R u102 Z1902 102),Z6030,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2928 u88 88),(R Z6848 u68 68),(R Z2928 u88 88),(R Z2928 u88 88)⟩,(R Z4074 u78 78)⟩,⟨⟨(R (R Z1177 u83 83) u88 88),Z5520,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u121 Z2128 121),Z6248,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),(R Z7057 u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4582 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4928 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1276 121),Z5570,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2240 u111 111),Z6320,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u126 Z3302 126),(R (R Z7096 u83 83) u88 88),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5048 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1574 u23 23),(R Z5702 u117 117),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2499,(R Z6532 u88 88),Z2499,Z2499⟩,⟨Z3524,(R Z7275 u111 111),Z3524,Z3524⟩⟩,⟨⟨Z637,Z5300,Z637,Z637⟩,⟨Z1773,Z5860,Z1773,Z1773⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6742 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3783,Z7819,Z3783,Z3783⟩⟩,⟨⟨Z882,Z5441,Z882,Z882⟩,⟨(R u7 Z1986 7),(R Z6092 u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R Z6880 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4276 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4951 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1362 u28 28),Z5597,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2289 u106 106),(R Z6374 u82 82),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3328,Z7137,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z451 12),Z5209,(R u12 Z451 12),(R u12 Z451 12)⟩,⟨Z1597,(R (R Z5765 u42 42) u106 106),Z1597,Z1597⟩,⟨(R u121 Z2542 121),(R Z6618 u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,Z7468,Z3591,Z3591⟩⟩,⟨⟨(R u46 Z670 46),Z5320,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1819,(R Z5964 u68 68),Z1819,Z1819⟩,⟨Z2836,(R Z6763 u68 68),Z2836,Z2836⟩,Z3827⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5474,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2047,(R Z6158 u111 111),Z2047,Z2047⟩,⟨(R u57 Z3034 57),Z6902,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4410⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4977 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1447,Z5630,Z1447,Z1447⟩,⟨(R Z2347 u111 111),(R Z6424 u83 83),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3384,(R Z7164 u111 111),Z3384,Z3384⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z5237 u42 42) u106 106),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u92 Z1644 92),(R (R Z5781 u42 42) u106 106),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2635 u52 52),(R Z6664 u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3633,(R Z7601 u83 83),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5374 u42 42) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 Z1850 116),(R Z6002 u68 68),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2876,(R (R Z6799 u68 68) u82 82),Z2876,Z2876⟩,Z3864⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5504 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2074,Z6206,Z2074,Z2074⟩,⟨(R u116 (R u92 Z3117 92) 116),(R Z7039 u82 82),(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩,Z4502⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R (R (R Z5017 u42 42) u78 78) u106 106) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 Z1533 126),(R (R Z5663 u42 42) u106 106),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2423,Z6478,Z2423,Z2423⟩,⟨Z3447,(R Z7210 u82 82),Z3447,Z3447⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5274 u42 42) u106 106),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1700 65),(R Z5828 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2700 116),(R (R Z6717 u68 68) u82 82),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3696,(R Z7712 u88 88),Z3696,Z3696⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z5421 u42 42) u106 106),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u102 Z1954 102),Z6042,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2946 57),(R Z6855 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4098 u78 78)⟩,⟨⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R Z5544 u42 42) u106 106),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z2198,Z6264,Z2198,Z2198⟩,⟨Z3231,Z7070,Z3231,Z3231⟩,Z4610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4934 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1288,Z5578,Z1288,Z1288⟩,⟨Z2248,Z6332,Z2248,Z2248⟩,⟨(R u126 Z3306 126),(R Z7102 u83 83),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5053 u78 78) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1580,(R (R Z5753 u42 42) u106 106),Z1580,Z1580⟩,⟨(R (R Z2503 u110 110) u111 111),Z6576,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3546,Z7366,Z3546,Z3546⟩⟩,⟨⟨(R Z647 u78 78),Z5305,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1788 u3 3),(R Z5865 u117 117),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u126 Z2809 126),(R Z6747 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3789,Z7829,Z3789,Z3789⟩⟩,⟨⟨(R Z886 u20 20),Z5452,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u7 Z1993 7),Z6112,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6887 u82 82),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4332 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4956 u42 42) u78 78) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1366 u28 28),(R (R Z5611 u42 42) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6384 u82 82),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3339,Z7145,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),Z5220,(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨Z1602,(R (R Z5769 u42 42) u106 106),Z1602,Z1602⟩,⟨Z2560,Z6630,Z2560,Z2560⟩,⟨Z3608,Z7485,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5330 u42 42) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,(R (R Z5974 u68 68) u82 82),Z1825,Z1825⟩,⟨(R Z2848 u23 23),(R (R Z6779 u68 68) u82 82),(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z3832⟩,⟨⟨Z1054,Z5481,Z1054,Z1054⟩,⟨(R Z2055 u8 8),Z6174,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u121 Z3056 121),Z6910,(R u121 Z3056 121),(R u121 Z3056 121)⟩,Z4434⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4987 u78 78) u117 117),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5639 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z6434 u83 83),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3390,(R Z7188 u82 82),Z3390,Z3390⟩⟩,⟨⟨(R Z540 u76 76),Z5245,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1663 1),(R (R (R Z5785 u42 42) u106 106) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2644 116),(R Z6678 u111 111),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3649,(R Z7611 u83 83),Z3649,Z3649⟩⟩,⟨⟨Z758,(R (R (R Z5378 u42 42) u106 106) u117 117),Z758,Z758⟩,⟨(R Z1866 u68 68),(R Z6010 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6811 u68 68) u83 83),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z3880⟩,⟨⟨(R (R Z1124 u82 82) u88 88),Z5508,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u57 Z2095 57),Z6216,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3195 126),Z7045,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4560 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5023 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1547 u78 78),(R (R Z5667 u42 42) u106 106),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2427,(R Z6498 u88 88),Z2427,Z2427⟩,⟨Z3489,(R Z7223 u83 83),Z3489,Z3489⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5283,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1715,(R Z5833 u117 117),Z1715,Z1715⟩,⟨(R u116 Z2704 116),(R Z6724 u68 68),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3722,Z7769,Z3722,Z3722⟩⟩,⟨⟨Z811,Z5425,Z811,Z811⟩,⟨(R u102 Z1962 102),(R Z6052 u83 83),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u121 Z2950 121),(R (R Z6860 u68 68) u111 111),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4114 u78 78)⟩,⟨⟨(R u57 Z1239 57),(R (R Z5548 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z6280,Z2212,Z2212⟩,⟨(R (R Z3235 u61 61) u64 64),Z7076,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31729 ok31729)
