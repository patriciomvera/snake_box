import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s35801 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819754097556504628) (lf 57349) (lf 57349)) (node (lf 8265006124671624773776) (lf 864785693166534700) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 50033081294923) (lf 1130507969201946632) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507057856721) (lf 6051198665889813790732) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 221195) (lf 116557561495636) (lf 221195) (lf 221195)) (node (lf 11342749833) (lf 8855446060660679245876) (lf 11342749833) (lf 11342749833)) (node (lf 1712209) (lf 1130511268676403222) (lf 1712209) (lf 1712209)) (node (lf 16779215084) (lf 1044928582373425178) (lf 16779215084) (lf 16779215084))) (node (node (lf 12013723795) (lf 98966515908636) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 981890277923356730) (lf 1482805) (lf 1482805)) (node (lf 16711950553) (lf 1103489671985922086) (lf 16711950553) (lf 16711950553)) (node (lf 3424565) (lf 1044957172628963398) (lf 3424565) (lf 3424565))) (node (node (lf 120407060603027) (lf 7822239234749645635624) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356211759) (lf 8634085149367948017748) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407143526599) (lf 1130517869235929162) (lf 131407143526599) (lf 131407143526599)) (lf 3506553))) (node (node (node (lf 1335431) (lf 12080734260) (lf 1335431) (lf 1335431)) (node (lf 55528357404707) (lf 1116987273641754668) (lf 55528357404707) (lf 55528357404707)) (node (lf 120410416439491) (lf 1103466580496564236) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056437) (lf 7305631306099873546252) (lf 2056437) (lf 2056437))) (node (node (lf 112711552966797) (lf 1117015862219309152) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204227498147) (lf 981884780365168694) (lf 129204227498147) (lf 129204227498147)) (node (lf 1080987069898670224) (lf 1103486372645683226) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3227913) (lf 1044942876695887908) (lf 3227913) (lf 3227913))) (node (node (lf 14295474325) (lf 1053928081825677340) (lf 14295474325) (lf 14295474325)) (node (lf 34638307680295) (lf 1117012562409111610) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826911) (lf 1130512369530224682) (lf 1826911) (lf 1826911)) (lf 3227975)) (node (node (lf 720662262378037388) (lf 105564391079976) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575585) (lf 8634112174264247173210) (lf 12953575585) (lf 12953575585)) (node (lf 1117024664621465768) (lf 1130534362850115672) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 810733704162213916))) (node (node (node (lf 4630618117) (lf 12214919222) (lf 4630618117) (lf 4630618117)) (node (lf 810740302977712260) (lf 8855256909476329340980) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 114912724082829) (lf 1130517865075179532) (lf 114912724082829) (lf 114912724082829)) (node (lf 991349) (lf 6051252713483388846100) (lf 991349) (lf 991349))) (node (node (lf 1695889) (lf 16644137080) (lf 1695889) (lf 1695889)) (node (lf 1062944631225090188) (lf 8486421108292781178934) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486623812) (lf 1103489671583268896) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3211543) (lf 1044943976610185258) (lf 3211543) (lf 3211543))) (node (node (lf 1302679) (lf 116558702215196) (lf 1302679) (lf 1302679)) (node (lf 8120623157) (lf 112163071557696) (lf 8120623157) (lf 8120623157)) (node (lf 1585320401457315872) (lf 972881980969123902) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424597)) (node (node (lf 10805829787) (lf 9150593959243499175976) (lf 10805829787) (lf 10805829787)) (node (lf 5704818755) (lf 15435874404) (lf 5704818755) (lf 5704818755)) (node (lf 15906726093) (lf 7231799291609604079624) (lf 15906726093) (lf 15906726093)) (lf 819747500218302504))) (node (node (node (lf 188423) (lf 1105978) (lf 188423) (lf 188423)) (node (lf 819747502366670982) (lf 8855301945472603127860) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6375989323) (lf 1130514567077117972) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 8781505945485701529622) (lf 2039929) (lf 2039929))) (node (node (lf 1187981) (lf 7822194192156302082076) (lf 1187981) (lf 1187981)) (node (lf 16174817425) (lf 1008906378800791606) (lf 16174817425) (lf 16174817425)) (node (lf 14161600663) (lf 1103490771363348516) (lf 14161600663) (lf 14161600663)) (node (lf 3178789) (lf 1071984267414585406) (lf 3178789) (lf 3178789))) (node (node (lf 118757994446996) (lf 136349911810076) (lf 118757994446996) (lf 118757994446996)) (node (lf 94905178124558541550600218) (lf 136352327729216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7181492323) (lf 1130522266879852612) (lf 7181492323) (lf 7181492323)) (lf 3539301)) (node (node (lf 87046201075363972919820304) (lf 98967589650476) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13893165251) (lf 1103458883646619656) (lf 13893165251) (lf 13893165251)) (node (lf 131957436268774) (lf 7305766411889671651336) (lf 131957436268774) (lf 131957436268774)) (lf 11275427880)))) (node (node (node (node (lf 548871) (lf 918833289358835764) (lf 548871) (lf 548871)) (node (lf 2886000675) (lf 9150449846254446313516) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 1130512367248523272) (lf 58829979639883) (lf 58829979639883)) (node (lf 1085498367919587536) (lf 5903633720499123699724) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1269899) (lf 14228185172) (lf 1269899) (lf 1269899)) (node (lf 1044928033423917192) (lf 1116991671688265780) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7584096337) (lf 1103496267982045206) (lf 7584096337) (lf 7584096337)) (node (lf 3227907) (lf 7969903251635556663322) (lf 3227907) (lf 3227907))) (node (node (lf 46732801122323) (lf 7822239228152575868956) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557072917) (lf 1080969471201902650) (lf 3557072917) (lf 3557072917)) (node (lf 16711885013) (lf 1103496269055787046) (lf 16711885013) (lf 16711885013)) (node (lf 3211577) (lf 1044957172897398858) (lf 3211577) (lf 3211577))) (node (node (lf 981870491076804746) (lf 100066832859176) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11732417495893935505438) (lf 1117009263874310228) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9076870068535266394310) (lf 1130534361910591562) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391869))) (node (node (node (lf 1597579) (lf 864791193341919286) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 9150638997438796218412) (lf 55528894341157) (lf 55528894341157)) (node (lf 8043708269824413548682) (lf 1103472078054785036) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056439) (lf 7231889365801174908940) (lf 2056439) (lf 2056439))) (node (node (lf 7527046286980976582794) (lf 131950455947364) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 128654337392778) (lf 12214288438) (lf 128654337392778) (lf 128654337392778)) (node (lf 1745107) (lf 1130514567479771162) (lf 1745107) (lf 1745107)) (node (lf 3195149) (lf 1044939578295173158) (lf 3195149) (lf 3195149))) (node (node (lf 99516339626117) (lf 864776897073512476) (lf 99516339626117) (lf 99516339626117)) (node (lf 65425170161687) (lf 15033172026) (lf 65425170161687) (lf 65425170161687)) (node (lf 1576312102422429726) (lf 1130525563669954602) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3408201)) (node (node (lf 87971467526284) (lf 918826689671823400) (lf 87971467526284) (lf 87971467526284)) (node (lf 5033746499) (lf 131956025983066) (lf 5033746499) (lf 5033746499)) (node (lf 13355992209000575549514) (lf 134706148212846) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 864776899690758172))) (node (node (node (lf 9463472261) (lf 112159514787898) (lf 9463472261) (lf 9463472261)) (node (lf 30239321546787) (lf 954862082686664756) (lf 30239321546787) (lf 30239321546787)) (node (lf 130306155323533) (lf 1130534357749841932) (lf 130306155323533) (lf 130306155323533)) (node (lf 2040053) (lf 7674728321559367811092) (lf 2040053) (lf 2040053))) (node (node (lf 1695879) (lf 756690503197851676) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 8265096208204882935862) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 1130517866417356832) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326231) (lf 7305793463174249873470) (lf 3326231) (lf 3326231))) (node (node (lf 10805764245) (lf 119857237147676) (lf 10805764245) (lf 10805764245)) (node (lf 4362510377) (lf 116561118134336) (lf 4362510377) (lf 4362510377)) (node (lf 123710025113761) (lf 1130525565012131902) (lf 123710025113761) (lf 123710025113761)) (lf 3244383)) (node (node (lf 10671579287) (lf 126455112319016) (lf 10671579287) (lf 10671579287)) (node (lf 6778691653) (lf 16643981412) (lf 6778691653) (lf 6778691653)) (node (lf 15906480301) (lf 5903651732698609958920) (lf 15906480301) (lf 15906480301)) (lf 981877086803935272))) (node (node (node (lf 1237127) (lf 1008911878976176192) (lf 1237127) (lf 1237127)) (node (lf 1035927981061849222) (lf 8486421107193269551156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449862223) (lf 138004279754772) (lf 7449862223) (lf 7449862223)) (node (lf 136905708437720) (lf 1044949472826228758) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14026940553) (lf 9150359765465805717532) (lf 14026940553) (lf 14026940553)) (node (lf 131954281644176) (lf 1080963973644058678) (lf 131954281644176) (lf 131954281644176)) (node (lf 999917878626533526) (lf 1130517866685792292) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3227943) (lf 1044946177378304068) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 6715425583125804515368) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 116561923440716) (lf 4094124077) (lf 4094124077)) (node (lf 15772442819) (lf 138004280148036) (lf 15772442819) (lf 15772442819)) (lf 3309935)) (node (node (lf 106113677910173) (lf 9150404810258172526636) (lf 106113677910173) (lf 106113677910173)) (node (lf 5436399685) (lf 1130485978969063432) (lf 5436399685) (lf 5436399685)) (node (lf 131407344877774) (lf 7674728314962298044424) (lf 131407344877774) (lf 131407344877774)) (lf 981879285827190828)))) (node (node (node (node (lf 548899) (lf 1008905281906409524) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 8265096202707324796972) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 1103500665089097736) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 6051225687487578062860) (lf 974931) (lf 974931))) (node (node (lf 24740152582149) (lf 1035947770391609434) (lf 24740152582149) (lf 24740152582149)) (node (lf 58827831877675) (lf 9150639001836842729524) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353743) (lf 138004279771158) (lf 132506252353743) (lf 132506252353743)) (node (lf 3293443) (lf 1044926383752790048) (lf 3293443) (lf 3293443))) (node (node (lf 10182836931262867980292) (lf 8633895967397272535068) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134152566751380) (lf 1053954470104891450) (lf 134152566751380) (lf 134152566751380)) (node (lf 52232909840411) (lf 1130525563401519142) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522875) (lf 1071984269159415896) (lf 3522875) (lf 3522875))) (node (node (lf 18143888236557) (lf 92365688094760) (lf 18143888236557) (lf 18143888236557)) (node (lf 105565935550622) (lf 126458065109076) (lf 105565935550622) (lf 105565935550622)) (node (lf 136905372803303) (lf 134705745363024) (lf 136905372803303) (lf 136905372803303)) (lf 3506557))) (node (node (node (lf 7158066364012550996100) (lf 981884783653765174) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517145063587) (lf 7084369478396991160372) (lf 99517145063587) (lf 99517145063587)) (node (lf 8634058124478159274122) (lf 1130496974353940492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056419) (lf 1044939576550342668) (lf 2056419) (lf 2056419))) (node (node (lf 647185) (lf 1138788) (lf 647185) (lf 647185)) (node (lf 1351112876580225060) (lf 8265006136212335362102) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1794259) (lf 134705744920602) (lf 1794259) (lf 1794259)) (node (lf 3162383) (lf 1044943976341749798) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 105563585773596) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 1053968763756265530) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101321375) (lf 882809988421550142) (lf 15101321375) (lf 15101321375)) (lf 3244363)) (node (node (lf 4228128799) (lf 8265096200508301541416) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 9150621011627589025888) (lf 15235326147) (lf 15235326147)) (node (lf 131407411962027) (lf 5903588682303826657288) (lf 131407411962027) (lf 131407411962027)) (lf 85771235917852))) (node (node (node (lf 10000375941) (lf 123154631229498) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 12080070708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062962225558880396) (lf 1103472078591655956) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147447) (lf 6051225692985136201750) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 756690506016423964) (lf 1140957193) (lf 1140957193)) (node (lf 11611218065) (lf 8855392018564662329398) (lf 11611218065) (lf 11611218065)) (node (lf 1098997070629994644) (lf 1130534359092019232) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3277083) (lf 8781532989073698357310) (lf 3277083) (lf 3277083))) (node (node (lf 14563942551) (lf 1116978477548732444) (lf 14563942551) (lf 14563942551)) (node (lf 1405158271735988264) (lf 1116998268758032448) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 123709957996704) (lf 1103512763341062206) (lf 123709957996704) (lf 123709957996704)) (lf 3440993)) (node (node (lf 14966579351) (lf 131952670539816) (lf 14966579351) (lf 14966579351)) (node (lf 116561924366530) (lf 136355548954736) (lf 116561924366530) (lf 116561924366530)) (node (lf 62129856929871) (lf 1044923083607244808) (lf 62129856929871) (lf 62129856929871)) (lf 1035920282600914984))) (node (node (node (lf 2751537157) (lf 12886007872) (lf 2751537157) (lf 2751537157)) (node (lf 2751782921) (lf 8265096207105371308084) (lf 2751782921) (lf 2751782921)) (node (lf 16040730831) (lf 1103472078725873686) (lf 16040730831) (lf 16040730831)) (node (lf 1007723) (lf 6125039693076896153626) (lf 1007723) (lf 1007723))) (node (node (lf 1204243) (lf 7527082315773431414812) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 9150620988537844842550) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568218308758) (lf 134705745002532) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3162411) (lf 1071984267817238596) (lf 3162411) (lf 3162411))) (node (node (lf 50031738724379) (lf 7822230227550390878248) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575901) (lf 123158993305676) (lf 4362575901) (lf 4362575901)) (node (lf 1603345245797105700) (lf 1103496271203270726) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3482023)) (node (node (lf 10805813393) (lf 981879282807029804) (lf 10805813393) (lf 10805813393)) (node (lf 5436399625) (lf 1103472077786349576) (lf 5436399625) (lf 5436399625)) (node (lf 202317723713616) (lf 7969885227341442498568) (lf 202317723713616) (lf 202317723713616)) (lf 1116987274648551468)))) (node (node (node (node (lf 1204357) (lf 1116991672963498036) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 8634058105779951190060) (lf 12013887651) (lf 12013887651)) (node (lf 129206509478091) (lf 1103512759717183496) (lf 129206509478091) (lf 129206509478091)) (node (lf 811059) (lf 7969687071156861091852) (lf 811059) (lf 811059))) (node (node (lf 81000834017446539126980612) (lf 14630871130) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 136351522422836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132506252353681) (lf 1130493676758532122) (lf 132506252353681) (lf 132506252353681)) (node (lf 3514795) (lf 1044949473497317408) (lf 3514795) (lf 3514795))) (node (node (lf 99516339626131) (lf 918820090991296540) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309031) (lf 1117009263874179130) (lf 4228309031) (lf 4228309031)) (node (lf 1126021967331868826) (lf 1103486373719425066) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3350935)) (node (node (lf 10478020867438799962124) (lf 11274764328) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819284126) (lf 136353669906516) (lf 12819284126) (lf 12819284126)) (node (lf 136355549880550) (lf 1130534362313244752) (lf 136355549880550) (lf 136355549880550)) (lf 9328607239))) (node (node (node (lf 2483101701) (lf 1053942377691824182) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 8264961099116549947444) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535388872717) (lf 1103489670241091596) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 6051225691885624573972) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 1117024658043895920) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15906218155) (lf 105565330604086) (lf 15906218155) (lf 15906218155)) (node (lf 14698569875) (lf 1130493677161185312) (lf 14698569875) (lf 14698569875)) (node (lf 3293455) (lf 1071984265803972646) (lf 3293455) (lf 3293455))) (node (node (lf 1252030385236402182) (lf 9150503880653881835548) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1107989974220062870) (lf 16107044922) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843297) (lf 1103492972131467326) (lf 1843297) (lf 1843297)) (lf 3490125)) (node (node (lf 6375596059) (lf 8634058103580927934504) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 131956428636256) (lf 14161633475) (lf 14161633475)) (node (lf 9224444023324234301610) (lf 7231790284410349322248) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1116978478555529244))) (node (node (node (lf 13221666949) (lf 128652189450298) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 8265006135112823734324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 1130507970007253012) (lf 5436465223) (lf 5436465223)) (node (lf 16712130743) (lf 7010483406417541988374) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957257) (lf 6641602571436743295004) (lf 5435957257) (lf 5435957257)) (node (lf 16174653585) (lf 8486484158687564480566) (lf 16174653585) (lf 16174653585)) (node (lf 16577716441) (lf 1103486373316771876) (lf 16577716441) (lf 16577716441)) (node (lf 3178785) (lf 7969930293024530235454) (lf 3178785) (lf 3178785))) (node (node (lf 14563844233) (lf 126454307012636) (lf 14563844233) (lf 14563844233)) (node (lf 34638576050203) (lf 9150639008433912496192) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 1103496271069052996) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 53330676293661) (lf 7527082324569524437036) (lf 53330676293661) (lf 53330676293661)) (node (lf 954875284410613892) (lf 138002266234954) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507192090855) (lf 7674593206973476683784) (lf 132507192090855) (lf 132507192090855)) (lf 1116985075625295912))) (node (node (node (lf 11342585993) (lf 1008918476045942860) (lf 11342585993) (lf 11342585993)) (node (lf 128104447402149) (lf 116560312827956) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966972615) (lf 1130496975025029142) (lf 14966972615) (lf 14966972615)) (node (lf 2056411) (lf 8191075029336124031002) (lf 2056411) (lf 2056411))) (node (node (lf 10134659219) (lf 810733701544968220) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 9150666024534118629430) (lf 12148170899) (lf 12148170899)) (node (lf 8120901717) (lf 1130534359360454692) (lf 8120901717) (lf 8120901717)) (node (lf 3309867) (lf 8781560015069509140550) (lf 3309867) (lf 3309867))) (node (node (lf 85232590831888008332066826) (lf 98967321215016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 126457528238156) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 1130525565549002822) (lf 61029808136231) (lf 61029808136231)) (lf 3408249)) (node (node (lf 123708011454621) (lf 1080958476085575724) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973254153) (lf 1103475376321282056) (lf 5973254153) (lf 5973254153)) (node (lf 16175194349) (lf 1044949471886704648) (lf 16175194349) (lf 16175194349)) (lf 11543863340))))) (node (node (node (node (node (lf 155653) (lf 98965375107124) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 8486367059599694495788) (lf 1335331) (lf 1335331)) (node (lf 50032947060803) (lf 1103489669972656136) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177961) (lf 6124985642184786214924) (lf 16175177961) (lf 16175177961))) (node (node (lf 352267) (lf 1053958870366240852) (lf 352267) (lf 352267)) (node (lf 15637749925) (lf 9150593965840568942644) (lf 15637749925) (lf 15637749925)) (node (lf 6510223437) (lf 1103490770423824406) (lf 6510223437) (lf 6510223437)) (node (lf 3187075) (lf 1044939577489866778) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 819740897981153308) (lf 12013756563) (lf 12013756563)) (node (lf 3557187621) (lf 105559827677242) (lf 3557187621) (lf 3557187621)) (node (lf 1843417) (lf 1130511269750145062) (lf 1843417) (lf 1843417)) (node (lf 3473717) (lf 1071984267951456326) (lf 3473717) (lf 3473717))) (node (node (lf 711654513434574986) (lf 8264961092519480180776) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 34638576148527) (lf 9150593983432754987092) (lf 34638576148527) (lf 34638576148527)) (node (lf 127008828350631) (lf 1130522267282505802) (lf 127008828350631) (lf 127008828350631)) (lf 3187075))) (node (node (node (lf 1597575) (lf 100059450884103) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 11543543852) (lf 29140078370853) (lf 29140078370853)) (node (lf 129206509461699) (lf 1130488178260787212) (lf 129206509461699) (lf 129206509461699)) (node (lf 2007267) (lf 7674566187574735667212) (lf 2007267) (lf 2007267))) (node (node (lf 6346382602072256233604) (lf 15033491552) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 94569476931722) (lf 100062269489206) (lf 94569476931722) (lf 94569476931722)) (node (lf 1080987069898653840) (lf 1130507970409906202) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3260681) (lf 1044949473765752868) (lf 3260681) (lf 3260681))) (node (node (lf 12147925125) (lf 1116978477548388380) (lf 12147925125) (lf 12147925125)) (node (lf 34638307680279) (lf 14630469690) (lf 34638307680279) (lf 34638307680279)) (node (lf 12913153249393756454942) (lf 1130514568553513002) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260743)) (node (node (lf 87971467575444) (lf 7822338313941447966760) (lf 87971467575444) (lf 87971467575444)) (node (lf 12953567392) (lf 126458467762266) (lf 12953567392) (lf 12953567392)) (node (lf 136355549880488) (lf 134705745477726) (lf 136355549880488) (lf 136355549880488)) (lf 819740903148535836))) (node (node (node (lf 2483200005) (lf 12214255627) (lf 2483200005) (lf 2483200005)) (node (lf 810742502000967812) (lf 9150404814656219037748) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713566560397) (lf 1130525561656688652) (lf 112713566560397) (lf 112713566560397)) (node (lf 958565) (lf 6125039689778361270292) (lf 958565) (lf 958565))) (node (node (lf 1302667) (lf 6346436651858344083484) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 9150503894947532996662) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623764) (lf 1130511269347491872) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227927) (lf 1044953872214982698) (lf 3227927) (lf 3227927))) (node (node (lf 1499287) (lf 8486484144393913319452) (lf 1499287) (lf 1499287)) (node (lf 4362526761) (lf 8265096213702441074752) (lf 4362526761) (lf 4362526761)) (node (lf 1585320401054597152) (lf 1103500668712976446) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3473749)) (node (node (lf 10805829783) (lf 123156577386536) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021443) (lf 1117021358502264932) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906726061) (lf 7305586267904576503816) (lf 15906726061) (lf 15906726061)) (lf 819747500486737960))) (node (node (node (lf 319495) (lf 1138746) (lf 319495) (lf 319495)) (node (lf 1035920284480454790) (lf 9150449850652492824628) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7449731147) (lf 1130517865612050452) (lf 7449731147) (lf 7449731147)) (node (lf 8121147481) (lf 7305793441184017317910) (lf 8121147481) (lf 8121147481))) (node (node (lf 14026940557) (lf 8043555121041219354652) (lf 14026940557) (lf 14026940557)) (node (lf 105564660367504) (lf 9150593966940080570422) (lf 105564660367504) (lf 105564660367504)) (node (lf 14966907031) (lf 1130512369127571492) (lf 14966907031) (lf 14966907031)) (node (lf 3195173) (lf 7674737355146901635140) (lf 3195173) (lf 3195173))) (node (node (lf 118757323341960) (lf 774711498777133096) (lf 118757323341960) (lf 118757323341960)) (node (lf 94905178115550791936065562) (lf 8634031101774372962380) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15772475619) (lf 1103503967650562116) (lf 15772475619) (lf 15772475619)) (lf 3391851)) (node (node (lf 10625756967207516225552) (lf 819749694074175532) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15503777987) (lf 1130480481410842632) (lf 15503777987) (lf 15503777987)) (node (lf 1080995317913796814) (lf 7674701293364533772296) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 810742500255236140)))) (node (node (node (node (lf 286731) (lf 954862086109429812) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 105564659515436) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 1130514566271811592) (lf 58829979607107) (lf 58829979607107)) (node (lf 974965) (lf 6272568601973985820684) (lf 974965) (lf 974965))) (node (node (lf 1400971) (lf 14228217940) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 12080414772) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298487312) (lf 1130517865746268182) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3252619) (lf 1044949473094664218) (lf 3252619) (lf 3252619))) (node (node (lf 46731190509573) (lf 8043600157037493141532) (lf 46731190509573) (lf 46731190509573)) (node (lf 93091568025196665124454420) (lf 1116998268757737530) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711950553) (lf 1130517866820010022) (lf 16711950553) (lf 16711950553)) (node (lf 3277113) (lf 1044953874765119568) (lf 3277113) (lf 3277113))) (node (node (lf 981871590588432522) (lf 864783491727310888) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11732417495893667069982) (lf 14227898452) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9076870068535266394278) (lf 1103500669920936016) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3416479))) (node (node (node (lf 1335443) (lf 918834388870463542) (lf 1335443) (lf 1335443)) (node (lf 55528357404677) (lf 128654404042796) (lf 55528357404677) (lf 55528357404677)) (node (lf 8634004080183119200394) (lf 738667312957390860) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023651) (lf 7453250294686092181516) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980775231620) (lf 136348502524004) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1417261) (lf 7527136373262611120182) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 1130517866014703642) (lf 14698586323) (lf 14698586323)) (node (lf 3244301) (lf 7305793449980110340134) (lf 3244301) (lf 3244301))) (node (node (lf 117110136348821) (lf 8486367050803601473564) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841255) (lf 131948912345146) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321435) (lf 134705745051690) (lf 15101321435) (lf 15101321435)) (lf 3457353)) (node (node (lf 1302559) (lf 8855355982071061905448) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 136354072559706) (lf 13356277955) (lf 13356277955)) (node (lf 13355992209000575549482) (lf 138004683096174) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 954848892238331932))) (node (node (node (lf 10000343173) (lf 116557561364538) (lf 10000343173) (lf 10000343173)) (node (lf 30239724216359) (lf 1053941275965210676) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062963875027697860) (lf 1130485979774369812) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007253) (lf 7674737328758622568468) (lf 2007253) (lf 2007253))) (node (node (lf 1695903) (lf 7527028272577902870556) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 954863183272247350) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070630109380) (lf 1130525562998865952) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162395) (lf 7674728344649111994430) (lf 3162395) (lf 3162395))) (node (node (lf 10134659209) (lf 9150593952646429409308) (lf 10134659209) (lf 10134659209)) (node (lf 8120705077) (lf 119859653066816) (lf 8120705077) (lf 8120705077)) (node (lf 123709622460577) (lf 134705745215550) (lf 123709622460577) (lf 123709622460577)) (lf 3277151)) (node (node (lf 12819095707) (lf 9150638995239772962856) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 9150639029324633423974) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080994218401956012) (lf 6272586614173472079880) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 981877087072370728))) (node (node (node (lf 1368199) (lf 1053947875249963072) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 8855355988668131672116) (lf 1384489) (lf 1384489)) (node (lf 14027448523) (lf 1130534358286712852) (lf 14027448523) (lf 14027448523)) (node (lf 1121531563521933528) (lf 1044953870872805398) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1319057) (lf 6715425576528734748700) (lf 1319057) (lf 1319057)) (node (lf 131954281611408) (lf 1116992771199893558) (lf 131954281611408) (lf 131954281611408)) (node (lf 1108007568621060246) (lf 1103500666968145956) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3260711) (lf 7969930296323065118788) (lf 3260711) (lf 3260711))) (node (node (lf 50029859676187) (lf 810740295796162600) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124061) (lf 119860458373196) (lf 4094124061) (lf 4094124061)) (node (lf 15772442787) (lf 1103512763743715396) (lf 15772442787) (lf 15772442787)) (lf 3408241)) (node (node (lf 12953329823) (lf 100067101294636) (lf 12953329823) (lf 12953329823)) (node (lf 5973270597) (lf 1103466580228128776) (lf 5973270597) (lf 5973270597)) (node (lf 1974385) (lf 7969876220142187741192) (lf 1974385) (lf 1974385)) (lf 981879286095626284)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965375451188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 9150539918246993887276) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 1130525561388253192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007715) (lf 6125012663782550487052) (lf 1007715) (lf 1007715))) (node (node (lf 42334217805837) (lf 1053962166686400519) (lf 42334217805837) (lf 42334217805837)) (node (lf 32438747488291) (lf 128654940913716) (lf 32438747488291) (lf 32438747488291)) (node (lf 132506252353741) (lf 1130534358420930582) (lf 132506252353741) (lf 132506252353741)) (node (lf 3318163) (lf 7231979448788838760480) (lf 3318163) (lf 3318163))) (node (node (lf 10537312403) (lf 9150404801462079504412) (lf 10537312403) (lf 10537312403)) (node (lf 1098977826827436180) (lf 1080976068271767610) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765696389844703002650) (lf 134705745018918) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244351) (lf 1071984269562069086) (lf 3244351) (lf 3244351))) (node (node (lf 15944730714125) (lf 1053934678895444008) (lf 15944730714125) (lf 15944730714125)) (node (lf 12886466742) (lf 9150639019429028773972) (lf 12886466742) (lf 12886466742)) (node (lf 132506789404841) (lf 127557308473424) (lf 132506789404841) (lf 132506789404841)) (lf 3539325))) (node (node (node (lf 1089541) (lf 1008906381418037302) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 7527091336166825705524) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679437) (lf 1103486371706159116) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 1044942875085275148) (lf 2056403) (lf 2056403))) (node (node (lf 385035) (lf 1117019160754192486) (lf 385035) (lf 385035)) (node (lf 1351112876580175884) (lf 864791190724673590) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 1728707) (lf 138004279803930) (lf 1728707) (lf 1728707)) (node (lf 3211535) (lf 1044946175365038118) (lf 3211535) (lf 3211535))) (node (node (lf 10256632915856606773254) (lf 8265060165114212745244) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974220161190) (lf 15435874362) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967070927) (lf 1103489673596534846) (lf 14967070927) (lf 14967070927)) (lf 3260747)) (node (node (lf 6375612447) (lf 954855486690852904) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 126458870415456) (lf 13624729795) (lf 13624729795)) (node (lf 131407411765419) (lf 1044912088490803208) (lf 131407411765419) (lf 131407411765419)) (lf 1035913685531148316))) (node (node (node (lf 11074117765) (lf 9328951354) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 7527136372163099492404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062963875027648652) (lf 1130493676355878932) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7986798647) (lf 6125012669280108625942) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731789) (lf 8855193845887406506012) (lf 2214731789) (lf 2214731789)) (node (lf 16174653609) (lf 9150539923744552026166) (lf 16174653609) (lf 16174653609)) (node (lf 14564352199) (lf 1103473179177041956) (lf 14564352199) (lf 14564352199)) (node (lf 3391773) (lf 7674737351848366751806) (lf 3391773) (lf 3391773))) (node (node (lf 14563860617) (lf 10469802012) (lf 14563860617) (lf 14563860617)) (node (lf 1405189058061565992) (lf 12885721152) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1013431976446263456) (lf 1130534361105285182) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3490145)) (node (node (lf 14966841503) (lf 136350717116456) (lf 14966841503) (lf 14966841503)) (node (lf 954875284410613892) (lf 137999045009434) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856929839) (lf 1044925282630533128) (lf 62129856929839) (lf 62129856929839)) (lf 1053934681110429736))) (node (node (node (lf 2751602697) (lf 12886040640) (lf 2751602697) (lf 2751602697)) (node (lf 2751766537) (lf 8486457135990288580660) (lf 2751766537) (lf 2751766537)) (node (lf 13893198023) (lf 1130493676490096662) (lf 13893198023) (lf 13893198023)) (node (lf 1007707) (lf 7010483408616565243930) (lf 1007707) (lf 1007707))) (node (node (lf 1543675923) (lf 7822230220953321111580) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 126456051843126) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 127554355683364) (lf 1777753) (lf 1777753)) (node (lf 3195179) (lf 7674755370644922777670) (lf 3195179) (lf 3195179))) (node (node (lf 50031738740763) (lf 8264952085320225423400) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074925) (lf 1080976068271964236) (lf 4094074925) (lf 4094074925)) (node (lf 13134604253569890156580) (lf 1130517868967493702) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359091)) (node (node (lf 12953329821) (lf 94564711350316) (lf 12953329821) (lf 12953329821)) (node (lf 5973270537) (lf 1130493675550572552) (lf 5973270537) (lf 5973270537)) (node (lf 24696987728) (lf 1044943974328483848) (lf 24696987728) (lf 24696987728)) (lf 1116987274916986924)))) (node (node (node (node (lf 1335429) (lf 12080021511) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 119858310889516) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 1130534357481406472) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 6051252709085342334988) (lf 679987) (lf 679987))) (node (node (lf 112710479126669) (lf 123154631262304) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884478223274941366282) (lf 864791188308705334) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069898670284) (lf 1130494776270176282) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3383707) (lf 1044926384021225508) (lf 3383707) (lf 3383707))) (node (node (lf 117110136283283) (lf 954848888547131420) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309015) (lf 14227767354) (lf 4228309015) (lf 4228309015)) (node (lf 1126021967331803290) (lf 1130507971483648042) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3547567)) (node (node (lf 88521223397525) (lf 7822284270745919422504) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 8634085152666482901082) (lf 1581121) (lf 1581121)) (node (lf 1117024664621465768) (lf 1130525566756962392) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 756690508633669660))) (node (node (node (lf 4630585349) (lf 1080963975456096310) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 819754094939258932) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495239061920104516) (lf 1130511268005314572) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1728691) (lf 6125012668180596998164) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 1117024658312331376) (lf 1187979) (lf 1187979)) (node (lf 11611185293) (lf 7822338321638029361206) (lf 11611185293) (lf 11611185293)) (node (lf 48933972369477) (lf 1130494776672829472) (lf 48933972369477) (lf 48933972369477)) (node (lf 3326223) (lf 7231979454286396899370) (lf 3326223) (lf 3326223))) (node (node (lf 10256632915856606773254) (lf 112160655638556) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 16643981370) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332689952801) (lf 1130514569895690302) (lf 53332689952801) (lf 53332689952801)) (lf 3178833)) (node (node (lf 4228112407) (lf 119858042454056) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 136354475212896) (lf 15235375299) (lf 15235375299)) (node (lf 9224435015574619766954) (lf 7305577260705321746440) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 1116978478823964700))) (node (node (node (lf 13221798021) (lf 131950724382778) (lf 13221798021) (lf 13221798021)) (node (lf 100616656707747) (lf 864790091213045812) (lf 100616656707747) (lf 100616656707747)) (node (lf 6376005711) (lf 1130511268542185492) (lf 6376005711) (lf 6376005711)) (node (lf 2023655) (lf 1044923084546768918) (lf 2023655) (lf 2023655))) (node (node (lf 5436088337) (lf 6715389547731715719196) (lf 5436088337) (lf 5436088337)) (node (lf 12953395345) (lf 8634058111277509328950) (lf 12953395345) (lf 12953395345)) (node (lf 14967054487) (lf 1130507971080994852) (lf 14967054487) (lf 14967054487)) (node (lf 3211553) (lf 1044949475510583358) (lf 3211553) (lf 3211553))) (node (node (lf 14563942537) (lf 9150638988642703196188) (lf 14563942537) (lf 14563942537)) (node (lf 32439015923739) (lf 128655746220096) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181475939) (lf 936856482887630916) (lf 7181475939) (lf 7181475939)) (lf 3424613)) (node (node (lf 10625612834976808796176) (lf 7822230229749414133804) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 116561924366468) (lf 134704134053968) (lf 116561924366468) (lf 116561924366468)) (node (lf 132507192090831) (lf 1044926382142177288) (lf 132507192090831) (lf 132507192090831)) (lf 1116985074618007563))) (node (node (node (lf 756683911430455428) (lf 13691347020) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11342766217) (lf 9150566944242804670516) (lf 11342766217) (lf 11342766217)) (node (lf 16040714439) (lf 1103486372377247766) (lf 16040714439) (lf 16040714439)) (node (lf 208915397509180) (lf 7969741122048971030554) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 10403094675) (lf 8486313007608072929308) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 131953610063926) (lf 12282388643) (lf 12282388643)) (node (lf 8120967257) (lf 1130496976098770982) (lf 8120967257) (lf 8120967257)) (node (lf 3375405) (lf 7969930297422576746566) (lf 3375405) (lf 3375405))) (node (node (lf 85232590957989897477251082) (lf 819747495050919976) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 9150666036628746534988) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407277777095) (lf 134705745281094) (lf 131407277777095) (lf 131407277777095)) (lf 3424633)) (node (node (lf 12953329809) (lf 1116987273641410604) (lf 12953329809) (lf 12953329809)) (node (lf 5973352457) (lf 1130496974085505032) (lf 5973352457) (lf 5973352457)) (node (lf 132507192074449) (lf 1044953869933281288) (lf 132507192074449) (lf 132507192074449)) (lf 819754091852234759))))) (node (node (node (node (node (lf 286725) (lf 864790093561856052) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 8633941012189639344172) (lf 2617548835) (lf 2617548835)) (node (lf 58829040083011) (lf 1130511267736879112) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175177937) (lf 7010429357724455305228) (lf 16175177937) (lf 16175177937))) (node (node (lf 614411) (lf 1117009264881107028) (lf 614411) (lf 614411)) (node (lf 128104447385737) (lf 123157382692916) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965261) (lf 1130512368188047382) (lf 7583965261) (lf 7583965261)) (node (lf 3195139) (lf 1044942876024799258) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 7084369465202851627036) (lf 1220629) (lf 1220629)) (node (lf 4094074917) (lf 1035933474257109050) (lf 4094074917) (lf 4094074917)) (node (lf 2040025) (lf 1130512369261789222) (lf 2040025) (lf 2040025)) (node (lf 3522869) (lf 8191291228506517274698) (lf 3522869) (lf 3522869))) (node (node (lf 8043492070650799079562) (lf 819747497869492264) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576148511) (lf 123159530176596) (lf 34638576148511) (lf 34638576148511)) (node (lf 131407143297191) (lf 1130525565817438282) (lf 131407143297191) (lf 131407143297191)) (lf 3219847))) (node (node (node (lf 1204363) (lf 100064886734902) (lf 1204363) (lf 1204363)) (node (lf 55528357437477) (lf 8634112148975479734316) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314800843) (lf 1103469879031496716) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007251) (lf 1044923083875680268) (lf 2007251) (lf 2007251))) (node (node (lf 7526974222789667537028) (lf 15033524320) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 128654404575370) (lf 1035927976698921014) (lf 128654404575370) (lf 128654404575370)) (node (lf 1728595) (lf 1130511268944838682) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 1044928583178731558) (lf 3293449) (lf 3293449))) (node (node (lf 14295408773) (lf 10469457948) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 1080987063388209210) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913153249393756454942) (lf 1130517867088445482) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293511)) (node (node (lf 87971467575436) (lf 8043699242826365239336) (lf 87971467575436) (lf 87971467575436)) (node (lf 1597507) (lf 9150639022727563657306) (lf 1597507) (lf 1597507)) (node (lf 61030076801067) (lf 138004280361054) (lf 61030076801067) (lf 61030076801067)) (lf 819740903416971292))) (node (node (node (lf 4630683653) (lf 12214951990) (lf 4630683653) (lf 4630683653)) (node (lf 810742502202318980) (lf 100067638165556) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 130306155323589) (lf 134705744805900) (lf 130306155323589) (lf 130306155323589)) (node (lf 958549) (lf 7010483405318030360596) (lf 958549) (lf 958549))) (node (node (lf 1695883) (lf 6641584557038233780252) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 112162400469046) (lf 4228243499) (lf 4228243499)) (node (lf 12544308434414017740820) (lf 1130512368859136032) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3277079) (lf 1044957170749915178) (lf 3277079) (lf 3277079))) (node (node (lf 12282159251) (lf 8634058096983858167836) (lf 12282159251) (lf 12282159251)) (node (lf 8120705079) (lf 8486457142587358347328) (lf 8120705079) (lf 8120705079)) (node (lf 123710025179345) (lf 972881981371777086) (lf 123710025179345) (lf 123710025179345)) (lf 3490133)) (node (node (lf 12819112095) (lf 1116985074618499112) (lf 12819112095) (lf 12819112095)) (node (lf 5704884293) (lf 15704342628) (lf 5704884293) (lf 5704884293)) (node (lf 16175177933) (lf 7674521149379438624776) (lf 16175177933) (lf 16175177933)) (lf 92368305340456))) (node (node (node (lf 581639) (lf 918839886428602432) (lf 581639) (lf 581639)) (node (lf 8486322021408760414342) (lf 105565196386356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6375989319) (lf 1130525562193559572) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583256) (lf 7674728322658879438870) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805715081) (lf 774704904525938716) (lf 10805715081) (lf 10805715081)) (node (lf 131954281644200) (lf 123157516910646) (lf 131954281644200) (lf 131954281644200)) (node (lf 16577519767) (lf 1130514568150859812) (lf 16577519767) (lf 16577519767)) (node (lf 3162407) (lf 7969885260326791331908) (lf 3162407) (lf 3162407))) (node (node (lf 118757994446984) (lf 9150359772062875484200) (lf 118757994446984) (lf 118757994446984)) (node (lf 4362575931) (lf 8855392030659290234956) (lf 4362575931) (lf 4362575931)) (node (lf 15504007363) (lf 1130525565414785092) (lf 15504007363) (lf 15504007363)) (lf 3441003)) (node (node (lf 10625756967207516209168) (lf 7084369473998944649260) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15503843527) (lf 1103463281693196296) (lf 15503843527) (lf 15503843527)) (node (lf 131957436268750) (lf 1044939576281907208) (lf 131957436268750) (lf 131957436268750)) (lf 94567328596012)))) (node (node (node (node (lf 286739) (lf 954862086377865268) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 9150503889449974857772) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 1103496267042521096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 1044917586317459468) (lf 1007735) (lf 1007735))) (node (node (lf 1663115) (lf 1008926172627337306) (lf 1663115) (lf 1663115)) (node (lf 32438747504683) (lf 9150620987438333214772) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709085573325) (lf 1130525562327777302) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260675) (lf 8781623041275036631066) (lf 3260675) (lf 3260675))) (node (node (lf 46732801187861) (lf 819740900799725596) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 12885426234) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 1103500667102363686) (lf 1794139) (lf 1794139)) (node (lf 3309881) (lf 1044957173300052048) (lf 3309881) (lf 3309881))) (node (node (lf 1286173) (lf 981877083783774248) (lf 1286173) (lf 1286173)) (node (lf 11732412989545260630046) (lf 8634112170965712289876) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9076843046387410583718) (lf 1130522267685158992) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3441021))) (node (node (node (lf 1597587) (lf 954863185621057590) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 136350985551916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8634058124478226456714) (lf 1130493675819008012) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023635) (lf 7674611223571009454092) (lf 2023635) (lf 2023635))) (node (node (lf 253969) (lf 136348770959460) (lf 253969) (lf 253969)) (node (lf 33538124898341) (lf 7822284278442500816950) (lf 33538124898341) (lf 33538124898341)) (node (lf 14295916739) (lf 1130522264061280282) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 7674728331454972461094) (lf 3260685) (lf 3260685))) (node (node (lf 117110136283269) (lf 8633941003393546321948) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 136347495727162) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025195727) (lf 138004279935018) (lf 123710025195727) (lf 123710025195727)) (lf 3162443)) (node (node (lf 2214846491) (lf 9150503887250951602216) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 1117015860944076896) (lf 13624713411) (lf 13624713411)) (node (lf 13355992207350703931434) (lf 5460866824533992112136) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 981870490002604060))) (node (node (node (lf 11074084997) (lf 119856096297018) (lf 11074084997) (lf 11074084997)) (node (lf 56628540153895) (lf 1080962874132086836) (lf 56628540153895) (lf 56628540153895)) (node (lf 936861435992506508) (lf 1130488178797658132) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007221) (lf 1044949472692011028) (lf 2007221) (lf 2007221))) (node (node (lf 927828394321723526) (lf 8043537106642709839900) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 7449600047) (lf 8486457137089800208438) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070630109332) (lf 134705744969760) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3195163) (lf 7969876249829001691198) (lf 3195163) (lf 3195163))) (node (node (lf 14563860629) (lf 123155772080156) (lf 14563860629) (lf 14563860629)) (node (lf 8120606761) (lf 9150593972437638709312) (lf 8120606761) (lf 8120606761)) (node (lf 123709958062288) (lf 127556100513854) (lf 123709958062288) (lf 123709958062288)) (lf 3318163)) (node (node (lf 14966579355) (lf 128654135607336) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 136354877866086) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 7969687068957837836296) (lf 1957999) (lf 1957999)) (lf 1008898684836642856))) (node (node (node (lf 1630343) (lf 1116998269764829248) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 9150503893848021368884) (lf 2751782949) (lf 2751782949)) (node (lf 14027448519) (lf 1130488178931875862) (lf 14027448519) (lf 14027448519)) (node (lf 136905574121688) (lf 1071984264730230806) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 14027071633) (lf 810733698726395932) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 12214632502) (lf 1466419) (lf 1466419)) (node (lf 1108004269683425430) (lf 1103503965503078436) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3309863) (lf 1044949475913236548) (lf 3309863) (lf 3309863))) (node (node (lf 32437539397651) (lf 7084360464600666636328) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362575925) (lf 1008918473428697164) (lf 4362575925) (lf 4362575925)) (node (lf 55531981545509) (lf 1130534361507938372) (lf 55531981545509) (lf 55531981545509)) (lf 3441009)) (node (node (lf 15100813471) (lf 864785690750566444) (lf 15100813471) (lf 15100813471)) (node (lf 4765294601) (lf 1130488177992351752) (lf 4765294601) (lf 4765294601)) (node (lf 202317723713616) (lf 1044942874816839688) (lf 202317723713616) (lf 202317723713616)) (lf 1008900883859898412)))) (node (node (node (node (lf 1106053) (lf 1080962875676033076) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 116559775957036) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 134705744773128) (lf 113813212455107) (lf 113813212455107)) (node (lf 1007699) (lf 7010456379322219577356) (lf 1007699) (lf 1007699))) (node (node (lf 80999653353768227677749252) (lf 1053962168901124186) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831894059) (lf 9150666023434607001652) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085556881) (lf 1103469879971020826) (lf 123709085556881) (lf 123709085556881)) (node (lf 3416479) (lf 1044939577892519968) (lf 3416479) (lf 3416479))) (node (node (lf 12147925139) (lf 100066027552796) (lf 12147925139) (lf 12147925139)) (node (lf 134152566636692) (lf 13690830906) (lf 134152566636692) (lf 134152566636692)) (node (lf 122610245001371) (lf 138004279902246) (lf 122610245001371) (lf 122610245001371)) (lf 3277119)) (node (node (lf 18143888187405) (lf 1080956277062320168) (lf 18143888187405) (lf 18143888187405)) (node (lf 12886466718) (lf 9150666041026793046100) (lf 12886466718) (lf 12886466718)) (node (lf 136904835915945) (lf 138004280246352) (lf 136904835915945) (lf 136904835915945)) (lf 3383707))) (node (node (node (lf 872488965) (lf 100064887078966) (lf 872488965) (lf 872488965)) (node (lf 99517413531813) (lf 7822239241346715402292) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388921925) (lf 855760903269236748) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056371) (lf 1044949472155140108) (lf 2056371) (lf 2056371))) (node (node (lf 385055) (lf 15436144742) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 8486367065097252634678) (lf 11611234469) (lf 11611234469)) (node (lf 1728659) (lf 1130534358689366042) (lf 1728659) (lf 1728659)) (node (lf 3244303) (lf 1044949473899970598) (lf 3244303) (lf 3244303))) (node (node (lf 1252017190627065862) (lf 8486421093999130017820) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1107989974220161174) (lf 15704342586) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14967070879) (lf 1130511271360757822) (lf 14967070879) (lf 14967070879)) (lf 3342667)) (node (node (lf 2080595991) (lf 9150539916047970631720) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 128657893703776) (lf 14161600707) (lf 14161600707)) (node (lf 9224444023324234498250) (lf 5682263782215928414216) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 1053928084040663068))) (node (node (node (lf 13221601413) (lf 128649974464519) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 7822284277342989189172) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 1130494775867523092) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 7010456384819777716246) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 9150341751067296202780) (lf 5435957261) (lf 5435957261)) (node (lf 12953428113) (lf 116560447045686) (lf 12953428113) (lf 12953428113)) (node (lf 14564352151) (lf 1130494776941264932) (lf 14564352151) (lf 14564352151)) (node (lf 3490077) (lf 1044943977952362558) (lf 3490077) (lf 3490077))) (node (node (lf 10805747849) (lf 8634112140179386712092) (lf 10805747849) (lf 10805747849)) (node (lf 1405189058732671016) (lf 9150620994035402981440) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 123709555343520) (lf 1103490773510832196) (lf 123709555343520) (lf 123709555343520)) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 6715425585324827770924) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112163408068740) (lf 138001460928574) (lf 112163408068740) (lf 112163408068740)) (node (lf 61030076833871) (lf 7231871349203642138632) (lf 61030076833871) (lf 61030076833871)) (lf 1080956278874701864))) (node (node (node (lf 9740061023700435124228) (lf 954875280517398604) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1333088032240467976) (lf 8855392017465150701620) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14966972619) (lf 1103473178237517846) (lf 14966972619) (lf 14966972619)) (node (lf 1007675) (lf 7453205266386399789082) (lf 1007675) (lf 1007675))) (node (node (lf 1812111379) (lf 8043591149838238384156) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 9150639002936354357302) (lf 12282405043) (lf 12282405043)) (node (lf 6510288981) (lf 138004279885860) (lf 6510288981) (lf 6510288981)) (node (lf 3244331) (lf 8191264204709729747014) (lf 3244331) (lf 3244331))) (node (node (lf 50031738707987) (lf 810740298614734888) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094074909) (lf 13691027532) (lf 4094074909) (lf 4094074909)) (node (lf 1603345245796859940) (lf 1103500669249847366) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3424627)) (node (node (lf 15100813469) (lf 1035922479140782124) (lf 15100813469) (lf 15100813469)) (node (lf 5973352517) (lf 1103473177297993736) (lf 5973352517) (lf 5973352517)) (node (lf 132507192107241) (lf 1044946173351772168) (lf 132507192107241) (lf 132507192107241)) (lf 11543085063)))) (node (node (node (node (lf 1597573) (lf 12080701492) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 9150593961442522431532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206375243971) (lf 1130484879725854732) (lf 129206375243971) (lf 129206375243971)) (node (lf 111830139851395718072385586) (lf 6125039685380314759180) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 95118293049477) (lf 1053965467436007520) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884532267570048622602) (lf 918834384642457654) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1008921229322190992) (lf 765696606900404250) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178761) (lf 7231979450987862016036) (lf 3178761) (lf 3178761))) (node (node (lf 10537312389) (lf 981870486714007580) (lf 10537312389) (lf 10537312389)) (node (lf 3691307031) (lf 1008926169741606970) (lf 3691307031) (lf 3691307031)) (node (lf 1126020317460381850) (lf 1103489672254357546) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162439)) (node (node (lf 88521223397517) (lf 864783494143279144) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356260897) (lf 123159932829786) (lf 35738356260897) (lf 35738356260897)) (node (lf 131957033582760) (lf 134705745428568) (lf 131957033582760) (lf 131957033582760)) (lf 774704907143184412))) (node (node (node (lf 1409392645) (lf 1116992772206690358) (lf 1409392645) (lf 1409392645)) (node (lf 810742502202319010) (lf 8486322028001467220020) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1495239061920055308) (lf 1130512367516958732) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9224480056518695862450) (lf 7010456383720266088468) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187975) (lf 16107233392) (lf 1187975) (lf 1187975)) (node (lf 15906218149) (lf 8043699250522946633782) (lf 15906218149) (lf 15906218149)) (node (lf 46734814781461) (lf 1130496975696117792) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178773) (lf 8781505956480817807402) (lf 3178773) (lf 3178773))) (node (node (lf 12282159251) (lf 8486457122796149047324) (lf 12282159251) (lf 12282159251)) (node (lf 4362526773) (lf 7822338327135587500096) (lf 4362526773) (lf 4362526773)) (node (lf 53332287299617) (lf 1103496270666399806) (lf 53332287299617) (lf 53332287299617)) (lf 3375445)) (node (node (lf 6375596055) (lf 8634085125178692206632) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 1053968763756265572) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224444022773874507946) (lf 7674512142180183867400) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 10470121500))) (node (node (node (lf 7231862348606289805445) (lf 136348502523962) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875314855) (lf 8486367063997741006900) (lf 127005875314855) (lf 127005875314855)) (node (lf 7449747535) (lf 1103490770289606676) (lf 7449747535) (lf 7449747535)) (node (lf 16577781943) (lf 7010510428015306260502) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 774704901707366428) (lf 9731940489) (lf 9731940489)) (node (lf 16174817449) (lf 8855419040162426601526) (lf 16174817449) (lf 16174817449)) (node (lf 16577667271) (lf 1103489671851704356) (lf 16577667271) (lf 16577667271)) (node (lf 3244321) (lf 8781587032269226901566) (lf 3244321) (lf 3244321))) (node (node (lf 87970997764232) (lf 128653330300956) (lf 87970997764232) (lf 87970997764232)) (node (lf 94905178124558541550665770) (lf 9150666030031676768320) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6778806339) (lf 1130517868833275972) (lf 6778806339) (lf 6778806339)) (lf 3457381)) (node (node (lf 10625756950164884652048) (lf 810742497637990444) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630279) (lf 16443572347) (lf 1630279) (lf 1630279)) (node (lf 132507192058063) (lf 1044928581165465608) (lf 132507192058063) (lf 132507192058063)) (lf 1116985075893731368))) (node (node (node (lf 1138699) (lf 981901276328181844) (lf 1138699) (lf 1138699)) (node (lf 15637749927) (lf 119858847760436) (lf 15637749927) (lf 15637749927)) (node (lf 16040845519) (lf 1130507970141470742) (lf 16040845519) (lf 16040845519)) (node (lf 2056429) (lf 1044926383350136858) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 8633886960198017777692) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 136351656640566) (lf 12282388627) (lf 12282388627)) (node (lf 15101272277) (lf 1103486373450989606) (lf 15101272277) (lf 15101272277)) (node (lf 3457325) (lf 1044949476047454278) (lf 3457325) (lf 3457325))) (node (node (lf 85232590957989897410068490) (lf 7084369471799921393704) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244527) (lf 136353133035596) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407277777063) (lf 138004280164422) (lf 131407277777063) (lf 131407277777063)) (lf 3449251)) (node (node (lf 15100813457) (lf 11543199788) (lf 15100813457) (lf 15100813457)) (node (lf 1477229061658427460) (lf 855758703843328008) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 16175194345) (lf 1044957168468213768) (lf 16175194345) (lf 16175194345)) (lf 819754097288069172))))) (node (node (node (node (node (lf 548869) (lf 864790093830291508) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 8855301941074556616748) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 1103490769484300296) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175145169) (lf 5682272791614206427148) (lf 16175145169) (lf 16175145169))) (node (node (lf 1155211) (lf 1117009265149542484) (lf 1155211) (lf 1155211)) (node (lf 15637749897) (lf 1035926877187637300) (lf 15637749897) (lf 15637749897)) (node (lf 62128917192781) (lf 1130514567211335702) (lf 62128917192781) (lf 62128917192781)) (node (lf 3219847) (lf 7969885237237047148570) (lf 3219847) (lf 3219847))) (node (node (lf 46731190509587) (lf 7527091322972686172188) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074901) (lf 1053947873035026490) (lf 4094074901) (lf 4094074901)) (node (lf 15101272277) (lf 1130514568285077542) (lf 15101272277) (lf 15101272277)) (node (lf 3178809) (lf 1044953874362466378) (lf 3178809) (lf 3178809))) (node (node (lf 981871590655615114) (lf 9150404808059149271080) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 96111964126363120197550110) (lf 1080980466318475348) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 135805189808295) (lf 138004280197194) (lf 135805189808295) (lf 135805189808295)) (lf 3375485))) (node (node (node (lf 1335435) (lf 864791193073483830) (lf 1335435) (lf 1335435)) (node (lf 55528894308389) (lf 9150620983040286703660) (lf 55528894308389) (lf 55528894308389)) (node (lf 129207314768067) (lf 1130491476795719692) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007219) (lf 1044926382410612748) (lf 2007219) (lf 2007219))) (node (node (lf 7527046280383705464964) (lf 128652189450340) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1053936882281627786) (lf 1053942375476838454) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6107603027) (lf 1130512368456482842) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 7231979452087373643814) (lf 3178765) (lf 3178765))) (node (node (lf 14295670933) (lf 7822284264148849655836) (lf 14295670933) (lf 14295670933)) (node (lf 65425170161703) (lf 1117015860944044090) (lf 65425170161703) (lf 65425170161703)) (node (lf 1576312652513787934) (lf 1130522265135022122) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3342663)) (node (node (lf 86321998758028) (lf 8265060171711282511912) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033730115) (lf 128657491050586) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 1130534363252768862) (lf 61030076604459) (lf 61030076604459)) (lf 85771235573788))) (node (node (node (lf 4630814725) (lf 105562444922938) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 864790088797077556) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 138004279689228) (lf 114912724033677) (lf 114912724033677)) (node (lf 958517) (lf 7305793440084505690132) (lf 958517) (lf 958517))) (node (node (lf 1302663) (lf 6715371533333206204444) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 8043735279319965663286) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486509076) (lf 1130514567882424352) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3293463) (lf 1071984266072408106) (lf 3293463) (lf 3293463))) (node (node (lf 12282224791) (lf 9150566931048665137180) (lf 12282224791) (lf 12282224791)) (node (lf 8120623145) (lf 9150539929242110165056) (lf 8120623145) (lf 8120623145)) (node (lf 123710025179297) (lf 1130522266477199422) (lf 123710025179297) (lf 123710025179297)) (lf 3490139)) (node (node (lf 14966595743) (lf 11275108392) (lf 14966595743) (lf 14966595743)) (node (lf 6778626117) (lf 16107044964) (lf 6778626117) (lf 6778626117)) (node (lf 16175177901) (lf 1044917586049024008) (lf 16175177901) (lf 16175177901)) (lf 954855489308098600))) (node (node (node (lf 1122439) (lf 981890281211904064) (lf 1122439) (lf 1122439)) (node (lf 1035927981128999046) (lf 8265060178308352278580) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7449731143) (lf 134705744871444) (lf 7449731143) (lf 7449731143)) (node (lf 136905708437736) (lf 7674737329858134196246) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1187977) (lf 8633850931400998748188) (lf 1187977) (lf 1187977)) (node (lf 131952939434128) (lf 1035927976699265078) (lf 131952939434128) (lf 131952939434128)) (node (lf 1108007568621060294) (lf 1103496268921569316) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3211559) (lf 1044943978355015748) (lf 3211559) (lf 3211559))) (node (node (lf 118757994430600) (lf 94569274638376) (lf 118757994430600) (lf 118757994430600)) (node (lf 4094124085) (lf 9150539935839179931724) (lf 4094124085) (lf 4094124085)) (node (lf 15504007331) (lf 134705745264708) (lf 15504007331) (lf 15504007331)) (lf 3285391)) (node (node (lf 10805829789) (lf 819749696892747820) (lf 10805829789) (lf 10805829789)) (node (lf 1035941177349128326) (lf 1103464381204840456) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957436235982) (lf 7305793433487435923464) (lf 131957436235982) (lf 131957436235982)) (lf 981879282806915079)))) (node (node (node (node (lf 548883) (lf 981883684142137396) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 112161729380396) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 1130517864806744072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 5903651734897633214476) (lf 974947) (lf 974947))) (node (node (lf 1155085) (lf 119856096378970) (lf 1155085) (lf 1155085)) (node (lf 58827026571307) (lf 126455917625396) (lf 58827026571307) (lf 58827026571307)) (node (lf 132505178595533) (lf 134705744887830) (lf 132505178595533) (lf 132505178595533)) (node (lf 3285391) (lf 1071984264998666266) (lf 3285391) (lf 3285391))) (node (node (lf 46732801122309) (lf 8486322014807327686684) (lf 46732801122309) (lf 46732801122309)) (node (lf 134152566751396) (lf 954875276826345530) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232909905947) (lf 1130522264866586662) (lf 52232909905947) (lf 52232909905947)) (node (lf 3359035) (lf 1071984268622544976) (lf 3359035) (lf 3359035))) (node (node (lf 18143888236565) (lf 1008898681950650408) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372703) (lf 9150621005030519259220) (lf 106115691372703) (lf 106115691372703)) (node (lf 9076870067985174806694) (lf 1130525566220091472) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473789))) (node (node (node (lf 1597603) (lf 954863185889493046) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 819754092120686644) (lf 95119098552483) (lf 95119098552483)) (node (lf 8634058123378647646346) (lf 1130494775330652172) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023603) (lf 7231979437793722482700) (lf 2023603) (lf 2023603))) (node (node (lf 385041) (lf 1106020) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 8043645207327418089526) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 1130525562596212762) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 7674737338654227218470) (lf 3293453) (lf 3293453))) (node (node (lf 7822230220957683957892) (lf 9150449837458353291292) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 819258) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321423) (lf 1130534359763107882) (lf 15101321423) (lf 15101321423)) (lf 3195211)) (node (node (lf 2214846487) (lf 112161460944936) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 15033204832) (lf 14161584323) (lf 14161584323)) (node (lf 131407546245347) (lf 5682227753418909384712) (lf 131407546245347) (lf 131407546245347)) (lf 1008892087766876188))) (node (node (node (lf 13221568645) (lf 123151745236999) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 1116991671687921716) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062963875027697804) (lf 1130491477332590612) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147495) (lf 5903651740395191353366) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 8264898035527627112476) (lf 1187857) (lf 1187857)) (node (lf 12953428137) (lf 8634031089679745056822) (lf 12953428137) (lf 12953428137)) (node (lf 1098995421161226388) (lf 138004279853088) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244315) (lf 1044942878440718398) (lf 3244315) (lf 3244315))) (node (node (lf 10805764233) (lf 1053928081826021404) (lf 10805764233) (lf 10805764233)) (node (lf 8120705065) (lf 123158187999296) (lf 8120705065) (lf 8120705065)) (node (lf 123709958062240) (lf 138004280098878) (lf 123709958062240) (lf 123709958062240)) (lf 3408225)) (node (node (lf 12819095703) (lf 9150666016837537234984) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 136355146301546) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929895) (lf 1044919785072312328) (lf 62129856929895) (lf 62129856929895)) (lf 92368305684520))) (node (node (node (lf 1122313) (lf 1116998270033264704) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 112162266251316) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966989007) (lf 1130491477466808342) (lf 14966989007) (lf 14966989007)) (node (lf 2056315) (lf 6051252716781923729434) (lf 2056315) (lf 2056315))) (node (node (lf 1712273) (lf 7084360458003596869660) (lf 1712273) (lf 1712273)) (node (lf 3691421747) (lf 8634112154473037873206) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568620961942) (lf 1130525563267301412) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3408169) (lf 1044953873959813188) (lf 3408169) (lf 3408169))) (node (node (lf 50029725442067) (lf 7527082322370501181480) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362575917) (lf 9150593979034708475980) (lf 4362575917) (lf 4362575917)) (node (lf 1603345245797105732) (lf 1130514570432561222) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3457393)) (node (node (lf 123708011454623) (lf 954857684640153644) (lf 123708011454623) (lf 123708011454623)) (node (lf 5973352519) (lf 1130491476527284232) (lf 5973352519) (lf 5973352519)) (node (lf 24696987758) (lf 7674737322161552801800) (lf 24696987758) (lf 24696987758)) (lf 1080958477629521964)))) (node (node (node (node (lf 1138821) (lf 1116991672695062580) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 8265123224305089069100) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 138004279656456) (lf 120410416455883) (lf 120410416455883)) (node (lf 811091) (lf 7674539165976971395084) (lf 811091) (lf 811091))) (node (node (lf 81000833945388945089052676) (lf 14630838362) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831861283) (lf 131953475846196) (lf 58827831861283) (lf 58827831861283)) (node (lf 132505178579089) (lf 1130491477735243802) (lf 132505178579089) (lf 132505178579089)) (node (lf 3482023) (lf 1044942876427452448) (lf 3482023) (lf 3482023))) (node (node (lf 14295408787) (lf 864776894657544220) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 1080980466318344250) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868874) (lf 1130534359494672422) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3309887)) (node (node (lf 10478020867438799962132) (lf 1116985074618155048) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 105565935550622) (lf 131955623329876) (lf 105565935550622) (lf 105565935550622)) (node (lf 136905372803241) (lf 1103512764549021776) (lf 136905372803241) (lf 136905372803241)) (lf 100064886702087))) (node (node (node (lf 1409359877) (lf 1035927979182309430) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552453) (lf 8043600170231632674868) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535388921869) (lf 1130507969470382092) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 5903651739295679725588) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 15704612970) (lf 647215) (lf 647215)) (node (lf 11611234445) (lf 9150449851752004452406) (lf 11611234445) (lf 11611234445)) (node (lf 14698569923) (lf 1103472079396962336) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 1044953871946547238) (lf 3260687) (lf 3260687))) (node (node (lf 1252030384766599174) (lf 8633995046589074866204) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1107986125593821334) (lf 1117024657037197370) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1008928926708908190) (lf 1130512370872401982) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457357)) (node (node (lf 4228112411) (lf 8265123222106065813544) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 9150666047623862812768) (lf 15235342531) (lf 15235342531)) (node (lf 9224444023324234498218) (lf 5903624711100845686792) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 1080949681536499740))) (node (node (node (lf 11074183301) (lf 128651921014842) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952419553286) (lf 8043645206227906461748) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465227) (lf 1130496974890811412) (lf 5436465227) (lf 5436465227)) (node (lf 2040055) (lf 6272613643467817746454) (lf 2040055) (lf 2040055))) (node (node (lf 2214731785) (lf 92369446043676) (lf 2214731785) (lf 2214731785)) (node (lf 16174817453) (lf 981884781036519478) (lf 16174817453) (lf 16174817453)) (node (lf 14967054535) (lf 1130496975964553252) (lf 14967054535) (lf 14967054535)) (node (lf 3522845) (lf 8781541996272953114686) (lf 3522845) (lf 3522845))) (node (node (lf 14563942549) (lf 9150620974244193681436) (lf 14563942549) (lf 14563942549)) (node (lf 1405189058732654632) (lf 126456722931776) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1859683) (lf 1130512371275055172) (lf 1859683) (lf 1859683)) (lf 3375461)) (node (node (lf 1318945) (lf 7084360466799689891884) (lf 1318945) (lf 1318945)) (node (lf 116561454579844) (lf 134703462965318) (lf 116561454579844) (lf 116561454579844)) (node (lf 13503521126143398363182) (lf 7305658325498614562824) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1116985074618007559))) (node (node (node (lf 11342520453) (lf 981896878281670732) (lf 11342520453) (lf 11342520453)) (node (lf 11342766245) (lf 9150539922645040398388) (lf 11342766245) (lf 11342766245)) (node (lf 16040714443) (lf 1130494776001740822) (lf 16040714443) (lf 16040714443)) (node (lf 2056427) (lf 7969714100451206758426) (lf 2056427) (lf 2056427))) (node (node (lf 1812127763) (lf 8264952078723155656732) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 128655075131446) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 1103512761596231716) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260715) (lf 1044946177512521798) (lf 3260715) (lf 3260715))) (node (node (lf 85231410240267290920763402) (lf 9150395800859894513704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094009373) (lf 9150621000632472748108) (lf 4094009373) (lf 4094009373)) (node (lf 1892455) (lf 1130522267014070342) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 106113677893777) (lf 1053936877918699564) (lf 106113677893777) (lf 106113677893777)) (node (lf 5436383241) (lf 1130494775062216712) (lf 5436383241) (lf 5436383241)) (node (lf 132507192107217) (lf 7969930263337716285448) (lf 132507192107217) (lf 132507192107217)) (lf 11543830572)))) (node (node (node (node (lf 1204359) (lf 12080021515) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 129207314784459) (lf 1130485979237498892) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023669) (lf 7010483400919983849484) (lf 2023669) (lf 2023669))) (node (node (lf 112710479093893) (lf 1080987065200279648) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884532267569981440010) (lf 954863182198292534) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080978823360118928) (lf 1130496975293464602) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3211529) (lf 1044939578160955428) (lf 3211529) (lf 3211529))) (node (node (lf 12147990677) (lf 85768618328092) (lf 12147990677) (lf 12147990677)) (node (lf 7986405399) (lf 1053962166686400570) (lf 7986405399) (lf 7986405399)) (node (lf 9224371956382669815962) (lf 1130511270018580522) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211591)) (node (node (lf 86322065875085) (lf 9150449844055423057960) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592289) (lf 14630551642) (lf 4362592289) (lf 4362592289)) (node (lf 136355080093864) (lf 127557845344344) (lf 136355080093864) (lf 136355080093864)) (lf 810733703893778460))) (node (node (node (lf 2483134469) (lf 1116992772475125814) (lf 2483134469) (lf 2483134469)) (node (lf 774711505958748292) (lf 8633895980591412068404) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 114912724082885) (lf 1130514566540247052) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007157) (lf 7969687075554907602964) (lf 2007157) (lf 2007157))) (node (node (lf 1302673) (lf 16644104312) (lf 1302673) (lf 1302673)) (node (lf 15906218125) (lf 918834386253217846) (lf 15906218125) (lf 15906218125)) (node (lf 48933972254741) (lf 1130507970812559392) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162391) (lf 1044942877098541098) (lf 3162391) (lf 3162391))) (node (node (lf 12282224791) (lf 9150539909450900865052) (lf 12282224791) (lf 12282224791)) (node (lf 3691421737) (lf 8486421113790339317824) (lf 3691421737) (lf 3691421737)) (node (lf 1585320401457315920) (lf 1130517868430622782) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391829)) (node (node (lf 6375858207) (lf 8855446054063609479208) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 1080990361923141732) (lf 1613893) (lf 1613893)) (node (lf 16175177963) (lf 6272568599774962565128) (lf 16175177963) (lf 16175177963)) (lf 810740300963545128))) (node (node (node (lf 73735) (lf 136348770959418) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 8633941016587685855284) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 1130512368053829652) (lf 5302214727) (lf 5302214727)) (node (lf 2023607) (lf 7305766419586253045782) (lf 2023607) (lf 2023607))) (node (node (lf 10805715085) (lf 7084324429206577840156) (lf 10805715085) (lf 10805715085)) (node (lf 16174620817) (lf 119858981978166) (lf 16174620817) (lf 16174620817)) (node (lf 14564253847) (lf 1130511269615927332) (lf 14564253847) (lf 14564253847)) (node (lf 3277089) (lf 1044957172092092478) (lf 3277089) (lf 3277089))) (node (node (lf 972865490509791368) (lf 9150666010240467468316) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 94905178124558541550665754) (lf 131954281152576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778806307) (lf 972885279906660420) (lf 6778806307) (lf 6778806307)) (lf 3506533)) (node (node (lf 10625756967207516225564) (lf 9150395803058917769260) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12027736546106338197510) (lf 138004682154094) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411994831) (lf 7231979435594699227144) (lf 131407411994831) (lf 131407411994831)) (lf 11275395112))) (node (node (node (lf 106507) (lf 1008922874092453972) (lf 106507) (lf 106507)) (node (lf 128104447402121) (lf 1008905279289163828) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297862) (lf 1103489670912180246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007277) (lf 7969759136447480545306) (lf 2007277) (lf 2007277))) (node (node (lf 10403111059) (lf 9150395794262824747036) (lf 10403111059) (lf 10403111059)) (node (lf 819754100241744018) (lf 954868679756480570) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1777877) (lf 1130507971215212582) (lf 1777877) (lf 1777877)) (node (lf 3522861) (lf 1044953874094030918) (lf 3522861) (lf 3522861))) (node (node (lf 120407194837147) (lf 7527091329569755938856) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244511) (lf 1008922871475208276) (lf 35738356244511) (lf 35738356244511)) (node (lf 128108608413863) (lf 1130534361642156102) (lf 128108608413863) (lf 128108608413863)) (lf 3473785)) (node (node (lf 15101075617) (lf 7822284272944942678060) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 1103486371437723656) (lf 1663051) (lf 1663051)) (node (lf 16175194321) (lf 1071984263790706696) (lf 16175194321) (lf 16175194321)) (lf 819754091852234763))))))
set_option maxRecDepth 524288 in
private def p35801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34bc33e82c10416345c1618063005e034c7da807f0cf219dc06581d3039e10c46d38c931b123e9c07b851117bd3f4662482970da233440698fb500fe0aac33c8677056a0aa467c802b005e00fc3ba8cb50322025435386830d963f441ca80cb03a6073c2188da71926362407b851102f13f463ba8cf9052e1b44155839b189200fc66880d31f6a01fc65a8191012a1aa434386db03b53f0e14b80bf05aa0e5214bc6d1052d3ede33c86771eb6110c2208d7f1ada0fa46cc4f918f061c725efc17901721b34399c7850d651b460e28fb6852f0a5c7e58d2f010633447da8bdf017e030c0e981cf0396369c6498cb51f4e27c407b8f9101a6035c06d8c491836366402480a7086611042238d891ada14441d38179081a1b443b387329f23018404186770fd202e4146828f16691fa607b80610fd12f7e6688bdf1f213eee7dd86b89f233f2c69783991f220cbc68b82c30412018c18b8cd11f6a3f0c06783950736076c07386d918361a0c13886e504a13f0e7e58d2f052e3f3c1cc8f91065e345c161806319a23ed447180831f863f327e7c677010e02240d287b505221e9a7e6c395019a0e6c22a81db01723f167d686d89f873e4466880d301ae312460d8087009209140518fab8296068a7c8c399062e33447da88e30c6a18a46498061066e0e541cd8f9102661afc34186d917be076c06780d301ae312460d827b1e37012403d4bdf831a286465a89f1032203846244a198cf202240c349f19f5606440438c4891c718d4314806900d60cdc7d147f78d061a7403a47f581ee1fae05c87e98d6a1f9e34586c302691dd60e58f8e86b71d9c375431f826601d435f87830d390a5e18f829704d6288c31a86290c420e641ad830f0622015c11f820b1a2e0cdc138814b18350d6e135823d13c2089c67c431f8fea0d6a14bc31f06b60a5c1ca435b8cf21fac3f38fb91f9634bc33b86330c5202fc0e981cf039607146d38c93196a03dc4718774852f19e418f87eb06b6091465a8fcb1a5e27c433b8a19052a0a5c3f487e71f72020c1cc8fc5062e0cbc6d38d171f4e094437386e90d0e1a2c366872f0d6a02e406780cd0742334406980d701b63eac6248c1b1b3205e4024846b001e029c6c4843308190d6e4b386350c520e641ad8336863f0c7c1ca87f58cf219dc319862903a6073c0e58da7196a14443bacd890b533d6c278431f9f9634bc4fe867714560a5414b87f90fea1fdc4b38fb9010618d431482db0742334418f8399019a0c5c22a835b1a2e0cdc12882450dd232d434586b50172036c6cc8fc508d63f0c6d3435b84fa36aa18fca230cee28ac2ad89fd1f9634bc5ef866f03a6073c0e5838f1b4e324c65a89eb0a22143c1ad831f0b523c6c3ba87649f9719dc7e4c08b05493f16041806912ce0e6418b832f1a2e018c10482c304a21ba434586b51f720b6c1d08cd11f8a033422a846f01723f1e06d8d989f8b334404380891892069465a81910f393f0e2888d889f8311042164f9181e203dc7c84fbf80c204ca7dec309008608b27ddc2510d271a4c37647638f161d8a7d7c6ed01721a4c35c42458cf23eba11ec23d003609127dccfb519a206ac7dbc3a107293ed60d58679035a06bc65a8c931f6702247d74fb1841209427d7c0ff03153eb63c186b091c732d46688fab1f4e020433c86770a2228644f8829511c605e40d281a30d9a1b4402880a70d0e1a3c21986b30e66103405c83a701b635b42238d989f5706340c7819118d631247d4c05101453e9e33c867708ca11847d2cd7f1eb636227d1c0c707313e8605f83989f3f01ac7cec20b04c13e6e0338f969f3301ac10582628edf17bc34bc6970edd3e5e073807a9f2b013c03d4f93809e3cba7c8ccb51f1f19e47c6c08903153e2e1d58f3507ce11e42a64f898c6a18a419b47518cbe050c17d8334842f13ec2448750842b085410b863c9f0f14247b146998d321e027c2c64b0d013e0e03c81649f03050c19b4f7f8c9e19927bec171032d3dee33286411ef31a543bc4f7783e206a27bac11f1edf19347b7469b8d363dce3c3867a9ee31d3c29f4f6f85ea0c423c4c1d307291d3e3a786958d2a1e2433d4f6d9e9a00c27b5c12103453da632584a909fe04842664f67894e130a7b2c6570a0a3d8e32486688e831df43a04f618c92164432a86669ebf03ac17147758efa1dd2380c77d0e013d7617080cc8beb17d4340409b83ee026c0d247518cca14fc251c77b0efa1d4224dc49b0182128a214c3b308513d6e0468473076610c27acc64d061d3d5e1f78df29eab1d9c3624f53818a03240184f518c8615d47a7c67b0eb61df43c64f4d841e084431e4f4b8c123d2623e80cc9e8f18ac31b84ea9e8b1954335448b88ae122a336c6490cd915262a48f4388de12827a0c67716693cfe03380e7050201ea79ec067050a01ea277c115046600c2214c08d08e610a2274c4ef0c5a13a279dc46f094202fc29b4f39981614446094f3789d613a432d8f349e5302341d68f289e6b11b4799c06d07560f9a798c46d09413cbe03380e900f53cb60e3854908de14da795c06708da0f9a794c43f08d610a2793c7950f0d3c9610982a29e471de43acc78b0eb13c862e486809e3f18ec316825d066d3c7631d862d0392072c19a4f1b8ce2156c30e4f19895a12bc0184f17842609a2332c6410cc93c56242848916dd) (ReplayFast.packedGroup 6 0x32bc0e78c6d0356032c1c9867719360b7413b827b0bca32645f6800108d21a1a1b0d08306c141e61229078a107420c844867715ee42141bc86350c5209dc1995089a106421413b90878632326a842c6350cee32647ac8a9304522f12841c3790cee420c1bd8b5b0cf202248405083848a0de483c5081874607040f98186a0ff07040ce50798c6a18a433b833515ed0d861b486210c6a18a4337867706be0d8417982f1051a2bdc5498311061e41e48318245066941e631a862919460a045f69079072a073c13b8336a0fb0abc1408cda848b0724122419f811219e40cf507b811219e401a8037186e31640cfc0fb033e062283cc05f07360e8464b80d706a21c34385874d0ece1a9437580751f6200e464d8277193141de0f981a8a0eb0d7c34dc69b0e1d41ce337867aa0e319dc23885fb0bc941be64f85a719513ce679c8beca0db03dc820506b88e20332834c3f11a49419e23e8536a0cb0ea4009504388ca1184821500d81ba4032831c0fb0ee93ea605f80c31f5141868309063183a063c6115063832a06446265061989e325c0c98c26a0bf331c0d78c86a05b40b463681ad18dd41760d58cbd035a06bc64f824518f11cce05c87330de51bc63c186f0a0b719e433b8d231eb6348282cc6790cee10b4817843320af00d404b5055841215e412c505380c63ec412b85791a41414605c8fb91f61413e3bb86e8a09b04cc63c504b8dba1a863bb86a09ff319dc03e80810106326c67d81cb1ff1412681a904780c204d2822c6790cee118c23390439a0e3d6c682504180c23ed281ac0f101ee40d281fc57915e540f61488aa8a0771e5438750398af235f281bc3ad08a540d63ba8c9aa067032c1cc5031863a2bba817c6790cee02347ad842d187a11046b9502d835e06d464b502b8cee2bda814c6350c52071419b8398a04f341c2bc8d6ea04b1e14354502387e2342a810c6790cee326c65485791eb6329a793c61d0cf63c9c3b9501f9ae6138c6c7501d9e9e15c23c6c78d0cf5406e02980a2a0333eac8065017829e302a7dccfb90dd140560319000a0270f1c7a85011835a064405c8097201f1ac43c186a6a01b021c02480a29f57053c7d5500b8092012c0d350099a4a0fbc0a98d269f8311ac7e0500788c6119c6b7468b8d161ad405c500580c60194682500384060aa2800c20904a53f0604386790cee3f027ffcffd04a13eb67d686ea9ffb1bac07b8fac9ff70ea41ef4ff99f1e3fde01582a89feb169c1d485110825091604482449fe700d47f8c0d10d053fbe7ad8d789fdb03c407b8775193d3fae6538f5b19513fa603a800302653cf60268f3c9fcf03dc7da4fe58d161b0c0994fe383e628627efc08d08d603327edcfc301713ed67da80b89faf1ddc3614fd580d601ea7e1c6c31f731ddc35a4fb58d6e3eb67aa813299bf337c65781bd18d9337e0da81b9191931ae2d38c86937b02040418c9e8feb0184184835102661c1c360c7830d7d1a3e03087f48d0f018401c80d70d0701d405c8fad0d390a5e66f8bf307da338a000cf8900d6000404382970cf219dc7dc868307260e6416780cb03a6072c1308da7196a00bc2188d890a2226ea341cfb91f121b446688fb51faa33e418b832f192601847ed81330d7e1a0c34e868704f6306c01c80d700e91a1e14b82ab00023f5467c82b71a5e081c7c48fb9062e0cbc64980610da233447da8fdb02661afc34186e1137a1b0434386850106021c3478d99131e31ac01c8f2f183531ae33c867700260e942178d89074e0f546b649bd80660144116830918d5263e1038083088e11046b68d89008e0e9c009468f862e3e241978c9300c21b446688fb51fb604cc361868b0d6a3ee414b8001056e34bc04186770902036c347839b072a074c6d385511f4e14ec05c89bd052a263a347cf890da233447da832f19260c5c0308fdb02661afc34186d901b63f7c65a80011f863f540358fd71ada0154362868f0e4618d4310830f0cf2078c0ed85390a7a14ec0c6818f1b42369c63584c903a614dc23c8475025e11546bf8d8900560ea41318fe18aee0f7a7efc1cb14320e540c68fdd8736076a7edc0f101ee1dd465a4fd79e360fdc60d4fb99faa3e240358cf900023f0c13582731e36306a7c4cfd519f2345c1368fb91faa33e468b820500c600040438fc3052e0adc697808305863e247eb8399062e0944374877711c61ad4066845501713f5e14b8001056e34bc161808300c6074c0e78da719263e9c05c86b50d161ba418e8fb09f130a5c00086d119a23f0c06b80db1836366403380491fae073c7c483931fb30b3c03d4fd7872a0b3c7974fd580020aec14b4fd387360c5c1c94fd184d6098418b813297bf052c63547e9836a04ca0cec19d14311b963c186e480031fa406180008fd3312414b86d119a2034c03f867d1fa234bc1608bdf0002031c0e981cf0396369c6498cb5034a064407b80611f4e3ed433b87e901720b0c68b827704c20c5c09986c10d0e1b340bb829512b9000614b86d119a231241558399072a0c5c1cd8001031a064450c8cb48003034c7da807f03b61b6436d86830d0e1afc35480950002000c01e8035026631ac60d814b19252f7e33e82971fa20b046978c490da233440698fb500fe3f0c010802b04161dd468b8cb500c60b0c0c88fcd18920a5c3688cd100561dd465a81911fa2)) (q (ReplayFast.packedGroup 6 0x34a469690d521b3181c69290d78aa214ec57250d5a15606ac06580bf0cee0b9c2f282bb1a5e30c4234807f01720e2c35b87670e29434e65e90ab1971434605f80d701a2036465c8ccf184e332415d860705cd4316164824902d242540e681ab0196017c85f87670e2a0e2a125c1ab0186017c33c824aa18709240b49095038207340e581ab0196030c02f8679197e336c06b90ab1a3642fc3b386c50dbe092e09981db01e2430a124c169212a07040e681cb0356032c061805f0cf219dc1248325218a32fc6a4826b04de092c12680d719b6353c8558d1b010643441cd90d30bca354c23485a7017234ec35a8f5b08621ddc69b83a50e420f7a869c5fd0c0e354c69f84691f8b14ec05c8fc503c543468558d1b019602fc06186790cfa19dc17590970bfa181c6a985a71a76433e2169037086109261228bd5183e00d40e68c8d218e072c63e82c9038231bc06b81ab00be432c05c86b30f0a1a1435887830db21a743538169212a02fc061867900ea09ac1248405031206340ed80950736433615582e2880b09140e08c6f0196030c33c8677005a03c407d84310026312c6438405032a025a5eac245039a323486381cb18fa0b240e08c6f01ae06ac02f90cb01721ac43c186d90d3a067c625803700ea09ac1378c7317aa406a865c08300fe31e4864d0b5183d431e33c867708c211946438f5b190943160e081cb0186017c33c8677064a41ec65f80d700ea1a7434f87830f0a1ac435f86a9218202cc1618d1b211642d415482ab186e00ac04a90c3831a0622860c1cb0356017c8608c5901e604d2860c1cb038232fc06b81cd1a9206ac06580c300be19e40cf80fb186e062403f818d0172118422d846520b234ea5eac18d038209140d58c7318de3f745ea50bf8586082404186770d6e1bac05c82590aee17542f48fa71b4d3f5e07b81b501060d641928177214e3f5c36750bd8df62c1a85dc5fd0bc142e633b87130e2e1ddc3a686e90d72096485bc0b90aee11a42f48fa6a157083485547278e321c9a85ac0870cee0adc15250b38bfa1792858d00f017141fe06b80d1197641fc61750af81ea03cc64d824518ed42b604586f8a15719dc04582b5054d412e82581da86c318c4314867706c1314e1ac8176983b00d401b8c5320363072854c0bf05c51a8635086aaa14f03dc09950a586b20a622eec5dd0c6218a433e90a4830f022433c82e3017e03840c390a19f1e03ec0d450959456091454886350c52425485050a58b1211b430450a38cfa19dc15482c08df319dc37c50a1952228ac0378cad848a18d4314815d20c60cd2626c05f01ae06bc0ed813316b33f5c36e4a2b96b23134515826b195a3e5e033804b1f2d32b65488a2b04d618a43198bed195a42841c786d111c609cc1388c99193632cc105832f04c615fc653816509e219e4281853708de0fc465550a1952218d43148335195a2d648398c4ca12318d43148332995b32b45488a2b04d642441ca80c7017e073c175826b0c6a18a419b8273193232cc105860704c632ac2bf909d87e2329a848cb59189a2a4431a8629029a0cd2656ca2b04d632b484e909105d5427e3a686aea13b32b433b80ef01d632ac64b85550a7a2ed284dcc99212f038415d82e2a1230fec659860719552d660828a2b152242441a4834d16b2425c0d18309193219dc80d9099a0c2257280dc08701c20aec80d50978c6a18a40a890958da20cd25acc1050c4218a433b8633099a19a45c98b59021a256c0f981a2a123041431a862106224242849c1ff0aa9424633b8a928df3084c15446918df2004c3a68690a11f18a4319908989e205442735083803201240d48188a1030de41d1507982aa0e8a839c14907453d9e2ff85e48d331a643a24bd5817e07045ea82e295232a448154bd5857606a25e9c57f04cd2a46515867715220d1c5e74a918c4218a428286688ef71df43bd4a5f9946091463e4a2b8cee0a344e6473f8f161cfa3c3c4311a751cf61548d1a8e1f0cd437dc39b0df63d02181c0630cee3ec41289003193d0a3614683030c6a18a433b8a2b059e0e4c1ca81cb039e1cf419b43039e8218d4314830319461c3c16786fb06661cf613e8cb28e1f19dc51546fb8cee40ac1bd8b5a860709140448679210219dc5ad86350c520cd47a0867706060dec57b43038c6a18a419a8f4118fa1bec18182831a9d0c0e33c867715b62f541b286210c6a18a4337830f19b628fc184830306960d7c57a870f0cd214243ca84f3159e1cf47b346fb8c4218d43148677063a0cf41a28cff04ee09f41878a9086c3162c2c6847b0bc90a367a086210c6a0d8438787950df60a343c390630622022433c81cb030e418c1b486d10352023c33b8a93178a08a4159478786c21c3c3ca878706d22f4c839428d851a420c83c8ca2851b420c18b828d048a421463e908f2112297a847c317210a091418e8c7ca11b34ec2318d52a117022433b82a494bf0c5c8428cff14be09dc66d4a5f848a0c5c8428089055619dc52f8f8f03820a9468d82af186e09ec0cf815c94bf18d4310821f061e0c5c84286290cee03ec62c830914be0d1413e8a918cce2a42844c317210a02241558677063a0e8c67f81c104ee06741528cdb186e0abc68d508583960e62146c31721060aac6518fcb0732327c4de81cf051a31b418e8ca3062e0e640e28c9703a6) (ReplayFast.packedGroup 6 0x2fc33b8209058602e418f825904d615dc17185e905560a6c14c90bf0baa0d640e98d52852f035c0d580bf00be101404090a70d7e1b143c187670d3a1adc37586f70e4609ac13790b505c60bac84b82ab19ae33d410482c30bfa0a6c05c82590baa33e2125c39b03ae002c0d2824b080a02040eb800b034a017c0d58405214e1afc3c1869d0d8a1d9c375872304de09ac36187770d9e03dc0c6829702f2144485a909719de335c0e98fd719b51c8e06b81ab0196017c33b831f00ea0b0c165800504aa42d42bb85e91a5d101606b800b03560e0418f82c3216a327a1c0c00b04d609bc84d42978356017c14b87670d8a04e214bc1d701ae1a8c14b86eb0d6e075c00581a501ae06ac06580c300be19e433b803b07023d6c2168fc1088602846ab8d5d054a116468f82c301710e0601c800519ca0e0413590968703035c0d580cb00be19dc18f825505920b2c2bb8d3b0bd23e2214bc00b034a017c037807504d609bc14b909719c90a5e06580c30cf219dc7ad842d0886425c14b424b83ae002c0d2818d01ae04c40d5805f0cf219dc64d808101ee429c36286c30ece1ddc35b86cf02ee05e41258d071eb63f048118d04849702040d586350c52144468881d3067633fc37d837d081202e2005c0cb018619e433b81cd001610141c0824b20fe344486c90c119f6422c15482ab005600bc0c48431031a341c04290d5216a1d9c61786ad0129092e0e68245019619dc856824b20f640f4391507b8cf218a433b8633010602142d48d228e4742b40e081cd039609140d5805f0e46346c65e80d720f6436c05c507ba15a032c31486770c660b348768d2e8e4742dc1c08405039606ac02f8723000641ec09982c51fb51c8e85b8381080a072c0d580cb018e030c02f86790cee43ac0c4802b005a03c421881330d7e1b143c187670d3a1adc3918075017209ac16282c704c634ec6a985770b0a3fec69b50b781a242da875c1cd039609140d580cb00be18a433b863321d642dc86d80b9058a0b1c6a990ed8bd2161427850db8702101486d86b6a16f05a484a81c1019619dc06b80d91992309c7e090b7198d43ae0c68169212a07040e581ab00be034487582ab051e02e435887830d3a01d413583a3030d43ae0688381080a06ac02f80950d5643a63bb86c30271092e8568381080a07040e681cb0356017c6a48ccb1a52035c04182c521d202e435886b50f061ddc36c86c3073e092a874c1cd0196030c33c867721ca439e6c28f5b086235e41d683ed1ac90e0620281cd03960e0418d8d48a1cb032c33b845f08c635e46d38fe18b0a17a21c0c00b0382072c0d580cb0186017c33c86771fc241fc67f8cbb208643648608cfb21160aa4155802b005e0624218818d1a0e02141c087850d520254871d0b5185d0e0635986db01720e040ed50c18016410c0e58cff20fe05a484a81ab0196017c33b8083058a02e435a87770e42430468385a71a2e17a42bb8ffb1a0a15ec68a50d9806a00dc617819f18a9430600580cb018619e433b8f5b086234141d683ed1a05410e33c867720853f8606586771fc240f623484651f4e40f42f44fe1a15a10140e58fe10e3a1c8439187830eee1d9c35386b50d8a436468d90c1058e354c1238d4ea1bb0b3469750d98636101285bc5a71ece33427f0c317080a072c02f90b706363f82865c0cb018601bc33c867719ca3d6c21883ad052d3f8606580c7018619e433b8d3b1eb610c469b802f074a3f8413450b7a15a10140b49095039642dc2d390c38636346a85bc317080a072c02f90b72186432c2bb8ffb21b2161418d8d36a1b30c6c6a950cb8196031c33b82690bd2082c67c50c3810a42b420281c1039606ac0658677219617a404290ad00be15dc7fd85851a6e33148618d20a197354c6688d2f21870b1434350b7818e017c13582670aee3fec81e8d7f0afe36aa81ec585048e35f2202c00b02d242541228c77215a31e48018c870b4e101464950038196030c33c86771eb610c46428bd5875a0fb46404405848e3242124c39b05d5091e06586770afa17a2005c169212a07040e681cb048a06ac061805f0cf218d43148247067609240058c6f18fa323406b82c9218e432c5ea80b9183e1ac435986b5006a1e0c3c287770d4e1a14374900304de31cc8558c79041210140c4818d207a0252801c0c30cee3ec4128900318f13eb606186771f6209448018cbc863f017c7f4874d0dda09440068005063d002e12481cd0356030c02f8677218643741648fad00163fa43a686ed1f6209448018d289fd3017c35286c71fd13eb686190dd059209240e081ab00be035c0688c27033e42d46278cbd01e63eb47d8400ba186437416482490356032c02f867721b21d9c35b86eb04a2095c00590b6a1c311a47d350df9f72095a86ec2490396070402f907b197e035c03a86a321b71d9c86a50d1999e17f466850c58cf22b7a861c05f038209ac13790d102d2425406581ab039a092412281cb0c6a18a4123833b017e430c17590c5217e1d9c86cc24921a9435e6638f5b1989435636281ab00be04e2862d0d3218a42ac69490d91a5943166778cf50c0e435c67450c3838209ac13790d1049209140e586350c52091c19d81cd0356032c061805f0cee0e6c86182c9218a434c86a8cd719de42d41548c2d040642e603f90b9071543560e081cd2156))) (q (q (ReplayFast.packedGroup 6 0x1c4c1c5435b852e09c4005835b19460a5c09886350c5226927fec5a71a350d6e098824b206a1ccc14b800b019619dc8148c9704e20d6c7fe82c3059632f46688fcb05ae17927fec00b192e0c747fe4fff855232f21c0c24b0262002c1c090351ffe328c8148c96a06b071c0e98cbe9fff0a5c138813104960e04399839b052e18d4314835b134b0cec18e873d0356017c7ff80cb018619e433e867705860b2c68d8d5305520a9485a85e5005e30dc2ff82d3086234fc2278d3b086e25fa1adc0f7052e092c09880cb00be19e433e867720520e4c18b835b198e14447fe82c3059632f46688fcb216a179461385ff05a63324227843713493ff602f81ab1ffa3eb21adc1ab0196030c33c8677086200bc154813b197a1b14161835b1f611cce6a4902919950e061cd8297049604c400586350c520de4192833b218a0e042d490350e660c9455480810592030c02f867706b205c469482a9054a42d410182ab188609440688035012a427c376473381020b240d580bf00be09ac1378cef1b4a0b8c17590ab212e17f415586071a52310c6d38d8f04120d64068845d0e660a6281ac081064a0b240d580bf00be071c85386c50ece1bac37b8fad04d609bc86982e3204308241ac8ff985560a62421c7770d86429a2d4ccaf038e325a1c0c6fb064a43141648379073604c4005852103aa16a442185210262002c0d5805f0cf218a433e86770c6613ac2788f5b195211842038ac51ff202e482086b5001a1ddc374825104b20e042bb84511e6a113a7fcc6770cf23d6c00580cb017e034406c8c23195642d42a5906f094217fc65a45a986f204c4005852103aa4314554817103ce245214bc24b0262002c33c86350c5219dc3198c9b197640a40e3833b19fe344414b87230a2216a468347238cf243141bd8b228ba319e45a54297849632ec098902919fe002c64d829719f60d640f58b0c852f092c65d81c71a2204c48148cff0c6a18a419d800b1936032c06186790cee0aa401784311a0e144418d8ade8497002c0d580cb0186017c33c867703ae035c125829703a6174464d8ff91a22410c391831707262b7468b9021059e40d467d82a9216a42ac0178c2f034a3354218819104e6341c28888cca06b3fe416380b90d6a1ddc3619048a043410c0d580c30cee0a9467d82c70d1d2b7606586770bca17f468a472384960a5c2e881d31a22410c81a8ff90016326c06b81ab0196017c33b90a7189a1afc36281910f061d9c61786d90d6e42d40f180b919f614ec1638d0b1ece345a2eac2ab1f51174618e80d7001606ac2e885d5193242ac64f82c304e20c7a2e8c1ab01ae017c07b90a7189a1afc36281910f061d9c34e86eb0ba21b7e02f826f0d5b00e403a45d181ae06ac2e88c2d215609c461882c3063d17461388722852f092c00586df052e328c07b8c4d031a415a14bc1ab0dbe1ab412580d70186017c33b82c9063e09ac1378297054a174407b90a7189a1b0c0c681910eee1c4c1c383591862406c66b45d1801619dc06182a5137a06ac05f805f212a32cc64f82e70412181c2fe8cab196a11742d380b920421ad48278258852f1ab40d586df01ae0b2418f826f026218d4314833b0496075c00580cb0cf218c433b85d1212a326485582bb193e069414b82d70bca32d483785a71eb640842c78af28ba306ac06b82c9063e09bc065805f0cf219dc04080f7214e313436286c3031a1d9c3bb82970d6e1c4c16b80b9070e17941ac8171207a2b6c2e88adc8d5b1b7c005824b0356017c64d8cff214e1ab43618c2f0eee1c4c85a8cfb058a3fa61ac83868dbf0c747f446ad8016326c040824b01ae06ac061805f0cee06440ed90b70dbe0d643b38cfb0d5a0a941558035012942de07b8081217e05da125c39b04960c5c1c990b7064a430482b473d818619dc10182090e79415e0eb81310016075486c8d3f20ae34d41f683f921a943661f883fb21ab34dc26b8d46a0af002c65180f70102035c0d580cb017e017c09a86bf0f061a9c36c90d503ba14e424e8433088e415c61b50d5817e030c0c7819118b230dc02890cf888e0292860c00b062e0e4c1928ca301ee035c0d5805f031a43040ee87e70db943060eb800b034a0c5c1c983250262075406580bf0a7243046a384d71a6e0fb41f88d351a7e111c24e50c18a72032c05f853d1a7e0fe424e84471a6942fe3f386cea16f0e6c125831707263fa618d8cfe84970e6c06b800b0356017c12582971936429c35f87830d4e1a747f48cd520ff00e413980749fd3035c02f8fe900ea00d480d8c2e9fd3002c64d80810736035c05f826b20360b8c61782ab080b00d483f429781ae002c0d580cb017e030c33c867d0cee0a5c20290950baa32648558c9f05860c7c13582eb1966181c2fe8cb5219e41ba2eac0d7001606ac065805f0cee09bc102831f1fd20b2c3a68cb50dda42da202c05f0356429c36287670dd61afc3c1869d0d4e0a5c06b80cb0cee10142ea831f00ea0b2c0028039207a42de12a909b8aee17a22eac0d7017e017c135826f05c60bac155909b0baa0b2c81e85fd1a5a42ac67a509b8102030c33b8203000a0aa4618907f832202522eac6b7010206ac05c86eb019619e433b82590aee17a481e85d5174e2cd483dc17112b940f669790ab19f1101602f81ab214e1b143b386f70dd61adc04080d70196) (ReplayFast.packedGroup 6 0x3f8633b8fe0a0930b141ac800f002205f4205829ea00f03dc18d81328653118c1944fff8196030c33c867721cd0ca633c8677209211a47ff432386520c8c7934fff88ce071c7f747879eb6361214dc071215a346c00589bd0196030c02f86790cee00e4103801305360e942d387869fd7401c6bf845f1b112b766a481d118f90a5e35880b884973f0469d407195ba092c03882971f4f0e2c6d2424b9f4e032c33b80710bd215dc12581c3001606ac061805f0cf242cc7ff8c9701ae3fac82c82a9005e080c2188fad010a32a282cc9bd193e08247d64feb8cf219dc23084651fd53ffe8598fa7019619dc03885e90aee179412581c30356017c33c808120b23ffc84b8fad08c2119486b509781b217fc6644fff818619dc10182091ffd1fde3fb86b0a0b3035c04090b31f4e032c33b80710bd215dc2f281ab00be41641028fad08b60e2c2ff8d94a0b3425c82c50b3a0b209bc0058071213e092c0e185cd019619dc2f2909721a1427e1c58cb2a12f01c412581c3052e032c33b85e50bd219e43188629071617fc2c68cf50aa236547ad90ab0a76361c696851106b22c7282cc0710496073c6b64fa780e2092c0e78add059235b61c58d4e95bb2b7403849a5832214ec46740718496073c0388327864e0b2c1668cfe864f345c1648d5280e3269412581c3039e0a5c00581ab0186017c33b80711a2e32d46688d531b4e3e9c04080b90d621e0c34e83271a5e0aa410686df19f10c9e0058cb5010206ac02f8fa701721acc3c286f30d9a032c05f80c30cf219dc1ac820905320aac4f8817b0a2236247ad84311afe0eb41f68d6c80e3269412581cf052e002c33c867700e234446a48caf064e34a41ac905908c6119c7f7cfef1b0941661938d290412002c65780810356032c061805f0cf219dc05c86b30f0a1bcc14f85a721cd0c9e0058caf010206ac06580c70186017c33c8677055200bc101820d086233bc6c2826f08c63eb42bb857907ce35e2038c469134a002c06580c30cf219dc038909519360c9c8378f5b0862329c814c3ad080b0fb46524327801606ac06580c70186017c33b82a9216a42ac01782031846326403f826f1f5a15dc2bc83e7194d01c623489a50496070c0d5805f010202e435887830d3a01c41938cbb0dbe434a193c469134a06ac02f8081017201c419386b70ece1d2c35887830d4e030c33b90290a22348c15290b50556101461f5029835614a2800cd071a07144429446af8cf2348c2888ba2864f032c06186790cee0ffc218802f075a0aa468f83ed20b501c623489a50356017c04080b90d6e1d9c38a86b50eee1ba435887830d4e092c0e181cf0196030c33c86310c5219dc1938f5b085a10c42c784330d5e0eb42408fc12052340c0388c3d03224162681c0811a0630bc01d8191012d01c6040805f0af2400403883ed202230ea814ccc520070fb466146af8cf219dc12581cf038611a40d5805f010202e435b87670e2a0c9c7ad86af19920fc466246af852e092c0e185510cee030c33c80cb039e11a40d5805f010202e435b87670e2a0c9c7ad86b10f061a9c357835907122ccc59481d90a7641642bc8d0a8d5f34fc1cec3f11a6d0c9e0d586790cee0e0419386af1a750c9e33c866f0cee0d641c48b23071a2cd41ce85110a1e16946838bd906430c9c1908f26870319e433b8381197d3ebe2d38b1e934b092c0e181cf052e002c33c867701ae034406c8c97197e332c6688c27199242d47e08cbd0703331c1ac85a70a222c7a125c2970496002c0d580c300be19dc6368c77191a02041c090c7134a31e4154802f041a31cc1378faf19260b2c8018fad01a24322801c0cb018e15dc2bc83e719093ebe125800b18da0a5c64680c3019619e433b89a518f20aa40178431190e144463b820d18e609bc15290c7070202040d5805f0bd217942bb90031f5a0b2463e90290bfe0b4c6378c8b0aa214ec4db4fad9f5e094a4d2c24b134a3eb4649500381b217fc6454fad871632424d2c24b052e32340058c6d0cf219dc8018c870d5f14441adc5a7174d0a5e125800b0c6a18a40e981d1067631f46368c77052e09bc63990ab18f20d641ad824d15510d6e12581d118ee0a5c648838b001631b40e98c7d04de31cc8558c7906b20e0404082c9038e31bc06b81ab00be1abc1ad8b328d5f324c33c86310c5219dc14f8b310de6163c3c28f5b0d66321c23180b88717032c33b90b286b719e431886290cee324c2c785a71eb6321a14bc24b03a2074c63e81c718de0e7c12581d118ee0e040058c6d0102074c63e82c9038e31bc06b81ab0196017c33c867706b6094c2bb85e9192615e46428f5b190e118c05c86b10d661e0c3c286a70de60a5c63c83590b4e0a7a1c0c0c30cee080c10482a918f10d6e0e8824b001631b463b81d318fa0b240d586ed0e9a1ba43bb87130d5e0a5c63c835907110a5e00581d118da02040e38c6f01ae030c33b82a5216a0aac2028c1e849706ac02f86350c5204c4125829707020d6c1bc82c9064a0cec13889a5212e03441c581c71f5a309c37490b50eee32f43898fe887170de4098800b03aa0c9416480c300be19dc55483590716094410182050552335c618901b03d22ae21c5c1ab0715425e1928271059206ac18f50498cf219dc231846721ad410e1ac8aa8934b0b2400581ab01860c0c1c5c6e90eee)) (q (ReplayFast.packedGroup 6 0x5b62ea8679200605b4591900302da3fd412481ab00be0a6c5ea81d3216e31f25ead0031fea431c860800b00e242b44de81ab00be2f5487a80b897ab0a6c80190d701ee2f5214dd0031fea43040b7829b03a643d483f50039fea433a0b6c16d1fea092486390c1001601c485689bd0356017c87e90ff017243ec80150ff9fea09240058071215a26f40d580cb017e1ac435987830f0a1b64366817901ee31f463781d3191a077429c853b191612843038c90a1fb05b47fa8249218e43040058071215a26f40d5805f02ea435c05c90f521f7074c87ccd1b058e354a87ac071215a002c06580c30cf219dc0ea8001058e34a42888d2308620eb465250d7849206ac35a87770d86435c29081d321e7436c56e50d78d6a1ddc36186b10f061b647fa800b0356017c0ea90d717aa3f4e0ed8fd3214d2f567fa80cb018619e433b8c8d0a22321c5ea84309feb092486390c1001601c485689bd0356017c09881cf15ba346c6a982c701721acc3c2872f21e63fd469d50f38492032c06186790cee10c41f683ad1a6905b61ee86290c6605b487981c3038e13c2879c29b03a60a6c0e79002a0ff0a6c0e78071031a431c00590ad137a06ac02f80b90d621ad43c187770d3a1b0c86b8c738322436c639468784e61a1a639c05f183e406c83f8c72a1af06ac02f90f68537063412490c72182002c03890ad137a06ac02f8d1b1aa632fc163818f032202e462c8c370d66406c7d4878519b60aac34286f30535433e0e390028493175412481c70386400a814c2ab2051432e06580bf018619e433e8677014602a400e80550862112a814c00b00e242b44de8299053a081c67c85a72195363613e860898b709dc19a8f9c8bab430400580cb018619e433b90eb205210c2124d0cf0baa09240058071215a26f486381ab00be430486480b90d661e14366835902ee03dc1f983f11b1a322c0a680f518c530ee219842c8bab002c03890ad137a431c0d5805f2182432405c86b30f0a1bcc36680bf018606342ea8c3b20c232041ac83ed02fa003407a829918b60aac02a80a2990332f40c78c56987717540c68249001601c485689bd218e06ac02f90c1219202e435987850de61b3405f80c3219e0d64640817d21ae003461d82990556028c1f88c40a19f09240388c1da15a41a22eac18d001601c485689bd218e06ac02f90c1219202e435987850de605c464090d7219e001401c8c1d19ae30b42ea8298a19f0924867855103a243cc87c816f001601c485689bd218e06ac02f90c1219202e435a87770d8643d2879c249219e15440e88071215a002c4de90c12192431c0d5805f01721acc3c286f302e21ad43bb8c8121ae05bc0c686c321e543e61f88cc8a19f01c4856800b137a430486490c70356017c05c86b30f0a1bcc0b886b50eee320486b816f031a1b0c86781d121e643d487bc13518dd43d60c790db189543ce0058071215a26f40d590db21e331e460f8c731f523fe61038ff8a1b7017c09a50d7832232f465c8207055e0a62867d0c1218e002c03890ad137a06ac02f90c9017209240b88c8102de063435987850de61a141bc80cb018e030c31086790cfa19dc31981d5219e063c0c890db01f230ec0a690d721e2132c1e684310062113c1018fa900260aac1d482991a4543c607c86210c6a0c3c09750db98c63194594c53b1651435e06580bf018619e433b842d014a30fc2888c429877016402883ed1875433e03890ad21820de406580c30cf219dc6688cbd19960fb41c08cc3075a10c2640c07106f2031c31a8629041609dc130813f066909260058071215a26f486381ab00be430486480b90d6e1d9c3a586b50eee1b0c35887830db2320487582491a46435c65e90db219e436486a50cf80e242b40c6818f18ae01448678ca48493430464090eb001601c485689bd218e06ac02f90c901721acc3c286f306b2092414c82ab21e109268608c8121d60d640058071215a26f486381ab00be432405c86b70ece1c5435887830d3a0f7405f80c704061ab485690c90c6218a413182610b120c5c3038249070d43c68608c8121d60d640058071215a26f486381ab00be432405c86b70ece1c5435887830d3a0f7405f80c70c6218a435682e721de181c2c446ad80be09ac13b827d0d5a33d2877c26705c60c5c1cd8386a1db0f7427850eb80e242b400590e7a12a43768378cb48827169c20950cf817e030c86750d9801601c48568c9f0356017c86c50db80e242b465e800b193e06ac02f8c31034a06444a48d2921b3074463c90a7216e0dec0ed49498cf214444a450d78356071c86acd031a51432616290dc990301c485680cb018619e433b83ff085a10fc7e08433190232961f68d1e9903431c0058071215a26f402f82c519020fb46528c3b006a401c80881c31985401e290900387ba3ffe314863309e1320664081c71ffd320680182c5218e002c03890ad137a017c64081d1195e35948648c4299030b14863800b00e242b44de805f200e320460f8c6d219300ec8085007801601c485689bd218e06ac02f82c501721ad43bb86c3200e1012863d0c107ba01c4856800b0356017c233846508b23fac65a8d2f0002369c6cc8fc11aa6071c0e88c4906b233446498191216d431607b8134a183032c33b85e50bfe01c412383f11b2942ce81a8d49038a332a82cc5a71669) (q (ReplayFast.packedGroup 6 0xca46a94687a1aa416a2e9cc851a4234dc194c0f706b205f2123c0b702da002c03890ad137a06ac065805f0cf219dc2e981d303a2314c123868706523d6c347898f0d9a1e143598c730171263e0bc817b01ee0d6463e468f819601c40b681d318a6002c85689bd0356017c801898f01711a1e12385d303a602dc0b680cb0cf219dc343868f17aa3d6c639d07321192f566bf8cc51fd611740c8902e8d1f06343438247019601c40b685d303a6314c0e880b7001642b44de81ab017e017c33c867701721acc3c286cd0de61cbc3478bd51eb6319407b817d06b2415c65f4c6598fa321c824841297ab34dc1ac8c648d0f091c065807102da174c0e98c5303a242b48018bd48ba702dc0b6800b00e242b44de81ab0196017c123868718a6073c00082c7197a31e47f685d302f21b3c36687770f0a1b0c36d8fd28ba701c48568687048e032c0b68c5300020b1c65e81cf18f2416c7fa80b7001626f40d580bf0186017c33c818d19020644618901b00a23ea466b80a5007209cc21980750d3a1e0c35f872d214e104418b85d307260b5c5d44687848e01c40b68ff5016e002c85689bd0356017c33c867701721acc3c286cd0e5e43040e780010d0e05e400780f7190a31e47ad90d68d0f002c03890ad137a06ac02f80b90d661e1439780b70cf219dc86786871eb631cc00780f721af104c6434c73801601c485689bd0356017c05c86b50eee1b0c87b818d001601c485689bd0356017c05c86b50eee1b0c35887830d3a31ca343c18d02da002c03890ad137a06ac6628c85032230f480d868719c5433e0c6800b00e242b44de81ab197a31e40c88c3120361a1c66b50c18d6e1d9c3a586b30f0a1cbc37986cd137a06ac06580bf0cf219dc0ea90c102f605e400790c706b234dc6a98f5b082634ea863c6b70ece1d2c35987850e5e416c65e8d29081a10cc29285390a76127469250c1835602fc06186790cee0634191868f217e34dc65f8f5b031e064469d8c59186e169c02884110866029285fc67920e70d64591468f99a2354c4f88359055605f40068298864719e465e8c811a5214940ec9073169502de0b6800b00e242b44de81ab0196017c33c8677016e070c0e281c70536314c1248ff506b202e435986b70f0a1d9c3668715048e1a3c7ad8c4b18d60c8c07b817686470d6433790b71b0a2f642878f4107120e342d28371064542de1ac867720b131ae6468511190d312e6d385110ba91a3e856824906b2321418d838c816f05b403881ab019619e433b868f03a6074405b8c53189631841948f5b1fc242341ac8c6b20ff324c2318c8698d7017c85b432983a2074c0b6800b00e242b44de81ab00be321419480f7217d31868568d211fc2400a629cc53058a0b1c69b8fe11aa5314e8568d1b1a423f848644c4b816e1a3c0e881d302da002c03890ad137a06ac065805f0cf219dc05c86b30f0a1b3437983291eb63f844c78c4b02ee003407b829f18d6324a625c68f016e263c35a87770d86074c29081ab02ea0d64879498f8d6a1ddc36186b10f061b640e98071215a346c86c8cbc865332146908d3701ee314a05bc68f03a2312c12380b70652334205bc071215a05b480180b702de05c40c6800b137a06ac06580bf00be063c0c8898f08ba118c8178c8718c230fc80d8fa919ca0aac10382990dea1ddc36190da931f064405b816f02e219dc2ea89f11892115c204840105560aec6cc8b11053a33e44c786f520531ddc3445003a0b6118c6974c4b8d1e074c03890ad048e312c7fcd0c921f1312e34781d303a2091c0b8818d02da002c03890ad137a06ac05f80c300be19e433b80b90d661ad43c287770d9a1bcc39786c317aa31947ad8c4b19a240d466390490b4e103c14e843301260aac0548c26989705bc0b8818d03a2002c03890ad137a06ac0c7819121b6312c60f901b21e131960c68cc5031e064462f8c3d20363ea47fc8ce297ab002c03890ad137a06ac02f80b90d6a1ddc3618c792186429a347c16d001601c485689bd0356017c1248ff517aa07541238001058e02e435886b50f061ddc36c86c318ca1a3c6468fd319951a3e03890ad02da09240058bd503aa091c00082c71fea26f40d586790cee14448018f5b0d1e321a801c16d001601c485689bd03561a3c6424c65801601c485689bd02da3fd40d5805f04922f540ea824700020b1c05c86b30f0a1bcc33c8677031a05c48018c651af1400e0b8818d001601c485689bd02da3fd40d5805f04922f540ea824700020b1c05c86b50eee1b0c35987850de619e433b851120063d6c663818f0322318461f901b20523ea2801c16f0356436c6424bd580e205b47fa90ad0492002c4de81ab00be073c14d8359058a02e45ea86b30f0a1b343798177001a0a64155800b00e242b44de81ab00be02e435b87670e2a1ac43c1869d017e0e241cd86ad05c53fd606586790cee3e948708d7921ca1e1a7d2c6770bca3f842ff8d7908b635ca5eac18d00e242b40b68249039e0a6c1628359001626f40d5805f0cf219dc05c86b30d6e1e143b386f30e2a091c5ea8d791b4e31966658f5b031e06446c28c651886169c7d482ab05392f5614d82c506b219e433b85110baa0e241cf8cc51eb60e022eac6790cee3e92123c16d00e2032c1238fe11af90a6e33c86771a6e35247ad85111a75092682d85111a51) (ReplayFast.packedGroup 6 0xaa46838021005e080c10682cb19ca09bc7d6857707ce409a4dcc5111b02036405b8d8921c206e4040800b00be0324060847f07ba1a1c69182c701721ad435b87770ece1b0c374871513720a6c62dc399062e2f4c2fd8d0697a7017c1388fb0937314446c482c7037219f41ac8389071a0e6c18b89b918b6182413e8bd298b7361c13e82ea93730d640dc82c7071a14443fbc3191a0d1a1e06280b70a22362487081b90102017c33b86f90552341c10682cb19ca02e413780390fed02de3f380b71b1e1a1c33b85e9016e0fc46bc857b1b49233e16c80cc8d0f02dc6c7847b07e235e22fdc32f214e31aa149c3f11a7d02de33b8687016d05d633c8677119d02de00586790cfa19dc2fd80b7011a0a4a05bc6770bf617940ba80b70a22002c69d8d81072a1b443448551198e263e29d88508d13238c7ae45fb82ea02dc2fd85110372020423d84771ade1a2480345fb8a2219dc4c785e5137217ec62d49b9801619dc69d8d23072a022c16b82a4931f05a40058677018a11dc69d8d23072a1be415282a91a0e0834672826f216a1b441678c3f198e06940c888c8816f19dc34380b6919f02342188023119d1f9e23883a78cee3d9a05bc00b0cf219f433b80b7011a11dc149c42d0862008c3f340b7816e0b141d385110372020402f867718d6360406c845b01721ad43bb86e9052617a42bb83f11ade3f846838325041209621d3c6770d0e0e9a467c6790cee02344c7842c874f01a400586790cfa19dc46783a68a970eb40708452874f144433b8d81074e17a41f88d6f0af6361a1d3c5110527360423d83f11add02de28881b901020a4c2fd80b720b50a4e33b8d2301161be41548071040608342a5417582e605c40ba8293074e323400589b91a920e641ca831707363134639c6d119950e9e6398471001619e433b85e5074e02342168431092e320601180cc98e719f433b83a7011a19e423b842d08620eb4229802318e5316e834905a874f0e9c288829302ea05c40058c6b1a760e641ca831707363134354c6d1198d0a4e0ba817102e6002c33b8069052626e46a48399065e3444343827100160e6418b839500be19dc6c780d918b61aa46c24c5b9b1e020422b8c5b1a520b0c8284c5b9b1e0ffc0b4867d0cee022c15290b50da20b3c621844f034a10dc46549b9810219dc1ac8d2901161be42fd82a91a223614101820d059233bc137803913721a1c6c749b980be19dc06c84571f5a02e42bb86b30bd21e1423d868520ca35e2149c67705261a1e2388f66852701a41d382930536002c1ca851102e6020433b86870d121aa60468477019a0b842f246899b02116c62d4687874e14440b8868685270e9c288817502e205cc040800b00be19e433b83dd08ca26e4640848108e232e41258d3b01a200d4046842d086210cc1d280970d561aa43bb87850d121acc0098293017132e623886310c5219dc83883990bd20cbc2c64c8182e214441d383dd137219f433b808102e614442328c5b011a19e423b842d08620eb4229806918e7002c3874c5b8016017c69d8d8101b20e6418b832f1a0e0b0c5eac20904e23eec05c49b980d2002c33c86770d0e11c40b68d23011a10b42f2898f892e0332343c069001619e433e86770d0e233e0468477085a10c43f3c3ad0e93114c387c0e101991a1e0b4800b0cfa19dc6918d3b1b02022c37c82a5072a341c13890b505ae1b4416781a5089e234c2a888cf090e232a1d3c51102e6020433b8359074e092404586f90552080c10685fb1ade152c2368f668bf7022c33b82a9005e19e423b84308a97017c33b8d6f1b02341c672847b01b2116c164826f0bd215dc7d643a786b202de1ee8677016e1204238816d048e17920b6c4710c6218a433b808b0df217942f485fb0b1902de28886790cfa19dc038808d08ee10b4218802f075a114c04783f105520ca2038c3f11b01002e33b80cb001602dc06880d900e2308c6558fc11ece43aa038c3a70cf22c8c0b681c7038618a431984eb02da071406580b701b201c41ac8d3f017e152c25086071a9d01c603880b7215a05b40e38d29038631e407b83a7016206ac02f85290fce1d221d3c16d038e070c314863309d60e9c0b680cb016e034406c902f0d0e360405f854b09421a463038d868d0f0e9c0b681c7019601c405b80d90ba6312c8568249038a0a6c1ac81c30c6a18a433b85a703d61c3c58345d38cee17947f085ff1ae50e9e319816d038e18a40e190ec870331247e08d988497352469f8c370a22092a194cd29186234942888fc11a45091e2ff8d2482db02dc06c80d101ae01c485686790cee32f46138cc91f82331c0b68cd10b4e091c1bc90b30a2201cc4dc827d199d091e05b80d701a2309c06c8cc91f82331c03890ad197a05b466885a70cf219dc65f824706b20e9c58f8cc30806111c5884247816e035c0688c2701b233247e08cc700e242b465e816d19a2169c057800b137a031c31a8629197e0e041ac8ccb03a231bc07b824718b632e2123c05f0072081c348829e82db02dc06b80cb0cee425c2f240b780e2002c06586790cee05b405b8ca71eb63f8487540b782da002c03890ad137a06ac065805f016e091c0e181c5038e314c7fa80b90d661adc3c287670d9a1bcc397874b0ba63f8433b86790ba63d6c343832918ca03dc0be83590d1f0d6c69d43299926))))) (q (q (q (ReplayFast.packedGroup 6 0x40f2343c67708fa1a1c85685e90afa34b2343c00b048d05b63438d6f1a42115c0b68d728d0f0f7422f84591a4605b46c0466f9a4a151469342478cf211f429b81b7010218c431486770bca17a42ff85fd0b1a01b427184d70aaa03ac066808b1a4633ec1238c790592115c2fdc0f7064a41020bacda7058e119c040800b00be02e435a87770d8605d46888399062e0cbc190d0a7191905d61638467070102de0ba80b7049719dc33c8f5b1af20fb41f88d651e52363a05bc0b702ea369c6c2824b01ae03446658c430da2352485a83208baf34446d386310c5219dc6bc84038b1e0e262bc8b30849702dc0ba8da71b0a118c04081690016017c1258d49065234a416383891a220e6418b832f19be3f9c6354389816e05d46d383291a520b1c1c0c0810016017c368839919960c5c0d68bd486530204005805f0cee022c37c8d1105520e641658203041a0c5c677826f04a21bb43a686b9017206b4639424b816e05d46d3824b215a0c8685b8d28849702dc0ba8da708c602040db805f059a02e435987850de634441258d290b4e0d64104829e849705d405b8da708c602040db805f059a02e404586b30f0a1a1435887830d4e05d4040805f0cee42d415282a918860aac101803503c31a4404a840302df05bc0094175816e002c190832902ea0e0412580b721c202040dc8329064205d41c0868b058e017c05c86b50eee1b0c005842f03c20e2469f8399062e0cbc1c6d0a719150e26005842f0cee19e47ad85fa83c3002c217808103720b1c02f80b90d621e0c36c817103c234fc1ca8fdd0a1d078602f80b90d621e0c36c86770cf23d6c0f04381837202041ac86770cf23d6c1c0838901b2002c046806b019e033423585771b2a09f41318999041609cc67443898c6218a4599858904fa01cc4cc4381858a0a2c870805f01721ae43a687690d6e1d9c38a806b0cee19e47ad800b0cfa10bc1c08b35071a0e2418b839b0bae15dc2e782671b1a2ce22ebc06b0c6218a433e85d7166617ac2c48bd304fa03847ce82c105c90e06005842f0cee19e47ad8d7f07e236620bac321001605d41c0824b81ae034406c824b0a1f10bc3688cc8870302dc870808103720ca40ba868b058e017c05c86b50eee1ba433b867906423d6c005842f0702143c2fdc3f11a6e1b4466285511651143e04081b9058e017c05c81710a1d0e061c08d728a1f1ac43c186d903c3002c1f88d3703c21b4429d8cc4885f023433c8677085d0e06163800b00be342c69f82090af20e6418b825883c334dc1ca86d1073607846624175816e18a433b867906423d6c318858f065206e4040800b06b20b141c08b33166a173c59c81750a1e036460e450fa1c2017c05c86b70ece1c54287838c82eb11ac0ba450f8cee2cd431486791eb618c42c78b330b9e2ce4430808d001619f4287842d086203340ba854a8a1f19dc31486791eb618c42c78b3308d6143c2bc90228a1f0c6468243818a1e034406c83808a1f345c16290e100be02e435b87670e2a143a217c46b01de320421843298cee19e41908f5b001618a431985fb065242b468d8399065e13c2194c66f016e17ec3458321011a05a400586790cee0ca415282a9005e0834218846b085e0c9c165839519aa342c16790b50da230bc2a881a5197609cc4d2442f8cf219dc04682a9005e10bc219843108d60a941558f5b21c206e4040805f01721ac43c186a70d0d307668585791ae51a2e0008d528cdf17ec33b867906423d6c05b90e10372020402f8d2f19f6346c16583290d161ba4165800b07320c5c13890528bf70c8433c83290bf642b41248c1d1e523292194c08d001619dc06780d101b20ca41548021019a11ac85a8c408bf702dc1bc83270cee19e41908f5b011a43840dc808100be02e435887830d4e17ec33782a505520aac0178431085e11ac2198687a16a1a1c348c03501311a1e62083f1187919be05b90e1010206e41bc832700be02e435887830d4e18a433b867906423d6c318858f011a092467d8579166605c41f88d25065211ac01a8c3b012d17ee04680810cf219dc69782a505520aac017820d085e33e42198fb700720264624450f86320e32190c66f016e14446c4850f21c206e4040800b00be1a1c69182c70d222f6469d8399062e1aa405c86b30d6a1adc3c287770ece1bcc36186e90e2a17ec19046a981ae1aa25eccd2306b2218c43080ef01991a4605b85111b121a1c69182c70cde43840dc808100be18c43148677018211b45ec80b901ae03446638c3f0da234ec1ac8b3513721a4459c85cf1666162413e82e713320aec1398ce497b302dc2888d890d0e348c163866f0372002c02f86b50eee1b0c3748bd918b634ea5ecc6b70ece1c546c482c703720d641c4839b08da26e40608d890d222f4e33b8b350c6218a41758b3904fa173c2c48b3293733624318862913711a1e05b85111b1243840dc808117a61a1c65c4bd381a242d461f49b98b1e409c599466f8a22360406c80b71b12143c87081b90102002c02f89b91972348c16380b90d661ad435b87850eee1d9c37986c30dd21c54190806b0cde34ec1cc83170bf519be1ac8863019a03ac2d2cd810aa22ca46634321858e002c68383211a760e6418b8bd28643341c10482c717b206e4040866f06b20a6414f8389071a0dbc2d283209973017c33b808b0df2) (ReplayFast.packedGroup 6 0x1b446a746ad8cf234fc7968cbe82d70f7433c80b7001605bc29b80710102017c314863302d619bc1f884031ece1a2c7f58ff5058e357405c86ad1a763eec6c046ad8b4e1ab26aec169035a40b465f832f07311ab61d4806b0016017c35886b30d6a1e0c3c287770d3a1cbc390840f07be10cc1f685770d5a098c00d8027005e3edc07785551aba13f41e94ff5a15a19e429b86290c66349468d8fbb8a8a0e6419784ec9ecf19dc2f285ff0e3b140c2aa416b87ba05bc03880b70102002c02f8c810d16119c1f88fbb03c21c843bb86b5017206b40b58403198e143c65f44038cf23cb43688d3e82d701c41ee816f19021a2c233808100160fc47dd805f016e078439087770d6a02e40b58173035a1c743c186a702d219e433b83ff1ece36540478035012e101c20189211e5a06920f0c679001614dc0f083a5075232947f6c6790cee3f9e04684309f770b1c165832719f6342c04580ef0e93238c06641e188ce19e4005853700be0f7c1f9857903c105be0058071016e11e43a48d3707320c5c23e868b08aa020402f86d1198a06b40b790ad065e34847dd8c8482df02dc23c874900e234dc3688cc5035a002c1cc831708fa1a2c23a84550102017c68282cb04e205bc05c8fb920a51d260058071016e11bc1f88d3f07320c5c23e868b08aa020402f86d1199206b43a490ad065e34946458fbb858e3f9a3a4c3f1016e11bc0388d3f0da233240d6847d0d1611d422a808100be342c165857904e205bc7d682091a4901c605b800b0cf218d4314867706f201c406780d701a203646ca83591f52021c3a489931f6e40bc7dd8f2d198e331465d806d09c6363419d8c6f19a23f761928fd38b4e2a9a7ddc99306f2148431a86290cee35cc6c0901f1aa6342c036833b064a363455385a71b31264e23784791ae51d2605b807101ae034406c8fa9010e36541ac80cf001619e433b89930a6e3edc7b38fc1085a332422185470e913ede03580cc932702dc23a89929f5319e46208f2d184d3d9e1ee86790c6218a433b8c810b1e36847968cc719a232ec2d383889b4336046cc85a70805365633c8d611e5a32f485a8c269ac3310485a8d249a4f34bc85a8c48990318c431486771901264e03880d901a202dc237847d0d0e360462090b51a4a0d642d3840301b219dc0398993198709f46ca440387ba18c431486770806342a588c5450e930fcc1f68d6080e302dc005807108ea19be04686790cee10c41d68023085a19f4217874888030fec6bb40718cde0d640db80b70102002c02f867900e2115466184011ade01b42718c8701ee04d436187770d9e05dc5888fe11b1211746c08f2d198e064461f808716712c4664383790c6a18a4683833b10af0c945544401816e19bc0388cc30cf2002c22a853706b219dc231845708021024588885710b2349c2e98d99092a0332693c67710b2215c005845506f218d43148d8d1fd6349c68b84e3064a0cec5534d8d8c6218a433b85e50bd22ce46394cc38cf2002c22a853708be3292038c66f058a06dc05b808100be02e435a87770d8601c466190b71ade138c8628c86998701c433782c5010206dc02f80b90d6a1ddc36180b718b635f46b28bd3198617ec6c1cd6f09c6321a6bec05f218a349a6b2c6771fc217942fe8d7c998702dc33782c5010206dc02f80b90d6a1ddc36186b30f0a1bcc1ac8bd304120a7c2038cc29aa7407c6454d279afe138c64945fb836e02042fd4cc398b6017c05c86b10f061cec1bc800b0c6a18a46618cdf1afe01b42718b390676324c192882499bf19dc2f285ff199f17f46ca4cc38cf2002c62d85370a7219dc24585eb07f617946d084d71afd316e23c847d1afd01c633780b7001619e462d90b700e214dc652c3f307e2360c2a28d8080e319bc62d90b7016e11bc0384c5b98b636243f38070990317942f48c738bfa163262dc66f058a02040db805f01721ad43bb87210d661e1437986cd016e41241f88bd4987715141f98da097ab002c02f86790cee1a1c29b83df07e615dc2f48d990a8a3682343c46f08fa3662337c0b70cde1a1a37cc6a1013119be33c8475011a19dc218802f055211d41ff866f20b51a1e05b800b0d0e1be45ea84671fd6400c036808b16712f5637c82cd036e02dc040805f01721ad43bb86c317aa42b460e8c2d9a42138c8628c78983b42b460e866f801619e429b83f307e219ba60ec46f20d12f5637c82cd036e02dc0b7899897a7017c68284e3218a31da0f0cd0f0a8a342a0b7c08b0102017c05c80b7001619dc85590b5054a0aa41558021040605bc59c81e11add2ce633c84790a6e033426b80ef134b03ac2aa41e18d661e1434286b10f061a9c040805f19c630f401c81e082df020402f80b90d661e1434286b10f061a9c4d280391652341c61783a902dd2ca602f857904de3eb24d2c6b30f0a1a1435887830d4e020402f8ce5185a0ea401a816f82de02524ccc2cd010206dc02f80b90d6a1ddc3908d2319f6266469084e30bf631e24ccc05f075215e41ef46f9816e1a1c1bc86790c6a18a433b8d2f1b12022c37c8d1713323fac22b840909c6366419d8c931e5a1bec07b832519a22a9c0b88c4c933334bc04586f91a2e0de419381b7010226646bf84e30bf6324a4ccc00b0cf20fcc1f88da11b3211bc2a285368ed31ac43c1869d1a5e022c37c8d170dbe)) (q (ReplayFast.packedGroup 6 0x2c33c86350c5219dc0db816f08aa078429b870f0a721e1c3f58f5b09c60cec83f8723112e41144a4c32515bd225e33c8d991afa3cb435f8cd10f06415a3f5c67908aa002c29b8feb1ae63ca42a28d5707f235da3c3c67908aa002c29b83dd08ce3fac6cc8f291621078622a86790cee05ec8708da708ce118c3c38c4682f7115433c8677190217947ad85ff1b1e11846c0416f836e001c03880810016017c0bd816f0e1e0c9c05c86b50eee1c8436187eb03c22f4c0bd800702de06dc040805f001601c4387832701721ad43bb87210d861fac0f086b10f061b6434e86790a6e14e429086350c5217ec6a98f2d112e138c19d8c6f0e46078a44bccc503ba1b7c0c6819119c6406c61e47eb8cf2002c29b8d99187635f20b7c0710cf218c4314846f08f211f4343899302de342a0bdc00700e2002c33c87eb02f6342c07788970ed32264066417b836e020402f80070fd6337c19380b900e219e44cc83dd02f641cc33b86791eb60f7403681b70102002c4a487691972416a4a4cd8f1a5203bc7d4476980da01c40058679113203340b480ef01c203ac6b08cc9034a06444a4417b836e020402f80b90d661e1439786f30d9a01c433c8d990ed21754077835904124124206884d02f60a642198093031a0aac0548c48933301c400586790c6218a42c78c4702d626623f5c1b7000e01c4040805f0cf21fac19380b90d621e0c34e8ccf200611b46858b2306b2349485586df19d1333e0db808100be02e435b87670e9601c4318862907ba163c66785291a21333e038867902d606dc040805f01722666038867920e61da23f5c1b7000e020402f847708e211ec6c08d0b1ae60ea416480b90d6a1ddc39083df06b719dc2bb8ccf0bc1001e1ad80070fd6115422c845d08ae3d9c2ea47eb800e33fc1ad80710102017c4cc8f67064e1a2c3f58c658cf218c431483dd02dd266623c839c88031e14397400786b601c4005800708aa116422e84570e1e1752003c1b706b6120403880810016017c33c8677000e14dc387832701721acc35a87850eee1b34379872f0d860fc42008d7d17a601b47ad84e309ae17ec6328555133203ac7d4c08b019910061f88d050bf6321426d84009a8f0234216470f8cf219dc640806d1eb62ce4123843586b22132003c35b08f211f4193800707e23412003c081036e017c05c86b30f0a1cbc37986b10f061a9c23a8479018a01c433b83f118b635bc21a8411081a169c0038fa886b701c4040805f0cf219dc1f8835b19ea1c3c6a48d3703723d6c69d9021064e1a2c05c86b30d6a1e143bb872f0d86400400783fb1a8e137c09a8c7ca04319dc2f28fbb8bfa353a67ac6790cee116c22b8fee8e1f06dc1ad83f100e20204005805f0cf21c3c19380b90d6e1d9c3a58c4700da33d468888990a4a14ec65d80eb019933d633b86791eb602040db805f017201c467a90730d6e1d9c3a586b30f0a1cbc0db807101023eea67ac06d010206dc02f80b90d6a1ddc37483a500220f9c2bb831904b1311e33c86310c5219dc6bf858f17462c8c5d388970b9e0d645d48d9b1a411c3e00586790cee32042f285e900da3d6c2fe85771b3633d468a81b700e20204005805f0cf20b2405c86b30f0a1cbc6c38d2d081a10dc1ac8c47109a1c3a67accf51a29366e33b808b119e0a9267ac011036e020402f82c901723eb4359826f0f0a361c67a86cd0de641248558d2c86b70fc4038808100be19e433b80c508aa366c6a48d3703723d6c23d8d3b064e1a2c05c86b10d661e0c3c286a70e5e4004003902106b6346a810c677216a0a9461b82ab086e0262800c413081a346c21b90b5186d3eee24086790cfa3eec2928483081a2dac82d90b5089d3eee6c28d29081a42d421b8c429b370fc402f80711f76115404081b7064e02e480186b70ece1d2c33b86791eb640041fd81b708aa17ec2948c8d09be366a800c1b708aa40046885003818a01c433c86310c5219dc6828d7f0b1e2c8c5d38ba306b2173c6908ba921560a941698ce304de26ea7ddc1b708aa0314040867708ee11ec6b78d05059202e435886b30f061e1435386cd0de61cbc21a840d000e41247d4cd21216a0a9461e82ab013110d616480c1018a02042198435086e355c61e90b500aa348481080a68e93438c67d46ad8d1605be2c7816b8af22e8a05bcc37216a346a038c00b016e01c40b580cf01ae034406c86ad1f521b440438cc908de1d220b5d02f1f7605ac33c80b7001605bc29b807100de100c8018399065e41a42a28164a0d335cc26b8554a00705bc0b5902f1f76174c005866f00e2423480150578db2078a817d02f001618d43148f81073140be82b85cd02d601c433c86771a6e40bc7ad908ca0af3eec33c80b7001605bc29b80710d1619dc640840309ae17942ff85549f7701c40b780b70cf2002c29b816b1f76414c345845d215a1204040905707321b4418b832f1aba41962aa84d71a423214163906ca0af01c40b780b70cf2002c29b816b1f76414c345845d2007314c8015053801618a43198fe11a6e0e6419790518a0613b27ddc481016e002c0b780711f761a2c22e9023205f0c9c80150238cf214dc31a86290da20e642aa84db066d400e0b580b700e2020402f87eb9a6e138c63e80f7036a1faa7ddc16f00e202dc7b3c4810cf2002c29b86771902135c2f285550bfa) (q (ReplayFast.packedGroup 6 0xc842e9800110860b1c05c86b50eee1b0c1c680ef085e03340438895034a169c3d68cc7032230fa421c00b1a4a32f463c80ef01ee03346268087032230c2190c08100be078c0f082c701721ad43bb86c3071a11b4190438d80be0e323e5c17502de001c856806b00e2002c12585d30f9642fc29447cb9a7e1a2c077842f112d14a633c8d25080303bc3b4424b83c642fc69f846d1a6d07860f08d9908da35fa0f1cd2508da34820f0c47108f635ca0bac16f000e42b4040800b07ba07841bc8399062e0cbc0f18cdf0002100407b900702ea3fd4163904083c70784003800b07320cbc0b790ad00e2020402f81e30002401c0ba846f08ea34946c082c7049510060f0800700160e64197816f215a01c4040805f191631e421782c7190e092e05c841308021aca0f1c3dd0c5218cc23e84f083c305bc00390ad00e20204005805f0cf2078466f8ff901721acc35a87850eee1cbc39081e3049614dc3378c1d194a0ea42098bd483c7020402f8007215a05bc0f08cdf1ff2078a0f0c16f000e42b4040805f03c214947fc80b90d661e14397816f0a4a001c856807101022244125846f08ea1a1c2098d808a4b11f42388d8e83c305bc00390ad00e207847fc808100be078e05c86b70ece1d2c038852883c319e42388d3f20e634920b7c007001605bc0db81b51aba1b440dc8c7d09c60e720b7c1e30902001c8568081001619e429283790da20e6418b832f07e205bc3e5800103c2419429b41e18102017c69481e1058e3f6a3e5c00b0cf23f846bc90530a6d05be1f88525000e002c1cc832f062e0e541cd86d106f2078c24090ad00e219e433b852102de15443458fe10bca3314344870f8a762232292c1e3000e01ac03880810016017c33c867707e2314c05c86b50eee1b0c2928d650f961a2c6a48d371eb62ce43878d3a8f9742b40358071001619e433b86d91afa19bc3e58359163e21342d38b391add1f2e02f8c2c8db319e433b8d791a52369c7ad83591f5e3612292c08100be078c00383f118a602e485680710cf219dc36c852516211b660f18d65000d092e03880811b4e34a412584131b0914960f1800700d601c400586790db21adc3b3874b000e42b40388679164614941ac853b19791b7621b88768db303ac3b441e3800e42b4040800b00be1f2c1bc86d1072a0e646ae839b062e0cbc1f881e3000205bc50b82c701721ad43bb86c303c211e4190d0a71909078602f832082df020402f81e1058e02e435886b50f061ddc36c86c3214e05ba0f0c05f03c231e442186dc83c7017c23e847b1af23214662853b214e2d640f144138752104a0bac1751a5105be0b78c6e933319e459147cb87e21f2c0db81b908f234da3e5c3f1000e42b43e580710cf219dc4cc8b119a3634dc3458f5b0d1d266600390ad0f963fe4040805f01721adc3b3874b07e201c433c899920e6285e69484791a412666856867916460d64681905a912342b460e8d288f97001c85680710cf211ec1f88d3720e634820dcc1b703723522194c48103ae14ec2a8832888cf32fc1628cbc865319e45ce4007801618d4314800707320cdc194817b88aa1f2c2338c8109c605ea233c00121c2119c231901f085e3fac2718d848f9711542408459204633d2194c0070016238c03886790cee266419487cb1a1603bc21783a7019a341c000808b112a169c67d47cb86522664003800b11c618a431a8399066e1b4403886790c621f2c0008a17035a264c66484e301de33142c780cd0af2224250bc00700e226643e58ce300011f2e00583950cf219dc3e543299332001c00586d100e219e424090230aa20ca45888cba86531b444c9800b072a0de403886790cee0ca434587cb8bca1a2416e82710f95266600386d117a626640d6899308de33224cccbd3000e26640008081142e30ec685846d1a0930ee0058399062e32e21c0c05f0701285e5e9800713320004062800b072a1b4403881690cf219dc50b8d0b197610bc68383a918760b1c67d90ab216a0a9466a8c2f034a0b3c13981911199285e4cc8007142e00025e9c0c5000e002c47186d107e22f4c0d68993167233125e9c3f10902001c4cc80010c5218d40058399066e1b44038867919c6341465d84e317a5338e0058399062e020465cc05f059602e435886b50f061ddc34e86e9070309c403a800504a10ca6165808100be02e435a87770dd2333c0058395073632e41c083291a51333e0058399062e1b4402f827104a23ec410290d29973020402f82cb1f8930ee00386d11976002c4cc80010182031447180710102017c05c8fcd0d6606443c28c2f0e5e42d42098cfa97a71544588cd110a762e7250bc00b000e0e6418b808100be0b2c2bc8271136d2666062800b000e0e6418b83950da201c4040816900be19e433b847d08e2264c4cc8d0b199209c41ad89b705863584692808f03220a940d282cf119926de86f80b89333001c368847d08e2154423d80c500160e5403886790cee0fc46bc8d05198a14ec1388b1d173626dc16782a5142e0a446904993837206b466546ad85863ec20f0ccbd02df14ec0f14007800e05bc69f80ef00e2002c33c867703c20e9c34586ad1a6e01b47ad88979a761e1e066870f8cf219dc0458ffd11291ab63458c6519fd0786003816f1a7e33fc03886790c6218a423684710d5a34da0b7c00700e2) (ReplayFast.packedGroup 6 0x3bc2bc808b116a03320f0c6790ba506fe00390e68163001c84a800b0cf219dc0df80b1215a1a3c0f081e30b4e1cc46b7846d1b011a3e06480cf215a100c1228679018a002c0c5802b0d1e18d4318862907ba210a343cc79189a32f2201c007212a002c6558cb5085e41ba058c007037e1a1c03880c5019e425400586790cee0c9c20181e10db209140c5802b01e20aa40f185a701621cc67ad842f1ae502c6058835b08da35ba36cccab08da329a343c0c5000e425400586790cee11bc3438475195636040c585a700560aa469244038c520f740df8007001618cc201842f0db1100e0038071019e0c9c0629095001619e431a86290cee1da4122818b067600ac07882a90162035c06884030e62169c663819d187d100e314863107ba163c2ea84028ed311540628007212a19dc65a8c9b195241bc04290ab216a0aa464c8c230406034459441bf88aa032406280cf000e002c02f86790c6218a433b80d907e206fc0388769215a432443d8245031600ac078868f11220ffc7ad905b190a1624041827d0172098435a83171fc9224685680070902425423f857f1a5a36ac2d38d868ed3001c1f881bf00e2033c1938768837f03240628007212a002c62d8b3908ea06fc2d38d6e8ed3036422a80c50016017c33c867710f609140c5802b01e20aa405883ff1eb6416c6828c8501060c947da40b188aa001c84a805f0162020c05c86b50eee1b0c44885a71a0e1da4643489180be324c3b48d1681631154062805f016233ec63c8085064a02e47e1904c90f7036422a80c5000e425402f86790cee329c65a8f5b20de32a485590b5054a021464c8c23055602e401c8437201e0262421c58904fa1fae19a82608f97169c63c4769864a04ca09ac135190d1cc6668819d18911756697857919f5100e67d8c79026b0c9457940cf800e002c33c87e7026a1f9c003800b0cf2100c2ea8403019e1f9c003872307e21cc433b85e5000e002c0358fe11f6e3d7465380eb05be0b640c347318cee100c2f285fd019e001c00586350c5232040368f5d071a0cec1228cb28e4719e433e8089010e0234611844f0dba32a2201c7e7000e18a4319847d08f6100c1f886d9995609142784403800e11f4038847b08aa032406287e706b6002c02f8679037e329c04182c5048a062c05c8c8501e21ac435a87830eee1a74361813308060c94682468f8c6a18a419a82688cdf0b2467d439d8bfa32ca067c7e7000e002c33c80cf026b328c69f80891432062c00f80fb080211ec1ce40cf8fce0d6c003800b0cf204d406785d59956174e0448a190316007c07d840188020332067c7e706b604d4003800b0cf20fc40678fe1194e022450c818b1f6e03ec20040cf8cee1f9c1ad8135000e425433c867d19023d6c0678089010e32a4227840710f5033e33b86790fce0d6c09a8c811eb601b41f885e50bfa033c1628083000e002c02f8d8d019a01c467a80eb01721ac43c1873b1b0e17f42f587e706b617340039095080e122c6d2853b21a10d6e003800b01ae034406c8cc9188206746554135800e11f4038847b08aa032406280cf058a020c3f3800b00be19e405c86b10d6a1e0c3bb869d0d860d6c20183f1195609140c581351915100e003800b00be19e465382450316321401580f101f6317c01b83a79fa201d209ac0f102690d6e0678083058a001c23e807108aa017c05c86b30f0a1a1423d8477018a1f9c1d383f106b636021d3c083000e4254005805f0cf2329c6828d6f0316082420580f101f6004c01b8c5e819f1f9c003800b0cf2033c8568d25193e022450c818b01f60e9c7db840181c23dda1d3c007193e022423d83f1037d01ce003800b0cf219dc6518d1b011201ca067c00b0cee033c64085e90bca01b42bd8d9b1a59033e1d38007018a11dc23e847b019e06fc058807105920d6a1d3c0d101b235821adc08508aa017c05c86b50eee1c841f8835b1ff506fe003800b0cf219dc65380731a41033e003800b0cf219dc64d807319f502c6003800b0cf219dc6548d2300e73fdc0c54071837606fc6468245195d001e039800701b2034406b80b1015a02bc06780710102002c02f86d10a1e0e646648cc7184e0c5c04390b511c6033465e846d08e2331400084130e621ddc36186e9199e32ec19790a718dd01ce2008071000e034406c8073074e19e433b8403186e1a2c7e0868e8ba333fc34586790c6218a433b858f1a6e14a62bc8ba0880701c485f8401801601c400380d101b20e9c06b8d95016e100403590ad197a14a4236908e8803001c068874900e6349c0058071019e19e42008c65188e01b43b4440180e2001c06880d900e60e9c33c86310c5211b42c7816b20050e9e33c8d3f20e63582039c7e7000e036406880710cf234fc6b08359074e01cc661898c80e701cc00343a79a7e19e431a86291a160ccc18c8aa0871b1c8c2e843218cf219dc7f7417586b20c94550416f8cf22ea2003c071001619e4003806b215a05bc22a8175071a31842e983a70d16118c2008320874f4384038800b0cf21b641ac87eb109a2ce21c6c17508aa0f7422f8321085e0e9c7f543218cde36020bac45508b2117422b85d51fc219bc6b7416f800e002c0b78175036e35743688403037105d60b78007215a01ac038808102d2002c02f86790cee05d43e586d1072a0e641cd8317065e)))) (q (q (ReplayFast.packedGroup 6 0x35bc1978d8901721ad43bb86e90fee415207ac629001618c44de80b306b6092c271858f08de1484039867701ea0e7667f8d370d1615e42d385d1166205c47d5895481eb04c41ac80f51b42354a07ac359200a42dc22a80c11a2e334410480db01721acc3c286cd0de60a6415589f102ee03d45ef424b873a0f74236824b1a7636141ac85a4849715441258d49216e369a125c6790cee144412590bf197e1a2c29d85a717350e761ce8d3b06b226e21cec39d1a92369c1ac85a70bad0e7628890bf0ba2169c3454361850e181c2ce435b800e19e431886290cee2fdc6008c0b18360d642d38b1f1e72138c2c783891811002e0598069000e002c075835b19020334271814f17da001c33c8f39086a30021adc00b000e0d6c0a78bec86b711f4005800706c20d6c0a78c1286c3001c80b435b801602cc0a78511000e19e48398c0080171f9c0348073000e19f41ad8a2b19522fb46558c9701ce036c0058c81019a138c04387230aa232bc22784070a7621e21adc0b30cee0d6c64085e909c615ec6d287e709c615441ee8069000e0d8479c829b0a22039c1ac8d81198e263c06643618fce138c2a88069000e19e44cc8359180234fc65f80e70a762234066435b8fce02cc039847d00160a3c19783231996036c292432f9b02036c663432386b214444cc430382a6139a147cd3f01b632fa123c00717de036c60740b3800e2fec0a780b283c718c43148d210b1e175435740b39a4602cc697846319f6018c0038bfb01ce327c0348073137a32f40f182470172034c61880870199091e697846319f6018c35a87770e42091c2718d21075217541ef42478d6e1d9c3a586b30f0a1b346978463000e2fec0738cfb1a521444191817918ca003c86341e3997a348c697846319f6018c03986310c52091c05c80db1a4a078c237846d0baa34a42c786ae848f34bc0038bfb048e34a450b846f2011091e35b87670e96118c68140b3800e2fec0a787e71a4a001c5fd80e7193e348c68d806900e619e465e80db0016091c06685511a521444387407380e60b141618cfe80e719bc68d400b88f6401423e84550fce26f405c800b074602cc0399087194501ce23e800700e606fc6008253850e353a0dfc317071a1fdc28883191a2101ce22a847b200a02e435987850de61b3403940b388aa11ec80280b90d6a1ddc37480c1018a02cc64d830304d60e7417540b388aa11ec80280b90d6a1ddc37486b30f0a1bcc366847d0c6a18a4199807304d63ec467f8d071a2214441c6407388fa030417582e30bfa0aac03983591a9d01ce14c800d041205f468385111a2100e61b085e080171adc3b3874b08aa348c64f8d251a5232f4288853b0a45001e0058073007202cc1ca839907360c5c19780070da240b40df81e188ea0782003c25300e602cc0058399065e0c5c1ca839b215a1b440f08007037e11f4000425380e602cc0058399065e00e4368902c800f00e4003909520ba169c82f41bf8cf20224005818b01e228640c68245007206fc62681bd199506fe63781b3191902ce01c80b500e6001c00586350c521b440598399066e091464b81b3195e138c6538253016311f4640403980e600e414781bf00160e641978317072a0e6c856808d0cf21b440588a1903160e9c0f0818d01e211dc34382c7000102c60058039085e19dc33c8f5b000e02c2147c0730016035c06c850e837f00e4059c6770cf23d6c0398007001618d43148399085e0cdc12280b0807301cc0039095001619e401c90ad072a0e641cd8317065e06fc1ad86a90166022450c818b031a03c436887e70d0e169c00041bf80e600e40058399065e42b420181bf001601cc1cc806f0da232b20dfc07300160e5400390950cee06fc64f8295051e10142f2868905ae1f92202c6290c6611f423d84f0880700e420183a78cf20224005818b01e200ac50c818d00e6418c1cc832f062e0e541cd90ad00d6017c36881e10d0e030422a80831f9a02e46378c4f006e0e9a201c0730072002c1cc832f215a001c65481bf137a31b4005807307320c5c003805f0fce32ac22b8381817243a435a403980e618d43148039016605ee1228337210902ce06b8073000e1b4464b403980e6002c31a862902f60e6401c8245066d00e605980071952326c16182cb193e32d485590b51f961f9c64c8c23055632ac01c86df086e1be20bdc073000e002c02f86350c520e6418b8337048a32a464d8085070205ec05c43818d621ad43c187770d3a1ba41c043a780be1ac435a87830eee1a7436183a685271f2c649426f8a8e13b2067d0510a6d02c684e8caa80e7001c84a800b0cf219dc06780b119461a2c044818b005a01cc2d38d3b1eb610c469b846b052501ce03980b1819e002c33c867d0cee02c413790ad03c2100c0df8481011a10b4218854b1f6d09be0588007001619e433b840504de02347ad8431194e00b40c5426f880a033c19380b10016078400390950016017c33b8ca7196a326c65481bf00da0214231808b215642d41528d9b1672326461180cd00e2081413780d105a23eb42e789d084a70f747f5800700be32d464d8ca9037e15e41d490ab07be3264392820504de1d343768252880b02c4003800b0cf219dc2e9808d086200b41d68f8f0809174e06780b100160fc40f086290c620f742c78007001632ac65a8c9b037e) (ReplayFast.packedGroup 6 0x18c42c79005018619f433b832303c642d415282a9089e143c155820301320c6c2d240918016032c64083271fd6401404086350c52070c0e8832303c642ac19983a3071a14446778d8f199642d40488c4283c7078c69441bf81023664693903d19a2024621b80d5007e4042005c0070cee002c04582a901222fb43438cb28123002c33b808b0552001c0488c0102771a1c6a7409181020244005867701160aa4010801b054a0aac85a90ab051618d431481b702760f7459c853d0bae06fc19d866f0d0e361c2fdc67d0c12113c28785fb0d120c9468a46898a9640ac2e78afa8bf7345c19285fa8d0f039c010801b080919be073835b8c6218a41ad45fb8cf236646938c4b086e2af22ebc007019e302a29ec0ef08da03320dfc00b011619dc154802102762ce485a86350c520ccc0a5814f034e0e8c83081bf1229033e0038c1b08c62fdc03180ce827706dc0408091064e002c33b808b0552008485a86350c523fac09d833b0a7a14942eb8d07190e360461f80d50bf5175e33e90b5089e022c33b82a505560aa431486310b1e4014101828b0132169421785d58cfa113c1928c8b183e321421b857916f1169685a828b0a96174c3a485a51a15152e33c86770a962b622e9c5791ae630f42d2c4371589152e5778407158102660408c931b32349c81e8d7f01ee026229ec081036e04ec7ff43218a22369c81c8af2827718a40488feb200a002c33b808b0552008415282ab216a42ac14586350cfa04ec292844f0642039c06683330296054c0a7852f034e418448a83190e92343c6858cbb0a7a24cc21b87f68a4b03bc0b6c46f019904ee048813b02d718a4318858f000e19e45fb8c1b18123ce40b540918016001c314863302da11f423d80910a4a2fb2048c00b02da11ec23e80070c5218cc0488c010a4b04ec278416d8cee022c15480211b361792048c08101221f9c33b800b01160a9415590b521560a2c80280b102da0c8409d85251a0e321c6c08c3f05920c9407b854781aa4102292c0b10c5218d419d8c810182401404090b50fce19dc04582a90406008400d82a5055642ac28780f70a4a14447ec838c8a4b363c6bc8cef188602661d4803f086e035404c80130a4740a4355450f8cfa113c33c8c6b1916307c21b8b6a8643001c0678c0a827718a43198302819f001c5fb8c0f17e62f8c164803f086e0354059d0b10131002e31886290cee002c048824b036e06d40dc8d3b19fe346c3458c7d09c6169c2c78d370ba215e40b98b30812302cc65181bb00e2024463640b3836e06d40dc8c7d0123138c058400b80e626f400386350c52002c19d80b304960c840678091180234ec67f868b18fa039c2d3831d027510d60038c0107ba01b433c8677053601ec0258049201641844a2413b81ee018c0038c0100da19e433b8aa715b605c4488900b02761b143b386eb1f6210c6135807a812318d4314833b06b202446838857190d024631a8629067601cc1ac840301ce0244216c319085d102e85f851118d60c94688409186b219e433b8823104a2a8455384090526169c20580f71a2e08242fd813b0d8a1b0c3b387770d1a1bdc3678013053205dc0198091055606340518c48819f0c8405986350c52002c19d86310cee163c0678d3b19fe34dc3458c7d0af2169c81840cf8c5202cc318858f0642092c31a800b06760d640678d07190e362481383251549033e19080b3049618d4314800b06760c8c067846f0859033e33c86290c66033a216c359080619e4218842d154110c631486310b1e0e24217c31b18ed0e2633b8325190a324c1498388885b0304064867d0cee2a9c2d38407153a113c6d58049080b0a1c03d4403800e19dc5fb8be91fba306a190c0b3049618d4314800b067601cc003867917f6346c6918cfb18f234bc03380e700c603dc192846301ea0f740ba85fb02761b143b386eb06423cb465e80d31862012403d8f3f04d60e7666b820504a10c8633c847909ae14dc0038bfb01ce019c31886290cfa34942aa80d518620124190844b1f160d6e03d82870b150c86024808701ce07d405241758cf2092456f40f58c6218a4690858f0baa2bca059c6350c52002c19d80070cfa1f9c0ba8a2b194632a45f68c9b18da32ac03380e7064a02cc23d80cd010e03d439141758fce18d4314800b067619f433b8321016601b41ee847b0bd215ec0ba8b39010e113c6a786790cee0d64412884d10b2212420387f682eb1f9c31a8629067619e433e817501ce0334043844f06b634ec14d8d3f0dba30da1adc6790cee0d64412884d10b221246358407064a341a0bac6350c520cec003867917ee2fa46008f3902e90c863f386350c520cec00386790cfa19dc5fd8d1b1a4633ec63c806701ce0c94059847b019a021c41c883101eb113c203882a816718a431980b109e1002e059800b04960d6c0a780b30016092c07a839d09c60f741ad80e700d20c8469d829b0f0e1a2a1d3c53b17350c8627183dd04960d641d390b706422f642d243a786b2138c1ee80e700d219e4625884d01990e761ad814f0c5218c42c7835b0cee0e9c1ce8d3a874f0d644dc83590c5218c42c786790cee0c8c29b84db0aaa0d846d585a7166240e468a432386b219dc82c83231b4d092e86e8a2a81eb002c059835b029e02cc005845500e626f412584e308de401407a8d3b1a0e)) (q (ReplayFast.packedGroup 6 0x1f9c05b80e702ea07540f1824904f60e8c17182eb055617f4333829904a6036c65e8ccb06b214445908b01069e263214cc6791992363c692851106b20e7c580425381721acc3c286f30d9a36942888d2d06b24294006817c84930b142338d291a4a144419441e388aa117c7d241d58aa201946908d791ae633141ac853b109d05d623d8fe0816f001c5fd8359016d04ee23c858e826b173c5d141318cf219dc5808b070a22033e2d38da68133164c03d409181ba4062005c0070c5219dc319800b018602fc06581ab0122328c6548bed1936021403182c9213e092c65a90ab216a0a9415484631932308c155801b007e026405980d30b52325c29081c3037d02660038bed086610dc6558f2f05a6127a048c00b0186001c33b80991802024468d813b0551024604c80cf0d16002c67f8d3b000e300404883dd017e031c31a86290b4e04c419d8c7d026a071c81a8175009210146a741758cee30dc0d28191063a24420b5cd3f1a7619f433b8c37089e069421b8191126d04d663e86790cee0a6c18e8ada8263001c60080bf03860744129843481eb006c03d40cf813235b400540998016030c00386350c5219dc04c8c0b1a0e033c19d8c87064a410c69182a90d0e361a067c0990016070c8488cc7019e0d6469190b5187e06940c887f71229033e3fb8aa88133026419380910016030c31a86310c5219dc09a833b0262071c07a90ab216a0aa40d2802f019e075404080070cf219dc5fb8be918362fbc5f98be300c60c94231803f0322034c4889011080e242a067c00b0cee030c07a82a9005e0a9415590b5215618a404c8091010206ac06580c70c62033c343858b07cd03d60058131038e18d431481350676026404880bf018e188431886770c660c8c07a816b0092101479f858b1e563cd418783a3005a135c2658161025e0634696835902ea169c85e41759a2e324c0318fd682d718d4314833b0cee06940b5835902ea169c37d83a3160d05d668b8cd11892324c1928191120505ae67d8c3118f232f41928191122903d619181c7017e031c33b80f500921014696835920b236aa098c6350c5204d419d809901220f7400581ab018618c433b8131051642ac85a82a505520aac017816b02ea0756343858b1e5505d6003867917ee2fa479c894882d70f7404086310c52033c343858b0bf504c60b58359081604c20b5ccfb18f20c940ba41358282002a098c6790cee2a9c55085a718950266005838b1b0e002c06586770bca0e2c3f380c30c6a18a433e8131067604d485a82a5089e0b5c1c6816b038e069404c842f064a324204cc38d013205c448a416b8a223e9a09ac6350c5204c419d800b019619dc2f485770bca1f9c0488081035602fc063800700e604d40e380f502d60d640ea8c7717ee342c65d806101ee012422b80db01721acc3c286cd02ee063486582d300f5075618c820900c6032c33b85e90aee1f9c33e809904b2112c37483ab00aa1ddc37a82990556432c7b483d682d7071c04081ab017e031c0038bfb1a4a32f467d8c790092115c06d8063064a10c44db40f58cfa113c0d2816b06b202640ea83251a1632ec07a8c2e83ab31bc64580f5183d05ae6928cbd19f630c463c843703220c9448341358c6a18a4098833b0fce02441ee800b000e18cc0ea813502d60e3479c81bf82b613aa0b5c0cb0cee17943f381e905ae432a09ac67d0a1e113c09a83590636026209ac6791a4a33ec6188249086e0c9455e41318016424409881c30a220e8c1c6413183a23e9a07ac191086e246205bc551000e19e479c8c13181e2fbc29d8b1c813319e433b8aa71542101c54e40918102002c065900519023fac0488d3b19fe1a2c69b873d075215e404c8c7d01ee03d42d38d1b016e42ac66d803f00261a143c2871f1ff503d604c8c7d0c6a18a419d8cff019632043458d370af218c42c786772061026667f80cb19021a2c69b85790c5218c42c786790262070c56e8cbf0a2217442d38d1b016e42d40c881a512850246314800b01963204318858f0c6a02446838d89204e04d40658c811b12409c31486310b1e19e40e189b917460d640b88d2312b242d40d240918122002c0658c810c5218c42c790050102030c31a867701320cec0b581c7037e03d414590ab216a0a9415481a50556080c0f183211a0a31dc65d874919aa0ea407b8191007e034c009852301290c86003832517d20d8464841e3800e078c5fb83611a29078e19081e306c240e2190c679154a2b640b8890e83c7001c6048be317de15e40c8890e81eb18a4318858f064603d41b083891a2906fe31486310b1e001c60d83611b5505ae7ff8099812218a400580cb190218c42c78635038607440b5836106660e8c1c685111a220c6419040918c52002c0658c810c62163c31a80911a0e36248138099026b0cec09a40999b02070c0e88cc70aa2361429d8bb28123002c0658c81064e18a4318858f035618d4048833b0132071c0df808f216a078c07a8389216e1d221c4c32507120d6463c40f58cee03d41ac8fd28647001c5fd83590805078e7f580811a2e324c6cc8cd1064a03dc06d9040837f18a4318858f1fd6401433e844f034a06fc0f18d0b185e32ec21b81911275078e33e844f0baa174c2a541bf9a2e324c6cc8c49037e0c9421b83591539026631a862901220cec00580cb1902) (q (ReplayFast.packedGroup 6 0x2b1460d87e7089d003600280991a76001c60082450c52022433c86770c66003485a82a900563e3c0c481cd053206a2006c085197e05a452f81af19fe091405986350c520cec54880731a36169c34587e71a7e0a3c22b80b90d6a1ddc36186e9063a00340994099800a05a412286350c520cec54880890cf219dc04c80e701b60c9c0be83a304a6422c85a82a905a600ac1018f8f0312032c0d581cd035204440ac854f09410446059867d089e09240888d07198e1fdc61f8d85073e42e2088c1110719094e00282450c6a18a419d809902fa0a1c06d828104d60c9c14d8d87048a02cc0b48a91052606ec18d825302721b143b386eb1f620e7214dc629048a18cc07d8f8f039a0a660ac84ea83c703cc3fa417d800a091431a8629067602640be8f9a833f019c03d417d8096022433c908282ef0e341498407158a0c9467d85a71a2d036e00282450c6a18a419d80990fce05dc1358281050e00e4169908b074600140b482450c6a18a419d8a9100e6036c6638d230fee0e7c0be40db871a09140598169152219f40428409080e34b40f181bb06362b14227819f04a63ec4376874d01b5094e18d81bb1976315466a90af073e1fd206dc6b90d8e02e409980f3189e036c63141e398ee31bc1cf831902fb2a6c14889e4807319dc01c41778fce001412286350c520cec04c81691522022433c867d0cee05dc85a82a9089e00ac7c78189071606a483c838d1b0e0446203811106362b120bbc005048a18d4314833b0132039c033867d02fa0e8c0bb82e283a3101c562417d800a091431a8629067602640b5c04d1e7d044663b8c6f073e0c6455540b380c2018c63b400d80c619dc078800d1f1e0964065909a813305a454882450112001c33c8bf718162fbc5f48063059202140d883250016306c23185a717f6422c85590b505562fcc5f180d3007e02cc2038ade8017021403180070cee1f9c607824708ae02e435a87770dd2002c12c820304120aa45fd400b800e19dc2bb85e10bfa305a002c005001642b4125816b1965001600580050222001c600817d04f601ac072867d215a02640bbcf1b05810446005806b000a074485681b70222078c13d817d0cfa0264160804901d601ea04cc27b01d601ac31a862905ce0b8c04c801b02ee09820f1c007181642dc60d4111800a002c85680070c4219e431a862917f605f466b814f18f2055403080f72186429c187833518ae1afc02183090f0628bc51b86bd02e2044204cc27b01d601ac31a8629029e0cd40f5826104ce009c04c85dd1f6d0746005800502ea078c02481d083c709ec0b580eb215a01ac31a86290cfa05f416082e703a2006c00b826104c60cd42ee81d5838603320e8c27b01d63f520dcc02f07b105f613d806b0c6a18a47ce8177829e0cd20bac007182e05ae33b857d217503d60a584ec816f082c11f4005801601ac00386310c5202dc00280f5180209ec0bb80f51a76002c8568d1b000a1a2c2d380071802039c13d8cbf00d63c6c0b540f5800a02dc005806b000e18c431480f5181609ec0ba817783aa05dc303858904c6006c7974175816e03d40dc80071816039c005827b000a36248568d23036e3fe44de867d02ee3604197860908ba02e40ba817c837301840328d8282fb039c13d86b30d6e1e143b386f30e2a42940dc90cc82eb42b46918007181601ac101820704c63394026809881eb001405b800b00d618c4314817504f6039c0be81d103c607540bb860701e9078e85b8fc719a10746073827b215a01ac65e80d31e3630c20bec00b016e00140ba827b00d605f40ea80e704f60744303817683ab11bc073867d00f6005c024804f16721144298849c83a301ac318862901eb162407a826282fb002c85689bd016e00140ba80e7036e3fe4035867d02fa0d640bb860903a2075423c84050afe00741f341d58cee3fac05c806510aa169c6bf41d186b2039c13d806b0d661adc3c287670de61c540dc82e305560a748528203040e098c04c804d0b4e33e20dcc35901ce09ec0db806b07360b5c7f490ef062e026400d826082fb09ec856806b0cfa34940be8d2102ee1824343857f04c505f6073827b215a01ac1f4825282ef039c13d83a305d505d68568007183642dc5fd4005816e19dc23e85e50bfa353c33b80b708fa17942fe8d87001619dc05b847d0bca17f40ba87e70b9a42b44de813104f6039c1d182e305320d640dc800521a21f9c073827b00d63c6c0f1400586b20b1415581d5036e02e435987850d9a1bcc14e90a5001a0014103817d080e02cc0e8817721a1074667482bb188106e60ba847d00c201943cc8c8503a23eda0bbc359058a07540db85eb037202e435886b30f061e1439d86cd0de60a74852800d02fa05dc20381d909150a668568d2c84a73e5468f424983c6332406a8c2683c7036c0698c4083ab117c22b8d7283730b14073827b036e01ac05c86b70ece1c547f4831701ea0982098c007182d02de00590ad137a01ac00386790cee06e405b8c011a76346c65f8d4904f6039c230851102621a2c7fc85a7112610d469b84130e5e1e1435980b901a63c6c61b41319a9232fc3f383291a7d02de00590ad016e331c691835907460e7c58640b7801642b405b83a303aa332c6948359073e04c20eac511217e19e465e839f169502de0dc800b215a26f431086790c52) (ReplayFast.packedGroup 6 0x19dc2de419d8cee16d20cdc64d0621062e32683148313192433341878c9219aa0c2c0890309060e044818282fb02240c4417b8cf2147a005c3ff001505e60358f1682ef001c6074175800e302a0b7c007181104d60038c048267001c5fd4111800e2fb2078c0071801036e8258074819f15a401840b98b821a02059c7710df901c618c807081632d640ed4099805e090a048c5370962147203dc74d0e2d01c61648063036e3fa40388fb080e70c7418f40718dd21ddc389400b800a18d4314817b000a1b4403890b5034a002c06d8a2a801700140058fa11f460e640658677072601c47e582d70bca030c0bb801b010a1b440d581cf03a642ac85a82ab00f60d6c000867900e604d203dc007019e2fa2039c00500160e640658677072601c47e582d70bca0004061817700360b3c36890b5034a42ac0e981cf1f463e840038f39080e01cc1ad8b150d1201ec64d831d18d901ee0b880b080e319e433b8071174e01c4515800500160e640e780b303a606ac36880070c4218a433b8f3918d614446888d2905860c748538aa70d8a05c43b389110dd6068c08f8fb102b228fc334834d15e901c6002800b0732074c0e781ab0196030c1c98fa31f421b4433b80910132012405c80710496179416e807a81730014368800b0732030c0d581cf0122032c1c986790c6218a433b80f1000a1b440058399018606ac0e78091013201247d18fa100f501c62888fa700e10266002800b0732026484f824a8133001436881a500160e6406181ab039e024406583930cf218c43148677013202e4078c2dd050e17940b740b98016001436881a501320e6406181ab039e024406583931f4219dc07885a71f12179416b80b881e3044465e40b98cf226641488a1a813300141cc81d3039e0de433e840718d614443998d1100e2310c18e87e70322113c4834091800e2fa45fb831d0131002e00286d10c4218d43148677066e073c1ca800b0122022c85590b51f9605dc0d282cf0036052c039906102a619a44ae86350c420c3c05c840711e224e41a688ca817319e447a88cd069a251a058c511080e3444677826d1195024600580050c5218d419b86d1012202c405c40db8cf219dc5d38f410cee41ea05cc1a50cee052c84c4091800a18a431a833711c6024400281cf01ce01247ec8394816300143148635066e073c47186d10cf218c433e81a50172138c058858f0002092c2d38cfb197a30c469081910af21ecc4a18525080e113c49a40b9800a1b440d2800b0c5218d419b867d0172325c657824b18461f9c2278cab0aa214ec21b80f1126502e600286d1034a002c3148635066e073c1ca86790172036c0998cca81b7069433c80db026714443d680f18296418206dc0c50cee34a403880f1188502e600286d11326002c07386290c6a0cdc0e788e3010a033422a80db1976332c65e8c2700c60b0c28885a71f121f9c23d82491992331405c843707521aec20687190e69036e00286d11326002c3148635066e073c1ca88e30cf218c406d813305ba0a1c01c816f8b16000409ac13502dd04ce00286290c6a0cdc0e788e30016039c06686d1034a021433c81110b4e3e243f3847b049240140a59061123a0a547e641118cf233ec6188191119a09b46968f3d19ad036e07386d1132602142888d111a52310c03182c30322034c7e6400b800a18a431a8337039e0e54368800717da2fbc5fb800b215642d47e58bf3034a2f8c167826d0322235a005c00717ee018c5f680050da22fbc0d686290c6a0cdc0e7839511c60c5c0428bfb0586044406d808701c2002c066800108aa04cc2928b39048e302405c8fb920a904ce0028001000e2fdc36886790c6218a433b8f39026614f4604858f0a5104ce0038c1317de19e433b8c0f0aa20e9a06dc0050da2001c5f78bed0cfa19dc0d28be301b6064479c87b50a4a303c2278437126d04460038bfb17da2fbc0d686770132169c04380c5183606945f180f18bca064416b8fcf0f39036e0038bef145619e433b81a517c606444a240cf800e2fb45f78f3917e62f8c07b803f0322034c04a81790d4e1e0c3654099800e2fdc5fd82c30b4e002c60d40738cfa3cbc227400d81e604ca002c00502d2003404c826b051a09ec0394099801a01ac0028245011219e431a8629013207040c5802b0fd5026600690ad00d6001412281690c6a18a433e83a3066a061c5488f9d04c20b04039801b01c201ea039c00d215a001c6058bfb02ea169c60d4071819e34a2006c005048a05a404480070c4219e431a8629067600340e0819d1432062c0cd802b02ee01cc088807114be300467f8c3718b2346c140907d0622336c851831d02f901c604486790382062c015817701e22864075819d02d22a4412286290c66026421681d100e2036c79681be840700b400c83d681b710b406d41d183823f8a0bec30913a905de33b82a88223001400681c1143203ac0b482450c6a18a419d8a91022234ec68d85a703e61a2c7dd82ea822319e404481c10316006400f8a1901d606740b48a91048a01ec04c40db816619f422781771a4636246438d81187e020c0dd813308ba03547ed40718cf202240c580f1003e05a454882450cfa1f9c066844f08aa11f403880db1a46321c6c08c3f0106151a06dc1d1071902660f9838d000e19f45fb8c0b17d22fec19284070b4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe641ec47338c8219d41b5817120e9119e250844e87b305241d183d9024e1cca1ecc73d0e8e052408286410e3e05cc33a87490f4a20bc414836b02e2129c194839d07b2065c23381d90a42153c4194749868a21ca3a3c831068a219a3a2c3450f511cf604680890962094a39dc1f303491ce60f983a28e6f20bc27b88328e6b021c04481f503491cce399882906962002399c3450682201a397c86906f620ca38fc087011213540a481a689ab021c04481a482e705cc3d384d50e3e1afc42f471f82e61e9c38f811f10060d0441246998d32122a38fc1730f4e13544128087011206840f988470e3e066c19e88028e3f18bc7b1834510bd13560438089029a05440d04173904a0234044871f1eca217c328817309e6135426d850309fe05ec425884d094e1cbc42880c50176021c044885b0942122433287790f021cfc1f3848b0a8606540c78e1682e7030c1cc81728d131a243c647318d8610d2397c34705ba1f12396c6410cca1de4395c7590d2a184c2164173904a1c7c7b2885f0ca21904395834110060e8c16781ff02921f94428818b06ee214c10f828302e6212c27b8d9f0cf905ce35e8247109a0efc0b9472b904a1c967b2885f068e1f12391ce3d032a3852390c18f0322381238fc71f1eca217a38fc847068a209238dc277016d1bc6105827704c51a9e02a80a6886f26cc1e389a28823050c254824509d613b423c8f3286bb0a441ae42198432086c31e440d8246062a1efc0eb038e0332163c2b5041a0a7214fc3c91ea105ce3398f508023156c128400988c6169c16380d5086e025c35386f1081a0f7c2088009002219bc0b9829e8e33036436f47178b820a9238ac5650cba18f2389c0c10bc91c4606082630e1f006c0cf46d588e61b521c0c1af07011c3613d82e68e1703840534705814206a237fca5106e627f237ec37512491b4e0ff86d28df714942aa46f98096067a37bc91b06e22bfa37ac55908591bce08f819a8ddb049c0cd46e98c5e066a371c4b105251b7607d81828db312ac12246d78b7e1a0236ac3b304911b4e2aa854f0d9f14941d143db80b20f521e8c3d1003a0f6a366c3270d971a5c2f946c581c6029a361c3a906511afe32b8f628d7b12ac14a46bb8e7e1d64217861708691ae639f84348d6f19e434046b58cee1a02359c1430d63197c27846af85ea1a42356c65f06691aa625482948d23197c0a183348d1f1934340468d83f20e8a345c65f028613fc27546898e82122a201c403065d1a1e11a85d0855304ac154468582420a5233ecf790cc919ee095818a833307640cc466f810a118c14b409b8136033404381a48cd7351c81b8fe68ccf00f403080d30cce0034334c6c10d4d199e0ca80948c63193412046218ac6067230ec5330962092a07fc1c901fe060a2b7c31b1f7d077604a856f03b9181608181828c0312c4295824a8bf7136c0b345dd847a08fc17b819a8a33016428c40cf8ad6033a22dc5dd08b6119477945dd9e0a116477a43b5876e0ed431e44ef89de0f4a2edc46d0491175e25482448bab07141ca45d388f609222e8c2f51eb116f603481cf019916ee2e0828e8b7317f417341d580d207522dbc6050d0116d62e382c08b5b039c024819e8a4b074c29245ab83a63d222d4c5e70bca16962b1828e8aeb176c06645738b8a1a022b8c03700e915be81286da8a9701340cf454989de0f5a2a3c0350322036a1aec69b06b914f623e85e68a2316fc14743218a220c82294c439012d004e7aa80128a471804340451f87560f4a28ec02f07a9146e32486808a3313241eb45179e9a090a289c47b1e651446375835b06a1040601581010336090a18fc6c1063d143e1d583d689df0ec41d7863c89a31a4c3528074867303b424e4331866218bc19c4099803a0262267c12309dd00360d7800c899b01b429e44cb80fe1a42003c0071e71131e1fd8f5680eb017c03a44c58ce216b2207c6710b550946321857280c7018c128409580fe02521efc085081d019603283de84ab018c12a425980c6096212bc06304ad04de03081368273018409c4411810a104204bc07f012d0c2e323830a8987191426344c18c8a1312245c64509850a7e041829e86bb19d41ae44678ce6144a1b1c67506c50d7e33a835e886b191426044318c8615d2217c6430add10b6321857088571df43ad44138f161b4a14bc783052d10363c1872c88171c6c38844098e361c12202c71b0dfd100e38d86d687cf1d543a943d98eaa1d1a1d4c7550e890e9e3aa8738873b1d5436a438d8ee21cda1c5c7710e550e263b8875c864b1e5419243878e9a1c321b0c7670e950d6e3b3870a86471e14191433b8f0a1b8a197c7930cf50ca63c8867a864f1e3c33d43258ee61872009c68d00250c8e342801281b7035c02f80da858b0d640db82c5070d0c8603186ac863f03dc03087e8862b195c7c343138c923d12188c0e91e610c3e07685488157021c05540a7810e029a154c64d062509860358260854f023421542a58cee16da134c06b04d10996035826484c701ac131426780d6099a151c08b05510a7604582a28537022c792429981160a9a14ac64b09990a4e33c8518851f19dc2dd428d8cf2146a129c6790a39092e33c8516849301b41f340a5810e0292051c087014502a604380a8848f192c26842458c96132a0edc64b099d074633b85b8837f) (ReplayFast.packedGroup 6 0x1eae77e83fb1dfd1ea630185a28f4f107c0ce47a58b92028422947a18f4236dc6d681911b691e863d08db1032637223d0c195031e36ba3cec22908611e6e2ac842e8f3301b43cc83f107ee391a3ccc06d00ce36ec1f48db88f2f008c00a83d68f2b0fc46fe47938cae06223c8c06d00d212a4276478f8cb206223c5c2d7047d1e1e035806905ea0cda318c63105811e1600d82608f073d4c124477d8bbe158c2c44777842a09823b9c1bb01e615ba3b8c4b3077618f212cc2c304b1105e20b861c8edf1934790476d8ef21d64217476987921d9e2ad842e8ebb12c412586d509e11d6e1e3842e8ea707147d4474989ea1d161e486ba897b185c25e82508e4b1dac2f9443d86ee024c193838d0879178e02a80aa8b4b023404585a4849b0d8c12685e30cae09322f1c2d70b3a0622126c36305ae166c1b182d70e92009c130836305ae01f404680870116093439287c30bc6170c14787cf058207442ab821f0b9a17bc3aa842c8bc71f4406287d30bc6173c736831d1d711c963928347106d1c963928753068e1d1441a475588561db23a2c75506d60d9c3d2874510011d56320867504da3d3c37a4753804e098439280c3011602243a9424d804e098439280c301160224459883f0fba09343a9cea51cfa0d641cc8ea88e8b047c3a24749917620ec1a387d48e4b0d8c41282cf0e491d16043808903e60682391c63b1eb10d8e1b188628d7f0314046808b0c56195439b436386c63d94460467d903204343dd4547835a151a280c50b1ec50e9e28086be86c721143fc867d00fa1cbc1d38745072219041a08363111a1c8c407436385e60da433a8087002e02240b8832f06c6102c3a4835f055e0c6418d8e530e3639423a2c07d0f5e0d043d087238a0e07fc0938160874f1fe433e807d0e5e1ef41d3829105e60da4320808701160d741b188a50636382c0c881ff1cad0e9e3fc867d00fa17c439787bd0e4622741a088110c9a0e9c05c8878874f19d443f83690c82227444d8329074e10cc04983cb0e8a10f42df8485113d1d2e0ff83a28e930bcc703831b06bd1d16179865106d2190433a808d010e022c0138089051e18dc2ab856304a61d2c13480930e8a1d2238fc08d010e00a400b85c10e3d1d361e5842e8e9721d479384a710ed1d26703831d1c251d1e10f8f508e770ea421a467d8ff219f439d865106d2190433a86950ef213ec332473b810e022439d87a48e5f021c044873a8cfb1fe42f8808b011219f4397882f072220c40b884fb09fe1d1c73f829110711d1e3258087011213fc70c8093017220aa397c67d11161fe433e872f072214e403e80c50186023404584a90a6e13fc2758f470cb61cde14781bf0b7e179a397c6410e5e0bcc3288737072222dc1b482f305220d8c3a2c17111311cde1b486751ee6023404488830522156c1b1832502e21294129887c8e5f0bcc1a0872f06d2220445383910522223c0b883628e5f023401480170116220440986ed024e18ec31c828f0b820f540ed467d8ff213dc39783a90cfa18443288435079220d233ec4f706d2190433a867c8e671de4332472f86d2190433a83288e47030c0ff872187320e8a337c5c50cdd1c7e1eb84508e070e24381445f810e022422f46a589fa1aa234dce4103223802337c08d010e124c22745f1818602341cc800488bf07e40d243d9894e122a1c8c08d011212ac1294383806a01d203ec07d07061414460438380fa0e0a1b1c675011602241b18c9d0d350e1e3b7832687071afc460437f864e0e24217437d8b5207421aec67506d20d7214bc3270d2e17c20b9c55b0859044611a82c082170a5c1c1407d8e3e05cc061808701120444281814d02a20e1c1ec839100fa042c3a281710705042e04487a5105220cc0b881d91ce501f61ec8387022205440a9814d09fe140c26d871f02e60234043807d01121cbc22f87a50f2e20bc414817103b20df41bf8e371c1e39d473c8dc9069e042c2308ff088bf1d241ecc71f0f7a05cc088814d08be0e1c0a8867506d605c41d1837907b1117e17682f305e2066c40043d986be102c320832e870f04440a684f30e7a1c7c0b988310f5a0dac3288341101e062c447821f0e590446088873d11310a5e3908e450326387a088c1110e922112088c3d90d521c7c0b9811103fe0a5c1c38171070a1d1a1c3c74b02cd0e1627c888a87071c8c73942978f4a20bc0b884f90e8d04461cd83d90d521c7c0b9808701121ccc0a7875302e2044441787371c7e38646e6810d0216034414b835100ea0e1c3524297804e0224135827104c239ea088c6a90ea605c41b581d70cea044443f874d0336062c31c82970316087c320889b06523d441ce84bf032d0a5e04680870116022470c8e7f068e1f3411a87ed0522024c44e85bb10f10446179817106d6190433a90750112053c08886a907060e1414b84f7002e02241a08347063220343e3864d03161a0415e82830e3639f214bc08d010e01f401380891c7e3a2470c8dcd068e0c6401e805f01a201d473d869d04d219bc14b8e8d08be161474347538f4a1ebc3d584f70ca20d041a387a10f36062c10f82350f621e741b4872c8e670f64354871f02e61ccc3d2873702e21d1e04380890e8e38fa399d0810e651d361a088108e67059c399874b86821e840b5818a8e670bcc39947479cee065470c43d98186)) (q (ReplayFast.packedGroup 6 0x1d822f6c4890e9217b2604c2290de9301627a894290db190c4364c0189d613b423c853697f7032c24e41a78c9e22d206fc4751a8d015606f8055034d2fde2e78bb2887719c45e7440788ea0a9a1c6c4a7080e13d41e28483086a10ec1c6874281bf068c0d380df014d06e600d81b8966318443984a638ce22cc2504ca0914c60dbc4ef496d97ee0d144b64bf792d20d3c5184acd8ca2193c5664bf389f62e125f7c4f515c52fb6569833f13692fa61a6834113012f8e0a48f36968713ec5a14bdf94e22a0c27a8a7694e313ec27c8a70956f13e4564499f956e0cf419f899e92fb0d2c1a6834112f9266e1a5834d1335119e043808d017603142334bd98ca2193c5794bd58ca23dea4aec95d14c52f4e532836f13c12ea60e281a2974f03841734a5d94ba29925d2c089010e069a5d1c6730ce22e9255bc98706922ada5d0c34110812e6e1b6837314152dae090907696b326cc1a0834b15612cfe1a08ade96730d045724b318ce62e9a189c59506252ca611483731ea12a863398aa08eab1e743aa85f29643194457b470189e61af230cc7010c320c2a58fc37311d128261b68373141126ce4d98b4c963b014407080a2909321245324b1186ea0dcc4724b0186820d344c24afb8242076a57acf230cc91b4e28386d28333024c0cc49d58c8e2752577c65b0c792b761d683da943312ac02d805703b5250e1e48a188e771cec3af48ef928623641b788ee95b70db41ba837311bd2b662c4858f0b26098255ec34115d92abe1e58730954f13d41e48434954b0f2466e4aa1894e1cc254ec3cb0d752a464ba83471475297e1e58a1994321d0c21a49d586e6275252ec34f12f1296e27b8ae090ff19c443f4a4b8c3e188c2c44a4781260c9c05982b29347268c3af4967844e259a329c2ef0ca60c9251fc65d066d1cc63228730946f197c0a184ea945f19644eb4a2b85be03322c8c65d0b2121fe43f878c94330e243b34a1780a602aa4f8c62f0311275e2cb818893ab08a443649bd8ab619c41bf45918b2206224b5c37713c1250e1bb837113ad243e4878a7712d62d1a487c943121d26e62ad875a936f1c0c185461b8ebe1d8420483a90c360c2a4d9c33d15c5186e30d84c093470ea4261496d868e25b24ccc34b167d264e1ba8952931f11ac15346c38d86130a4c6c65b0b1125ce1d98473054d25ae19e8ad292bb25dc1a18a4292b329e45a4834b173121b6338855b2039195632a858e8a83196c2c744a38a82128c332483d8c82190c544482786622162402c805107a21b41a0882692ab0d9c5844949869e25c24a3c34b069a26824a2c01d0481250e1a58341155924de1a58b4a90b30d2c42c493586822aba499c4b30061249e2618435061212f248ec34b16a52466082870492230d1452e490f94aa0d1451a487790ee296a465c8cb14b1242e1a28a3690d3079c06646fd86ce1bf23e3c8690f8d23ee1d4875e91c723ec1b88a5c91af0d2c5ad48cd86962d12465c345147123161ba836d125d22ce47f837114c5229e1ba8960914b140c273489f88ee179244ec7711fcd226e2ac837e8e9f12243a7489986ea25622f6c76b0bd9225e32a8588912b07ac1d14893859201ca448c4b50c79223e4b983471471223625a81450d61220e1e486bb0ef1220602d83d68ecb23141a388ea898b156c262876510ff10ac3b4487d949e25ac1a38a2e90f70b54066483d86960cf441e487996a20cf4575487590ea2d4a43bc345147521d61a58bc88703257c0868b9480c301841c0486986ce0dd4490401187920042433c10d12b521364268a4706d623ba431c86306ea0db4493486391e60dc452a485b891217ca0cbc1d9032d21661a08ab290af084c151485583b22d72429c1c1040121466668da30a763642427c10d105b22141a0882c902f0d9c1ba836d122d20164028817068a1ff2426c37106ca23b2424c34514891f1e525836b11f907763388a928203034c0ee40f981f20402318c67f0c6101ce1388072882313fc20847ab89021eaa3e2c36b1ef914a63e287c681ab03542944515839a14523f3c6a50fcd025e01e80968e1b039c386400d80c20032265c0d10995211e2c9824890870f54122483f81c202a241dc1ff0a9d20e60fc8550906f184c197483380560064120483184160992415c31d00c520a631c858c89a30c7413880f3006e20a47df80b5015a134412b4829806e09c43638f550d261a8c12b80af00e9209631d833684b309dc7cf4063840a09b4031420984120962411c057025d1bde37b836506d6249a3dec37506ee277a3d5c3f10fa1131e3d58df9098e37ea3d5c7bd0f55204e1e38b78816303dc0c880d30161204610282c900c5203e106823e901b073436e48078ace00c2400c4f70e5915be06b8074816306bc1cf80b10add145623a85150a6d1fde2e08569083a06723fac2e30b8e0baa3f6c1cf072d1fae312861f09e11fa62538434894b129427846b98ef2129c35c474f8e9e150a3f3c06900da13a406480c70d7a14da3eac1bd208d1f4677383f71df9025e0ca80d3012d1f3e03680671be637b41f48df88f9b0fa46e247cb8c7618bc27847c79dce0fe477f47c587da0fcc77747c39ae20fdc6aa47bd87e60fc478547b585864052208c65f08211ece6f983eb1bd91ec62e386808f5f008c00a864b07ad1eb6064806b00ce008c7f6800b02e9) (q (ReplayFast.packedGroup 6 0x2fbe30f86250052031442384ed028601f24d2c4f317de12644d24bef85ba01e427981050c92192c3268d4917dd366632686490c962f7c63182291b2b2e2427a8bac9b1b13e46c64d8f8cfe18246be861f0c4a3d2c066847b09cd363627d8b7e9b13192c2874d87819619fc2378f4a9b0b21a406681cd0345360e324864b189d360630f8625038e070c2754d7f83e6059a33ec1050c92192c3268ba50cfa221a6bec61f0c4a01a403684ec9af316b40b34d778b4630fa6b9c5c30ac60a92195c58f0eee0cac31e4d6f8c863d3a65ac369196935b635d87328a3b006c28e4d6588fa0f7a3f4c47d08ea1882394c3fd0e521fa26b0c4a91abb197c0a184ec81bb192c35b4049809203726abc0530d891a2e254868a95eb1da427c8af49aa71a9427e8d4f80b209126a4c14302c5351e23e85e495b7158c56d4d3f8bb2188264ac319192934ee0ca818f1c25325616482568103020c0408e80984b165c3364c21984a32540ca8c20984b064c0c78c249a6f34dc70146cf82861b3a69bce3b0322390a697c9c512ee08a44b242238446089454446cf80d215542a7807d0d9d1fce45687f304522062696c02907a903de07b904687630ec41ea4d2984320a720d8c1b11ca9349e1148d049a4b02fc065849e9a3f006468f4d2385e60d7a690c1cd0305347e01683d48427084c1304d1b847a02dc68bc2f500ae066a529ca5315560d2c5194a53868a0d045294d1582860592688cd0b14ba1d8a687cc65006204540cd4d0b8aca0f8c2c64d0785ea32e665c8c929a0b190c396860f0c1a4072681c63b0c5e13aa67fc1270315316657a843096ab109c1254af1a0760d7a334c6790d1d09965788b55067a2a3210dcc591996316a10ac21504c905b6074806703a605b204bcfc9053a086c0ce400d812e19a400645b38b66179267dc2d3048533e633a836b1ef51ca639f872890b7216c45e4cf580d601a419847d185e20d9c1af47cf8f9e1f443d583ed1dd933be036806b00d2398472e85791cbd195e32b88bf103a197c5d047878cbe1e1a674c65117ed33960358069196718e43158336864b0bb419248c585120b3c12146998d3219922c2c58504c521367b78240902f205c426419786e2065a459c8c511651186290846095b716fc65948ef95b623ba41ec6471079140632c850090230c644084c9f835e327a671c6430d291cae321872a99bf08d47ac43d380b20f4a66dc21f0861335e33a836b0d293356283883a99a317a43044b8189f213ec5c04451810e02342284ccf811202341294b598a5237ea0a2c14509da3244275413d827a0cda35cc6b919962bf419e8a9881bb037405348cb96b2232a665c34506962912664c6390c560cd2663c1f90351187612582530c3a07340664cc58cba1632569c14102c92ade55b8ad2998712ac2578f8c83031cf40c08030991b32345b04cbf838a068265ec4b3077932ee15182c09973082c3b14cb585220ac259ac6750ce22cd2591c6730cea2c8a659c5d90549224632d8890995f0a6c61f405d823a0172652c08d194932b634090a1034932ae048828c97f702fc5fd40d59d2a3b6c29d8ede8083010406a4ca9a0c60e8a653c1cb1f1932961d6803099470da41b389e0993b2e6464e8bba993f03cc8234c5b98b62df2230c46108b532765e78b7d071a2eaa64dcbd91ef52ade27d8ab69933124c3624c97828e0cda649c2630ec5324623c824898db31b45164c8d96760dec57e4c8b9f1a068a4c4c34f068a26220c0c4b90302322c20382529917092c14982a703023d4a643c17f052532164da84f5138132064e08483135931f61b4836f161931e663286f298ef0eac3c1499b875631922fdc5fb02b925264cd894914a931be05f839498db2f3c1488b3a8f2b3c043ca8f0c98d70a741474119823200c2632c2f705f200c252ec2fb14b925b6035896c98c7287427a8a1294bb0bf4018494794ba251c4e9834916c131865ef834b1685313e6278bf389f22fca62fc143146e13a4259824898b70f145cc4c5996820f145a44c578142113a62ac1430661314e08f818a97df2f7c5a1834b067a2b4e5f78ad296872d0c5a384f516992d0e27c8b42989f2e6427a8bba989b07d42a94c4b97b2199235ccb6116ae2d245a586b91efd31264da834914ed311e0a386b090d307c44344a5d94ba2a62621ca45068e25e24cfc4850d9925f6241897c92db01a40638395066125764b6895c92fb0f1427a8eea92bb267c4ae496d92fa25b2620cba110391ad62e186b494af295c5a44937926e29f261fc65b0b1530f67328dc107e2398a61dc229044e259261bc1f50aa930c63178f62985f2d7c1a58a96985b305c7ac4c278b961a02611cc0b056505ce2e78172892b125424680cc983f0d2c545491d923a2a2a43bcb53068a2bb242cc85910ed307632d863d100f15944034c1b805e08fa60bc231047200c2607c97906822622424c84906820d2c55c4bd396b60d1457b4b9b97362f4a52bc34b14f126ce1a28b48926b2a645b0833d15f9242e0ab8c0e8ec7197c7c0471589661c52207c9b315050ab6156834b12150ab649a8a5682e7190c1c385ef0ed61d643b18173055a103a5fbc6651e4605ca4b3c22912cd027e04f81a897732fdc5dc4c1394460dcc545496792ce27824dec6431379142609085090529103e2ad840e981f05242764c0b880a) (ReplayFast.packedGroup 6 0x36446788c1507e20fdc1878d7a80c70fc46bd403d95d20b745594037801200cc6ce80091b2200cc01b826b02a2056c6478c1501e603642b8869d0d8204dc3b98317007a352a01bc6490cfe193401b89771b3a140c0ad8a831b223054244827304e20fc454a8cf11a2635ec304820b0b0900de6ce80eb020a187c31386490cfe19343128503006e25743488f81038a08047af82eb0c1201ac5d288cf1e9611ec359403782b6140c0a886270c9619341d086910ea600dc1a381f112ea09841e4801b005e0f5c6b340378c9a25a451c8d91182a12241398a41006e33c2004c00904fa0a0c143826b00660414313876300c6362c6868163182233ac06c86df0d3a1b944088d4307421fb2031c00904fa189c3b18283050e09ac3248151007a07c4031839b05ba16642bb821b00f6028c66981e318e9028e164825680f702d40dd825718e9018e004827d02a2189c3b1803d03e2140c14380eb00660414324864d0c4a201403184d700f6079c1008853038206ac14980a3029d079e0828ba503ce100212bc2570dd61b947aa869d0ee62f9c644871918e1086e67e8c7b09a22ffa0f8c1f119fa0c7463d41c18c961924326890f07922bac4138a3a829f31fc6018d011a66356406c889281470f74324864b0c9a243c40283bf0a1e0eac00b884710d22c8c05188cb055a332c394848916bd028e32586490c9a243c4a888b30c9219347a88aa1061229ea03dc61f07ca11cc3ae807a80c7140c324861f04fa189c3b181510c9a201403180eb0c461894278858f038e08045d2840108ea14cc03dc6490c9619fc32686b9077e112c10d406381d6188c30f86490c4a17f42cc857b09e20d840e38ba5040100f60e283a1072d0026324864d128e192400485fd0b4500261d086270d22002201bc2d7047900260198631007a00246c58d811afa19242cf85a31eba0f941f88d74801300cc01e80370ea618c41d080eb0c46187c324864b0c4a01ec0a881f303d6167c2d180630aee0b5c2c784f115b2084c7db8475003600bc22a80a307ae00240a787730d921c9c3e183f100ca0f046ac414f99060fb463f407b8c62188c30f8649038201ec031814e83e30c6c18c8c7480c71924162403d8c620e841cd8649007a056c03181c100f607c4162c06d0b3e168c1f28f5c83e3188c30f8649029f163c2cf407b8382098401581f30305018e5ff86490c9a2fac031821304b22fe45f88359061221f2031cc19059a188c30f8bf50632018c363877317ce137c603858f207d018e18c807b0d260b140318bf9058e2fc201ec6310c3e19243128c111afa36040a784ed09d611e47ae85a2806704142798033007a138c33e81f1097e050c22347538c92192c326875317da29da3a9c64b17d2192c32686cf946a0d1c4b844bf820a13cc0f886cf03f636043a944478c92192c3268bdf088e12fa318c0270116005c043863106c51d4e30f862509d613b423c80cd199e3002367cd810c9219344ae8201028603940b141f18c3e19243268625174a07cc0f8895d028628dc27684791b0919f62798d7c8a8313ec4d845278c0e339a271c03d03fe00cc27986270c9219344ae8da10d2100f62798105007a059a24ac2bb047900f60198105092a13cc0b086490c96193401e86cf17be050c25fcab7067e0d044da4495806613cc08284bf0b5a06a422385551f26359c27981050c9216b42d181a9088e181c2aa44478c92192c3268bdf021a13d427c894a8623181c2d140ed83f2153a019c033109603b42238287020a13cc223849500ee36241888d66892b07fc367816086230c441fa8d90888f13cc082816703fe360a187cd6700b63622076c03309e60414324864b0c9a0c3c076816102d60a1c367852719e10c3e42584f3020a188c30f86490c4a058c0b38d7d1a92139c03e830f098e16641b0cd6504fa1502076c4f30c3e18940a784ec806700cc143803300ee03b46c4864b07a20efc6bd83ef1b22111c13d8c4517ba0414311861f0c9218fc326858d06c2053c01e8ccd035213e40ca88b312a2226c4ab436189e6187c31284ec81db00cc03c8067109613cc082867f01da359c25f83eb07ea00f46bd8d9102c20c44236849f03da114424a40ed850e00ce3d7884b006609ac27981050c92192c326816302ce01a44d2803d09ea2f8427c83fb0cfa0d846c484e300b603b42a68ce70a4f0c245ef40ed82c6059c0e1806908da03b406643618c92359c6ac85990afe15ec236830f01da15dc6808d6b1ac611a43a986eb0dca0d8434e8075015a149a3a9cc950f6a34cc3a98d1c97c30414279884b0f5e059c30f862507f60fcc6b8830f09cd269608284f313491ebe27981050f5e300c4d2c4bf007a058a3d7c64b134a2fc460a884b09e60414324864d02c6059c1848bdf03fa352403e81c30f5e19242cc8be1181b0f940664be18f5e187c31284e70a5e03324d2c283182900f6324864b0c9a050c48740338c9600cc01b803d008a300c5f083d10a1e111c60383ef18192546324864d151204344a848798c92193443c8a888013328468c8c331aa234f469c81930011212e16e8d83134a13cc6d18d7d10962fbc06681ed0a62153a5f7c52f09221532425c4f30c960224045801700522fbc1eb8d67196234ac6a584bf06b2212a6d2c10d1731368e2798d831b430e540f681d30a9d366e4a5810d1705)))) (q (q (ReplayFast.packedGroup 6 0x3bbc1fb8dfa81fb03f449947e384f60cc20fdc1fb1f05154e297855308da13a20c2c0fb03091f1602880a4881f196c12e8f8118aa050c31d84eb09da31bc23c81d3019909ce465840e84db09cc138826d1ba51e9e2e087a68f8700bc14e47af8056006411f4785984610b236bc6770dad1dce1e781da8ecf345c2e847658c221834344458989660f8c27645658aca0f8c2c4473780ae01340b1472980620454426471b85ea1d8a199c2f50ba23dbc19980570e351c9e316863b06691c662c283f71be11c3e2b185988df3171c2e4849e800319dc6a38000876316fc1d8819c8dd303bc7a146a989fe1aa236fc3bf19b51b2631786f28d8f172462b46b98c7218ac19946ad839632fa220c4410d8a00744c746a18b92114a33ec5e10bce11dc147463d9e42127a104d04f0411161e03680cd00520922074c0e90cf9160e077906a81af160c2c3863c80e7035c03945ff8bfe128234dc0cb017e1282349c57f04c5075607581d48cfb3cac00e819e8ccf019c07380cc8b6b039c38745a584f61e140cf426f84de13c22c2c5851bd60fc4775458587d20fb46fb457b90ea2a2a2b8cb5716660dec579453b95da2d4c1bd8b2e89c71374269863c89a3282c4f5837b13f9132e52e86ac828f051c25fc65f09d5125637c8160888f0144097443985a60b5c202c6490c9a251a200c61f0c4e0cda1e0c04f033d0e961d683d68427099c1098ada84e73a6c1398dda83db07b42a9439f8a6e079c066438d8452282a0c8cad516360dec5a44101832204021b0c64708790d661f883e91bd902c67458edb1cd23a640588e348637006c01783d6861f0d3c43541d983b21f12171c4a915dd0b36404834b10c90b260958ba485270a4c40183690fc50b1608f8ba4849707c412542ad811a022c2884111810e022c088429386ce0dcc3f2424b810e022c2da41f1802e009c67d824083cf19e406280c3011a022465541e38b8616920e0c62f0c7216220d5c659030d064e34d8e388307386c73781931c81053e0c98e1c826f18bc414410f8dd20622079c08d011218b412940db818a02340458736811f0b3c1b14043846a314a01ec02d096e00ce1298d210495004e0f981210e09003607080a480130414324864b0c9a00240098309011e0d040068137008600cc56882dd121d00ce38e864b0086036c564400d801200cc00983070612023c1a0834b069a0434082871d007a003446381c1130500f638e8043007a3414570403d8c7e043c079803c821f0f24400860d1ea1023e0a7801306120024324864b011e2d1c0878137801a1d4a087c64b0c921c745c182dd172a036e2448d910506339a047c0090306023c082828102ba059c14184df00c5023e0c18013021a053c1848009020a192467380db011e06a4497871d05ba06ac4af40db80260c240198ceb03060434087814f060e00240828043196e09ac38e813703c6054c26d8bf119da06cc06d41e382ba31c413d831d19a504de3248aeb15c60f2409b41838026043418480090066041432481830e3a078c19f891303822b8a0f1c71d0c9223544e081c18352070465b8ceb19ce14ec67685ad03cd070632684948307004c1848009001b0c5c082814302ba039c0b5819f0b5a32dc6738c71009e30a466e84390019053e004810500260d240a781e3021a07040d18183061232dc1cf8cd903960e6c1ca4183801204140c1814e83c71924325864d008631220e0c1050c92010c46a4183828605ac0ae414f80260cf41cd8309060e002408286490c961934487887912ba1c740868ae3122606a41e4808f026f192431f813715f20b4c4f482b30382101441b40138026053a09bc63f01e712245ed86cc8087187c3138f81028609ec0ae4013801204140c1801302ba050c09b401387360d3c1a281f10066187c313807704f60a04143801303c60cda009c345073600cc324864b0c9a243c51d87ff0ff60f246ce8d13199a33c46b38153040a010c1eb8c8f074a03cc0098c9e83e30414324864b0c9a25744a489750286057407385ad033e0b8c02783c9055631fc66086671871060e00480330c9219340c1855103e20ab452c82c512ba0a4c42842c58aa2193452c828710a10ab61568077050e078c2a8861f0c96193431284f11b1229e44288d67079229fa156c3a3020a1934156838f0396068c2d68c210ec90ab607382c9055a0b12164c0670c4e1894359819f0036005c6068c92858b15443268851111d0ab63268c430527187c31386490c4a3e04359857f0b3d086e1e5876683e30024019810502ce057426f8143028207c41cb864d1516193452286510c9a018c33287790efe1a5c10d825705ba1d143a942578c46187c32485a30b3209f42c7421b8b9a17f42f78a9680c730540318d9083e319341d18a64830700240198105030617ea0f3c4db02b9060e31386490c9a060c1d1869112ba28c413d828703e2078e0a98d9c8307074c0c181430731060e0e980e700ce041430f86270c9619fc32681610a0607147c0827b0b5a067c0d4801b002e00640278183192603342298c210fd214cc47888f311ee23d41c688fc838b074c1cc41c18566302c12841ab8c92192c2448d9a82a31a84265414f8c9a192454c41378c9a332a06cc419033902d630f86252111028e2c7859880f70b5c1b140379e461bd2004c033001200dc6ce830902b6) (ReplayFast.packedGroup 6 0xf640ef4067917e008427b878b003e19943c083e70ef21cfc03480670a8614fc0eb852102ba10040828f5907b20a0c3d481de803f1e1c3d140158f2222fc063806900ce007c00a806d025e05741d0806900d60cc4620406d8f22195c45188bf018e01a403381f302ba04140368611094901b645f84f70f16031c24587430d2e1f7c16e885a8047183430a86988043008c063878b0fb20b3c03580670512005401088ab048601b427980c70f161f6416787f108d21ee41bb864300d2019c42e8675017a057408281271052221205ec0c70f161f6416787f10f720ddc16e88b903ae07fc3a7406d818e1e2c01187d900ce0b74064806d0f26100c263402380da019c0118015034e02f43768793114613ec1eb8b58834f031c05e878b019201b40338023002a1e1c28184ff1146069c08287cb05ba0f5c2018358834f140c45184ff017a1e1c063878b0192008c00a81a70f960b741eb84030f31069e281878b034e1f7a0efc6690f91069e06380c900da019c01182dd080614641ac40bd817a069c430879700da1f3a0d3c7910cae228c063806d00d601a403381df19ea33941d08cc502ba04140d384a58f16031c3ef888905ba129445e41df83be1e7c5d0865711461e2c06387bf0ffa0b7432884a510291e7e063806900ce04140ae81f30f3e213c40e41df905a202a05ec0c700d6019c00a8021118a1e2c3d680c9017a1efc1a087c103be1a042db86f905cd129627d806d00d2085c34c852109491f2e033806902ba075c0b184f30f820d043df819b0802148425187a38ca221023cfc7a306821e7a3ccc06d00ce1e647258e4907da36f23c5c0c70fce09ac3d68023002a00843e582d70fe222ac11f878b044a1ea47c28681110a0f5c55247cb84d601ac03380150042168c13687cb04811fd628187928fcf0d1c420834d00d61c6c40e479189fe1e443f342a982561fd415447cb8f5a0054010868f057a08fa200c06d00d21f2a0f2c5c50d1d077e0358069080102b60f280ad03bd11a6063806900ce07cc234478b818e01ac033801500421e2c13648618a0e1e4e063806900ce07fc0b24791824e1e42234c11f02b90cf60958468818f25b40638871117e0d1442040c792da21c43c98841018e165c4ce40c79082031c1cb879310e203240358023002a22bc1a1833d0fbe20742ca85e7116a0a0c4308cff06f60f5c4448cef07920c74753499d86861f7a3a7c74f1145266e321889a91f32c444ee837711f1177602d85dc931f05ac368815c92eb04e477049719d4a09c46ee49698c7218bc31a863b0eee163247fc5a30b191bb609386ed0feb18ec14a40a384f2028a3d5cd29051d0d663fa87ab06b237ca3facdf91dda0fb477e44698dda18ec0ed4463843e34120f6c2fd0d21064e28181ec8307060c0c94195a0ee1fd20c7c67f0c11060e0c18195031e384222ec45d08d2118c78244b99dde3bfc1f48f0a810b030c1ca40838c8619145c4407f810601fc0428e2a866b197417a833488b312e425b8030837706ec5758985069e2aca0ddc1bb138a0d0c5a841bb868e0d144ce41b788b2117422b8ef88003000400241b586d60d9c47f41b18cea2cea0d7c5c30ad60a8415241ad835a06d40d781bb1ce506b60d881ad036e39620d8c1b11c9d259e11a818a92bb072c30249518ad215ac08b41bd9de23afc2d38ee8836706cc0de8e5a91bb0d9c46e493992f2089411389e089d712c4275493586ee27ba0e1c1cf03860e8c85449338c0a040c063803d18c9100e07784a0832f100c0cb474d8796268c3a641e1839a0782497c5590eb5245e24385f28a9712a435484ff11ea045c1d5824481cb03942a548fd802e34b247dc249188d051e2988146870700b400e812e846f2ae41a389a0845f08bc11b803081a303441c148f796ce043449c47918cae1e4242acbb710aa257a081c10302f9106e1b38694824b192c2b94117822e049401842e38c960b8a01ec41b007901960778064856f0adc5d345658cb615922d2c0e70b4923d627f8d6091e3196c68545b388ee16ca46fc5bf1a7d233e2548d52839307247d9461d896218722e3c5c7197506661b7819882e719c40b948cb8602259a07cc01901f1224e0ce847b0199209602b8f6c81ef06d407b45858c5a2092232c4650b0a0fcc1f783eb1bd11196232889307f20fd46f748939dc60fec6f3446588ca3b923b6c3cb09ee35b238cc1270d511c0e320878d1ef610ac307875a8df712042f9469d9ef61994309876c843b097c10e46898c8a1a22341c6fb0d1915362a682448bff23ec21744658e323bea178c42d0e060bc2127c849126904e65e68bd10b9e2f3a02fc07f00be3fca032c4710bfd003e068803500ea1a743608f9100fe017c0de84650faa1a0c0078139049e0192447c65b09d9109630e8425019a21f629a8c8690f30ddc52348758ac6159c151486b8bce06722a6c54d17c6153a178c2f106ce0c2a432cc311eb121460b88d229097087c62948479ede174409180b6906f13d41e4892690530f24361482781de1c72408c3c9078e2d92404c6270ec517e62fc8c6a900b17e434048039006237c1b288dc90070dbc1b489168fff01b44cd46c38c8a1b0a21bc7ff13520f1421b480180b215223ffc3c9086d1e3e2ca878e8ff709ec1314051834a01440d147ed8176030c10047e98f1a184c21747e59e16)) (q (ReplayFast.packedGroup 6 0x236e1b8836512050dbe1b8836f11b504b631d812c917b141c07642fd8c5e0bf2200c4f708011fa61b488bc832714c40c9479781821e5a041c64101051ca639482408f3f190c3f447658cbe1e7a305c60b0ec9109625884248ca7191c32942659222099243ec87d18c51e5e062879690fb13e427d8a108def11641cc46858d0a0dac49a468592360da447041cf839e0ddc1b48920839f27dc1b588e681bf037c0e784f30dee200c379863b0d0a13e449646f7846a010c67f84f90ded073e06f81cf10060e147ba8c5310fa25cc10f8ce8839f037c11a804319fe073c37b892912872bd43088942925b24b44ff836915fd24b61b7836513dd1dce482837713c914be54d836b12090e161c28a0506d22c1a1c2c36f06ca27da0e7c1cf160e0dac49641cf86e20d9449040df839e259c09180df0b920444257823505a2337c317863b19fe1a1c1f18773114a14c429780cc81bf073c11a8cff19be18e41e88687166a18bc31d89670246190434a87790ee6037c25783850cca194442240df87c632f4452852b01bd258e76a8de507da3b3a48fc2a30191222e31c862f0c760ef444f858e8e7b0f2455d46df87920f1c58744c58dbe0cf20e7c0c7039d0ffe33c873d09621e8a0e7c91f1116073c3858877098a258c1e48af7155227ac55083fe911713e426241cf8a06023c0e744c58e16140c4458ad5068a2d240e7c40d0e9612bc1cc83e3039d0ffe1488adf07fe13124b1c6510cca1de44b1834516b5258e3ac87691365247e38c8773966a2fcc7bd86110ca22c8456a894315d904b617b812d0ee61b4a476cec306423ada257c6d311d912b631d84af095a01a245cc8b911920ddc4b148e591ca247c1bb89f291cb0da41b588e4925324a448f8371160525564b5895514c125ae1b2836d149924a61b2836b125123b63c5802b00d11c2e09386a485770aec385440d8472103246cc96b11b20da4476492b83fe059a471c8e306ea0db4495496d88e217924b4c62712d12106420836f06ca27d20a7cd371a76053c73848b592da25ea0f4c3a303d214fa43ec8b510f9257630886510c9e2b345608aaf15cd24464ae83411221257655a834b14791bfe4ae81cb0dbb1b740cd412999461bfa033c129047208c4033498983860e8c0e984f082533d640c581290da5073e0e981cf09d1019e3698067033525ce4b9836f06ca278a4b9ca9b06d2279211bc989046d25b61a38345131525460f581648a9b14ac2a648cf95ce0d0454348c589fe129208cc5070231230e461836506de27e2461ca0706d22c22341c683156d22fe28180ec886b185421a48bd86ee0dcc47648b986d60da446148b586ca0dbc4f945fb8c9a1bcc08f8c530c6a17ea457c3c516e522ae3d4858a91530e8c0f5853e914703041744145896a0512449c3770d8522260ff83a30a9e14942aa4499817e0b9a248c499092216f2442c675163504fe1c7813e90b70e3c42d41458cbe0512072c16301ca058224bc497091e0332100c0c10196080243eca0106d22c0a420ca0306d22c12401c80310820dac1bb89ec90f700bc00e823e90e312c443e4097812e0742434c16102ca012c797486182c2059408e819e90bb141c849485b83d20e8a427c0bf018214da198c9c7065b0d34545413f827e0cc217ec63b065a13c2096c12d05f912962528295048a0f3408b44a5895a129408b83cf048d21061b8880287ab233c1ea45d59a9e0a521eac3d50bad145e2ea805702b912ae255851682fb03ec0be42fd823600c209ec2fd0279145e32586791432145a416c07702b92096290868a903b0bd47b784cf1eb1205607e81150f45202e5ef8341156d201e25987a28a9b12a42a647fd89fa175a2a6c6a509fa15323d8c52b09d50ffe1ff86008bf707d40d487b10ae6355c02485fb0aa11fd605081a48d070d145a140ed83f2117c34180ec8fe307d40d181c902c11fbe2ef80cc8efb177c3be84730c411f9e10c829886ff190c1bf47df839205723ecc05b09491f3e16d80cc8f97049c7b747c980da06fa37dc6fb0f491f06333828888b3072c5d44015802a11623dfc01512a1152e00a854a8f730054412422f802a08ba08bc015022d1ede00a8892884b00542124683802a1a0a3d6c01514551ca600a872881fb005407e47a9802a201a3d1c0151839103e00a840e8f3f00546884575802a15d23ccc0151fbd160e00a858289970054265439f802a0e7a3cbc0151b0d1e4e00a887a8f23005463c478b802a343a3c3c0151ac9060600a81808edb0054434461d802a18723a7c01519491b4e00a8c648d7b005452e4699802a305a1efc01507bd195e00a8fa88b570054369409b802a026a2a1c0150b55149600a85248a7f00547ae44cf802a133a066c015019900c600a8030894b005478c4469843e21b20bdc97302f50f9e1e583e703bd10f608f870488030f2c3b683e78c1e184439d842e83bf2a7439941a78a1630da08cc4932125033e1bc874a8193172405082c0818f097438d40bd802a11645aa803080db0054067406b89fe1af2034c0151859019e00a8129023100567b2801480430fb4756401f8ce610f200ac7f50f22222445f8021114613dc00a8469003e19943bc80c700ce122403482dd059e0a0c3db87ef03160ddc082802319c622a2034c8a3002a22fc01084f70f16007c33287790e7e1e1c3d487cb020a) (q (ReplayFast.packedGroup 6 0xa3459a859f07f6171c29481cf0e0232722e3c5c713990f4e0ab83d30b3e1f92274c4c9033618ec3179088899305240ab84e8897740cc190443d8cb61ea42c7432185ae0d8c17082dd019a070c19083df8316263c454432185ae0d8c454831f05c20b5c1b180cd0e3201cc41f82dd073619341d081cb0d1e20141e886030fca13742698123022a1ddc455824910f609b422d431f8e3201cc34783d10c060d62165c02109920c74190831e858712ec3ff41b3838626241ef84f080e7193442c405f887a06cc161805f1c4a01cc70642c385960b0c76348b587e63c422aac5550a9e03bc2db889388de127a448c135062204c2331cf070cc63b0a060c0c105cd21662db849a8f9b0844271451f898e147c3f2446988d22d621f6c8590f9a0fb41fb8ed290b33b2c6ef83f11d91212633b865b0ac6138c2c648079122201c01846c18b3e1b0241ac6770ac60b8a3f2c7e507f70fec1fc83f51bf10fee6f683fb1dd91f663ec8483091226aa3ecc9bf090a269a164c5d1073104b6164812b02590aa61e888fd0a3a04ac15487d9052920be08f8d7e9057073c5fb88e4901f234c3208cd713291f366f083e91bc5108621080cc899330f426487cd1b851f56143827b026d1f26046841d095d1ece25080c508e21fdc25747b187a21d3c2dd4795893e11c43cc80c50f911dee24d80650fed1dce78a8b7b172a25f45db474d853a126239ec80f09311c8e33e82a48e0f0f44360c49b06b11a8e39e8abe8a5f03ac1734499854a0744046806c88c301641eb445b886e115e74b8e851c66151c6f6435786ae118422d84571e190d5e29780619bb637746e88db31b8e0b0c069831d00c1000e297849906ae000c01a87070d821e543ea8e0c8ab705ac0c5804b05ba3e6a18fc31d063d0c86138832106a20d6c35180d11c520fdc71640af82d6156a010c021015d1c065908f7a8d13306c1eb468592b62e4c514843b112519ee7b782f51a36053419b46638b4e3c42322c7790e7e1dec26186850f19175e1348288863f0d4419087071b7e0c7c6e545c7886e06f22b7ce6b1d6e0c7447642bd8c9a0af4340446d88da100a1ceca13073a28822adcf97031514a629484ac8a5f09c475883f11d6914a613889711d72169c75944f78d360e62057cdd91baa0fa46eb402180420fdc1f88eaa80430084757407586ae1c1c1ad86e50d4615bc03a80d1015e386c704882b1c3913261fb83ed1ccd12661ab835b0d4615bc06884988977016402d818a895b37d46ee85a71bfd126671183f11c4111a629487b2887b3c4c76285a71e110f36781817787e23c3a0b7cf031dee169c760413582ee04d41f4816e848b1324096c3cd0cf501a62568245052a0f3408d812d00d1104e31c83bc873b0f244d1876885230a44509432b8c9a163c19582590e450dbe2e8832982d63452192c645064e0e241e482d9885e185c39841d9874612641cc41bb8ab21d320ccc65f0a06050c3d8415f8c163dea06fc0df17a5029616c80a50b8d037e2eb8aed0332175c32080df10fe2b5206fc0df109206642eb815f03760dbc2978ab882bf037c2eb815f11b614bc0ec8aab0c22198c52f415f82be0dba0eccaf511b506ee21e89728333037c38588590bae037c7b48469137a0efc3fe40df9092175c33886410ee606644b986950f1a1de421587010ed221243b985d70ce206644b986410d2a1de43308aad069e037c55b866483331dcc42481990bae19c432088b5065206ec5588ae1069e156c4de839d13063dcc25d8663064a337a0ddc5d7033221243b988b50652198427b839d156620d40dd870112ce010c66f8779020a048c4868aa308260764369803d15ad0e76338886d1ef6087c308818b020a1a22194c6710c822ab44178ac9069e260419489670086337c1ce81050246242454f81d90da600f456348b591b614bc55884f711d514be1b2834f0a5e010c45a48eb92862aca46dcaad06e20d3c484804313011dce38c884881bf175c4c080df159911a64758a3106ea2412139c95d1ef5066613986410ce2175c487852f0f1a1dec0cc84690e03175c33081bb1242037c7bf8ae688d309cc2eb819912520d3c338890f0a5e1984436821f0316041455b85d71ef6257430580df1301066632086710bae09cc487852f0f1a1dec194839d0cc2049c234877311b624345708abf0376279c55180df03322b9c0b88f7f0e022b5a46dc86d043e33fa3b9c6710c820c9c1c48aab13722aca234c12712ce33fc23481ba8a5f236c297436f86de1dca494cab115562acc2008aac921f09cc2eb86710c82047c4878929064e02cc1a78c53043e21b4551898512ce32d44f349298bae243c139836512e6010c1a788b49243296c565490f9556248455942738ce2175c320892904e623ac1938389125909ce7b4866104e6294c42c8401121d24b652989b910b124a62eb8aab156628c4490890506ea0f1c4de4921956210047b48aac8f3f1de43bd87590f3d175e1a285d6923702ec17545d78bae2d6a488c42f0c2e13022ebc3450bad1b7604580870581175e5a988490e32175c5a446058c0a1b722ebc65115e9072627f85d682bf140c0fa811f0352068c024815f0392140c300852b08823132481c393000910f60fa843c8f4b02ec174467b825a066a262c4c50cf51b1e3d2874f0d8d23ae1b8836d11d5239e5c6892f16c5) (ReplayFast.packedGroup 6 0x1cc38c800308da01c401e86d500b6406c02b805e80e3005c043808d00bf143c226405b80b6168436a8f5904c218e417b82c302461e2c1f08403089a0fec15b85bb0bce017c4e68c4b037a12b43bc877f07ee1b2c407405b8daa0b3c58e83330472143c226869b099900f6001871900e6193432d83e507c6100c01e824d2036015c186805b0a921a8202dc30d00ae19343d787a90f46138c270852f02c900f6001865b0e32193401e8f59100208c411c828309ba1f9201ec00307c61034369400f85ae06cc29f40038006079403940038e3201ec05480030b420204007805b04760302007c0810e3201ec054800300e6003c0cd82f712661b4c11f803d0b92066c17b823f0c7618bc36986391062087c2d0901b05aa0ad4038869b0dd201943bd879909d2139c1de84f3077e031c294814f179e253c06bcbd918b1031e531805f139a2f645fb8f7b11a20dac4c84071833618ec31782f905ee18e41ac83a50f62131c279867d00e2031c09c84f102ba2f6429081d709462ee45da400f81021c6403d80a90006168403980d7001e0f5c26780c186b201fe060840280c313e42a0405f939e26d44e089c5027217b2007c87b0b9218ac31685a1020a20c41cd901b05aa0ad4391867d001e1a6c20186e90f32115420b84c9077a06141df805f0a522f3c5c08c4b0ef21cfc2618347159d017e4e6816f095a0fcc331814d00be389c73e85471d21003e43d82b520360d641d2807f098e01c40a6815709b211741ab8061139a003c1f8816e81af1c64040830d00f602a4001811500e6193440080d70f72133c258864d20360304201844d113a179c2e0873c81af200425987710642406c374844c81031c6403d80a9000601cc326818b1eb218ec317821502460c8436985210b4209b4374853d0fee01c409c89d1139a2f6410b8bb880e33c0c0bb8dfe80071c6403d80a900e603e40388f590336015c257823101fa337c80d825905b618ac2cc8231043e015c082826b07360b1c01e8b2302fa0204001869b08061ba403287b30f3213dc22a84c9077a0efc06b8473023604e445a8f028237313c23c40d7820a13cc0a680d702721a1475c805f1bfd000e163901b04b218ac08a8599043e015c1808359098e0e943d884f3029a055c26c85e1001e035c0db800300c103e6039871900f602a40388f590336015c2cc823101fa193440083210dd20d62038c2f90c5e18ec20684af066608d43e18599061a087c01e893305ee18e4135839b05b6096407c869b0dd201943d9839909ce298c27980d702723ae47638e8f00e23b8207cc2db0b3208d4206826b07360d641d287b114c6166426384f304b2087c2f080c7131e11cc06b81390799035e5ec882b1ef5031e0a084db08fe033203dc64d002e00a405d80c5011e0d8c03d863d0b460f5c1ac40a98cb601cc05485c50cd20b74063819b1eb2015c12c80d700560844639843c818f196c31d8639018e242c0f584e903160964833858e818f25a431c83a30bfa0caa054c65b018e02a407c819b00ae035c108820b11fd03e618f80c78e3201cc06382310472035c0cd828304b204da06bc64d061a2052063c65b0602062c7ac863b0c720be417b8123095e0c84499803d1e760b3c58e829d018e0d640e087b11a8d031e135839b04fa031c3d882ca818f09f46a3843c81530c7c7ac40739eca02a42e881d5018e341c039849b015217447b7876703aa031c07c82f50c9a1c6c06b84d30afe147a07cc2f50cbe19341da84a902363d343dc878311fa168c06b8a3f09be1f92063c2f50cbe19341da87670ba21a1c11880c70f06324401284b501f2137425f41d58152197c17a876700e6126c326871909de0d6403985a30152197c17a876700e6126c32680c70b321c64277835881533d94039849b03aa023c16d80a909061c64199823104720a0c25d851f09bb193427183b70f1512ee18686d307c2147c06684df03d60572199c5990665120e039849b0e320a9c05480730b3111e6320864518950c8619084f0859711940a682ca88e737746ed8dcf00e23792199cf5905120bdc13440a983aa023c05483e3066608c411c878a8667023c0c5824d9eb2048c36940a983aa0b3c16d80a900e6126c38c824d054f0f441ac424d8cb60b3c16d808f04d6126c1cd864d06020a0c13e818b1eb20f4431d863908ca34a42c78123095e053444584f1059607343f741d580e61c640ea82a7066609340cd82c30316168424d81cf04761f9436984df07c205740f58792854f07540398719054e015c1868333022a073c32682330f0600a41da83e10f261374272895086670f4436042a78b42098419941d580e6196c153818b0336096431c85a30b1625a423d827102c6059c03e81d484e311ec26f815d01d607ac17380cd03c617920a7c7a104e2053a1e9cf1516f6120c5db42a78e3201cc24d85a307a20ccc130825900ae0c3408a83d307ca23c4039849b0c9a147c27188490f521604153808b0a5222da1e9c5a306b109867ac826d05ee09820e7c0c1039d003e75a8df91c6a39a477e800f1e190cce24d83d1086e1f647764321829a139a18fc5a312d1073e43d824880e73d9416e82d700e6197c19983a10cbe174433d8d1480e70b5c16e836300e61c6419080cb09760e8c18f83e508e611ec23c83e104ce0f4c0c5819b058e181431c82c30a22))))) (q (q (q (ReplayFast.packedGroup 6 0x3d6417b86390c5e0bb431a863b0316048c08a810500061c6440180bd0106053c64681b101ea03545e78149189e20a207ac003191a048c08a8393017e06dc05b84290e9e2f240bd8ec91d9a0fcc07a8dde82f70f1c1e48b66829f000c40180df018202dc5ec8b230d063dea05ec05b1eb218e431782ed0c6a18ec0c58123022a041438c80bd0362000c64688030106053c06a878d08562f3c3b48bc8829f000c04181b1191a200c1c981b707a2126c5e487730d2a3b2c3b585f3102102f6001880301be06dc05b8683036502de019808d084e12ba02dc4f31eb20bdc31c862f05da18d431d818b0246041400187191006016c04180bd191a06c405b81b7179e03544148149965a0d7451040d5829e284a05bc7190006062c7ac863b0c6a18bc31c82f700b602f40d88c8d01060564176810510060e4c32683d1065e102c05b80d5032e05a40a484d702f5065e1af8b271246065c58541498b6e0fb206acf5905ee000c1c9818b0c7618bc31c81590e32016c31a80bd191a0f4464e80b7824602fc06082ad0daa12bc19080b7084e213a05ec15909e6048c08a81050006200c1c980df017e03040db82ad0daa1d3c2578321084e213c0a480b680b71c640c58105022a048c7ac863b0c6a18bc31c82f702b202f40018c8d09e60bb440183930106016c0db8bcf17920e7443f814e80b7062c0ab815909e63d6417b8123020a000c1e8849b07da135c02d83e30f4a1e2a02dc49b0b32035402d40bd8006037c0db849b0006037c279880307260f440d9814907da135c0f380bc829314ec0a4818483672c8c0d941b78c9a1f242e087aa8367190434a8779030a19943058b8a830b1c0c1928b6882ef008c0af416f87d23b3a0a7cb9306ba2c620a4c023032102e633b80b8826f1564217892f07921b7c55d837b167904d6692829d0f29046e1e386a281f3190c80e40c78ba61b5404b40c18b262b6c2b185d9195d02fe2df85f9033902de2b483bd07da108c24e40af817e0ba2054c427006501fe59186c3173101ee2b484991ea6179a03ac41d0b7501ce2b481be80e3173c5e0405b97062dbc5d681bb1761014e1e58b94801f21c4210861c801719d45974003800602bc0058003001e140c0ff82cf02d61c34143836f03163d640a5808f1a06154c29887c08017000c005816b0ba1002e007800b000605ac629400f8ab6000a005c00300160b3c057400b800605ac001818b00963d947cd8363001609ac7ac80030316012c36982f70c7218bc31d8155201a0e6c18080e70b4a0a74478871902b2052c68184ed0ade203429e8f4305860f8436a8667089a06fc0e980b10ee60fd40de8b8080170a1c001c00b1eea000a005c003117e002c16b8f650016000c0f98719023e20bc021815d0e0a168c26f87068017000c379800b001e0b7443d836300060c34369805300b640cc39c405b8a7e1ab40f4400f8006003c379403b8a26131a007c00b06c6003c03f830d0bba0bdc11f805304b218e401d81cf1eca016a034c8af170d017e5bf83c516d900ee00183590b46167432a85b903ee06a2007c30d05f2000c16d823903e605740a081a9019a0aec20b8c8a8017314c001c003074e003c005803b0d0e017a01dc00b001e18d47ac8003074e00ec034400b801e18d47ac8003074e002c11a805f85ae017a005c00f0c6a3d640058719001e19dc33c8f5b0c6a3d640cd805700060e9c03482dd0d122242034c07100bd003e00181ff001e000c2818d14801f000c0ff8003001e0b5c1b183a30a060594248871c801f003c15e800300d2140c4954069800601a403a83a1104e0b9a034c363000601d41d0806900e60f44347844503260e62039c00f06c601d41d0828300060b6c11880570a061e2c0b285bd07c211a2007c00300f61dbc007818b074e193416a87c500ea1bfc1d080730736168c1e8826108b5020627e87fd07560f5203dc00f00ea0e840ec40758e96000a007c003001e0e84281816502820b22034c64d09fa01a4039c4fd0aa9003e0c58f5900060b6c047862f0c760e9c1d1814903de09bc06683e50665000e7b2800f000601cc16b803b85ba18d47ac819b00ae00ea039c00300be000c31a8f5900e30a0c098400f800618d47ac819b00e20b742f886790c5219dc319800b1eb60c8423a800e80e33d94001805f000617c431a819b1eb2015c33c8677095e002c1d68f5b026a11ac201405f8b4604c2005c17504b2002a001cf6500be0b5c00185d100be08cc03985c90d0e1d9c2338d0705ea193438a872880bf000c3b385d10076000c01ec5d104ee1c6a01dc0b70e35000e01e800300e60b7416b836300be1b5401d818b0336406c1618075089900ee02f803d05ae0b7403980030e322c7401d805700e201d643d85da80e31b54344844c807700f416b8b1d05ba017c13380030daa0d8c03985c50cd20e6c32683011eb205f4591863b0c5e18e41618d290f5611342cf849700ca09840e181eb117227340b28457095a13cc01d8c9b00e9017e01e82d706c60b7400183e50a7e070c1ef803d05ba0b5c1b1800307ca14fc0e180730c9a2c7402f8057061a08fc0f587cd02c9017e32d82d706c60b742e2864d1eb218ec31c82c30eee114c3038065187d00f6001871900e611b4038803d0316066c12c901b0c720be4161844d07661b5434c805b8b4635dc13887e4807b) (ReplayFast.packedGroup 6 0x11dc046859300fe1db43628bfb0bee32b2054c4f30bce008624d821f072601fc14283ed0a7632340c883c918b21834010407f82d60a9a010c21f072615f414283ed004214ec18c89730245016e23282850021011e6c68d94802b01e40fe8164802312e40088eed07de3b9a008c3f507d63bf2006c011046a00344328505001b004466f86350ede0044169801112ce041411a8cff00060e4c1e8807f002a037c62d800d0b3204e42f08ef0801b337c17b8235081a0c042bb8e9d055609ac00682a31c5e3aec01f8207045a1b8419d86e50d3e1ed40688ea70b4a377a00ac003002208d467f8967020a01fc1e8805b0a72337c17b8393081a170c08884af002a05f402385c3020a01fc1e8839305a202a431083b308461f5424f83ec808f0aac2cc82d10bae3a7c7418ecf0f8a05540a580471c623a540d6810081530b442ef87ef093e064a02dc01119be18d43b7805a814b16644ba407f8a7632340c881490792130c3a183a907121e04332860f085d016e008823519fe337c17b896700060e4c206805b01be029464683d10936316c76587731e2a055c42a8e9280b7004466f85c30c6a1a3a008c01100b601fc2858c2480ff016c008800307261034326807f0cde15cc249805f0b8a12bc33c800501be10543358c8d201a03c203fc003081a0044385807f07a202ac0418803072602a406f8b35006632340bd8e2f016205ec69a88030c9a3d6474e863b05da18bc3f380d51d760abc43f8a288153016c32686d680ff000c008870b0106016c06080330b260f4403f403381be3234019407f8006037c64680110e160e4c0bd8ece80b7004402d805f0e1601fc1d38b350006037c401808302720e1c5e8405f8e1610343e4871f00be12bc1188569029d01fe00880a90006016c03f80df00221c2c0418c8d00661c2c0418b3510061e343a0842b01be323405b821f017b21b45e740b78106062c7ac810505da02f406a407f881a1f242b1805f0462053a02dc0110e16000c1c9840d00b614ec03f850b10ca19b47b18231050a0f4405b8d4117fa0fe469840b7816e193435b80f3002a172a05bc003072602ac29d80f510060cbc2058aed12a62cbc4288b9e8153142c189407f80b6000c43b8bc880b7004438580031006061403f805b166a02a443280b1843e190c3c6886d1ea210ac1e488e681532cd406f86430f1a10ac5e78b9904362df200ac015095d016e03f8185081a000c40180b110ca3d8c10f862d0c5e1afc0cd84af022a02a4591805a8163004438583d100fe061420680ab0006200c1c985990162087c0db814901ea3b3c07c811b079215645a240b1800601fc2cc80110e160f440c2840d0156200c1c9818b1eb2041408a82f7016e175c591817d026e01e40aa814b00d204d476783f5016101fe0c280110e16000c401807f0626190c06f843b0f1a1d042158c8d02f61d1c321818b1eb20414176891101a90616281801080ff01fc3768313081a19340cb8185016e066c08a83fe82373d440d9811a816f18ec17c80b6836f048c33a86df1abd061610f800310062c8c14f818483673d441a2817a832f000c03f83130dda190c401840d03163d6408281150c7602dc591878d0e8204dc0c284f9079213042538baa830b2b5400189b31731052664684f9032104de1e88803072606cc646817b1d9901fe00180110a16141c279880300fe087c09186750c1a06c436f8c5882470614085c17b1ea101fe00180110a16141c2798803081a062c7ac8105022a18ec05b81b302f601fa081c9d70b8a18a428d40bd8792244203ec071178901a629d85711ade04da02fc67703163d64091863b0c5e18e40db40119eca004202dc6430f1a10ac7a886f5102500ce5968aeb17860bcc0a44015805a109c00a80328023016c10f80030e32200c034805f0362020c5e7878d179210ac0088b9880bf01a402f805b047208c403e87c9017e15a4460878a80fb01a40d88003191a1c6402f805b047208c410f8803072602f4085406980be016c11c82310e32000c32680df0cee16fc03487c9017e18e43158569033620043c5808b010e0744032844c80d3017c00180df018216fc02d82390462087c38c8803072601a4081810b0c6e18ac2b4878b018e01f4276410b87a2030433b82310c9a02fc36a85b702d60fb2081c0030726016c50b88030e32087c02f80df018201a407a84f3193503d633a8c35124a2c5404989fc80d32f6429d8c4f0e59017e001805b043e200c02f8069179e21b45e440698006017c646805b0e320e4c0cb83d1093601a43b98ed91d9605ec6ca40698006200c38c805b043e08c411c805f0362065c05e849b07a201a205ec5570ad203e4456878a80d319dc0018c8d07261934085805b0006323411c83930c760be418680b702d603d202fc00300b6087c38c88030726037c05e81970206017c6278d4480bf126c1e886831d9a3b640c280690912017a0cbc23904621f242e0814f0ad2119c3c5414f853a16ea081c71909e6000c401805b043e037c05e839307a2126c081870f0ac6353413941038006037c33b83930c9a040c085c19b09c605641f6410380b6285c27987190006037c11c8803072618ec17c830d016e2c8c081818501ea056c085895281eb08e4118800307da137c214815d0fda0804257829d00e60f8c2f340bd8a76313c682405b80b6)) (q (ReplayFast.packedGroup 6 0x1fe00f807f069a0d044bf810f130101fe00f86cf021e01f6041896e803f01f442e84810ffa15341df82cf0c8201fc1a089eb122a2b1400f8ade80ff0b3c006864113c229bc480801f14f901f600682cf02ca23e403f80a302360f9c328807d120d046e051811b0e6505960b2834102d22b2c0878abe82d305941a08ad5059e05941a08ac5122a27ac1e5810d0452059e30d879c82cb003453c810f14dd058e16e8145828a303a0abc7e1069a20820a2c34d068e2912007c029001d00b6016814482ab003468340bf8ace02fa0a8c27b04fa04c20a7c6770f55052615f80fb834a06a407d8ca6825704ac535413786ea0d9c46441358ca22b52096c64b0d6904ae540840114e9048e53483cb14e5047e50f8a0f0802285208dc74500fd0446281883a821f13e41e2807282072334539405d813a0172080c67111ae0772039c64100e61de4332860d166101ce39f807281eb13e443140f38cc23182078c661128d036e62a875104c503460f980d081af335442e80ef112503560ff81430152140c7cb816481a3050c0ae40c791b21fa41ba88dc817f0bec10e40b9900e00c431d83e309e102ae25484ff0cbe050c600404f8286058c6ae804f18ed02a60ff850302860582052c4f303e63452051c4f900fd020e1a38a3280ff01fc1ba837311c101fe4ed837711e501f61bb837513b101ee59c8a8480f305440684073886a1a52034c003001a08da033c34316c1017e27f8246807b2c945898b2b08022c5a006c03d0019014e0298b7a80b70e54002405588fa21aa024cb0d06d624c2021c3cb113500ce58c8365168d00861c98c8d12c5007636a80c7005e02a2008c56b00da016c0458498801b003400885fb00220e9c010801d0bc2000c06f8393191a029200ec00d0de60084008800d0c72036c033801d0086047c62981f500be0aec0d44021801a1bcc32d8011001a18ec0108ccf0c0214ac03383b31149008608f85030fe10046006807b00220b4c001800d002201e4010803300d2037c6468b35005201f41df83ab075e0124039812b052a091402a407d8006037c1c9833d00f232345e480ab173101a61698068806700440108003001a165c2c9804300d2037c59a807d00660efc096807381062f245e6879b00fe3d3a019c01100fa1714006802f0086000c01080690532037c01985970b260e4c326833d1792028c5cc83c91a6a148c22583b31d920fb4039857904fe3a9a051ced11d7a0f2405b407d805e0034008804300060084034829901be00cc2cb807d07a204ac02ac19b00aa0bb40b48bc9167613143ab8af100ff31f4516407d81be0e4c19e8bc902f631b475d4073908226f45e54069803a00b401785bf0e9900ce00185970b2632342b8853b01be16fc2b4819d075a0cf40a4819111063dfa008c02f0042000c00680110fee00cc03f80a300d20efc03980bf017201f205fc3931dc101a60108011001a028c0198069017d01f603e8bc6817f000c1c987f701be02944f886f280d3003419e802100221fdc017807f014600cc001853b0c8606442b88b3507923bc43cd80691e9d02e659a806910963d4205bcb9305222c62051c00d0506314a03fc235123d01ce29d86430ae22cd4268879b071201cc321832702e60e12039cb3511860c9a019c02100661592024c1c10de500ce1f1800d004200740168029087a09e46294011801a010c0068021002200cc00180490b960e4c002868e80d3230c1c285cf108101261db80728023003400880030726012400280690c9a01fa034c049001a01a4379407f87a204ac4b38c2680d318ec209404980420eec03f8049001a0eb419e801100061934051804309360e4c2e580b70d6e01a2051c00d008601fc00885cb093600841dd8049001a0eb419e80030726193435b806901460fb203fc00d075a0eec00880210006037c6468393093601fc09c8ed71dba0fa47684011804215a40088073833a170c3e18072816f3b540b78eda80d32c8c2688c7d00d1028e006828518a500467b280108093165444b4011875a0ee4010800d01460cf424d8599054e00440ac86f3008618bc02440a38ad201fe4c6865b0146314a010c00d004201ee1628066804300340108033005e0edc03d807f08f60f8c2f4407f808602fa03dc00d0086008400183e300fd00ce04683b300cd00860018393004200cc00281e500f502c619386c30e620e2425e40758ad21f0c03a407b80060e4c0198005004219343b780b90e260ba2019c02100f6040c006808d00ce008403d82d30006107406f83ad067a0e4c3268c8d0de618d4176808301aa00cc2fa80ab87923b3a03dc00d011a019c20e889e80f31b244eb4021804201e4006840d0de6047c31d86390a120f441de8ba50f21016e2f085b10b5e01ea010c00300f200841c980050c9a2012010c00d18a6008424d82a900b50086279800d18a6010c379807900423da41e840218c7218ec1de802100ce036c2f0402180060cf401040a98ad202fa03fc8a30bcd01e60068079023e043c03c800d0de618bc4eb84770b2a179a03cc00d18a6047c0468067075a11dc03f805b093a0ce403c816680ff13cc001800d18a6087c379862f023e010c0468067075a0cf41dc801d08ee0e4c32680a900fe02ac02483ed0d8a0ce40d440498092056c0a981a10a2a13c2055c53b191a06441e480d680ff) (q (ReplayFast.packedGroup 6 0xdc09e4137869a04da0b1c2cf00f1054632f802d180212cc018413d9a0a2264547412382861d8c2c28d031aba32441f0858681eb0ea455340d78eca097c2a5407981e201e432e825d027a01744788c55010a08bc09a407981e201e40a18503002a035c0fa873501b3154c62f85310199035e03c81990822047c06c81230c9e03d47bf87790eb2035a07ac0f51335048e08f88e3020613e419240d98792295a06bc79b11c61a7203cc66100f2251a007c425001e060203cc26b01b23da402e82ab024610cc05080f302b61d8c0a88f211b3a311406b80791829056e31a86271e41048e06c8f6901e6056c0f3812282b703647b480f30286197c1688123084a18743ae800f080d048e05c86650ef21d640918643023e1a543a2830514f104d63b1816305110366330894701b2009c00b80250052021c04680bb018a092c40b8783094223d41eb817d089a0b3206cc2d301b104061e48d6681b3104409a82d1036e17240a1810102b6032c20b8419072a332439380d90f6e1aca0adc411036e04d4080815b05a2050c2f380cd02fe05944164101902e295c080832482ff06bc3fb84cb006212d40dd4165902e214c0e386e302fd056e02e8411026a056c16881b70b92050c40b816502b20a2412d81bd0196105c1ca869103da33242238cbb08321edc06c82fc837b0e0c23084a104920d620b2cd9f02c9056e0db815a83770e543c480cb11f506de20880f2826b104400f821f01e602e409a41b38d1613fc05581c70651048e21886f50366048c0ef88cc8367266453441a99f320cda02ec1a905ea3d641198f6f00ae017432f86910e361a4c001808501fa1e2419041ad8286064c39b86bd197106a602e81a905ae03c20d4c05d0cc2168a0c5c18b1201068601380170481051e12e85030286315478f814707290176167805c832307ec08d84ec830b050c27f88f50d1607ec1f2839e80bb0b4c0a1805d0b9219842cc825d147e18d4313868082ff047c0b2c32514ad046e1f280cc80bb0b4c02e40b98c9e046a02ec14302fe0f440b2865f0cc2166412e8a3f18aa04f465986350c4e0bec141828700ba0e543c480c3017105fe7b481658506007a0b1c0770d79056e40b8462826b19943bc87590269008e7bd8d050612008a0a2c3050e7e1d6437a842d0e56185c1ba8307091624f209ac6f511c6341208fc673126d015602a819c81af05640ad870480db000c021c043059e0512021c043117e010c7b4818500d901ee3c6861901f101b60368075823e035c1b9816480db01b47b4804280db01b445f804280db010c0f98043013e01ec036807507ad01b60b1804300da1bdc1d1406d8746010c04f807b0b8211440c28043022601b48198fa1038a05fc591812917aa064203dc185166a01ec0948ce30ef219943088b21180a04d20cdc871082e1f3a04fc11d013d03662e0853720ce03620bfc5c1083e1e9c0bf87ef10d505fe20f817f0519064e0178944807b190c01e816f8cea106a08dc11b16f1010e0218068806f00dc7bf40698cc201a411b40438006010c1a08193032e20842d5816e832f13e453c419380860d043288a5119f22402021c04303260514522891506ea0b3c0c8419389f62b92021c145108a010c2d5888915aa13cc0b44191948a349c4f541858cc2202a024c04906e20d94492411b976610045c84043859e031a00fc01f02360034021834f138d046e0218c1f003f007c0218b528147096c3b140438146174400f88170236010a0b4c3c900e5010e00f804316820d2c5374043814617440c28043069605bc0b441858086007c0c28b4e82fb03cc0b440438146020402180a3003e174408789488087010c1a5800d021e29e2021c0a3003e19040cc817d0a062d240218b5710e6103a0bec6731695046e2e880a28103020447a40a3803e08dc00f866100d30034127401f80d2174400f832d0146271c00fc069003e046c2e8834d02fa062e1b58a5082fb01a42e8811b069a24020bbc8f306d6292208dc069003e028c09b85d112f1007e03485d102fa0d345378185003e01a42e8817d069a046c0bb8a810c82267a08dc2d7023505f605189af02fa061627d816882fb007c05189c282f7299c1a689a682ef19d4528411b8146007c034811b0ba22a1427d817392723412034c0a300d2051208dc34d00fe13ec4e140a3803e046c0518baf12a613ec0068a8b06ea2dd45d7864105ba2f1c243834115da2cbc33a88251ee1046e08d801f02f605dc0b9417b801a05bc1ba84fb129905de167801f023613cc051800d02de13ec50f81770452184c8094177929a0dd450f8229012603e461586730bc61b645ce417389f62dc20b7c4fb1509046e08d86fd023600344808377059e278208dc2cf023605a46938a0e823700340b48a6e8147028c00f8661008e028c08d89930236028c4a98b8b021a05da08dc0a3001a2a2a051c01f17e6046c0b78375014624ea0b7cd0502d22da4184817682d30f1c3cf86650c1a1c0a0b2cd050452047a08dc00d003e035e5428a79080229ba051c3e7128101fe4658d0480972174283814310d1007e00f80d505ba007c0ff85d10cbe140c0548d15009609ec06b813d025d01f60ff8503015234540168077025d007e00f807d0e32051203ec003003e01fc03e834d06ea0d04463407d803e020c367807d09f20f9a041cb011521) (ReplayFast.packedGroup 6 0x16e00a802300b60f245c28489110a01aa02dc0150792008c5cb40159eca008c006800f002a017c030805b15060db45a640578162184c30a873b04a10056011800d001e005403f8bbb010a13d402b407f801e2e6200ac07f002a008c00780811776190c042832707120b64279840e810b184c30a85ff154d020612e800d14ee2e0c24487551426056c3b1407589ea01d43cd861501ea1d7a03fc00f17a101d632186c3061202c2035c6430d9901865a3836d14ed017e5ae836d1529016e24487490e4900ce5a4836d14f100567b28023001a003c62d83d3002a2554019805b16860db45ef405b8d761c9200ac023001e316c1e8849b07a6356c02d80151ea1016e2cc8eec802b003c0118c5b07a2126c1e98d5b0c863dcc81d8015055609ac18b857704ba103c75684f3040a050c62a82551cca0de437386eb06763d541ad8fbd01ee0d4c36187d11631015e32183270f1a0e243a0879b171e249c5464015801e015c207805b001a2e6c006801504fa06aa02dc40f006e050c32f8c550ec616146598d0318de0a746ae85430daa06fc7b1805e80af015c12e800f001a1414504801480af02bc02b40238046016c040802280b7141c01b84a48047008c02d8410805b06d459d4023804601ac016825d027e02aa02fc5e10936166409c83d31e1d016e01b88f507c6045a00ac49b0b3200541e98d92809f26f47a8889b152608a451240318c860c9c1c486f500f62a3200ac01f00620052016c037095213fc02f802d009d00c632183270712007c37a8031078e2832011c023082100f61df805e803f190c00f889b144d00c6114856d0eb629b2011c4ff081d007e3218b2911362a3200ac3c716ed003e0078015003e005c013823f0ba2055a00fc023001e005401e8017001a117c012801f025e02a200fc017004e0034121845f003e19bc0ff80c5011a022c42e850702861ff42088d15088a09742d48cb3050e30fa011c03117e600c400a800f001a00f41cd826b062e008c0068089018a030c0f9809b00e900f60078015001a00f400b802704861cd400f866f0f4900f600a8143011a030c02d80c5017602241ca809118aa1c9c359825d0b0d00c600a8391018602aa00ac015000600c400a80d5002a00c401e84f303fe153c84981431a2a05b43f140499e3e0642018c07f00620124030834d14e10176114807a8093003c03f8049018e017203fc03d00622fca03cc0370286197c6a4816100ee07ac0a88f1f180101ce32f814309d607ec2998535019900f6018826b009200541cd800f062e008e0638d05004629e440f881b13c20d444808a5100e608ac11087090cea0f0c191810702bd008e682803d00460c243058a14804700f40118a148063003c0184049802a012406a8078809b0374026407b8c8601ea03cc01500f213cc0248bf303e604846bc8b6a80f30124007812900bb01fc0b9404d83e604840d18b6b0b5a1f7a024c015117e3da45f980151ed2003c3218075025234140cd804916461e343a0804d007a0c241ec8a14809b0c9453c4049943629f401ec3731a4d0056007801500371c6c0068846802b19844a3800f0062190c00a88ef009206640a3811f064e00f41c4804d09f2006c52a403d869600f41a581968093003c0188049001e03cc0264049802a003c01880f3069623bc01e40158092050c2818147002a07d406c4057872a3152024c00f006203cc024804d973634141c6803c8093003c01880f30696003c5cd803d82d229e201bc2fb014500c60188411118a0bec12f876280633da43e5865f0102007c25581b28037040c60489fe801f003c001800f1eea174410f800d0036021448d804910da00c418787d28063078c15686f10d71006e00785d11ede08cc02e811500ae0bd4326815501fa1e8c0b58130801f01e400782cf01a9003e03c805d05ae00dc32e801b03e600c426a800f0b92032404f87050eca044c12f88570d8e1df4201400f80f200dc00d803105aa07cc26a8163007a0afc15c8739032a02fc0a4811d001d00f602e807905ae00dc24d801b1ed20f440b180310e7207cc26a865d071e1e4c1f2877d007a0b042d68358807b21d442b8cc48063006c01b816300f20174018804d00ae0342018c1a1007a090200dc03702c601e402e80b9003e172436e80d700361a4462a88950f260f940e0847d05f9006e00f82d50b921b7401881430cba0e3c368879307ca1df406d815d0b5a067c00d8cba81b7007c2e481430706056428c80db0d6622342c2844710ae0b0206dc46f06b1035e2e486dd02860b5406b81eb07421e4c39383e51ab9035e0a184951a2902e60b1805d00f200dc0188143043e20cc0d0882301ca13cc16a82b502d6057405c81eb0fde35ca05ccd05026e1f1c4a18176806300c400f85c903921b741e780d6806323d41f184ff028620cc0d08737006200f612f8764806f058c03c82d70822050c01b81f309aa0b5406d8861071e1e4c279803d0142105c07d403d817219943bc877f0d2e048c01e812a824717cc244848502f500de01b841102c601e400f85c90dba036c1c782d50da21e4c20b8b23024613cc09e834d151e193c0c58f7a827b27243278f7f1ef61de40a289788247048c3888d14806f050c32f816300f2017410f88330326068409e84f3006e1bc40b587630b0a04c406886270f7104f60d081ac806f)))) (q (q (ReplayFast.packedGroup 6 0xac01284a5040502060f58ad280fb002c1274043808603c2034c00b00d101ee00587528023158c008401d8b7e007201bc03713d101e60c48946806f00dc5754051834a0144071807880c301846174031950600c44e0407988921be4362407598d2319c340406b801601b2021c00b0086020a030c00b008501760058afc807700ec3f2405383e6014c1d18057801640ca029c73903a61cbc3e7404f801609a2026cd2f009a088c61d89de809b27141118a20800f3f04003404b8a1603b2024c00b00da037a023c087011a113a022c5d30bb61822020c7e50bb611a201ec00b04c900de1148225148600344c34031867e2b8a00bc4710bcd0056266858e802711f409d400f8c86013a005c00b001e22c2005c00b001a005400b80310b22004a018c00b001a00540098017001600c400a865d1ec600340a6833518de0baa00dc9c700362f22018cf6f0015005e0058017002a0034009c00f138e004c00dc34f16a5005e0058017001a3dbc03585d0802f002c32c800d1ede01d42e840158006002e005800f1eca0cc45e4400b802a002c16780168017003c00d891d0016006c00783308017002c45f80370092152c03e402381ce0f0200dc00b0a02004a005c015001e0cc400a800b001e0b7448e400b8016003c5e3400b8036002c1a6800f1515006e7b2800f175a002c7b2800f091209ac2f585a3047a20f45448a2104460dcc67986cc8017002c0078bae8017003c4e3800b002a005e007891c802b3d94009c00f1791002e0078a8b1eca20f4244800f00260974609800b027e00dc0a1876318aa061414e8cb305da0de45e48a23165e2e2c1ae8297021e2f142e6871716e9004e00780130822011a009cbc917822cbc7bf816f0ef1003e0078f650045003e0078013002a3dbc2e8823b046603f440e81430d5e05541f187890d61005600d800e8027000c007cf65002a003c0098089002e009404387dd10320684113834910de00c422f81ff0f76060c025812e8063003c00a8f65002620643ee834910de068440c87dd044e00c416b80bb002e067c044885f06ce03140618087007a07cc5b580a50136221c62d8056807b0b5c40c885f06ce19d43ee8227007a0102018c8a1018a02ec45d85a3094212247514013802a3d944a38013002a0352009c0151eca251c7b2800f1532004c7b28015001e00c442d82d703620b8429f8c3b00e6011405e85bf0aea025c20c810a808b0b840f982d702422dac02681a30b8a01743538afa8063004c7b28015001e0b5c0188041810230ec0d8886d00f603e47a885590082014c0228c5a80a7256c0868b92808b237c56d841905360b8409f865680832e3c08689568063020461d81b10079004e7b2800f1532011401880410026003c7b281b103e6005403089cf166e089c1b38f5100f624640294061801e3d9403083671675018600780151eca07cc0d88061044e3d4403d81050e0a316a030c643136a265c1b3816f00f21dac1df83cb0df626b2009c1f316d63dac009809d00ba04847b28015001e076c2d1851d07a6126c4268e4d06123a8a02ecf1d198501167b28015128d01067b2800f008206c4321802d0f1a1d041938389008a252c41b893e808b3d94007802d002a274c1138da500f501060078f6503623d940078041114e00f603d803d1ea101067b28015001e089c4e9403180623d940078a9880630054172805d1eca0184018800f1eca06c41cd801518760c5c042872b031a190c03d832701f23d4402280b30aba157c2ac809117a21dac37782b10be60acc02083f70d56082413a409186aa1f5c3ed89b50e12042419140859eca003c516406180ba003c7b2801500c102063de8b1e80ff04344da40619876190c03981b100f621b419380f90166155c03f83810562018443380b680c30c9c34b80b30562018414585ef0b9a1c5c47b407f94260434474405d801e3d9454c800f1eca01cc00a823d00ba28b2030c91710f2252a02ecc3b0b4633cc02e8b29007b041401e40578c86015c03082250cea27f2035c6591ec23d8c0a6806a80eb01ac0a6859d030d01ae17a81a880c31cc430b837e8067190c02b4031801e01aa014c1710fa1007e4db86f4802b003400a801f05260b3c00f800d002a003c7b2886f06da206200fc01f0a020054011c00f1181007e7b28015001e007c42f86750052009400b80270f0623d40308886803f1e3c4604015801a003c00a8501003e008c16780728047003c00680150a0200cc00fc023002a00c402482cf0a02003c0d8800d003d012612e813f0cba050c28180488063003c0118015006201d4280800d079206c4321889b151a01e63218f510f1a0c242158741122101d62808b9880bf156402f401f803e2e62018c147002b005401882cf001a04a2039c06b13be0da4527406b86e60d9c4fd40618792190c44d832509ea2ec200fc3c9003d00c60078015004600347b281b100c22e6419284f317be01cc03c8105006208a4167887c80c300540078f650362050c32f802304ba3c7c09f819109e6016e1928b98802b003c006805b002a28bc1698a0880b7003c00a8a2f17760054517805b001e01ac00683c900c101ae0078015145e2f340a1825d0b261d944788c5500ee145c09a406180ea2a6202dc023002a28bc03f403395320db45b040158046005402d83c9001a00ca02fc22901f1) (ReplayFast.packedGroup 6 0x196c2c440318cb612a42e08563025a00c2042c2d7011100f601e807c8103006c031400f801e2f2201ec00f007901fe007807e806f003c01b407b801e2f3203cc00f190101ce0078072805b003c0164077801e0f4a03ac00f036101c6007813880df003c459406d801e2b0a035c00f11a901a6007895e80c7003c4e94061801e284a02fc00f143901760078b7c80b7003c59d4059801e2eea02ac00f1731014600789e8809f003c4b0404d801e26b2025c00f12c901260078976808b003c4894043801e2f3a01fc00f145900d654c800f8016003a009c8bd059e004c01a801b086d00d645e801307a20b3c02581f90a720aac0c6839b05ae168c74b8d69015a005436d9025057e38cc0698095007e00d4750816b1bd9001e0058007060201f2003c1f50e421a3407680cb03a6072c0038051107100f6006805c801300242fa403380121ad2018c009029d00be00485728057002436b402380123c82010c0090431007600485b6802b0024340400780121a0434681f90d6e03ec39081c5210a028422c855102b2001a007c069001e01b455e4013801207e404e8f2119521fd2007c00300da2a2a004c02300920074010828700121f3c01584f301010026011828704fa00c4024800f0c46187c31280cb07ca004c00a832100122f92015c02f003a012401182cf0f9e074c0e586e3009d008600e80490046011416e80310016192c33f802117e630540158d9d08060564004807480431924325802117320f240118031001e192c60a8d6704f601dc47883d6804700c400d86490c9a010c03d89c5079200cc60a80231acd00ce00e802f074201ec324801b0c9a010c4e283c912ee192c042805b12ca013438e8373190a00ca018c05500f6192400d864d008627141e48977003a00bc1d0800b0c9601641ee803d00121c740188c8509861d0c1c4838b0f3a0ff44b284890872274201ec00f00b20f8c1f2805500f6192400d864d008627141e4802f003a0e8403780490c9603bc02d85bd007a359a02cc055005e012400e800f0c46016402d8525131a0444032405b8c920c4202cc05500f6192400d864d008627141e48977003a01bc0048063010a2594026837302cd015600e802f059e0e84037800b0e4207140e580810dc613cc027cb2300161934027806b18262f54576404f96461924325864d00e6016c5e440498016012400e402f801600740178049811e18c2017c01d074607ac075800f0236007430f83a30036002c00786230c92193405a87871496163c12b827d010a084c0218965139625dc4ea89c48057003c311861f0cfe0f943be858d131a25b42d28062803b1924326807c802b188c30f85830029003e00786490b3200ac5ee86490c9a00745e6807d005e0b3c324864d145a017c54c40458a062222017c01b0c92274a015c01d004319245e4401d8c92193400e800b0056233a00ec623001e007433f8723004216cc6d480971a2615e436a8d7a8043003c311867f003a187c312805510d6067400b847b0fd6139c0a98062803b003c2f08da90c92193400e802100562ef2010c02100e22efa010c6490c9a00aa00ec64d003a173c0308bc6803b01245e2400f8c9a10e4010800f0116021c0f88cf11a56311415787f8801f008430f864d003a003c0278045005d013e3d680458f2e013c3f5400f803a008400780e70c3e189402c87ad008a1e5c1814059801e054c00e8021001e039c30f864d0c4a363c07484e70f2e00be29f80788043003c3248020803b003c324801d00430a1c2cf401d801e10e401090a90386032c33f88a903a61fac074801d19a1008616e802f0042003c02c8281087219240a08cf11a26323c18e803680b3187c3138c96809f133423d818e808b137c2668d8e801f10e4324864d001e0b7411e859f19e2009e021804c801f003c01084390c92192c3268959128e15ec144809911020402007c0210c0e101414185fd0c92192c0178bcd001e2fc4669852719ee00242bc83f718a2338466e80590a1d003e3248027005e10e40108607080a17f432687f3006e003c05287ad072e2fbc6cc8d4306323432007c64d0c9228245e686230c3e192c31f867f09e6003c26b84df0daa1d740ce8ba301463dcc5cc8a99064a194c2538b9e801f19343248a09179a188c33f804f015201141fb83f1033a2f5c007857a815334246cb85791ae1013e5fa8c070af23062022c64b07ee0fc46aa8009075a118462e402f8c921934035857a804f2024010c0a9004e013c16e827d0a06002c31186490c9619fc1348179005e0c6c022835900ca0a9406f802081531fec13d85b4804f009c027c00b04cd009e13e804f05be192c013802f014a1eb46c7848f03720102052cd8115a5028e2ac85611785019e27a832480bb274c00dc0a300063d9400d834700cd006e7b2826b00ba0294135801a814b000c021401b803601ac02e40a39eca09ac02180a3067e2a62051c26b00860172050c0a31376002c56f80a1067e29f2050c0a31376000c05040a381463d945d540a3801a29f40058b3e81430d0c5a5409f8086261a03fc07f12ed02760508cc68137000c0444097801605e2035c06b00d10236045808d018a0df2044c0890d5102461d583da8113049c03e408585ae0b3c2d1405f86e6017a012c0251a3d020e1ba89bc807b11840ae402b979a002c036803c804b)) (q (ReplayFast.packedGroup 5 0x83c106820b000a05ac02083bf07b600242e48043054a005c01d4005987e00e4171400199fe00ac000848110ba0012004c0091379001618a8005000201dc240800b0b92011c7b48cff006a003c0e486a9118a01641df802f0912010c0418068801733fc006400599fe00ac67f82d70045000638c8005062a003c00584a9003a3da4000806f004e13fc0e485d5077e009421f8445137a240c00f8043091a023400888c5051e21ac32d8020804f000400e80050016072421f80a0800300747b48315000a003c00581c90d520efc21f844500020b5c08c807306c626f402187bf00ca0672000c1c9077e0c54007801f000200c4016401f83920efc3548315001e119c4628033001900760028037093600ac7b48315010a003c00f8073001e01d47a8801d04d6009a00ec2dd003900de01587fd11fa16aa002c0050e320c540e483bf1ed21aa400780190b921b744628033805e00b6021802d137900be2e486dd05421efc1608443051d008e0e483bf062a01d40078073137a010c7a8899b004e030403d40198e32003618a81c9077e003c03980751ea20064007400583920c5404d8f69000a0c54016400986ea013a002c023062a0efc00789bd0086347c28e800b000a19cc4cd807b05fe20d2002c4ff1ed21aa40068add000a03fc004402b862a01f200cc0190069002633b84ff062a12a42ea800d010e166400483b080470c542548ea309fe1aa40e487191e1602441df8efd07e637e40a5888f001e01ec2ac8d9306fe0c1401a401f878e017200ec079009900560018034801b12a42ea8842800b023c04c809c80030014000859b001a008c01980710bc236aa006c0150003003401a82cf001e01ec00c855900020bc402d40058102003403d801d000a00d200ec2cf001a01ca002c2cf001e15640058007003a00dc0288045000a1e1200ec2cf00020bbc00f8019845200fa00ac00300f6003c00080270dea1d84204801b004e012c024837306160bbc045400580a2024c0364001874e00540008005001a00d4086804e802b028c02a4013812a0442002c0a30002000c1d3801b00fe01aa000c11100a6041400281f90346331c00c80130b5a005433b908b03c2000409981750b4e010a00cc0ed0a8a069a002c105003a07e40d181cd08be14fc23a801900ae001200cc1f90346073422f853f012e0b840098cc7005e029c00c809e803b00ac08281f90346004c66385511932110400c801d0eea0012051c1050d49005600a80e1057e0b9a050c90302490136026804b00920d84035409f8a1a3e3204ec2530141026621380a0812f14b405040958a560282047c4b70141022e005809e810f) (q (ReplayFast.packedGroup 2 0x191c33a8f73207600f40148012800b016400783670cea019c02a400380060c04039800500ea003c3238327071210c41e48054800b001c007822900c201d4180807300ce017a001c03d00360b3c0314001862a022400c82cf09fe12a414a80010006064c0d0831500320b5c2d1803509fe3da400781170422) (ReplayFast.packedGroup 0 0x3d94000803d002a016c001804f007a0014067800506ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35801 : (runProg 6 (evenMask 217) (s35801,get4 s35801 0) p35801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5927 := (m.poolC false [34] [57, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h87 h88 h93 h94 h100 h107 h110 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35801 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4256,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z808,(R Z5241 u114 114),Z808,Z808⟩,⟨Z1873,Z5996,Z1873,Z1873⟩,⟨Z2916,Z6887,Z2916,Z2916⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4568 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 Z1008 88),Z5400,(R u88 Z1008 88),(R u88 Z1008 88)⟩,⟨Z2030,Z6204,Z2030,Z2030⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z7341 u52 52),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4951 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R Z5513 u93 93),Z1288,Z1288⟩,⟨(R u107 Z2274 107),Z6418,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3566,(R Z7830 u52 52),Z3566,Z3566⟩⟩,⟨⟨Z632,Z5092,Z632,Z632⟩,⟨Z1558,Z5770,Z1558,Z1558⟩,⟨Z2651,Z6656,Z2651,Z2651⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4312 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z871,(R Z5301 u114 114),Z871,Z871⟩,⟨Z1908,Z6038,Z1908,Z1908⟩,⟨(R u121 Z2950 121),Z6939,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z293,Z4668,Z293,Z293⟩,⟨Z1056,(R Z5423 u93 93),Z1056,Z1056⟩,⟨(R Z2081 u100 100),Z6258,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3353,(R Z7544 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z479 76),(R Z4975 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1352,(R Z5564 u93 93),Z1352,Z1352⟩,⟨Z2401,Z6468,Z2401,Z2401⟩,Z3645⟩,⟨⟨(R Z699 u94 94),(R (R Z5126 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u88 Z1640 88),Z5828,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R Z2717 u100 100),Z6700,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z4060⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4366 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z914 u114 114),Z5324,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1954,Z6084,Z1954,Z1954⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7068,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4732 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u94 94),Z5459,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2157 u46 46),Z6318,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3424,(R Z7671 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R Z5020 u63 63) u127 127),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u28 Z1398 28),(R (R Z5607 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6585,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3710⟩,⟨⟨(R u71 Z733 71),Z5176,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1714 36),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u126 Z2806 126),Z6756,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4130⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z964 u87 87),Z5349,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u7 Z1992 7),Z6148,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,Z7264,Z3071,Z3071⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4927,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u88 Z1228 88),(R Z5488 u114 114),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u107 Z2230 107),Z6374,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3488,(R Z7796 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z5056 u63 63) u127 127),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1471,(R (R Z5652 u63 63) u127 127),Z1471,Z1471⟩,⟨(R u57 Z2518 57),Z6616,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3783⟩,⟨⟨Z782,(R (R Z5207 u63 63) u127 127),Z782,Z782⟩,⟨(R u107 Z1802 107),Z5954,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6849,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,(R (R Z4188 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4272,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z823 1),Z5245,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,Z6004,Z1885,Z1885⟩,⟨(R Z2925 u128 128),Z6902,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4586 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1020 u92 92),(R Z5406 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u36 Z2047 36),Z6214,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3321,Z7384,Z3321,Z3321⟩⟩,⟨⟨Z450,Z4956,Z450,Z450⟩,⟨(R u28 Z1302 28),(R Z5518 u93 93),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u76 Z2284 76),Z6430,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3582,(R Z7840 u52 52),Z3582,Z3582⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5101 u63 63) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1577 u63 63),(R Z5777 u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2660,Z6672,Z2660,Z2660⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4320,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,Z5308,Z882,Z882⟩,⟨Z1919,Z6046,Z1919,Z1919⟩,⟨(R u121 Z2954 121),Z6974,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z297,(R Z4682 u114 114),Z297,Z297⟩,⟨(R (R Z1075 u87 87) u93 93),(R (R (R Z5430 u63 63) u93 93) u127 127),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6272,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3373,(R Z7603 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z483,(R Z4985 u114 114),Z483,Z483⟩,⟨Z1360,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1360,Z1360⟩,⟨(R (R Z2427 u43 43) u63 63),Z6484,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3653⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5142 u114 114),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),(R (R Z5836 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2740 u54 54),(R Z6710 u52 52),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4380 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z919,(R Z5330 u93 93),Z919,Z919⟩,⟨Z1966,Z6100,Z1966,Z1966⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7147,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4907 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),Z5466,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z6332,Z2177,Z2177⟩,⟨Z3430,Z7769,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5035 u63 63) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1405 28),(R (R Z5616 u63 63) u127 127),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2489,Z6592,Z2489,Z2489⟩,Z3753⟩,⟨⟨(R u71 Z742 71),(R (R Z5186 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1726 36),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u126 Z2818 126),Z6764,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4158⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4444,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z969 u87 87),Z5368,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1997 7),(R Z6164 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7285 u52 52),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),Z4935,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u88 (R Z1232 u87 87) 88),(R Z5496 u114 114),(R u88 (R Z1232 u87 87) 88),(R u88 (R Z1232 u87 87) 88)⟩,⟨(R u107 Z2237 107),Z6384,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3501,(R Z7806 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z599,Z5073,Z599,Z599⟩,⟨(R u62 Z1509 62),(R (R Z5716 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2550 121),(R Z6624 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3824⟩,⟨⟨Z787,Z5220,Z787,Z787⟩,⟨(R u36 Z1819 36),Z5964,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6858,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,Z4222⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4288,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z5270,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,Z6014,Z1895,Z1895⟩,⟨(R u57 Z2940 57),Z6918,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z259,Z4632,Z259,Z259⟩,⟨Z1032,Z5413,Z1032,Z1032⟩,⟨Z2064,(R Z6228 u52 52),Z2064,Z2064⟩,⟨Z3325,(R Z7421 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R Z461 u12 12),Z4962,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5538 u93 93),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2310,Z6440,Z2310,Z2310⟩,⟨Z3596,(R Z7851 u52 52),Z3596,Z3596⟩⟩,⟨⟨Z654,(R (R Z5109 u93 93) u114 114),Z654,Z654⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5782 u63 63) u127 127),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2697,(R Z6682 u52 52),Z2697,Z2697⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4340,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z892,Z5314,Z892,Z892⟩,⟨Z1923,Z6056,Z1923,Z1923⟩,⟨(R u121 Z2958 121),(R Z7007 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1098 u24 24) u54 54),Z5436,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6286 u52 52),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3382,(R Z7616 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z493,(R (R Z4990 u63 63) u127 127),Z493,Z493⟩,⟨(R Z1388 u92 92),(R Z5577 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u107 Z2434 107),Z6569,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3665⟩,⟨⟨(R u7 Z713 7),Z5150,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),Z5845,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2758,Z6716,Z2758,Z2758⟩,(R Z4100 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4396 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z938,(R (R (R Z5339 u63 63) u93 93) u127 127),Z938,Z938⟩,⟨(R Z1975 u110 110),Z6114,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3022 57),Z7174,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4915 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u88 Z1220 88),Z5470,(R u88 Z1220 88),(R u88 Z1220 88)⟩,⟨(R Z2188 u110 110),Z6348,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3446,Z7775,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z579 76),(R Z5045 u114 114),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5641 u114 114),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6598,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3760⟩,⟨⟨(R u71 Z749 71),(R (R Z5191 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5872 u63 63) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2828,(R Z6791 u52 52),Z2828,Z2828⟩,Z4172⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z4466 u63 63) u127 127),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u28 Z978 28),Z5375,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2013 71),Z6178,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7294,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z387,Z4941,Z387,Z387⟩,⟨(R u57 Z1242 57),Z5501,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2241 107),(R Z6394 u52 52),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3517,(R Z7817 u52 52),Z3517,Z3517⟩⟩,⟨⟨Z609,Z5078,Z609,Z609⟩,⟨(R u62 Z1516 62),(R (R Z5737 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6634,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3830⟩,⟨⟨(R u76 Z795 76),(R Z5227 u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u36 Z1825 36),Z5974,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z6865,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4308,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z5288,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1900,Z6026,Z1900,Z1900⟩,⟨(R u57 Z2946 57),Z6928,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z270,(R (R Z4648 u63 63) u127 127),Z270,Z270⟩,⟨Z1044,(R (R Z5417 u63 63) u127 127),Z1044,Z1044⟩,⟨Z2076,Z6240,Z2076,Z2076⟩,⟨Z3337,(R Z7481 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z472,(R Z4968 u93 93),Z472,Z472⟩,⟨(R u28 Z1346 28),(R Z5549 u93 93),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2344 u110 110),Z6458,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3613⟩,⟨⟨(R Z676 u46 46),(R (R (R Z5114 u63 63) u93 93) u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5788 u63 63) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6688,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,(R Z3918 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4356,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z904,Z5320,Z904,Z904⟩,⟨Z1937,Z6070,Z1937,Z1937⟩,⟨(R u121 Z2962 121),Z7054,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4722,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u88 Z1106 88),(R (R Z5442 u63 63) u127 127),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u121 Z2128 121),Z6296,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3388,(R Z7632 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5010,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1392 u92 92),(R (R (R Z5585 u63 63) u93 93) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2454,Z6578,Z2454,Z2454⟩,Z3677⟩,⟨⟨(R u7 Z720 7),Z5168,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R Z5851 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2769,Z6740,Z2769,Z2769⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4408 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,Z5345,Z943,Z943⟩,⟨(R u7 Z1984 7),Z6136,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3048 121),Z7193,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4921,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u88 Z1224 88),Z5483,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u107 Z2221 107),Z6366,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3469,Z7787,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5050 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1461,Z5648,Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z6610,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨Z774,Z5197,Z774,Z774⟩,⟨(R Z1763 u114 114),Z5930,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2852,Z6813,Z2852,Z2852⟩,Z4182⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4528,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1000,(R (R Z5381 u63 63) u127 127),Z1000,Z1000⟩,⟨(R u71 Z2021 71),Z6188,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7304,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4946 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5506,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2256 36),Z6400,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3524,Z7822,Z3524,Z3524⟩⟩,⟨⟨Z621,(R (R Z5087 u63 63) u127 127),Z621,Z621⟩,⟨Z1553,(R (R Z5746 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2632,Z6644,Z2632,Z2632⟩,Z3859⟩,⟨⟨Z800,(R Z5232 u93 93),Z800,Z800⟩,⟨(R u36 Z1833 36),Z5982,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u88 Z2908 88),(R Z6876 u52 52),(R u88 Z2908 88),(R u88 Z2908 88)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4260 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z5242,Z811,Z811⟩,⟨Z1876,Z5998,Z1876,Z1876⟩,⟨(R u88 Z2917 88),Z6888,(R u88 Z2917 88),(R u88 Z2917 88)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4576,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 Z1009 88),Z5401,(R u88 Z1009 88),(R u88 Z1009 88)⟩,⟨(R u36 Z2041 36),Z6206,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3318,(R Z7368 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),(R Z4952 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1290 28),(R (R Z5515 u93 93) u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6420,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3568,(R Z7832 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R Z646 u93 93),Z5095,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1564,Z5772,Z1564,Z1564⟩,⟨Z2655,Z6660,Z2655,Z2655⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4313 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,(R (R (R Z5302 u63 63) u114 114) u127 127),Z875,Z875⟩,⟨Z1909,Z6040,Z1909,Z1909⟩,⟨(R u121 Z2951 121),Z6941,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z294,(R (R Z4670 u63 63) u127 127),Z294,Z294⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z5425 u93 93) u114 114),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R Z2082 u100 100),Z6260,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3355,(R Z7559 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z480 76),(R Z4977 u93 93),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1353,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1353,Z1353⟩,⟨(R Z2423 u43 43),Z6472,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3647⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5138,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5831 u63 63) u127 127),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z6702 u52 52),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4367 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z915 u114 114),Z5325,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1957,Z6092,Z1957,Z1957⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7069,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4904,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),Z5462,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2159 u46 46),Z6320,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3425,(R Z7683 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5031,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u28 Z1399 28),Z5610,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6586,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3712⟩,⟨⟨(R u71 Z736 71),(R (R Z5177 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1720,(R Z5858 u114 114),Z1720,Z1720⟩,⟨(R u126 Z2807 126),Z6757,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4132⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u87 87),Z5350,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u7 Z1993 7),Z6152,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u28 Z3081 28),Z7265,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u71 Z364 71),Z4929,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u88 (R Z1229 u87 87) 88),Z5492,(R u88 (R Z1229 u87 87) 88),(R u88 (R Z1229 u87 87) 88)⟩,⟨(R u107 Z2233 107),Z6376,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3489,Z7798,Z3489,Z3489⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5059 u93 93),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1472,Z5713,Z1472,Z1472⟩,⟨(R u121 Z2544 121),Z6618,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3803⟩,⟨⟨(R Z783 u12 12),(R Z5208 u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u107 Z1805 107),Z5956,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2874 u87 87),Z6851,(R Z2874 u87 87),(R Z2874 u87 87)⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4274,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R Z5246 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,Z6008,Z1888,Z1888⟩,⟨(R u57 Z2933 57),Z6905,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4588 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R (R (R Z5407 u63 63) u114 114) u127 127),Z1023,Z1023⟩,⟨Z2054,Z6216,Z2054,Z2054⟩,⟨Z3322,(R Z7390 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z458,Z4958,Z458,Z458⟩,⟨Z1313,(R Z5519 u93 93),Z1313,Z1313⟩,⟨(R u76 Z2287 76),Z6432,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3585,(R Z7844 u52 52),Z3585,Z3585⟩⟩,⟨⟨(R Z651 u93 93),(R Z5102 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1578 u63 63),(R (R (R Z5778 u63 63) u114 114) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2661,Z6674,Z2661,Z2661⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,(R (R Z5309 u63 63) u127 127),Z883,Z883⟩,⟨Z1920,Z6047,Z1920,Z1920⟩,⟨(R u121 Z2955 121),Z6976,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z298,(R Z4686 u114 114),Z298,Z298⟩,⟨Z1076,Z5432,Z1076,Z1076⟩,⟨(R u121 Z2115 121),Z6276,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3375,Z7605,Z3375,Z3375⟩⟩,⟨⟨Z485,Z4986,Z485,Z485⟩,⟨Z1378,(R (R Z5574 u93 93) u114 114),Z1378,Z1378⟩,⟨(R u107 Z2428 107),(R Z6486 u52 52),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3656⟩,⟨⟨Z705,Z5145,Z705,Z705⟩,⟨(R u65 Z1689 65),(R (R Z5837 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2741 u54 54),(R Z6712 u52 52),(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4384 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,(R Z5336 u93 93),Z922,Z922⟩,⟨(R Z1971 u110 110),Z6104,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7153,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4910,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5467 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u110 110),Z6340,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3441,Z7771,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z574 76),Z5040,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1407 28),(R (R Z5631 u63 63) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2498,(R Z6594 u52 52),Z2498,Z2498⟩,Z3754⟩,⟨⟨(R u71 Z745 71),Z5188,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,Z5864,Z1729,Z1729⟩,⟨(R Z2821 u114 114),Z6767,(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z4160⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4456,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z970,Z5370,Z970,Z970⟩,⟨(R u71 Z2007 71),Z6168,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3121 u92 92),(R Z7288 u52 52),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z4937,(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u88 (R Z1233 u87 87) 88),(R Z5497 u114 114),(R u88 (R Z1233 u87 87) 88),(R u88 (R Z1233 u87 87) 88)⟩,⟨(R u107 Z2238 107),Z6386,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3503,Z7808,Z3503,Z3503⟩⟩,⟨⟨Z603,(R Z5074 u93 93),Z603,Z603⟩,⟨(R u62 Z1510 62),(R (R Z5731 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2551 121),Z6626,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3827⟩,⟨⟨(R u76 Z790 76),(R (R Z5221 u63 63) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u36 Z1820 36),Z5966,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2878,Z6859,Z2878,Z2878⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4292 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z5275,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z6020,Z1897,Z1897⟩,⟨(R u57 Z2942 57),Z6919,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z267,Z4633,Z267,Z267⟩,⟨Z1034,(R (R Z5414 u63 63) u127 127),Z1034,Z1034⟩,⟨Z2070,Z6232,Z2070,Z2070⟩,⟨Z3326,Z7453,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z467 76),Z4964,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1339 u94 94),(R Z5539 u93 93),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2318 u46 46),(R Z6442 u52 52),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3609,(R Z7852 u52 52),Z3609,Z3609⟩⟩,⟨⟨Z657,(R Z5111 u93 93),Z657,Z657⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5784,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2699,(R Z6683 u52 52),Z2699,Z2699⟩,Z3879⟩⟩,⟨⟨⟨Z35,Z4344,Z35,Z35⟩,⟨Z895,Z5316,Z895,Z895⟩,⟨Z1924,Z6066,Z1924,Z1924⟩,⟨(R u121 Z2959 121),(R Z7014 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4704,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5437 u114 114),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6288 u52 52),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3384,(R Z7621 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R Z514 u12 12),Z5005,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1389 u92 92),(R (R (R Z5580 u63 63) u93 93) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u107 Z2438 107),Z6570,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3666⟩,⟨⟨(R u7 Z714 7),(R Z5151 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R (R Z5846 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2761,(R Z6729 u52 52),Z2761,Z2761⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4400 u93 93) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z940,Z5341,Z940,Z940⟩,⟨(R Z1976 u110 110),Z6116,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3033 57),Z7175,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4918,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u88 Z1221 88),Z5471,(R u88 Z1221 88),(R u88 Z1221 88)⟩,⟨(R u107 Z2217 107),Z6350,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3452,Z7777,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R Z2505 u128 128),Z6600,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3762⟩,⟨⟨(R u71 Z751 71),(R (R Z5192 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1760 u100 100),Z5890,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2829,(R Z6804 u52 52),Z2829,Z2829⟩,Z4176⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4468 u63 63) u127 127),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u28 Z984 28),Z5377,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2016 71),Z6180,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7298,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4942,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R (R Z5502 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z6395 u52 52),Z2242,Z2242⟩,⟨Z3519,Z7818,Z3519,Z3519⟩⟩,⟨⟨Z615,Z5081,Z615,Z615⟩,⟨(R u62 Z1518 62),(R Z5740 u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2585 u54 54),Z6636,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3833⟩,⟨⟨(R u76 Z796 76),(R (R Z5229 u93 93) u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1827 36),Z5976,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R Z6867 u52 52),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4309 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R Z5291 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,Z6028,Z1902,Z1902⟩,⟨(R u57 Z2947 57),Z6932,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z288,(R Z4652 u114 114),Z288,Z288⟩,⟨Z1046,(R Z5418 u93 93),Z1046,Z1046⟩,⟨(R Z2077 u100 100),Z6244,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3341,(R Z7499 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z476,(R Z4969 u93 93),Z476,Z476⟩,⟨(R u28 Z1347 28),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2345 u110 110),Z6460,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3620⟩,⟨⟨Z679,Z5117,Z679,Z679⟩,⟨Z1606,Z5819,Z1606,Z1606⟩,⟨(R Z2714 u114 114),Z6692,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z4052⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4360,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z907,(R Z5321 u114 114),Z907,Z907⟩,⟨(R (R Z1945 u46 46) u54 54),Z6072,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z7055,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4724,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u88 Z1114 88),Z5454,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2138,Z6300,Z2138,Z2138⟩,⟨Z3390,Z7652,Z3390,Z3390⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5011 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1393,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1393,Z1393⟩,⟨Z2463,Z6580,Z2463,Z2463⟩,Z3689⟩,⟨⟨(R u7 Z722 7),(R (R Z5171 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R (R Z5852 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2770,Z6741,Z2770,Z2770⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4412 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z945,(R Z5346 u114 114),Z945,Z945⟩,⟨(R u7 Z1986 7),Z6140,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7200 u52 52),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4922,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u88 Z1225 88),Z5484,(R u88 Z1225 88),(R u88 Z1225 88)⟩,⟨(R u107 Z2222 107),Z6368,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3470,(R Z7789 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z590 76),Z5052,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1464,(R (R Z5649 u63 63) u127 127),Z1464,Z1464⟩,⟨(R u57 Z2512 57),Z6611,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3778⟩,⟨⟨(R Z779 u12 12),Z5198,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5935,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2854,(R Z6816 u52 52),Z2854,Z2854⟩,Z4183⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4552 u63 63) u127 127),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u88 Z1002 88),Z5395,(R u88 Z1002 88),(R u88 Z1002 88)⟩,⟨(R u71 Z2022 71),Z6198,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7328,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4947,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R (R Z5507 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2259 36),Z6404,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3527,Z7823,Z3527,Z3527⟩⟩,⟨⟨Z623,(R Z5088 u93 93),Z623,Z623⟩,⟨Z1554,Z5750,Z1554,Z1554⟩,⟨Z2645,(R Z6646 u52 52),Z2645,Z2645⟩,Z3860⟩,⟨⟨(R u76 Z801 76),(R Z5233 u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u36 Z1836 36),Z5984,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2910,(R Z6879 u52 52),Z2910,Z2910⟩,Z4253⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4262,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z5243,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1877,Z6000,Z1877,Z1877⟩,⟨(R u88 Z2920 88),Z6892,(R u88 Z2920 88),(R u88 Z2920 88)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4582,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1012,(R (R Z5402 u63 63) u127 127),Z1012,Z1012⟩,⟨(R u36 Z2042 36),Z6208,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3319,(R Z7375 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z440,Z4953,Z440,Z440⟩,⟨(R u28 Z1299 28),(R Z5516 u93 93),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6424,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3570,Z7834,Z3570,Z3570⟩⟩,⟨⟨Z647,(R Z5096 u114 114),Z647,Z647⟩,⟨Z1565,(R (R Z5773 u63 63) u127 127),Z1565,Z1565⟩,⟨Z2658,Z6664,Z2658,Z2658⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4316 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z877,Z5303,Z877,Z877⟩,⟨Z1911,Z6042,Z1911,Z1911⟩,⟨(R u121 Z2952 121),(R Z6944 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z295,(R (R Z4672 u63 63) u127 127),Z295,Z295⟩,⟨(R (R Z1073 u87 87) u93 93),(R Z5426 u93 93),(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨Z2083,Z6264,Z2083,Z2083⟩,⟨Z3357,(R Z7576 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1358,(R Z5569 u93 93),Z1358,Z1358⟩,⟨(R Z2425 u63 63),Z6476,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3649⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5140,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1659,Z5833,Z1659,Z1659⟩,⟨Z2732,(R Z6704 u52 52),Z2732,Z2732⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4368 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z916 u114 114),(R (R Z5326 u63 63) u127 127),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1962,(R Z6094 u52 52),Z1962,Z1962⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7073,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4905,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2161 u46 46),Z6324,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3427,(R Z7685 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u107 Z535 107),Z5032,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u28 Z1401 28),Z5612,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2485,Z6587,Z2485,Z2485⟩,Z3713⟩,⟨⟨(R u71 Z739 71),(R Z5181 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1723 36),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u126 Z2812 126),Z6759,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4136 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4428,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z967,(R (R Z5351 u63 63) u127 127),Z967,Z967⟩,⟨(R u7 Z1995 7),Z6160,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7267,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4931 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u88 (R Z1230 u87 87) 88),(R (R Z5493 u63 63) u127 127),(R u88 (R Z1230 u87 87) 88),(R u88 (R Z1230 u87 87) 88)⟩,⟨(R u107 Z2235 107),Z6380,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3498,Z7799,Z3498,Z3498⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5071,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u62 Z1504 62),Z5714,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 Z2547 121),Z6620,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3805⟩,⟨⟨(R Z784 u12 12),Z5209,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u107 Z1808 107),Z5958,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2875 u87 87) u127 127),(R Z6854 u52 52),(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4276,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z5266,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z6010,Z1893,Z1893⟩,⟨(R u57 Z2938 57),(R Z6915 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4624,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1025,Z5410,Z1025,Z1025⟩,⟨Z2058,Z6224,Z2058,Z2058⟩,⟨Z3323,Z7394,Z3323,Z3323⟩⟩,⟨⟨Z459,(R Z4960 u114 114),Z459,Z459⟩,⟨Z1322,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1322,Z1322⟩,⟨Z2295,Z6434,Z2295,Z2295⟩,⟨Z3586,(R Z7846 u52 52),Z3586,Z3586⟩⟩,⟨⟨Z652,(R Z5107 u93 93),Z652,Z652⟩,⟨(R Z1579 u63 63),Z5779,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2663,Z6676,Z2663,Z2663⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4330,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z885,(R (R Z5312 u63 63) u127 127),Z885,Z885⟩,⟨Z1921,Z6048,Z1921,Z1921⟩,⟨(R u121 Z2956 121),Z6977,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4688 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1081,Z5433,Z1081,Z1081⟩,⟨(R u121 Z2117 121),Z6280,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,Z7607,Z3376,Z3376⟩⟩,⟨⟨Z486,Z4987,Z486,Z486⟩,⟨Z1381,(R (R Z5575 u93 93) u114 114),Z1381,Z1381⟩,⟨Z2429,(R Z6488 u52 52),Z2429,Z2429⟩,Z3661⟩,⟨⟨(R u7 Z707 7),Z5146,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R Z5841 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2744 u54 54),Z6713,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4392 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R Z5337 u93 93),Z926,Z926⟩,⟨(R Z1972 u110 110),Z6108,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7165 u52 52),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4913,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u7 Z1149 7),Z5468,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2185 u110 110),(R Z6342 u52 52),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3443,Z7772,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5041 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1409 28),Z5636,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6595 u52 52),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3756⟩,⟨⟨(R u71 Z746 71),(R (R Z5189 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,(R (R Z5868 u63 63) u127 127),Z1743,Z1743⟩,⟨Z2825,Z6775,Z2825,Z2825⟩,Z4164⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4462,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z972 28),Z5371,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2010 71),Z6172,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7292 u52 52),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4938 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1235,Z1235⟩,⟨(R u107 Z2239 107),Z6390,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3505,(R Z7810 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z605,Z5075,Z605,Z605⟩,⟨(R u62 Z1513 62),(R Z5732 u114 114),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2570,Z6628,Z2570,Z2570⟩,Z3828⟩,⟨⟨(R u76 Z791 76),(R Z5222 u93 93),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u36 Z1822 36),Z5968,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6861 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4302,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R (R Z5276 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,(R Z6022 u52 52),Z1898,Z1898⟩,⟨(R u57 Z2943 57),Z6923,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z268,Z4636,Z268,Z268⟩,⟨Z1038,Z5415,Z1038,Z1038⟩,⟨Z2071,Z6234,Z2071,Z2071⟩,⟨Z3331,(R Z7459 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4965 u63 63) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z5541 u63 63) u93 93) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2336,(R Z6444 u52 52),Z2336,Z2336⟩,Z3610⟩,⟨⟨Z663,(R Z5112 u93 93),Z663,Z663⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5786,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2701,(R Z6684 u52 52),Z2701,Z2701⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4348 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z901,Z5317,Z901,Z901⟩,⟨Z1925,Z6067,Z1925,Z1925⟩,⟨(R u121 Z2960 121),(R Z7029 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4706 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u88 Z1103 88),Z5438,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6292,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3385,(R Z7625 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5007,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1390 u92 92),(R (R (R Z5583 u63 63) u93 93) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u107 Z2440 107),Z6572,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3670⟩,⟨⟨(R u7 Z716 7),Z5155,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R (R Z5849 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2766,Z6732,Z2766,Z2766⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4405 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,Z5342,Z941,Z941⟩,⟨Z1977,Z6120,Z1977,Z1977⟩,⟨(R u121 Z3046 121),Z7179,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4919,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u88 Z1222 88),(R (R Z5472 u63 63) u127 127),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u107 Z2219 107),Z6352,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3456,(R Z7780 u52 52),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z583 76),Z5047,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5645,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6602,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3763⟩,⟨⟨Z754,Z5193,Z754,Z754⟩,⟨(R (R Z1761 u100 100) u114 114),Z5918,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2837,Z6810,Z2837,Z2837⟩,Z4180⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4516,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z993 u24 24) u52 52),Z5379,(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨(R u71 Z2018 71),Z6182,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7301,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4944,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),Z5504,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2253 36),(R Z6396 u52 52),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3521,Z7820,Z3521,Z3521⟩⟩,⟨⟨Z618,(R Z5082 u114 114),Z618,Z618⟩,⟨(R u62 Z1519 62),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6638,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3837⟩,⟨⟨(R u76 Z797 76),(R Z5230 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u36 Z1829 36),Z5978,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2905,(R Z6872 u52 52),Z2905,Z2905⟩,(R (R Z4249 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4310 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,Z5296,Z859,Z859⟩,⟨Z1903,Z6032,Z1903,Z1903⟩,⟨(R u57 Z2948 57),Z6933,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z290,Z4660,Z290,Z290⟩,⟨Z1047,(R Z5420 u93 93),Z1047,Z1047⟩,⟨(R Z2078 u100 100),Z6245,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3351,Z7531,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z477 76),(R Z4971 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1349 28),(R Z5559 u93 93),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2346 u110 110),Z6462,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3642⟩,⟨⟨Z680,(R Z5121 u114 114),Z680,Z680⟩,⟨Z1609,(R (R Z5822 u63 63) u127 127),Z1609,Z1609⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z6694 u52 52),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4362,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z912 u114 114),Z5322,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6076,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2964 121),Z7059,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4726 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u88 Z1115 88),Z5456,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2145,Z6304,Z2145,Z2145⟩,⟨Z3412,Z7659,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z522 76),Z5016,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1395 28),Z5598,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2472,Z6582,Z2472,Z2472⟩,Z3707⟩,⟨⟨(R u7 Z723 7),Z5174,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R Z5853 u114 114),Z1706,Z1706⟩,⟨Z2771,Z6743,Z2771,Z2771⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,(R Z4414 u93 93),Z87,Z87⟩,⟨Z952,Z5347,Z952,Z952⟩,⟨(R u7 Z1987 7),Z6142,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3059 121),Z7218,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4923 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u88 Z1226 88),Z5485,(R u88 Z1226 88),(R u88 Z1226 88)⟩,⟨(R u107 Z2223 107),Z6370,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3471,Z7790,Z3471,Z3471⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z5053 u63 63) u127 127),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1469,Z5650,Z1469,Z1469⟩,⟨(R u57 Z2515 57),Z6612,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3780⟩,⟨⟨(R Z780 u12 12),(R Z5202 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1765,(R Z5947 u52 52),Z1765,Z1765⟩,⟨Z2857,(R Z6827 u52 52),Z2857,Z2857⟩,Z4184⟩⟩,⟨⟨⟨Z194,Z4560,Z194,Z194⟩,⟨(R u88 Z1003 88),(R (R Z5396 u63 63) u127 127),(R u88 Z1003 88),(R u88 Z1003 88)⟩,⟨(R u71 Z2023 71),Z6200,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3197 126),(R Z7330 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4948,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R (R Z5508 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2269 107),Z6414,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3531,(R Z7825 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z625,Z5089,Z625,Z625⟩,⟨Z1555,(R (R Z5752 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2646,(R Z6648 u52 52),Z2646,Z2646⟩,Z3861⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5993,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u88 Z2911 88),(R Z6881 u52 52),(R u88 Z2911 88),(R u88 Z2911 88)⟩,Z4254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4264,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z5244,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,Z6002,Z1879,Z1879⟩,⟨(R u88 Z2923 88),Z6901,(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4584,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u88 Z1015 88),(R Z5403 u114 114),(R u88 Z1015 88),(R u88 Z1015 88)⟩,⟨Z2044,Z6212,Z2044,Z2044⟩,⟨Z3320,Z7379,Z3320,Z3320⟩⟩,⟨⟨Z447,Z4955,Z447,Z447⟩,⟨(R u28 Z1300 28),(R Z5517 u93 93),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u76 Z2281 76),Z6428,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3581,(R Z7838 u52 52),Z3581,Z3581⟩⟩,⟨⟨(R Z649 u93 93),Z5100,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1574,(R Z5776 u114 114),Z1574,Z1574⟩,⟨Z2659,(R Z6668 u52 52),Z2659,Z2659⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4318,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z879,Z5305,Z879,Z879⟩,⟨Z1914,Z6044,Z1914,Z1914⟩,⟨(R u121 Z2953 121),(R Z6969 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z296,(R Z4680 u114 114),Z296,Z296⟩,⟨(R Z1074 u93 93),(R Z5427 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 Z2089 57),Z6268,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,Z7597,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z482 76),Z4981,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1359,(R Z5570 u93 93),Z1359,Z1359⟩,⟨(R (R Z2426 u43 43) u63 63),Z6480,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3651⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5141,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),(R (R Z5834 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,Z6708,Z2735,Z2735⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4372 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R Z5327 u93 93),Z917,Z917⟩,⟨Z1963,(R Z6096 u52 52),Z1963,Z1963⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7145,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4906,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z5465,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2162 u46 46),Z6328,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3428,(R Z7687 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u107 Z538 107),Z5034,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u28 Z1403 28),Z5615,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2487,Z6588,Z2487,Z2487⟩,Z3739⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1724 36),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u126 Z2813 126),(R Z6762 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4152⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4440,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z968 u87 87),Z5366,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u7 Z1996 7),(R Z6162 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7273,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4933,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u88 (R Z1231 u87 87) 88),(R Z5494 u114 114),(R u88 (R Z1231 u87 87) 88),(R u88 (R Z1231 u87 87) 88)⟩,⟨(R u107 Z2236 107),Z6382,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3500,(R Z7801 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z5072 u63 63) u127 127),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u62 Z1507 62),Z5715,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 Z2548 121),(R Z6622 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩,⟨⟨(R u76 Z785 76),(R Z5216 u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1814 u100 100),Z5962,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6856,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4221⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4284,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R Z5267 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z6012,Z1894,Z1894⟩,⟨(R u57 Z2939 57),Z6917,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z247,(R Z4628 u114 114),Z247,Z247⟩,⟨Z1027,(R (R Z5411 u63 63) u127 127),Z1027,Z1027⟩,⟨Z2059,(R Z6226 u52 52),Z2059,Z2059⟩,⟨Z3324,(R Z7397 u52 52),Z3324,Z3324⟩⟩,⟨⟨Z460,Z4961,Z460,Z460⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5532 u93 93),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2308,Z6436,Z2308,Z2308⟩,⟨Z3589,(R Z7848 u52 52),Z3589,Z3589⟩⟩,⟨⟨Z653,(R Z5108 u93 93),Z653,Z653⟩,⟨Z1585,Z5781,Z1585,Z1585⟩,⟨Z2665,Z6680,Z2665,Z2665⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4332,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z891,(R Z5313 u93 93),Z891,Z891⟩,⟨Z1922,Z6052,Z1922,Z1922⟩,⟨(R u121 Z2957 121),Z7001,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4690 u63 63) u114 114) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,Z5435,Z1082,Z1082⟩,⟨(R u121 Z2119 121),Z6284,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,Z7613,Z3378,Z3378⟩⟩,⟨⟨Z491,Z4989,Z491,Z491⟩,⟨Z1384,(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),Z1384,Z1384⟩,⟨(R u107 Z2432 107),Z6492,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3663⟩,⟨⟨(R u7 Z710 7),(R (R Z5147 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2746,Z6715,Z2746,Z2746⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4393 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,(R Z5338 u93 93),Z935,Z935⟩,⟨(R Z1974 u110 110),Z6112,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3020 57),Z7173,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z334,Z4914,Z334,Z334⟩,⟨(R u88 Z1219 88),Z5469,(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨(R Z2187 u110 110),(R Z6344 u52 52),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3445,(R Z7774 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z577 76),(R Z5043 u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1412 28),(R (R Z5637 u63 63) u127 127),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6596 u52 52),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3759⟩,⟨⟨(R u71 Z748 71),Z5190,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,(R (R Z5871 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2826,(R Z6777 u52 52),Z2826,Z2826⟩,(R Z4168 u114 114)⟩⟩,⟨⟨⟨Z141,Z4464,Z141,Z141⟩,⟨Z973,(R (R Z5372 u63 63) u127 127),Z973,Z973⟩,⟨(R u71 Z2012 71),Z6176,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3124,Z7293,Z3124,Z3124⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4939,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u57 Z1239 57),Z5499,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2240 107),Z6392,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3509,(R Z7813 u52 52),Z3509,Z3509⟩⟩,⟨⟨Z606,Z5077,Z606,Z606⟩,⟨(R u62 Z1515 62),Z5736,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6632,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3829⟩,⟨⟨Z794,(R Z5225 u93 93),Z794,Z794⟩,⟨(R u36 Z1823 36),Z5972,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),Z6864,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4306,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z5285,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,(R Z6024 u52 52),Z1899,Z1899⟩,⟨(R u57 Z2945 57),Z6927,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z269,(R (R Z4646 u63 63) u127 127),Z269,Z269⟩,⟨Z1041,(R (R Z5416 u63 63) u127 127),Z1041,Z1041⟩,⟨Z2072,Z6236,Z2072,Z2072⟩,⟨Z3335,(R Z7466 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z470 76),(R Z4966 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1341,(R Z5548 u93 93),Z1341,Z1341⟩,⟨(R Z2342 u110 110),Z6448,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3611⟩,⟨⟨(R Z675 u46 46),(R Z5113 u93 93),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5787 u63 63) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2710,Z6686,Z2710,Z2710⟩,Z3914⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4352,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z902,Z5319,Z902,Z902⟩,⟨Z1928,Z6068,Z1928,Z1928⟩,⟨(R u121 Z2961 121),Z7053,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4720 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u88 Z1105 88),Z5441,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u121 Z2126 121),Z6294,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,(R Z7628 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z5008,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1391 u92 92),(R Z5584 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2451 u127 127),Z6576,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3675⟩,⟨⟨(R u7 Z719 7),Z5165,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z5850,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2767,Z6733,Z2767,Z2767⟩,Z4110⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4406 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z942,Z5344,Z942,Z942⟩,⟨(R u7 Z1981 7),Z6124,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7190,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4920 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u88 Z1223 88),(R Z5482 u114 114),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u107 Z2220 107),Z6356,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3458,Z7781,Z3458,Z3458⟩⟩,⟨⟨(R u76 Z585 76),Z5049,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5646 u63 63) u127 127),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2507,Z6604,Z2507,Z2507⟩,Z3775⟩,⟨⟨Z758,Z5195,Z758,Z758⟩,⟨(R (R Z1762 u100 100) u114 114),Z5927,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2850 u63 63),Z6811,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4181⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4524,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u88 Z997 88),Z5380,(R u88 Z997 88),(R u88 Z997 88)⟩,⟨(R u71 Z2019 71),Z6184,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7303,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4945,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R (R Z5505 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,Z6398,Z2254,Z2254⟩,⟨Z3522,(R Z7821 u52 52),Z3522,Z3522⟩⟩,⟨⟨Z620,Z5086,Z620,Z620⟩,⟨(R u62 Z1520 62),Z5745,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2613,Z6640,Z2613,Z2613⟩,Z3854⟩,⟨⟨Z798,(R Z5231 u93 93),Z798,Z798⟩,⟨(R u36 Z1831 36),Z5980,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2907,Z6874,Z2907,Z2907⟩,(R (R Z4250 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4311 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R (R Z5297 u63 63) u127 127),Z864,Z864⟩,⟨Z1905,Z6036,Z1905,Z1905⟩,⟨(R u121 Z2949 121),Z6937,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z291,Z4664,Z291,Z291⟩,⟨Z1049,(R Z5421 u93 93),Z1049,Z1049⟩,⟨(R Z2079 u100 100),Z6248,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3352,(R Z7537 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4973 u93 93) u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1351 28),(R Z5562 u93 93),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2347,Z6464,Z2347,Z2347⟩,Z3644⟩,⟨⟨Z683,Z5125,Z683,Z683⟩,⟨(R u28 Z1612 28),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2716 u100 100) u114 114),(R Z6695 u52 52),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z4058⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4364,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z913 u114 114),Z5323,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1951,Z6080,Z1951,Z1951⟩,⟨Z2965,Z7064,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4730 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u88 Z1118 88),(R Z5458 u114 114),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2151,Z6316,Z2151,Z2151⟩,⟨Z3422,(R Z7665 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z525 76),Z5019,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1396 28),Z5603,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6584,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3708⟩,⟨⟨(R u7 Z725 7),Z5175,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R Z5854 u114 114),Z1712,Z1712⟩,⟨(R u126 Z2800 126),Z6752,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4126⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4416 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z5348,Z958,Z958⟩,⟨(R u7 Z1990 7),Z6144,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7258,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4924,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u88 Z1227 88),(R (R Z5487 u63 63) u127 127),(R u88 Z1227 88),(R u88 Z1227 88)⟩,⟨(R u107 Z2224 107),Z6372,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3472,(R Z7794 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z594 76),Z5054,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1470,(R (R Z5651 u63 63) u127 127),Z1470,Z1470⟩,⟨(R u57 Z2516 57),Z6615,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3782⟩,⟨⟨(R Z781 u12 12),Z5206,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1791 u43 43),Z5950,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2863,Z6848,Z2863,Z2863⟩,(R (R Z4186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4564,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1006,(R Z5397 u114 114),Z1006,Z1006⟩,⟨Z2024,Z6202,Z2024,Z2024⟩,⟨(R u126 Z3204 126),Z7339,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4950,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u93 93),(R Z5511 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6416,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3534,(R Z7828 u52 52),Z3534,Z3534⟩⟩,⟨⟨Z629,Z5091,Z629,Z629⟩,⟨Z1556,(R Z5768 u114 114),Z1556,Z1556⟩,⟨Z2649,Z6652,Z2649,Z2649⟩,Z3862⟩,⟨⟨(R u76 Z803 76),Z5237,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1871,Z5994,Z1871,Z1871⟩,⟨(R u88 Z2914 88),(R Z6883 u52 52),(R u88 Z2914 88),(R u88 Z2914 88)⟩,Z4255⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35801 ok35801)
