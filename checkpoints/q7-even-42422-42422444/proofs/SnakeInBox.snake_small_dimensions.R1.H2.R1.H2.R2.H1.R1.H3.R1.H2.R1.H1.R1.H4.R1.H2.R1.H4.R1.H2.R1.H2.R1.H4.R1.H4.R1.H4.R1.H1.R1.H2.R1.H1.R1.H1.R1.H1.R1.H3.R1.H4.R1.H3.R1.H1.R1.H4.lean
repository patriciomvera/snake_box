import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s22002 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008923973335646294) (lf 155653) (lf 155653)) (node (lf 127005338443943) (lf 1116998268758032448) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510062301381) (lf 8191327257303536304202) (lf 121510062301381) (lf 121510062301381)) (lf 2007277)) (node (node (lf 81000834017446539126980612) (lf 7822284264148849655836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 1103486371437723656) (lf 4228243495) (lf 4228243495)) (lf 118211661586583) (lf 3522881)) (node (node (lf 14295408787) (lf 8486313016404165951532) (lf 14295408787) (lf 14295408787)) (node (lf 1107986125593821334) (lf 7969669054559328321544) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15101321425) (lf 100066028249116)) (node (node (lf 1302559) (lf 105565330817088) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 8191210129628363997196) (lf 15235375299) (lf 15235375299)) (lf 13503521126143398363182) (lf 117659959124054))) (node (node (node (lf 1335435) (lf 136348770959450) (lf 1335435) (lf 1335435)) (node (lf 335909) (lf 8265105231896812109908) (lf 335909) (lf 335909)) (lf 62128917192781) (lf 3178761)) (node (node (lf 90119) (lf 9150620974244193681436) (lf 90119) (lf 90119)) (node (lf 91880723694654925561987088) (lf 1103496267847827476) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 66526963769429) (lf 3490133)) (node (node (lf 1252047977422446598) (lf 1116987273641672748) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 102816351084699) (lf 8191120055436793167880) (lf 102816351084699) (lf 102816351084699)) (lf 61029808136231) (lf 92368037249064)) (node (node (lf 1581215) (lf 117659958804566) (lf 1581215) (lf 1581215)) (node (lf 116561924366468) (lf 8191246162823429537812) (lf 116561924366468) (lf 116561924366468)) (lf 1085498367919390896) (lf 136351656796280))) (node (node (node (lf 11074117765) (lf 131950724382820) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 1008923970986836054) (lf 11745468587) (lf 11745468587)) (lf 14295916691) (lf 3293463)) (node (node (lf 1140957193) (lf 100066833236008) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607913) (lf 1103478677137915946) (lf 132504104607913) (lf 132504104607913)) (lf 1558297154224275482) (lf 3514795)) (node (node (lf 1220745) (lf 837768493448773684) (lf 1220745) (lf 1220745)) (node (lf 1564735) (lf 7969930263337716285448) (lf 1564735) (lf 1564735)) (lf 925799) (lf 1116987274916986924)) (node (node (lf 12013838499) (lf 864793389747929146) (lf 12013838499) (lf 12013838499)) (node (lf 729159) (lf 8191246166121964421146) (lf 729159) (lf 729159)) (lf 2023635) (lf 963875882433953856))) (node (node (node (lf 11342520453) (lf 6641602571436743295004) (lf 11342520453) (lf 11342520453)) (node (lf 11068316686594672459788) (lf 1035951066443448416) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 9003002017000365523092) (lf 3522861)) (node (node (lf 1812127763) (lf 9150539916047970631720) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 1103496271203270726) (lf 12550824083) (lf 12550824083)) (lf 6376087631) (lf 3416479)) (node (node (lf 837755303000948874) (lf 8486511179185817124916) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1581121) (lf 7969687071156861091852) (lf 1581121) (lf 1581121)) (lf 16040878251) (lf 1080962874132037643)) (node (node (lf 99517413531813) (lf 9150666026733141884986) (lf 99517413531813) (lf 99517413531813)) (node (lf 12175202411205714526218) (lf 7969876242132420296752) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 974951) (lf 1080976068271767563)))) (node (node (node (node (lf 286739) (lf 1035945571099918422) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 8265096220299510841420) (lf 127005875364007) (lf 127005875364007)) (lf 8707800064226900869260) (lf 7449862207)) (node (node (lf 112710479093893) (lf 8486457122796149047324) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819243183) (lf 1103496267042521096) (lf 12819243183) (lf 12819243183)) (lf 9076798002144061571222) (lf 3195211)) (node (node (lf 14295474325) (lf 1116992774689718316) (lf 14295474325) (lf 14295474325)) (node (lf 8120606761) (lf 7305604282303086018568) (lf 8120606761) (lf 8120606761)) (lf 1013431976714764496) (lf 85771235917852)) (node (node (lf 4228112407) (lf 1080969475899916352) (lf 4228112407) (lf 4228112407)) (node (lf 5704884293) (lf 8191246158425383026700) (lf 5704884293) (lf 5704884293)) (lf 16040911023) (lf 123157516910603))) (node (node (node (lf 1597603) (lf 1035951068658057312) (lf 1597603) (lf 1597603)) (node (lf 335881) (lf 1117009263874228308) (lf 335881) (lf 335881)) (lf 132506252353681) (lf 3178765)) (node (node (lf 81605370723245044590002182) (lf 819754099502645288) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 1103490770423824406) (lf 106114751783085) (lf 106114751783085)) (lf 136903762043093) (lf 3490135)) (node (node (lf 12282224791) (lf 9150620983040286703660) (lf 12282224791) (lf 12282224791)) (node (lf 102816283967642) (lf 7674701293364533772296) (lf 102816283967642) (lf 102816283967642)) (lf 131407143297191) (lf 1116985075625295912)) (node (node (lf 1843357) (lf 12214632538) (lf 1843357) (lf 1843357)) (node (lf 127008023044291) (lf 7231862349700968775702) (lf 127008023044291) (lf 127008023044291)) (lf 974947) (lf 963872583899070522))) (node (node (node (lf 13221798021) (lf 136348770959460) (lf 13221798021) (lf 13221798021)) (node (lf 12550791339) (lf 1080981565830103126) (lf 12550791339) (lf 12550791339)) (lf 46734814781461) (lf 3391773)) (node (node (lf 9731940489) (lf 837761896379007016) (lf 9731940489) (lf 9731940489)) (node (lf 8855301943827497320592) (lf 1103500667773452336) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15101305045) (lf 3539301)) (node (node (lf 118757323341960) (lf 864790091213045812) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115691405487) (lf 7453151215494289850380) (lf 106115691405487) (lf 106115691405487)) (lf 8121098341) (lf 837768495797583924)) (node (node (lf 15235080355) (lf 954865382295502906) (lf 15235080355) (lf 15235080355)) (node (lf 663621) (lf 7305703376888051138596) (lf 663621) (lf 663621)) (lf 1728691) (lf 105562176782400))) (node (node (node (lf 106507) (lf 9150359765465805717532) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 9150666047623862812768) (lf 130304007577765) (lf 130304007577765)) (lf 52232775720983) (lf 3309873)) (node (node (lf 10403111059) (lf 1008898682219397160) (lf 10403111059) (lf 10403111059)) (node (lf 3557072917) (lf 1103512764549021776) (lf 3557072917) (lf 3557072917)) (lf 123160269340830) (lf 3539325)) (node (node (lf 1279055281468424212) (lf 1116991671688265780) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12953575601) (lf 6272640659568023879692) (lf 12953575601) (lf 12953575601)) (lf 130857723248810) (lf 102266795671563)) (node (node (lf 810742502202319010) (lf 8265096213702441074752) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 44535388921925) (lf 7969876249829001691198) (lf 44535388921925) (lf 44535388921925)) (lf 16712130775) (lf 963886874261880843)))) (node (node (node (node (lf 1204357) (lf 1117010364661170262) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447494) (lf 9150548943038434689100) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 6376005711) (lf 210014103650366)) (node (node (lf 7526974222789667537028) (lf 9150548916650155622428) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 1103489670241091596) (lf 16040452267) (lf 16040452267)) (lf 1777753) (lf 3375437)) (node (node (lf 99516339626117) (lf 864785693166534700) (lf 99516339626117) (lf 99516339626117)) (node (lf 171531867521064) (lf 8191093033839028895752) (lf 171531867521064) (lf 171531867521064)) (lf 15504007331) (lf 1116978477548142603)) (node (node (lf 1564831) (lf 963886880704348244) (lf 1564831) (lf 1564831)) (node (lf 55531042086981) (lf 8191327223218675843084) (lf 55531042086981) (lf 55531042086981)) (lf 62129856716849) (lf 12214952036))) (node (node (node (lf 4630585349) (lf 1117015861950873696) (lf 4630585349) (lf 4630585349)) (node (lf 792726454291169416) (lf 1035944469373681748) (lf 792726454291169416) (lf 792726454291169416)) (lf 1080987069898653840) (lf 3211535)) (node (node (lf 1433745) (lf 810740298614734888) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 999883787524096026) (lf 132504104607919) (lf 132504104607919)) (lf 16711885015) (lf 3473755)) (node (node (lf 118209782210711) (lf 954863188640956468) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124077) (lf 7969876220142187741192) (lf 4094124077) (lf 4094124077)) (lf 1071983720075411622) (lf 100067101990956)) (node (node (lf 1843393) (lf 1117015865104990304) (lf 1843393) (lf 1843393)) (node (lf 1035945575395639430) (lf 8191246163922941165590) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 811059) (lf 102261292744715))) (node (node (node (lf 319495) (lf 1117024658043895920) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 123152013983834) (lf 26941055131685) (lf 26941055131685)) (lf 12544308436063486509076) (lf 3522845)) (node (node (lf 1187977) (lf 7896071247040891846696) (lf 1187977) (lf 1187977)) (node (lf 12282405043) (lf 1103500668712976446) (lf 12282405043) (lf 12282405043)) (lf 14832803997) (lf 3482023)) (node (node (lf 50031738707987) (lf 8265096207105371308084) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911309487) (lf 7453160222693544607756) (lf 105015911309487) (lf 105015911309487)) (lf 8120999977) (lf 963869285364187188)) (node (node (lf 1351717) (lf 102261293006906) (lf 1351717) (lf 1351717)) (node (lf 565257) (lf 7969885243834116915238) (lf 565257) (lf 565257)) (lf 958549) (lf 1035933474257109003))) (node (node (node (lf 1155211) (lf 810733701544968220) (lf 1155211) (lf 1155211)) (node (lf 1062944631225090188) (lf 9150666050922397696102) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 103367511432038939215151126) (lf 3178809)) (node (node (lf 7748434236364146507923) (lf 1116985074618499112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152566751380) (lf 5682227753418909384712) (lf 134152566751380) (lf 134152566751380)) (lf 1585320401457315920) (lf 3441023)) (node (node (lf 10537361557) (lf 954865387798429754) (lf 10537361557) (lf 10537361557)) (node (lf 13356277955) (lf 7305676342096147333132) (lf 13356277955) (lf 13356277955)) (lf 1974509) (lf 105565331218496)) (node (node (lf 810742502202318980) (lf 963875880085143616) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1495239061920104516) (lf 8191291221909447508030) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16577650871) (lf 116557561495636)))) (node (node (node (node (lf 1204359) (lf 126450683035659) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 1080976068271964236) (lf 2751782921) (lf 2751782921)) (lf 7449862223) (lf 3318163)) (node (node (lf 139275) (lf 9150593952646429409308) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 1103503963892465676) (lf 1450033) (lf 1450033)) (lf 6510288983) (lf 3375445)) (node (node (lf 7822230220957683957892) (lf 9150503889449974857772) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11584834534455804051482) (lf 7453232278088559411208) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6778560549) (lf 100066832744459)) (node (node (lf 12819095703) (lf 1035944474742407252) (lf 12819095703) (lf 12819095703)) (node (lf 954875284410613892) (lf 7231979442191768993812) (lf 954875284410613892) (lf 954875284410613892)) (lf 132507191877809) (lf 131953610063883))) (node (node (node (lf 10000343173) (lf 126450683117579) (lf 10000343173) (lf 10000343173)) (node (lf 96768365985928) (lf 9150666041026793046100) (lf 96768365985928) (lf 96768365985928)) (lf 6107603027) (lf 3162391)) (node (node (lf 1433735) (lf 918834390816620584) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 1103503965503078436) (lf 106114751766673) (lf 106114751766673)) (lf 16711950553) (lf 3375457)) (node (node (lf 14563860629) (lf 100067638542388) (lf 14563860629) (lf 14563860629)) (node (lf 4362575901) (lf 7969885227341442498568) (lf 4362575901) (lf 4362575901)) (lf 7584145509) (lf 1035922479140667403)) (node (node (lf 3422904355) (lf 1080990366620844134) (lf 3422904355) (lf 3422904355)) (node (lf 4765294601) (lf 7231979445490303877146) (lf 4765294601) (lf 4765294601)) (lf 2007267) (lf 1116994970222805003))) (node (node (node (lf 1368199) (lf 819747501627473948) (lf 1368199) (lf 1368199)) (node (lf 90671650296583557193433100) (lf 131948912345178) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 121510330671253) (lf 3309863)) (node (node (lf 1712273) (lf 7822338313941447966760) (lf 1712273) (lf 1712273)) (node (lf 12550856883) (lf 1103496271069052996) (lf 12550856883) (lf 12550856883)) (lf 53332690034775) (lf 3187075)) (node (node (lf 102815008792731) (lf 9150548929844295155764) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299327646) (lf 7010456379322219577356) (lf 864796144299327646) (lf 864796144299327646)) (lf 925737) (lf 98962757812235)) (node (node (lf 55528894341157) (lf 1035930175722520634) (lf 55528894341157) (lf 55528894341157)) (node (lf 729097) (lf 7305703380186586021930) (lf 729097) (lf 729097)) (lf 2007221) (lf 112156226453515))) (node (node (node (lf 24740957921293) (lf 7084387479601361141788) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228259887) (lf 1103472077786349576) (lf 4228259887) (lf 4228259887)) (lf 122610110881943) (lf 3391803)) (node (node (lf 46732801187861) (lf 819754099771080748) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 5682272789415183171592) (lf 105015642742935) (lf 105015642742935)) (lf 123710025212113) (lf 810733703893778460)) (node (node (lf 10537312397) (lf 1116994974384062522) (lf 10537312397) (lf 10537312397)) (node (lf 13624729795) (lf 7305703363693911605260) (lf 13624729795) (lf 13624729795)) (lf 16175177901) (lf 116560447045643)) (node (node (lf 10847144907794593103878) (lf 1008911876358930496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 8191291225207982391364) (lf 114912724082885) (lf 114912724082885)) (lf 16712122612) (lf 1117009263874179083))))) (node (node (node (node (node (lf 286725) (lf 1008923970718318603) (lf 286725) (lf 286725)) (node (lf 127005875314855) (lf 9150620994035402981440) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724033677) (lf 8191327260602071187536) (lf 114912724033677) (lf 114912724033677)) (lf 2007261)) (node (node (lf 95118293082253) (lf 864776897073512476) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 1103489669972656136) (lf 7449600047) (lf 7449600047)) (lf 122609976533143) (lf 3547567)) (node (node (lf 99516339626131) (lf 9150395803058917769260) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220062870) (lf 8191029983444245594120) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101305049) (lf 954848891969896476)) (node (node (lf 2080595991) (lf 1008911881861857344) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 7674728317161321299980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175194343) (lf 12214550539))) (node (node (node (lf 1597579) (lf 123154362826848) (lf 1597579) (lf 1597579)) (node (lf 2751766537) (lf 963886875201421396) (lf 2751766537) (lf 2751766537)) (lf 7584096337) (lf 3227913)) (node (node (lf 253963) (lf 9150666010240467468316) (lf 253963) (lf 253963)) (node (lf 91882494582086001678942224) (lf 1103500665894404116) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8120901717) (lf 3539285)) (node (node (lf 10256777031044682629126) (lf 9150593961442522431532) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104466155454634) (lf 7453277314084833198088) (lf 104466155454634) (lf 104466155454634)) (lf 131407143526567) (lf 92368305684520)) (node (node (lf 1843359) (lf 1035945574254035030) (lf 1843359) (lf 1843359)) (node (lf 1630279) (lf 7674755343157132083220) (lf 1630279) (lf 1630279)) (lf 132507124760752) (lf 864793387331960843))) (node (node (node (lf 13221601413) (lf 136347495727111) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431523) (lf 8855446079352376918102) (lf 102815948431523) (lf 102815948431523)) (lf 14430134467) (lf 3195163)) (node (node (lf 3288473613) (lf 1035927981128466472) (lf 3288473613) (lf 3288473613)) (node (lf 132503030800529) (lf 1103489672657010736) (lf 132503030800529) (lf 132503030800529)) (lf 1558297154224209946) (lf 3424613)) (node (node (lf 1777813) (lf 9150422829054728552500) (lf 1777813) (lf 1777813)) (node (lf 4362592315) (lf 8191291192222633558024) (lf 4362592315) (lf 4362592315)) (lf 991335) (lf 100067638829108)) (node (node (lf 15235063971) (lf 9150449853951027707962) (lf 15235063971) (lf 15235063971)) (node (lf 5973270537) (lf 8191327230915257237530) (lf 5973270537) (lf 5973270537)) (lf 2023603) (lf 963875879145439243))) (node (node (node (lf 11342585993) (lf 6862963500321660567580) (lf 11342585993) (lf 11342585993)) (node (lf 97318390292645) (lf 1080987063388242016) (lf 97318390292645) (lf 97318390292645)) (lf 9003002018649834291348) (lf 3178801)) (node (node (lf 10134659219) (lf 963862685945610280) (lf 10134659219) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 1103500669249847366) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6376054815) (lf 3441021)) (node (node (lf 837756402512576650) (lf 9150593965840568942644) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362592317) (lf 8191048000041778364428) (lf 4362592317) (lf 4362592317)) (lf 16040681643) (lf 1116991672695062580)) (node (node (lf 95119098552453) (lf 918839883811356736) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758980291) (lf 8191327243009885143088) (lf 13758980291) (lf 13758980291)) (lf 974935) (lf 1117004865827602443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035945568885194763) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 8855392030659290234956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8707854109071898132620) (lf 210014640652382)) (node (node (lf 112711552835717) (lf 8855392004271011168284) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468655) (lf 1103500665089097736) (lf 16040468655) (lf 16040468655)) (lf 9076770979996205891734) (lf 3244363)) (node (node (lf 12147925125) (lf 7084387488397454164012) (lf 12147925125) (lf 12147925125)) (node (lf 8120705065) (lf 7453178234893030866952) (lf 8120705065) (lf 8120705065)) (lf 1859683) (lf 1035913685262712860)) (node (node (lf 6375596055) (lf 1116998272918945856) (lf 6375596055) (lf 6375596055)) (node (lf 6778626117) (lf 8781541968785162420236) (lf 6778626117) (lf 6778626117)) (lf 131957436235950) (lf 123157517262944))) (node (node (node (lf 7158066364012550996100) (lf 1035951066443415563) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 1008922871475208276) (lf 97318121824421) (lf 97318121824421)) (lf 131956429430988) (lf 3195149)) (node (node (lf 1187979) (lf 7084360464600666636328) (lf 1187979) (lf 1187979)) (node (lf 132503030849709) (lf 1103496267982045206) (lf 132503030849709) (lf 132503030849709)) (lf 14564384981) (lf 3359067)) (node (node (lf 14429708439) (lf 9150666019036560490540) (lf 14429708439) (lf 14429708439)) (node (lf 855786745484361882) (lf 7969849198544423469064) (lf 855786745484361882) (lf 855786745484361882)) (lf 135805189808295) (lf 1116985074618007563)) (node (node (lf 15101075613) (lf 136351656640602) (lf 15101075613) (lf 15101075613)) (node (lf 117661100425350) (lf 8191093041535610290198) (lf 117661100425350) (lf 117661100425350)) (lf 974931) (lf 963872580610506763))) (node (node (node (lf 7231862348606289805445) (lf 1117019160485757030) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550758563) (lf 1117010363385938006) (lf 12550758563) (lf 12550758563)) (lf 12544308436063486623812) (lf 3440925)) (node (node (lf 1187981) (lf 9150422822457658785832) (lf 1187981) (lf 1187981)) (node (lf 8855301943827497287824) (lf 1103503966308384816) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15101305037) (lf 3285391)) (node (node (lf 1269787) (lf 8486367063997741006900) (lf 1269787) (lf 1269787)) (node (lf 106115691405471) (lf 7674512144379207122956) (lf 106115691405471) (lf 106115691405471)) (lf 925797) (lf 864790088797028363)) (node (node (lf 12013887651) (lf 9150539925943575281722) (lf 12013887651) (lf 12013887651)) (node (lf 5436383241) (lf 8191291207615796346916) (lf 5436383241) (lf 5436383241)) (lf 1108019663920054450) (lf 105559827677195))) (node (node (node (lf 221195) (lf 819754098697338908) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 1080990361923141732) (lf 792728653582860428) (lf 792728653582860428)) (lf 48934106488855) (lf 3424565)) (node (node (lf 12013723795) (lf 9150593959243499175976) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 1103503968992739416) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 15034212510) (lf 3359103)) (node (node (lf 1279055281468424204) (lf 8855473082258443518004) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12953567408) (lf 7453232280287582666764) (lf 12953567408) (lf 12953567408)) (lf 130857723052202) (lf 102266796335162)) (node (node (lf 774711505958748292) (lf 954868680830386240) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535388921869) (lf 7674737351848366751806) (lf 44535388921869) (lf 44535388921869)) (lf 16712130743) (lf 116554273030155)))) (node (node (node (node (lf 1335429) (lf 123151745499147) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1008918473428697164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5302214727) (lf 3162371)) (node (node (lf 7527046280383705464964) (lf 1116978477548650524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 1103490769752735756) (lf 12819226791) (lf 12819226791)) (lf 53332287348821) (lf 3457357)) (node (node (lf 117108525670533) (lf 8486367059599694495788) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 6272640657369000624136) (lf 1531963) (lf 1531963)) (lf 1859779) (lf 1116978478823964700)) (node (node (lf 1826975) (lf 116560447094868) (lf 1826975) (lf 1826975)) (node (lf 117111747289283) (lf 8781650055176219508748) (lf 117111747289283) (lf 117111747289283)) (lf 7583965233) (lf 126456052113510))) (node (node (node (lf 2483134469) (lf 1117015860944044043) (lf 2483134469) (lf 2483134469)) (node (lf 96768366002340) (lf 1080980466318475348) (lf 96768366002340) (lf 96768366002340)) (lf 131956429430928) (lf 3244303)) (node (node (lf 1302667) (lf 9150395800859894513704) (lf 1302667) (lf 1302667)) (node (lf 106114751766697) (lf 1103490771363348516) (lf 106114751766697) (lf 106114751766697)) (lf 136904298930389) (lf 3490139)) (node (node (lf 7896026205551422750854) (lf 963870387895713844) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094124061) (lf 8191237149027105013768) (lf 4094124061) (lf 4094124061)) (lf 1108012517094375590) (lf 864785690750451723)) (node (node (lf 1008911880251736208) (lf 126456051843172) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 5436399685) (lf 8191327228716233981974) (lf 5436399685) (lf 5436399685)) (lf 679987) (lf 102263910334522))) (node (node (node (lf 581639) (lf 1117024657037197323) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 1080987063388209242) (lf 26941055131661) (lf 26941055131661)) (lf 119311307530437) (lf 3162407)) (node (node (lf 11879456905) (lf 8265006128515753967656) (lf 11879456905) (lf 11879456905)) (node (lf 12550840499) (lf 999903578733396030) (lf 12550840499) (lf 12550840499)) (lf 14832738461) (lf 3359091)) (node (node (lf 85231410240267290920763402) (lf 954862083760619572) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309471) (lf 8781325796003048243212) (lf 105015911309471) (lf 105015911309471)) (lf 827433) (lf 963869282075574283)) (node (node (lf 29140078370853) (lf 1116994970223067194) (lf 29140078370853) (lf 29140078370853)) (node (lf 729169) (lf 8191246172719034187814) (lf 729169) (lf 729169)) (lf 958517) (lf 1080969471201902603))) (node (node (node (lf 1269899) (lf 9150395794262824747036) (lf 1269899) (lf 1269899)) (node (lf 1062946280693858444) (lf 1103458883646619656) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 103367511432038939215052822) (lf 3277113)) (node (node (lf 1220629) (lf 8855473075661373751336) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 7453115184498247565320) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 193520556818520) (lf 3506559)) (node (node (lf 10537361549) (lf 1008908583326974010) (lf 10537361549) (lf 10537361549)) (node (lf 13624713411) (lf 7453250294686092181516) (lf 13624713411) (lf 13624713411)) (lf 1941709) (lf 112162400469003)) (node (node (lf 10846892702916925472774) (lf 9150548936441364922432) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1495239061920104460) (lf 7674737355146901635140) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2039929) (lf 1035944471588290644)))) (node (node (node (node (lf 1335431) (lf 131948912263179) (lf 1335431) (lf 1335431)) (node (lf 335911) (lf 1117004865827799116) (lf 335911) (lf 335911)) (lf 1712209) (lf 3416479)) (node (node (lf 253969) (lf 1035913683048103964) (lf 253969) (lf 253969)) (node (lf 35737416605737) (lf 1103472078591655956) (lf 35737416605737) (lf 35737416605737)) (lf 66526963769431) (lf 3391829)) (node (node (lf 1237015) (lf 8265096202707324796972) (lf 1237015) (lf 1237015)) (node (lf 11584834534455803985946) (lf 8191102041038283653128) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 13134604253569890156580) (lf 100066833555496)) (node (node (lf 14966579351) (lf 1080980471016194132) (lf 14966579351) (lf 14966579351)) (node (lf 112163408068740) (lf 8191210134026410508308) (lf 112163408068740) (lf 112163408068740)) (lf 132507057660081) (lf 131953610285168))) (node (node (node (lf 11074084997) (lf 126453166162020) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 117654455795798) (lf 1400875) (lf 1400875)) (lf 6107619411) (lf 3211543)) (node (node (lf 1433759) (lf 954863187835650088) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 1103478676869480486) (lf 132504104607917) (lf 132504104607917)) (lf 1117015867454570708) (lf 3408225)) (node (node (lf 1237129) (lf 1035927981933772852) (lf 1237129) (lf 1237129)) (node (lf 4094074925) (lf 8191246156226359771144) (lf 4094074925) (lf 4094074925)) (lf 8121016421) (lf 1080958476085461003)) (node (node (lf 6644129827) (lf 1117019163639873638) (lf 6644129827) (lf 6644129827)) (node (lf 5973352519) (lf 7969849208440028119066) (lf 5973352519) (lf 5973352519)) (lf 2007251) (lf 1116994971498381370))) (node (node (node (lf 1630343) (lf 7084306414808068325404) (lf 1630343) (lf 1630343)) (node (lf 11068316686594672508964) (lf 136347495727194) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 9003002018649834406084) (lf 3195179)) (node (node (lf 14027202705) (lf 918826689671823400) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 1103500669115629636) (lf 12282388643) (lf 12282388643)) (lf 6510338139) (lf 3219847)) (node (node (lf 102814874558611) (lf 98962758123572) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299262110) (lf 7231817308207136849932) (lf 864796144299262110) (lf 864796144299262110)) (lf 991273) (lf 98965375451188)) (node (node (lf 95119098552483) (lf 1080966172667314234) (lf 95119098552483) (lf 95119098552483)) (node (lf 1663051) (lf 8191246174918057443370) (lf 1663051) (lf 1663051)) (lf 2023543) (lf 1008918473160097803))) (node (node (node (lf 42334217707533) (lf 7822257242551085383708) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449485359) (lf 1103473177297993736) (lf 7449485359) (lf 7449485359)) (lf 135804250415303) (lf 3506491)) (node (node (lf 10182981046450943836164) (lf 6862999537914772619308) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 855784546461073558) (lf 6272568599774962565128) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101321437) (lf 810733698323546123)) (node (node (lf 14832345229) (lf 918839889314283584) (lf 14832345229) (lf 14832345229)) (node (lf 14161600707) (lf 7231979437793722482700) (lf 14161600707) (lf 14161600707)) (lf 15906480301) (lf 116560447496276)) (node (node (lf 100616656707747) (lf 9150593972437638709312) (lf 100616656707747) (lf 100616656707747)) (node (lf 121510062301387) (lf 8191327254005001420868) (lf 121510062301387) (lf 121510062301387)) (lf 136905708437720) (lf 1117009265149542484))))) (node (node (node (node (node (lf 155659) (lf 117656804687958) (lf 155659) (lf 155659)) (node (lf 100617059360931) (lf 9150666030031676768320) (lf 100617059360931) (lf 100617059360931)) (lf 8707854109071898132676) (lf 1941725)) (node (node (lf 112711552868493) (lf 9150449837458353291292) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 1103490769484300296) (lf 11879702699) (lf 11879702699)) (lf 9076798002144061571270) (lf 3227975)) (node (node (lf 117110136283283) (lf 864791195556511788) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362510377) (lf 6125012661583527231496) (lf 4362510377) (lf 4362510377)) (lf 15101305041) (lf 963856091224653852)) (node (node (lf 4228112411) (lf 105565330899008) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 8191237151226128269324) (lf 1613893) (lf 1613893)) (lf 16175194287) (lf 12214952026))) (node (node (node (lf 1335443) (lf 123152013983755) (lf 1335443) (lf 1335443)) (node (lf 401449) (lf 8855401042256591503444) (lf 401449) (lf 401449)) (lf 132506252353741) (lf 3260681)) (node (node (lf 385035) (lf 774711501595705384) (lf 385035) (lf 385035)) (node (lf 91882494649641645491159056) (lf 1103478675795738646) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 8120967257) (lf 3359063)) (node (node (lf 12282159251) (lf 1035922479141126188) (lf 12282159251) (lf 12282159251)) (node (lf 104466155454618) (lf 7231979435594699227144) (lf 104466155454618) (lf 104466155454618)) (lf 127008828350631) (lf 1035920282332479528)) (node (node (lf 1286289) (lf 1117010367546851414) (lf 1286289) (lf 1286289)) (node (lf 6912925767) (lf 8191291198819703324692) (lf 6912925767) (lf 6912925767)) (lf 132506990543024) (lf 918836583665713163))) (node (node (node (lf 11074183301) (lf 136348502524004) (lf 11074183301) (lf 11074183301)) (node (lf 11611234467) (lf 9150593984532266614870) (lf 11611234467) (lf 11611234467)) (lf 14430134419) (lf 3277083)) (node (node (lf 5435957261) (lf 1080963977402253352) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607889) (lf 1103490772168654896) (lf 132504104607889) (lf 132504104607889)) (lf 1558295504352788506) (lf 3457381)) (node (node (lf 14563844233) (lf 7527136372163099492404) (lf 14563844233) (lf 14563844233)) (node (lf 4362592303) (lf 8191327221019652587528) (lf 4362592303) (lf 4362592303)) (lf 8121016361) (lf 100067638149131)) (node (node (lf 11476983971) (lf 918836585276473402) (lf 11476983971) (lf 11476983971)) (node (lf 581641) (lf 8191102056431446442020) (lf 581641) (lf 581641)) (lf 1859795) (lf 105559156588555))) (node (node (node (lf 756683911430455428) (lf 7084324429206577840156) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318390292621) (lf 1117015860944076896) (lf 97318390292621) (lf 97318390292621)) (lf 1761367) (lf 3211569)) (node (node (lf 10403094675) (lf 9150548923247225389096) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 1103503967784779846) (lf 1482805) (lf 1482805)) (lf 123710025162911) (lf 3473789)) (node (node (lf 1286173) (lf 1035926877187637300) (lf 1286173) (lf 1286173)) (node (lf 4362592305) (lf 8781343810401557757964) (lf 4362592305) (lf 4362592305)) (lf 15235375275) (lf 1116991671687872523)) (node (node (lf 99517145063557) (lf 9150503900445091135552) (lf 99517145063557) (lf 99517145063557)) (node (lf 112163810721930) (lf 7305793463174249873470) (lf 112163810721930) (lf 112163810721930)) (lf 7986798679) (lf 1117004867103031372)))) (node (node (node (node (lf 1106053) (lf 1117010364392734806) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 9150539935839179931724) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8707854107422429315212) (lf 210014640652350)) (node (node (lf 112711552966797) (lf 9150539909450900865052) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 1103503963624030216) (lf 11745452199) (lf 11745452199)) (lf 9076798002144061472918) (lf 3260747)) (node (node (lf 14295408773) (lf 837764095402262572) (lf 14295408773) (lf 14295408773)) (node (lf 171528109326376) (lf 7969687068957837836296) (lf 171528109326376) (lf 171528109326376)) (lf 1892579) (lf 1035913683047514123)) (node (node (lf 1302683) (lf 954875283403079756) (lf 1302683) (lf 1302683)) (node (lf 6778691653) (lf 8191264172823892541452) (lf 6778691653) (lf 6778691653)) (lf 1974385) (lf 12214919268))) (node (node (node (lf 872488965) (lf 1080987063388209163) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 8855446078252865290324) (lf 92919941079177) (lf 92919941079177)) (lf 123159329734800) (lf 3244301)) (node (node (lf 1187975) (lf 7527082322370501181480) (lf 1187975) (lf 1187975)) (node (lf 106114751783081) (lf 1103500666028621846) (lf 106114751783081) (lf 106114751783081)) (lf 136904298930391) (lf 3391835)) (node (node (lf 14429905047) (lf 864791196093382708) (lf 14429905047) (lf 14429905047)) (node (lf 4362575931) (lf 7305793433487435923464) (lf 4362575931) (lf 4362575931)) (lf 1108016365720846534) (lf 1116985075893731368)) (node (node (lf 1581201) (lf 123157516943456) (lf 1581201) (lf 1581201)) (node (lf 126457193447558) (lf 7969876227838769135638) (lf 126457193447558) (lf 126457193447558)) (lf 974899) (lf 102260621656075))) (node (node (node (lf 73735) (lf 1117019159478976523) (lf 73735) (lf 73735)) (node (lf 6862972516324592599178) (lf 9150621006130030886998) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 12544308436063486623764) (lf 3473693)) (node (node (lf 11879456909) (lf 7527136365566029725736) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1103489673596534846) (lf 1466419) (lf 1466419)) (lf 15101304989) (lf 3309935)) (node (node (lf 50031738724379) (lf 9150449850652492824628) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372719) (lf 6272568601973985820684) (lf 106115691372719) (lf 106115691372719)) (lf 7584129065) (lf 918833285130780683)) (node (node (lf 15235113123) (lf 963872581550260282) (lf 15235113123) (lf 15235113123)) (node (lf 729157) (lf 8191327236412815376420) (lf 729157) (lf 729157)) (lf 991349) (lf 105562445217856))) (node (node (node (lf 352267) (lf 6862999529118679597084) (lf 352267) (lf 352267)) (node (lf 1062946280693907620) (lf 1117019159478976612) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 52232641372183) (lf 3506485)) (node (node (lf 12013756563) (lf 1035920280117870632) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1103512765085892696) (lf 99517816152213) (lf 99517816152213)) (lf 123160269340830) (lf 3383707)) (node (node (lf 10478020865789331144716) (lf 9150620987438333214772) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1597507) (lf 8191102043237306908684) (lf 1597507) (lf 1597507)) (lf 129757540335786) (lf 105565331185728)) (node (node (lf 810740302977712260) (lf 8486457142587358347328) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 42336231399437) (lf 7969885257028256448574) (lf 42336231399437) (lf 42336231399437)) (lf 16577781975) (lf 1008922873824018516)))) (node (node (node (node (lf 1597573) (lf 6711623691) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 9150593979034708475980) (lf 1384489) (lf 1384489)) (lf 7449731147) (lf 3195139)) (node (node (lf 7527046286980976582794) (lf 1008892085149630492) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 1103496267310956556) (lf 16040452263) (lf 16040452263)) (lf 5973401685) (lf 3490125)) (node (node (lf 117110136348821) (lf 9150449846254446313516) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 6494001586253917896712) (lf 34638576050203) (lf 34638576050203)) (lf 1859747) (lf 810740300963545128)) (node (node (lf 10671579287) (lf 1008922876978135124) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 7969687075554907602964) (lf 117111747289221) (lf 117111747289221)) (lf 1657386792661942320) (lf 126456052146278))) (node (node (node (lf 4630618117) (lf 1117015862219309152) (lf 4630618117) (lf 4630618117)) (node (lf 92919873962120) (lf 1117009263874310228) (lf 92919873962120) (lf 92919873962120)) (lf 1728595) (lf 3293455)) (node (node (lf 1433739) (lf 837769597523804200) (lf 1433739) (lf 1433739)) (node (lf 97318390276241) (lf 1103496268921569316) (lf 97318390276241) (lf 97318390276241)) (lf 15101272277) (lf 3539291)) (node (node (lf 1237141) (lf 100067638460468) (lf 1237141) (lf 1237141)) (node (lf 4362575925) (lf 7453376393276635529224) (lf 4362575925) (lf 4362575925)) (lf 1108016365720617126) (lf 94564040146955)) (node (node (lf 1335331) (lf 131953610063972) (lf 1335331) (lf 1335331)) (node (lf 5973270597) (lf 8191093043734633545754) (lf 5973270597) (lf 5973270597)) (lf 13651122103079349665842) (lf 1080966172666970123))) (node (node (node (lf 1122439) (lf 1117024658312331376) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 1117015860944044122) (lf 24741897609229) (lf 24741897609229)) (lf 117112149942421) (lf 3227943)) (node (node (lf 14026940553) (lf 864783494143279144) (lf 14026940553) (lf 14026940553)) (node (lf 12148170915) (lf 1103490773510832196) (lf 12148170915) (lf 12148170915)) (lf 1008927826794610844) (lf 3252619)) (node (node (lf 85232590831888008332066826) (lf 9150539922645040398388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7084410014100092207262) (lf 6125012663782550487052) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 991345) (lf 98965106933812)) (node (node (lf 55528357437477) (lf 1008908577824047162) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973352457) (lf 8191291208715307974694) (lf 5973352457) (lf 5973352457)) (lf 2040053) (lf 1116998269764829248))) (node (node (node (lf 1400971) (lf 954863187030343708) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 1103463281693196296) (lf 1433647) (lf 1433647)) (lf 119311441748167) (lf 3309881)) (node (node (lf 46732801122323) (lf 9150620980841263448104) (lf 46732801122323) (lf 46732801122323)) (node (lf 134152566636692) (lf 8190984947447971807240) (lf 134152566636692) (lf 134152566636692)) (lf 193520556818512) (lf 3539327)) (node (node (lf 14832345243) (lf 102266796015674) (lf 14832345243) (lf 14832345243)) (node (lf 14161584323) (lf 8191120057635816423436) (lf 14161584323) (lf 14161584323)) (lf 1941677) (lf 112162400985164)) (node (node (lf 10847144904496058220550) (lf 105559827890240) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1495237412451287052) (lf 7969885260326791331908) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 991351) (lf 1035944469373550603)))) (node (node (node (node (lf 1597575) (lf 136348502523994) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 9150621000632472748108) (lf 26940786647049) (lf 26940786647049)) (lf 6510223437) (lf 3482023)) (node (node (lf 385041) (lf 1080949679992897564) (lf 385041) (lf 385041)) (node (lf 62125695672361) (lf 1103478675661520916) (lf 62125695672361) (lf 62125695672361)) (lf 8120901719) (lf 3424597)) (node (node (lf 1252017190627065862) (lf 9150539918246993887276) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11584825526706189451290) (lf 7305676339897124077576) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1892455) (lf 954855489039663144)) (node (node (lf 14966841503) (lf 1117009268035223636) (lf 14966841503) (lf 14966841503)) (node (lf 116561454579844) (lf 7453367392674450538516) (lf 116561454579844) (lf 116561454579844)) (lf 132507124990160) (lf 136351656763512))) (node (node (node (lf 13221568645) (lf 131950455947364) (lf 13221568645) (lf 13221568645)) (node (lf 32438747504683) (lf 1080981565830021206) (lf 32438747504683) (lf 32438747504683)) (lf 14430150867) (lf 3227927)) (node (node (lf 783713206245867654) (lf 963870387090407464) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 132503030833297) (lf 1103489671985922086) (lf 132503030833297) (lf 132503030833297)) (lf 52232909840411) (lf 3440993)) (node (node (lf 1777815) (lf 1080963978207559732) (lf 1777815) (lf 1777815)) (node (lf 4094074909) (lf 7674755336560062316552) (lf 4094074909) (lf 4094074909)) (lf 843877) (lf 1116987274648551468)) (node (node (lf 11208532131) (lf 1117024661198012528) (lf 11208532131) (lf 11208532131)) (node (lf 663623) (lf 8191210137324945391642) (lf 663623) (lf 663623)) (lf 2007219) (lf 918839882200645643))) (node (node (node (lf 1122313) (lf 756690506016423964) (lf 1122313) (lf 1122313)) (node (lf 11068316686594672508940) (lf 1117019159478976602) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 9003002018649834406036) (lf 3457325)) (node (node (lf 1543675923) (lf 9150503887250951602216) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 1103503967650562116) (lf 12282388627) (lf 12282388627)) (lf 6510338135) (lf 3375485)) (node (node (lf 711654513434574986) (lf 1116991671688183860) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 864796144030826654) (lf 7305604284502109274124) (lf 864796144030826654) (lf 864796144030826654)) (lf 15906463915) (lf 1035926879402246196)) (node (node (lf 99517145063587) (lf 1116994970223149114) (lf 99517145063587) (lf 99517145063587)) (node (lf 50033081294923) (lf 8191291210914331230250) (lf 50033081294923) (lf 50033081294923)) (lf 991351) (lf 112156897542155))) (node (node (node (lf 42334217805837) (lf 837755299309240348) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 1103475376321282056) (lf 3154468903) (lf 3154468903)) (lf 119311441649815) (lf 3522875)) (node (node (lf 10537312403) (lf 7084360466799689891884) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220161190) (lf 7231799291609604079624) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 123710025179345) (lf 100066028216348)) (node (node (lf 121506572181645) (lf 954868686333313088) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235342531) (lf 7305766414088694906892) (lf 15235342531) (lf 15235342531)) (lf 1957999) (lf 117659959091286)) (node (node (lf 127004935774371) (lf 1035933474257403968) (lf 127004935774371) (lf 127004935774371)) (node (lf 112713566560397) (lf 7969930297422576746566) (lf 112713566560397) (lf 112713566560397)) (lf 16712106200) (lf 117656804606038))))) (node (node (node (node (node (lf 286731) (lf 117657073123414) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 7896161338824648720460) (lf 127005875298467) (lf 127005875298467)) (lf 8117504253868195217548) (lf 16376496348)) (node (node (lf 95118293049477) (lf 7896161312436369653788) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 1103492968507588616) (lf 11879702695) (lf 11879702695)) (lf 8191327264458147414166) (lf 3293511)) (node (node (lf 12147990677) (lf 100067101671468) (lf 12147990677) (lf 12147990677)) (node (lf 8120705077) (lf 6272586614173472079880) (lf 8120705077) (lf 8120705077)) (lf 15101272273) (lf 85770967482396)) (node (node (lf 6375596059) (lf 1035933479626129472) (lf 6375596059) (lf 6375596059)) (node (lf 5704818755) (lf 7453376395475658784780) (lf 5704818755) (lf 5704818755)) (lf 132507192058031) (lf 123157517230176))) (node (node (node (lf 1597587) (lf 123154631262304) (lf 1597587) (lf 1597587)) (node (lf 3288670217) (lf 9150548947436481200212) (lf 3288670217) (lf 3288670217)) (lf 132505178579089) (lf 3293449)) (node (node (lf 647179) (lf 9150359772062875484200) (lf 647179) (lf 647179)) (node (lf 97318524526761) (lf 1103489670912180246) (lf 97318524526761) (lf 97318524526761)) (lf 123709622509781) (lf 3424599)) (node (node (lf 14429642899) (lf 1116987273641754668) (lf 14429642899) (lf 14429642899)) (node (lf 104466155389082) (lf 7305766411889671651336) (lf 104466155389082) (lf 104466155389082)) (lf 135805726941351) (lf 1080956278874701864)) (node (node (lf 1581213) (lf 123157516910682) (lf 1581213) (lf 1581213)) (node (lf 98531217821735768159698950) (lf 8191048005539336503318) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 958547) (lf 954865381221548043))) (node (node (node (lf 13221666949) (lf 136347495727115) (lf 13221666949) (lf 13221666949)) (node (lf 12550774955) (lf 1035945568885309526) (lf 12550774955) (lf 12550774955)) (lf 1744981) (lf 3375389)) (node (node (lf 3288473609) (lf 1116992774421282856) (lf 3288473609) (lf 3288473609)) (node (lf 8855234388183685070992) (lf 1103496269726875696) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 12765570287405265141786) (lf 3506533)) (node (node (lf 1777801) (lf 8265006135112823734324) (lf 1777801) (lf 1777801)) (node (lf 106115691405495) (lf 7231790286609372577804) (lf 106115691405495) (lf 106115691405495)) (lf 843817) (lf 100067638861876)) (node (node (lf 12013854883) (lf 9150503897146556252218) (lf 12013854883) (lf 12013854883)) (node (lf 5973352517) (lf 7305676355290286866468) (lf 5973352517) (lf 5973352517)) (lf 1859763) (lf 1008911876090232843))) (node (node (node (lf 1138699) (lf 774704904525938716) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 9150621011627589025888) (lf 97318390243469) (lf 97318390243469)) (lf 52232775721031) (lf 3244337)) (node (node (lf 14161191059) (lf 1116985074618417192) (lf 14161191059) (lf 14161191059)) (node (lf 3557187605) (lf 1103500669920936016) (lf 3557187605) (lf 3557187605)) (lf 15034212566) (lf 3506557)) (node (node (lf 15944730714125) (lf 1080962874132430900) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047702576) (lf 7305649320498383061004) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 130857723248842) (lf 1116991672963498036)) (node (node (lf 99517413499013) (lf 7896161332227578953792) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 7674728344649111994430) (lf 1679437) (lf 1679437)) (lf 16712130791) (lf 963886877550231636)))) (node (node (node (node (lf 1138821) (lf 1117010363385823243) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 8265105227498765598796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8707854109071898083468) (lf 210014640521278)) (node (node (lf 6346382602072256233604) (lf 963856088875843612) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 1103512759717183496) (lf 12819226795) (lf 12819226795)) (lf 9076798001593970114710) (lf 3293515)) (node (node (lf 14295670933) (lf 9150422824656682041388) (lf 14295670933) (lf 14295670933)) (node (lf 171531867422760) (lf 6125057697579801018376) (lf 171531867422760) (lf 171531867422760)) (lf 15504007363) (lf 1116978478555529244)) (node (node (lf 1302679) (lf 1117004869988712524) (lf 1302679) (lf 1302679)) (node (lf 5704818693) (lf 8781559983183671934988) (lf 5704818693) (lf 5704818693)) (lf 7584210993) (lf 12214632459))) (node (node (node (lf 1409359877) (lf 1117015860944044039) (lf 1409359877) (lf 1409359877)) (node (lf 97318121808009) (lf 9150593983432754987092) (lf 97318121808009) (lf 97318121808009)) (lf 131955422757008) (lf 3162383)) (node (node (lf 1302673) (lf 8264952085320225423400) (lf 1302673) (lf 1302673)) (node (lf 132503030849705) (lf 1103489671180615706) (lf 132503030849705) (lf 132503030849705)) (lf 15101272279) (lf 3440987)) (node (node (lf 118209782145171) (lf 918834391621926964) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124085) (lf 7674728314962298044424) (lf 4094124085) (lf 4094124085)) (lf 1108016365720846502) (lf 100067101212683)) (node (node (lf 1843345) (lf 1080987068085960800) (lf 1843345) (lf 1843345)) (node (lf 126458200121478) (lf 7969885235038023893014) (lf 126458200121478) (lf 126458200121478)) (lf 811091) (lf 102263641899066))) (node (node (node (lf 188423) (lf 1117019160754192486) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 9150666042126304673878) (lf 1417261) (lf 1417261)) (lf 12544308434414017740820) (lf 3490077)) (node (node (lf 14026940557) (lf 7822284270745919422504) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 909831586185822270) (lf 3959857203) (lf 3959857203)) (lf 14832804045) (lf 3457393)) (node (node (lf 50031738740763) (lf 9150503893848021368884) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372703) (lf 7010438364923710062604) (lf 106115691372703) (lf 106115691372703)) (lf 991333) (lf 954862082686615563)) (node (node (lf 8338730055520019054755) (lf 9150548933142830039098) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973254153) (lf 7969876236634862157862) (lf 5973254153) (lf 5973254153)) (lf 958565) (lf 1035933476472012864))) (node (node (node (lf 614411) (lf 7084360458003596869660) (lf 614411) (lf 614411)) (node (lf 1062946280693907596) (lf 1117024657037197412) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 103367511432038939215151174) (lf 3522869)) (node (node (lf 14161240211) (lf 1080956277062664232) (lf 14161240211) (lf 14161240211)) (node (lf 134152566751396) (lf 5534653800828964536328) (lf 134152566751396) (lf 134152566751396)) (lf 14967029918) (lf 3408255)) (node (node (lf 1279055281468375052) (lf 9150666023434607001652) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 5033746499) (lf 7010528436916257636364) (lf 5033746499) (lf 5033746499)) (lf 130857051963562) (lf 105565330604043)) (node (node (lf 810742502000967812) (lf 9150539929242110165056) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388872717) (lf 7969930293024530235454) (lf 44535388872717) (lf 44535388872717)) (lf 16577781943) (lf 116554944118795)))) (node (node (node (node (lf 1138823) (lf 9328951386) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 1035940071327170636) (lf 26940786663433) (lf 26940786663433)) (lf 6375989319) (lf 3252619)) (node (node (lf 7527046286980775231620) (lf 8486511165991677591580) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 1103500665357533196) (lf 16040583343) (lf 16040583343)) (lf 66526426882133) (lf 3539277)) (node (node (lf 117110136283269) (lf 918828888695078956) (lf 117110136283269) (lf 117110136283269)) (node (lf 11584834534455804051498) (lf 7010510420318724866056) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6778806341) (lf 100066833522728)) (node (node (lf 12819095707) (lf 116560447176788) (lf 12819095707) (lf 12819095707)) (node (lf 116561924366530) (lf 8191093040436098662420) (lf 116561924366530) (lf 116561924366530)) (lf 132507192107185) (lf 131953610252400))) (node (node (node (lf 9463472261) (lf 126452897726564) (lf 9463472261) (lf 9463472261)) (node (lf 96768366002312) (lf 9150621005030519259220) (lf 96768366002312) (lf 96768366002312)) (lf 5839167571) (lf 3178773)) (node (node (lf 1302663) (lf 864791195288076328) (lf 1302663) (lf 1302663)) (node (lf 132503030833321) (lf 1103500666968145956) (lf 132503030833321) (lf 132503030833321)) (lf 16711885013) (lf 3318163)) (node (node (lf 10134659209) (lf 1008906384169500724) (lf 10134659209) (lf 10134659209)) (node (lf 4362575917) (lf 7674737322161552801800) (lf 4362575917) (lf 4362575917)) (lf 9076870067985174806694) (lf 1008900880973791243)) (node (node (lf 2886000675) (lf 136351656640612) (lf 2886000675) (lf 2886000675)) (node (lf 581701) (lf 7969741122048971030554) (lf 581701) (lf 581701)) (lf 2023669) (lf 1116994971229945914))) (node (node (node (lf 1237127) (lf 6641584557038233780252) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 126450683117658) (lf 26941055082509) (lf 26941055082509)) (lf 119311307415701) (lf 3260711)) (node (node (lf 1450129) (lf 9150449844055423057960) (lf 1450129) (lf 1450129)) (node (lf 12148170899) (lf 1103492972534120516) (lf 12148170899) (lf 12148170899)) (lf 1826911) (lf 3449251)) (node (node (lf 87421711769747) (lf 963869283015376948) (lf 87421711769747) (lf 87421711769747)) (node (lf 864796144299327662) (lf 6272586616372495335436) (lf 864796144299327662) (lf 864796144299327662)) (lf 8121098281) (lf 98962086723595)) (node (node (lf 55528894308389) (lf 9150593969139103825978) (lf 55528894308389) (lf 55528894308389)) (node (lf 663561) (lf 8191327237512327004198) (lf 663561) (lf 663561)) (lf 2007253) (lf 954875276826345483))) (node (node (node (lf 1663115) (lf 1116992773615976476) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 1103464381204840456) (lf 3288719399) (lf 3288719399)) (lf 122610110881991) (lf 3359035)) (node (node (lf 46731190509573) (lf 9150666016837537234984) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642841255) (lf 5534689829625983565832) (lf 105015642841255) (lf 105015642841255)) (lf 193520556769360) (lf 756690508365234204)) (node (node (lf 121506572230797) (lf 1035930181091246138) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 8781415867995595816972) (lf 15235326147) (lf 15235326147)) (lf 16175177933) (lf 116560447463508)) (node (node (lf 10847144907794660253702) (lf 1116998268757950528) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1495239061920055308) (lf 7969930296323065118788) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 991321) (lf 1117009264881107028)))) (node (node (node (node (lf 1204363) (lf 136347495645195) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 9150666036628746534988) (lf 3288670245) (lf 3288670245)) (lf 7583965261) (lf 3383707)) (node (node (lf 647185) (lf 1116978477548732444) (lf 647185) (lf 647185)) (node (lf 62126769446957) (lf 1103489670777962516) (lf 62126769446957) (lf 62126769446957)) (lf 6510288981) (lf 3473749)) (node (node (lf 10256777031044682629126) (lf 9150548925446248644652) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911276699) (lf 7453250292487068925960) (lf 105015911276699) (lf 105015911276699)) (lf 6912794663) (lf 92368037167144)) (node (node (lf 1302685) (lf 117659958722646) (lf 1302685) (lf 1302685)) (node (lf 954875284410613892) (lf 7674728321559367811092) (lf 954875284410613892) (lf 954875284410613892)) (lf 132507124990128) (lf 136351656640523))) (node (node (node (lf 10000375941) (lf 131948912345099) (lf 10000375941) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 1117010363385856086) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14295916739) (lf 3277079)) (node (node (lf 1187857) (lf 1008906383364194344) (lf 1187857) (lf 1187857)) (node (lf 106114751733905) (lf 1103500667102363686) (lf 106114751733905) (lf 106114751733905)) (lf 1558297154224275530) (lf 3490145)) (node (node (lf 14563860617) (lf 1116992775226589236) (lf 14563860617) (lf 14563860617)) (node (lf 4094009373) (lf 8191264170624869285896) (lf 4094009373) (lf 4094009373)) (lf 8121098343) (lf 1116987273641295883)) (node (node (lf 11476967587) (lf 7822284280641524072506) (lf 11476967587) (lf 11476967587)) (node (lf 5436399625) (lf 7969876230037792391194) (lf 5436399625) (lf 5436399625)) (lf 2023651) (lf 954868679756480523))) (node (node (node (lf 9740061023700435124228) (lf 9150341751067296202780) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068316684945203691532) (lf 1117024657037197402) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 9002984002601856041108) (lf 3506477)) (node (node (lf 1812111379) (lf 954855486690852904) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 1103512763743715396) (lf 12550824099) (lf 12550824099)) (lf 6376087639) (lf 3391869)) (node (node (lf 837756402579759242) (lf 1008905279289163828) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 860289795624386718) (lf 7453178237092054122508) (lf 860289795624386718) (lf 860289795624386718)) (lf 16040878283) (lf 1035926877187244043)) (node (node (lf 99517413499043) (lf 9150620990736868098106) (lf 99517413499043) (lf 99517413499043)) (node (lf 99739700883462732043010058) (lf 8191327239711350259754) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8121147479) (lf 1035940071326973963))) (node (node (node (lf 81000833945388945089052676) (lf 9150422815860589019164) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 1103478674856214536) (lf 4228243499) (lf 4228243499)) (lf 122609976631447) (lf 3440961)) (node (node (lf 12147925139) (lf 810742497637990444) (lf 12147925139) (lf 12147925139)) (node (lf 1107989974220161174) (lf 7453160220494521352200) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15101321433) (lf 100066027339787)) (node (node (lf 990878240020267148) (lf 963875885588070464) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 7453340366678639755276) (lf 14161633475) (lf 14161633475)) (lf 7584211047) (lf 117659958689803)) (node (node (lf 100617059377319) (lf 1080969471202197568) (lf 100617059377319) (lf 100617059377319)) (node (lf 130305886871693) (lf 8191327255104513048646) (lf 130305886871693) (lf 130305886871693)) (lf 25502318652) (lf 117653784674315))))))
set_option maxRecDepth 524288 in
private def p22002 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7040f74cd18d0217fa32bc6570ce60c3264fc29706b930f661e851a81d7009407582f103dd3246646863f193530b60648064980f0dc41cd46e9819e100c04946e786e20e72370c57504dd1b6e01686d886eb0ddc1ba85ca8db3017c6488c9a8daf1bac30546d18d7e13c2181c0d908590bee17d85c306050ec600a83b08d9b01a464f461780a2185a365c10b18591b0e02d8cb68c5f01a4317405f809a017a28dc5cf0a35054e0358152810301a4040415580d605521f0c06f07c10e9e02983a683eb01440fa41f780a207da08fc04f023d0486027812087bf01bc1ef407f80d201fa175c5d305d511462e88450889f1744227444d8ba21132225c5d108951b0619b8c068d4f1b5c35346838dae1b0a324c6e10c9102a636c80a88c271b6430946818d061a0233ec6830cf919be341866e8cc31a0c33046518d06194235fc6c10d7d1ace36086b28d531b0435446a18d821a8234ac6c10d29193e360864e8d271b4434946c58da21b1235bc6b70d9919d635b86748ce71b2c339400b8db6002a2ffc6e90bfd1b9637385fe8c2b1b942ff400b8c2a002a309c613001532360288c8c993703840278c9a839317a40e44c4b80ea312a04bc071012d024e038809285e717641794c1580b23052105c0590415084e02c8212841f0164107420d80b20832108c0590421093603a824c983f01d460f445d8bae1172099c057026502460388090811f01c4047409580e20252231c5d708c5117e2eb845e88b7175c22d44618bae1182178c5d905e10bd62ec82f482bb01cc0ae416180e605821d7c05b075d333e2f38c56987f176461f4ccd86f20eaa607c059181d332e14b80bc9993144c0154cc78ae6181a32ec6d10cb933162bd8404986f140461b43b1805207ba10bc05b0761047610b811c9987009c008839c981317dc604406580aa0192069c03b01a533060c780bc997f04dc2454cbd837a07aa65dc12b091532e609d848883f301440fc4cb781b602f264fcc9f0101324e18a876a991b09f464646898db61a2245ac2bd0179199e21285a48c5f00b404040a98c5e02a208ec0c7023919661a188b483e7188c333411d809a047435b865903e600240018c92823b01343138641023932d60df826e993f327c05446318c6202a264bc3150152325c0a94cb38c4618b2658c43b09b21302644c059191132be0cb8cad85120d6a655c6ef0cf31b8433c4633832e0a4c1ad426780e2033413386329953123c653c13d090932261438c88994b130437786ad8dc21ab231ac6350151325635486c10de51a6e370869a98430cbc16783188ddb080c17e46d58bc613743074677826e0c0232dc19106b5187e30f86768cab0a6411b423f847e02a464a865a8c7b1b5432a46238daa188a091c04f015218f409146d38dda19da315c6db0c5516d62da85ff18421b4a651c60f0dd717fc61086ea8dc71b8c2ff46338082023a30bc0a90c66185c32a81f69943076c1194c9f8c5e1b6431442a38186095c1514c8b8332015c05e46858c6602a2334c6d50d09047602f80010239199631586db0cc918f631e86d50c65186630c86688c731b6431c462180be02a464586208c8b1b2c3224c9d83220d7a64dc1830239194e36c86528c871b6c3214c99832213ba64bc643192b1b6c318415f80e6057a31fc63f0d96195a649c11d00be324631c86d90c41323e027811c83e3186432c41e983d2004c0f8416380e6058a646c1b703e5058e074816299171b643174c89837a082a367c059052606f4106461d8c3a1b3a2fdc4db09e1035601e80d4895301cc0b14359833a13aa1abc35901760d5a0e4c5d7095217ea0e3c1c70392172a643c4b718ad32162eb8606990704b41804169829a05a2640c5dd0c1d31fe08386df8bb21b7a63ec0d9036531ee2f585f98baa17e230fc61f0dbb1b742ff4c79884631de63884f098c317941d2846e8dbf0b4417844f58bfe13d463086de98eb17ac62b4c7389e631c635d861b8c361b7c2ff4c6f98c613ca636c1c1005531ae0838c6698d306742764c678baa0b4c1784c6589e2318e34d8c618dc21aea62fc5d7087a12ac268810908b9317620d859c98b7175c169810f05e131662f484b118af17542fd469d8dae1a72355c6ab0dda191a62ac5d50bce17e2629c6b30d8219ea628c699189f1bb43554c4d88de1a64352c6ed0d4919ae36b866a85630b1415880bc98970a3c1264c498ba2125421b844a988f011c1d04c4586f20f92177c5d905dd310e6218b41077a2ce2621c3d307822cda620c6cb0c7d30fe16982ee987b17fc36186d70dc507060e081c30b950eb602d83ac8757016c1d54c3b8b3a169414580bc987316fc2e28488986f064c2744c358996103a619c0ad016e06ca618c57b0c0d17f62ea85fc845f02ec0d940d380aa034c1178064985f035c1644c2d81fe077c015448d8516162a1f2c07707c9121e24685c1090d1416282860689f313e43034c2b815e13aa614c05b06e20eb206ac05501aa0192613c4d30c0d309625f8c238bfe1aac610c6ed0db9307e0e2824c983b096c60dc5ff0cba1b443724c198996181a60bc5c90b82080c1804c158a52303a516c6ed0dd528965128a2d092e290a512c49b09422892609c43f088200aa608c32d062d303e0e2828d0425303626c8c0b887612fa604c9f3093227ea603c29f04b5301620f84231429) (q (ReplayFast.packedGroup 6 0x3c039877b1b3e132c3ba807d0f220e7c5ad4d9f895a06ac3808d9f0e61368625c8c56895b12b46bd4d9f829a02cc03880730f0213bc26f8b6300fa2e543ba48178996205a6ceca2d0c192e5603b80710046003c2b98b9496b70e445ad4d9989a6102a6cac56d0ade15c42c54bbb8afa18323cdc0b501661e442a885490e361e6c160835f06d52ede1c6844a902f15dc40b4b95873a10325b0c07100ea0aec3934b0d8992129c6ab481780ee01c4212840a8ee310e42264747805a017a07bc0f7003e02cc099874709621e823a3c0b3003e04cc07b8d948e4f15e413740f781ee181403b80750ada14343c8853b0f291bae677856a8c3b1bac30645958c2a18742ca46278aa21524393435583c209c207bc13d01ed0c362a7881681ef1e14059801f026604d46ab87470ed602d403980f706aa1c043bd8771029a0d0c2518bba81ef06c41b080b3003e04cc09a8d570e8e1dac038807302761c040a6877b1b322e545b08b0d01f203dc0608bb7061a017c33a8626976f02d40108073042a08641058bb69b3710cc2054d9789b613023a3cd971b36069c3a34d9b80e201cc302813502fd1d1e03b80750e8e041c17885c70ad936663bd84a10f151d1e3b883070e8d365e00f80b3027a04cc6cacd7b0f4134fe69f86e29b07360c2254d93851a07141064d91845632f26c7c287037a08ac1064d8d8086024a46cc8df071623620e6c12d087a116c614848a8397072c0e685ca9a371ab468d4d8b82160bd26c4c5e10c19361e06b819301792d1e6be80bd00e60ca21f5c3eb07d22d1a6c2c56f0ae60f926bfc529042535f603a828f017935e607684a89aef01240154d758a1e17bc2e54d73857215ec042826e9ad30d1c16c83229a8b12dc2fe49bf89ba318243dc87b067226fa69bc43709261132699c4b90bf931be21b849309ba31bc2264d2d8926346626e86d51a2f13cc426c6bf0de520ae08382f090331344699480b8b861fd608782f08fbf170c17847d18992181a3afc4c908b51ce6072815c87430e8440c8d45109a1ce425c882a8e7312446a2884d00d601bc26d8d430d5e1ab434e86a70d7613c425b84b10fea202c21c8c490bc60ecc237470d851e0d7234bc32d1ad119862b8860688b30de41d643a180d601bc034866110560e8469687f5099e1f7c6ba881887430e846a2884d0ebe1162330c6610e721a5c19f83370e1a06ac3e846618cc2351442688398baa345234bc6610742351442688390b9e1a5c3fa838d1af11a5e034806d08b6172469b86b10cba1a5c68c825e8cc3132469687f488b31fd422d85c118ad0e861d0875f0fea35cc22c86610e7215ec6a28cd510991d7e40c806b00de35dc68946619ae603cc1c283a10cc21fd468b875f067617446c1844f0872206268bcd73074219843fa8d17067e041c3864d799b0635fa68bc3851a8a213468b84951af9345e6b980f3188f17446c184508cc31164330469780d201b412f81d105dd19866a2884d0baa331a1d0cd730fbe0e8422c83851a8a21342ea806f00d20fd434b86510cc220e468b80f300d601a40368d7902da097c38681d9188d3606023839a9af30cfc19d870d188f04543af43a1988e35ca1cbc397002a0e826b9cd730fea01ac0378d791b01360e35086e49af335cc3fa8d779aee1abc34e8d451afe2132696cd45109a35e44158d2d09961abc3ef869d071235fa6bcc06b00de35e46c0cd13103135fe6248d7d901635ee2f48c569af32064357869d093e10e42258d77871a20e26b9c06b00de01a440c8d73099e13243ef882b1aeb10746a186b107e71a4c1f94d7388ba17046a28c57109935c634983f49adf136c2794d6d85a60ca26b5c39107e9131e26f84c69ad30d0c18d4d6785a60bca6b2c2d305e1358e0968d618be2123a6afc2d11aa535762f882fe9ab70b042cf4d59887a117a6abc43d08b9355616882f29aa717c409682fe9aa317643034d4f85a6353612383289a971a6c26e8d498d7613c26a3c5f1025a12ac2444d458a9e20e26a1c4db098534de035806f086a34da6a0c4390d5e34fe34e844c9a7b0a3c1ad4d3b83c233fa69cc11308c122d615588b49a6f131440c4d35822a0bca699c10908b9097614f825c9a6303e40b64d2f8d2e198412f4d2d80d601bc26488191a261fd2695c2470ad134a635984c49a4f091c1914d25848e0b4c191431d859e0c72691c06f00d2347a690c2b306d5347e21083f29a3b01ac034833902d5346e35d84f29a3307643af4d178e7234562ba86069a2710e42624ba7808602420afc15f174d34462ec81ec9a1f14342b34d0d806e0242664c515199132162678c849a1713443034d0985120b2264bc37d06f6172a13fc06d04fe325a683c63f191d341610c8c8c9a070da432d4d01832202f267fc2d105dd33f6659807e99f705ec3034cf98ae615b259ec599167933de00780649983015c660459b8b36181a67ac0c1005a08a402f4cf3899e181a678c35d05b20ca21a5c34b017909a6134856d0b8e070c17881ec996f0a240ce8cb699df162c676c50d0ad933ae017805e99d300ec032461f86ea0e7218bc61f062d339e1b883aa99cb14342994ce3993618fc0fb4ce18ae215b232bc6571919337e167831699bb0fbc03f4cdb899e11721ccc37107313366014839a99af07040f54cd58baa181a665c19d1995115e22b839c99a7) (ReplayFast.packedGroup 6 0x1a842f1843709ba3892755c2d91d5317bc1804d838ba2360a71dce3b05d53a9e2f8812d09113a9621285089d470b0c15780bc9d4317bc2fc4ab187ea2ac428d4e059c0a1b9274fc041012d3a762e185f89d2717441c88e9287030dfc1c04e9b80fa0fd247ec33f067223f274cc57d0a613a5e16c834706493a562f78e069d271b9434a83f49d2301040484e57933a395c49846c98a9e254a363c6c70d9219bc3508e8d9d1a0baa747c30710ed234e18488d29cf70c1c73d4e8d8b66113a745c0cf012131762be8c5c9d1308e406482729d0f0c1446e48cd86122332456c30b11593a1618389fc9d070adc2d24d3f886e34fa740c41d18e139fe16c8d749cfb13746394e7b860a23aa678c15d19e139e62ee85e114d939de182885e9ceb136c6514e73865239c6191819702b92d8e045826e96b32d645b2860916c539be15d85a49cdb0f445394e6b8ab6150c4764e6986122312733c5e309be328a732ce55136d28ee26e8a3a9a73133c1ca8d389cc717342e789689c371d0c70d876c9cc30a3c72fc19706b50c5e1a183169a931ab46a44e5d866a0cbc4e14e5b802a07b272cc0250951395e183897c9cab0c1c4c24e53866a1b72728c4430055393e228844b05d21122726c135091d392e0cf80bc9c931acc379860a9c8f132c66a4e458bda1212721c38d089d39066298d129c7f17bc17e4e3d85fe03a60ca80e902b938ee2d9844c9c7303642194e37867a0cd44424e3590e60ce44a64e33860e27fa718c14b064938be2118c709c5b17842bf860a92c3258429e895e9c570d4c17f4e29846e098c11a4e2788721e2a712c44b08de0ecc2784e23888a172a628c4391a2631442254e2180920e7270fc8850a9e220a70ecc4f0d710c76197831c9c370c1c3ce4cd1866a33441b34e198686277269bc0f91a6d385e1c68c489c2b0eac29b4ddf892603e46ef8d36862f0b3c18b4e138ba603e469f4e11860e27c2707c30714dd38262e685d112a936262bf8d889bd301241394dd5860e27e26e7c4991445371e15d836a8c1b32ac306427f92820ccc43840eb830a09fa071c0e301d536ae3008daa9b4709e46d141cd8956073208ec277023905a619981689b6f15d46f44033806637526bfc3c51b8d33761e28dce993f031466e44c78876131a616cb0d1b75307e2698db6972b132c5ca483f852a35fa3eec19d193d18be060862e8e6f0cbc39b4037806e30b239dc28d183d0fce2b883f3107e380c3ee806900de01b42ba8e090e75382e1cd845a8e6f01ac036831c8e6b0a4405e43f39c061cd43ee85d300de01a42ba8d230c2a1cdc1f94d23866a0cec3994737883e1f7239ace0303621cdc3ee8d230d261a4462785750e6a0cec705473580d601bc6a187349c1b174c19786149c17174c30a425f8676076412f47378fba01bc034806d0aea1cdc4128e098676076412f8e050cbd1f86035806f086a131440947dd8fc215cc3ee47e18a9615cc2b887e09c0f0b6417e4e039c0615c43b04e058d2a0e2c1fa4e038eb214e42a483a118aa1d92700c0e30022009c1ce8dc50735083e0de820e9bff0bec3ce4dfd8b8e14ca6c2cd850ad1367e2e4830099130b4c1924881845632220dbc1b71b3d21ee43d832d066622026fdc33d067e240a6fcc4c908b937262a585410aaa29b2621cc43078a3722241c5f109060c02686c5590aaa23c2064c0c91a1937de0df81ea9beb172c1ba8df38a2200aa6f8c32906bd03be07784a89bdf15cc28983e30acd37b601780c700bd06660cc835c9bd706f41094de9848e09b2400c043011d1fb640087ed09361f9a400c4a1092e20026f3c4cf08c137962dd85b7091d378e0b980909bc310e42254ddf8d361aec27b4c7198e213da6ddc05700b636ec2434ddd87a20f5c5f94ddb87a22b526eccdc7165a0f2459b4dd780b601642f685329b8f0ef46e34dd584ae02026e9c5c90b86123a6e8c3c1079a2cb26e7c3d107b22fd20e6c5f10399373654583c11509372e00e800d0bae0e726e4c3d707b22ff26e3c3b7165d20de2a1854f106d14d62e285bf091514c629a85bf0a6137162678d569b8717743054db78af602342074c6198c217e46db8dbe9b830074006839c9b7f016c02a83bd07ae2cea6dec437089536ee05b84ea9b73016c02b843d091536de05b85e909d92d1602d805700aa2d14581846b1675318663085fc9b6b07e431f811e9b6702b421985770859318625884b7092231ec62a8c610f2536c630786d18da21bca6d7c2bb03d536b602c805705a20c02630c7870efa1ddc21b8c6109e21a9435c4dab9a2209c26d4c5630aca14b26d3c5c50b92073a6d2c3fd06e60f920aac0df02ce05520e3c1c70415368e1b2822505490e061c085ca9b3f09f40fc4ced8bb230c25e0c5f10b952d6e0c88d7c889316bc224851a8f370cfc3cd4ab18d2a1b1a3cdc07d07ef185434983f68f17136c25f47858af60234137478180ee01d4676426b80e201d415981e104d5057e0af876a8ef702d403b80750b7e179c6ca477590921cc629e884e8e031d9c07c871289d31074278415f8f361e840af878509d2069c38044e9829a31643c58731066202cc03984e90f0232c426c86b315621b920afc79b0f4203dc059802300e606ac3808785029a12b43c087750966315c2f3821709de137c0af8bc308d62f023bac1ab0e02053439880710046))) (q (ReplayFast.packedGroup 6 0x1024302840684f309e431a86191b453f7e01d8c6c9fbb173c30d4fdb83c20bba7ecc13305ae0bc26fcc4b51bf13f5e0f08c3e9b0f0a2c6c34fd5850a0b1a7e9c07100ee10327cfccdd1f3e2cc2097c12f075a122a7c8cf891f21049e092830081fb3be401580fd02b611140934fd18bde080c7764fcf9dde24da7e6c34319453f2e0318f9c9f9307ec0e74fc782520d6a7bac5dd1ee9149e29385ca9f8b10e42274f118bde14ca787cf0f1e213f0e0c684a89f830b742544f839db63e0c52a4fbf885a168a7dec0ad08593eee015815b1df9049e09380f09f730b647a74f278be23c9a7dbc41d1d0f137463b49459d0e253a466c8cd12893ed60de8f4e9f670b446ba49e78946279a7d8c5830ad1388e2f68e229f5f1cec7d44fad80e601d41944e599cb209327d1c0771f453eae1a183189f5314c47bc8ccc9e133de47844285850a0a2c2b44fa7850a09327d2c0af0859327e01a8c9e9f470dcc015411f81ba047a66fc32f19bd3e862e482f09e1f12947874e098ba638227bac5e31ee908360968f4f1aba0a4c1064bc185a22f027cfc3b716713e7621685a49f37238424f88ea9f3323ac20e88dc9f2f17bc7c485ca962b2c544c548b786e23e3232cc659116d3e56472830513e5234618488d09f2702c4057835a9f2317c47114f8f8ada16141264103820600aa7c6c2d505ae00aa7c4c2db1f113e2e02c80b91de91ba602186e8923b248c24f891c9f130b740154f87852a08327c2c41d09ed3e0e26e8a3e99570d0c196860f19560c6a469c42d0b4122be46988ae9f031b5451f4f7f82fe067c2544ea7825a3a9c2438443075939ee73d89ee9b3302346cc4f7d825a0bea7b1c10705e93c4e2e482fc93d3358c25d460d86860cb4306831a92a325444f483071e233c444ce49e993d227bc24f89fa93d3128c4f44c118686304273dc8e1060a255258ac34312f10896114822504362c52725c5dd1ec5251e0d28e4a91a739ec46989fa915f258c457830b128d3c3626d8c649deb015c05b835b05f50d2e1a58ef5127d0d2e7868f1286930d241a542b981060ae413749e7893a279a7bdc54b13793de62f6852e9eef13343034f758bc229327b9c0b1015e0d727b8c92903b225b20ebc1d903ae229a7b7c5c318ad2d1e2148b4694e314f45384f6d85120d727b5cf5305dd24ae49581d912dd3da62a5892a9ecf152c51c4f659e4a1b727b1c5e3134932962f184df087632943054f3f886e3cfa72ace5512713b1e2e78ec69ec3152c5344f5f8b8a10fc7764f5d8bda172c6f9c50f1be53d6e76f802a9eb30e4c2304471992a11c22d9c5b309813d5e68b8c809eab152c4b74f5383ba07940154f5186ba0a5c14985309e6b050c79a4f4f8be2320a7a6c4430a1e3b2a7a5c4431ae937566ea895e93030c1c4a9493593020c1c49a4f49860a23a27a3c54114c13d162f1843b09be32943074f439a2e183a773c4d31dcd3d064a4833711fd3cfe1c68d829e7b16ac2604f3b870a146a51ec4db09ba28f279cc109096e117279bc3350676244279ac13509153cce24884f29e6303cc797c49108993cb627584889ae335c43584f2b852a071a794c2d31055165614f83370b2916d635d86ef0b6936766ce86989e4f110c2e546f189b610e416984a11bc21abc3788d971902052c1a08c889bc31a746f0844c9e2f308c78b4f25989e13026a5c49f1893352c6244de181e60bc2632c389083a127c6328de08b6b178c26e85b49e47010c0bf4f218712360a78fc32503221c36194870d06493c7630d86ef0c213c6e1c48c489e3303cc78a469f893e0e2420e844b07e21a4c34f4f178872130278ac17f0196024a6cbc4391b2d3b86770894d066e240a789c8a9061624b2788c49f136127a625289e892a325444b1849f12a9254625284a312a13c3e25189949e1b0c1c18488b69e170c1c18488ce9b3701c403b80ab1b353c0e21b8d829443288424f84a51e053c1677c8322944328842518f049443288424e8a2e9e130eac2984f0780ae01540a44f05892a2912781c499144d3c0602a8059046d3bae2688109096e3bac22e4eff89a204240d28d8d02fd38762788e1d09853bf6192832700ea3be277dc07300ea0c9a77cc2df05c200aa77bc07300e205fa77ac8c7060a262a6a4c4d91a923032779c5e7190d1b4626e849b0da2370a376c5ef0dd9381e1a38e069de317ac6434eef93620c1c4c14eed875614ca775c5c1190d3ba60b8815c9dcf15dc66a4ee58af2181a763c33b03b23b1a51dc4db1475342e2eb8d0a9dc70cec4344ee1866a0cec48a4edf8bde14442e54edd807e03340474edb89be136c5224ed98c0a167276bc33d0676219a76ac30911813b4e268810908c133ce2eb857719e53b461e983cd07822fca767c4df14813b362e383229d8f1b8c335868305d63b1c28d4ecb8bda172a764c3731b013b1e1c280f308c137d62f78df49d8b175416c85eb0b95314615b827291fb0e24628486f91fa218419b886e9d870cd419e833b10c9317619d86e48b6b182c62e84f08a2f145c2da4bb7893e2eda760c4391b053afe1a38e9584063a52173c2e70b693af62a789f491cf27dc18288e69d770c1c46a4eb98bd2172a75bc5b70b7214b2752c4cb1d4933c60ae8cf1064d3ad626e860a9d6714f44b64eb1894a28aa757c3471d5b0b041b5491b894a246a712c6bf0d52) (q (ReplayFast.packedGroup 6 0x38a66df86011bea2a0c5428c29017a161c157859e9c0f175c0318a831512109c1cb4c3b9876018c2148a8898771c046df86030c02381c61d85089c0f16dc2eb85bb084a0e5c541813b0a02122266cce071bfe17542ec849f19b237fc2ea85d90a9625bc53480f90352228a6ffc5d50bae37fa703c5d70946153c2aa8a329bff3d9c51a4df58b6e16ec095819309111c0607986030baa175c2ec8ef70e021fea6c3c5bd1b0d36fe2db85bb00ae016c2454d879f5a03da6a3c5d50bae17642fb8959144e03e444885d50bae06a45104d179b0e1672630cc610946345c2ea8c610bb222cc07c885f093e06a44754d178aa631842ea85d90946127c66cc96914ca03e40d4889e9877139461d4c618baa175c63085530ab628d2630c5d50bae313646f854f11c130ce286856897c7091c12581ea97bf0ad41394bd787b6343a5e9c47719992f0e12183289767004c66c4bb19f2200aa5d0cf891be92e4621e8b458be204b424544718bc611c43074b3b8c0a09ba59ac43d1a8d25ee58684c9094e24be023845a922f36f447bc437189923ce2868da291db134423048a78b06343a0fbc28103ed22662e08f12912f080c119482989b628b46278f3d0c151ff606c85088fdb174430d47cf99ca162a3e0c5510ef91ea647888b303b2229a0e9c1d303aa25a22a8c5510f5223bc29f88ec8f5314ec2a488f28aa315142a8855714d51df63be88f10a9623da3bec5590aa629ba3a0c8490e8207643b347778bae1f423aec02307351d560e5824c8ea32cec25e8b348e8700443a1474980da01ac5ab4743804e0e6a146c029004e0b8c1ba41c5838a0a3410546fd86f2085a37cc2d1008a0bc237bc97b060e24ba36dc2951bd51b6631c8f891e9d1ae602481ee8caf3a7417746439f1a00ac07f82f08c73143c1d48532841b0b447da820c8c6f153c48b45df8b92170c244446b8bb23eca18ec10f05e90866286852e830704ec17d4171912a14f42a7889718aa226207dcc0f046503860248fa2800703ec07080030bbe1e1c248805900ae05c417d83410f0e124468c417180b601647f484f30d7228b44148e990c1503ee07080fb0005054e2868d2a81f7016402b877d05f60d042ee8787092202dc2768feb1b7d038606e80e10bf22032070c00309221e1c02c8057015a3fd427986b9145a1b541a08dfe815b3fbc3c3400380ae01540a480b709da1e1c00c800d0006046405684dd168a318479c8057176601645eb821902e205e45e18b9101821b6a056c019001a000c08c878701ba1d4407080ad01f50386630880d015b0c1c0d387c0800703747f58c6100061d4440687fd01e6016402b83070f821df417d8e0702120d043d48705190205a432486ee80073fac63080b709da03743c380ad00b2006431b8003103a0424387815d03660c74070846b178605343ce8e070f6d038602b84991765000e31b8b450f0e02dc02d805900ae006424d8bff17ae2ecc28f80e102ca05745e18c9b0c8207c41848ce303ea027400186d881c31e1c24d805917ae015c5d9805b17fe147c31b8b45017202dc00c801b02121bf40ae8bc30306038464d863b0c82190c0f88153036e0c4c5ef8309023a093477a86f705662f8a31bcc610f0e1d8c24d87430c6e042437c46378eaa02dc00c816502ba2f0c0a687491d2e30ca07dcc571fe903767f686571866037407d85c10c6e124440c87ec8c6f1e1c06e80fb094217c462f877681f7195c61980dd0b822f4c24888191e71037671484650f9e1d746308d170976111c02c875d00b638a423280b709da3fc402b8bb100aa2cec32b87cf1a2e318405681b3028605945d0879d005e037407d82fb0c6e0d0440e863919363d127f8c7cf0eba38a46308ff09a2f119405b84ed18c2345c3c34e298f9e1d746308bd28ebb1f3c3c3875d17a617ac2f48fe897a720342f8879c90631e1c3ea8c610bd213743e047cf8cae1f3c18387430bde3f8a3e7c76d0bde150c3e7479787b6159a32bcff710622f4c32b8ff3061202dc27687871c521e5c38b4e298bb638a41a08dbf9b7e36c27fbc787094a3fca3cbc05900aa08dc16085550f2d38a602c805705f52f6e0a68cb097a720c47f5475d89ba1e1a38ac43708dd195e3c388310ea202dc27684dd0eba016402d8bd300aa2cec02b8361003608643a187150cae0bec5ed83471c52312a3aec78710621d4426e80b709da016402a875d078a2c6a3aec51f0eba17bc3a14ff390621e1c7f987630ea23fbe26e8c609a2f016c02c8bd717fe345c2ed860b0a423fba7f6c8311fd93fae7f587869fe720c47f94ff589ba20327f9c0b709da1e1c7f6880d063a3fc61d28fef909617bc3ce431d89ba0d8402d805900ae01545d88b3b17a61e7410c82fb06220d041a386710daa1edc31c86530dde326c646867906393fb63c38c611fd7137426d87fc9fd313743be48318be217a4418879c88a303e42284fe38a861d72418c5ed0be220a62a1879290470b0411b4787904620a402d80590f0e3f9c78848239fc620c429d88229fcf016402b8fe58b8e16fc1804fe398f61e1a7f0c5790576167a7d8c5ef1b593e1e69582471d9934ae2ba8d2a9e7311943f687f7092620c2761c5291f0d398e36f81ec9c6b38dc71a4da38ae23ec2437c4d11e7118d6761886e8067030c01946198ba6398a204c5eb1b4109a61318268880f) (ReplayFast.packedGroup 6 0x16dc2de8dd705fd00e615b82bd00ca00e401e8709153e3184346470985560adc34582bd00ca15e400985b70b7a17542ec82bb079a1c242ce8ae71d8604fc180834a8e13019400a800f0d860eac0a38df48d170f2415b868b006e1c2439183d715051c8e0218e988e130ef41eb8a848d1715e420d859d0c06175c38483970d161c6e205856304e11c261eb83d315061a360a38ada8d17180c2eb83970092102c343c3730739192e19c8c708453160c10c4221844208a458746278652065c191455787922ff228fc029073910c6404853d100905a621e8eca802f005c2a78168861b04543434169802e05a43ad830d060e1f32186c30d02d2189c007802116c20b040f7851f112e1e42186c1690eb6005c184872282d30c543d9830d002e1a2c2ab843101e6043c08382d103621fc4384882702d210e42508de10c951a2e1868791062a1ecc1688c7f0e1205343e687b3016a02cc1ad8d5306863d14403468789a23bda334c1071ded147e00b851f0a8620ea322c07700ea3382313c0170a9e1554420430d861a005a2abc6df08610d56038807506a9147e2a7801688630c541efc01702be09ac5b083df0e46155c42043df8c4e005e1ef8605002e008c3c083ac87bf0f7c21880170046003c1d5843d0956382a1efc4310a3e133c1ef85d7015610cc2bb86068a3f133c28f807700e2102c42485771ffd10c61ef851f002e02cc27580230862185e28683ac886320d441084db10921fec05580770046003c03a81551b4633e442a84310fca0e7c210839117f1147e00b802318aa0eb21efc01700460f7c25683aa87bf0f7c03a88f31ff913162ba8780897b15ec61342f798a6131200bc2f718f6005c3ba426b862a09ac0af42f78ef61e5400bcc55002e0bdc3d0447f8b86171c2964457840608da20bc07100ea1c9a1efc8550a9621221d3c3c51bb9005e00b83a718f608a438d43a7802e08a439642f98876130200bc01705f21e82195c5c31bf90be62fc85e70f2214f43ca427d8bfa0514062c7df0bf1005e63d80171092031413e88550a72213c17bc5ef0406339213ec84900ea23cc39841b782821b7a062c0ab19ed005e00b80c5036e31ec42741b7802e14f463d8848830f0b647d64017818a005c0c381b70a3e17e442741b7816a008410980b300ea01cc5898b0502aa171c6f88b170656324a0c3c5bf02ab02d403b80751b29031605a80b300ea01cc58480c50b8617bc6f840c5818a143429640c5836e33940aa80c502362c2400b80b5016601dc0078075004233bc2ba81870b920bdc247827d06bd061e05a80b300ea01cc6f88203030d06de2868155018a046c5848017016a02cc00780210a6606dc2e482f7091e3d441af8b6104fb0c5462a874103de20442368b10836f01d42998b09016a02cc0398df1040617e43a88848830f17e4424872d0a9a2152062c0c502ab055400b80b30046003c27584ef163a17b40c381b709fa0e746bf41b7909209f40db4187887a129c24541558166008c007815508fe11e42758b1d1092061c13e8e0b036d09f640b8ffe836f1fec42480170046003c1cf87e507220f0459841878c0a1e020aac0b309dd031603b807500e603145838b1f15f62c8425e83a6818b01dc038807302aa0e9c0628af315e212f457a40c596120e9c00b80b5016601dc00f807500e606dc5858b3f082e061c0628df1026631642e485c3090a136c2578834818b147405a807700ce17bc17c85310f9e2c6410d827d0c2e030c0628b3d164506de58480170166007c0db813305f2143478841b7836e0e9e059801f074e04cc62c8820874f17bc2fc8820836f0dbc209851d016a02cc03a807308ca17b41d3868703e206dc6f885c9194d06de17c81b7160a12f458d41558a3a005c03b80710046003c0398af915de2c0c57f84bd082e061c1b78d6d07be1a2c34686690c8a0e9c0aa8467076e2bdc580845715f935b603b8aff00e22bbc011800f07ce0fb41cd8afc961331545844b1d816613ac25684ee96131e8442485ef0ea21eee10185330b8e0bf23a8c5530e590c5603a80731ad9005e7fe8c55016a02cc00b8751062a06c41ad4315802e01cc059807506520b640d88f50802f01cc5848075163a005c011800f164e3bf418a87ba9fff152c42a4ffd9ffa1dee3bd853d10911d4605984eb00e62c2403b875110411dee3bd85f89ffb213c63d87949e7710d42d78f3b11d93fee0f08f629ff315e466a4ff784ca0a24194819701793fd61238db71fe709c406680909fe307841364be3987e35940228be29db33b642844fef8a6e33342b34fed8a9e27c260dcc1b04c13fae2a988b2996732cc3174ef59dea2552703c3d107ae0f1456c8e0715c1375e0c885b91bae02f42dc85b705260a5c2974fe98a86153c4d94fb58b7a180403a80711f5a09bc0af4fb396c2057a7cac1b109753e462a788b09e7b04f417f4f3992b23c4e2a7895691a33e5418388d09deb0e444a74eb183220da47b64e9d8baa17641a54e298bb200ec0f681bf03d2180401b80d304dd381e0248e989a8f28d424f8a6499b3128c758470198c2351c2fb8700987716e4300807500ee15b2380ccd907820f4c1ec83cd092230ec70387009b7f00f437347018e02124471485d90baa175c2488dbf0b6e16f430085bb027637d424480bd055e167c66582ff1d5a254274cc5d70dcd)))) (q (q (ReplayFast.packedGroup 6 0x2cf62e98cd0966f15c47c740e3867a34c2008c01101c52cb61968faa964717645e04b2185b63b7a58fc54f1cd50dee1b8837b08c11cd62b387350ad92c760658ba6926b24d44d54b1b8196378a38dc04518d9185e41d86171e120eb21dac5c11b3d0af638d82bd07860eec1da8b2e8e371c6c58d83cf078e2cda58dcbf307aa2cb238dc71b17e92c6621c86e51d821acc1f484be962f13c425f809d88360f6c04e4b1389ba36c2588c5791a150c862bd832116c63be2587c14d1b2d2c2e1c689169613137448b4b0789b636c2582c14d1ec92c0e6668cc496030d0c7334aff86721b8a3ddc5ef0f751c6e38d8bfc8a3f012428f81ee95fb24f44c4c989060e26f257dc6f90c852be619f807d18352bde06c862c95eb15b42b382910b152bce68b85a495e3133c22d423f80da08fa577c50706052b5e12581ce95ab0b3c19782ea95a308c4566c29304252abe7b782ee955715cc6134a9b868e0b646a94a91841a33fa538c6df19fe042c65e4a6b893e0e347274a0b8a1616a45dd856893d318f4297487986861b5233cc38d0716282a2cbc5970c0d16ce24c84d918ed0c6664086ef0cf21ab42d9831890cb21e4432832d10c521e619b833110f1236e19f8333121d22de02d88b691b327a446d838911b1294e023861e93d30e3446c4095819602521f4c3e918ed05fe022804102fd272605580b30365039e0738e5092ef07fc1a68f7c916304b42f88203033a305c7be834f03623cb2179c4c9021e11742e4843f08823d4c179485585a211ac7ad484f807e3a2a424c03f012106762f6820319063df40968fb90b9216f42e3848909163e4c0ce83a9017a3e5c14480610f0208c2110c4db1a36130210dc21b044121066e488410a9e150c53548419b9229bc6e48a70907700a412682911bdd20d6012801103d5209e2ba824704e120862bb8c188e63044439848118af2078c6284807887a10fc7e847f182520b6471547df8b06054a3e6c5791cdd16162c280bc8f670e546f346f98df233fa3cac2d102160bca3c8c50f075214b23c0c045007605223bdc02b01fe398a3bac2d11e9d1d6e7c98c8a8ea315ec139474185a233fc36f836b05fa01146c8473183ce359a396ca3d14a51c9e16c8fc08e370af41e58b38878301641e047098956355a366c575048e15b235bc02b18260e4c47640cf819e023a346c18d1cb235940728ee88d17174478b46858af6366231ec5c70b7e0bf2317cdbb000518b614b8d00878306f41e0442f885e30c4311c42f099610ca295c3ad0a4f149429585ca8a47148c29345998b3210ca2c0c6050b4910560578432842f14a410b404f81ae3302004c189009e105434281230c7a00240fc4415800a001c6da43ed80520eb21f5cc9707550f061ba8d76857b0af459883bf17ed0af61d983b916810aae2bc82b71fe10a0e70c8a00844727ac1a189c8842326141a189748417261c1a18976830311ec23a85ca824308446f5823881ab04ac0a4409f826217c4244409d89a61012040c3eb173d01960328ba307da2d2a032c3ef07d22d2201cc5d9037a07b201acebb116100b6023811880270adc15e868b006a004c0168ad915c20f14544803d00c900b615d82b7006a004c74e85b90b6e16f42bc85990a5a00b456a83c1078a2b6c5418037027e00e4180402d80260aec15b8e9d0bae0af41558dcb072e0354212802c8073364c6c78270805b00e40168dcc807316f42ea85d70b7612ec4f48c3b196e354a016c5b70b7a17542eb85bb002e0f641e280bd15c604a44f48cb705fd004e2ea85d9056e0aec0168013069500b601c80350d16180c2eb85790b3a2a2456c8e07072e1c8c38d40138b7215e42cc820b0556005c3618599007200d42dc85b7056e0af42bc801315063a646148ce7025a012429782710e4e37d2009c2ab002e1b0c01a82b70026339c66683ab15222b5c04e802d013d004e1ec8181006a1a2c15b82bd0556119409880130102048204ec3d90556005c36180350d160adc15e824f1916065c0098081013a326c557402d87b20aac00b86c30b3200d42dc85b7056e0af4127802d15be2bb46148ce70a5e04c4393402d805a030402680170d8606042eb841504461b341f38397085a2b6c56684fd0c122b72111c5bd05062b345688ce708fa357201ac3d10baa176415b82bb06960f341db868b0b7216dc2de82b70af200d45708a8515c616647148037027e14b41808d9304e100d61e680170d1617542eb82ab0af200e45448a8b0b321b0c1118129006a1c22111c5b9041709942b4409f805200546d5409d805a03040c085d7072e0dc474c83e707560124023862f08ca18b408f86231536088c02f4013816616e42db8aad15562a9c2cc8c291d3214bc009868d041502061ec868b0baa175c04e80810e462a9c56d870902361a2c1ec809d01021c8c56c8adb0b3211dc56f8add0c120644566409d9882189467a40818b7216dc15b82bd0af22a4454a8a9718523a642cc852f00921c9c13840358302119401c8081024200d4736408187a229da01ac035070a00e434585d50bae176415b82bd0576093c31d862b010202741c4838b146a3c2c4a9409d8c5e2a240d1842c8103190435b863b0c56180c2bc824f0b1a0f9c207840d010218bc2cc8459013a027c547851d0b011c9e0e28d9300ea1a362ea85d70d1a1c260d184ba8d1b) (q (ReplayFast.packedGroup 6 0x6e0d38018801b006402c8055001a006c1128daf0435145e0d8801889c702343a8444d821e306205cc5171b0502de02d805900ae0ed46b0401d822a3e844764019803a0064271401d816e1e7400cc76d016e006400e8f8b0172015c02c83b51fce2c8c4068d6501e6124463f8c5b0e1e1fdc19c80dd8ba234fa05ccfb1106d007600c80b70eda02e47c58d6501e636b42ed805700b20bec1a08fb1076a3f9c591805b00aa31fc62d801d0e1e203442587f706720e9421b849516722f445d780dd089900767d8805700b20ed47f38b230616007430784a3093a1f9a307cfb100ae01641da8fe71646183c404853b1009183e02b805905f60d047d882d10c1e150c3f9460f8672016402a84371bc219fc1b38543053208dc392401d80b6007400687030e161c1425183a5073a1c1c1c68bf4817302e4271c54f0f1902e605b879c803302dc70d801900ae02dc3b180591f163aac7f1401980aa02e402b80b70eda0c1c0a483050e52016470d82fb06820ed400e8019001a3e2c3178eab1f7206a47ba884b02321d7c271860f1b12135c4288ea50735138e19a805900aa1bd4340865506cd037634c86a3145a1a04307836709c6047205cc05700b202dc70d876d09223e2c75582d90602176c2f880dd0f260c1c425880d096a0e943fb80b90f9e1a643528ba310391f3e21b8f2e8f273f8c3b140b981f206a438740b7816e1e342fc85e70a7a1e4a05bc0b9016e016402b82fb076a3f9c762835a8f9338bc3c347b7899214223b6c76d0a9e1f223b6c7d50f6e17ac3b647b78faa36843ea88310bf10fa6125832886f7011c791426981c23c1c0d884ab000503862eb87f505ea038413485c90b86171c16b84b706f63d4c59f8ba700b208dc29982c110810dee07084b7096a12441f487f50b921b7c6c88b61034e0dec3e787b70aaa17345e083330a9e298c7408a188f6f364436f80e1096e12d43fa85c916c20dec3e78f7b0f6d1f3e07086df18b60b0475681a1028e08dc100835e8f6f038425b86df136d1dae198833310d10dee4208d7f0582051c11b420f841e038408787f50b86321c36f8d9105ea175c0f58015174e0f7c154cb1f0552151c2a98a6c855323c429e88f4841f09a43fa82d71b22043c17a81e70056083c1bd83790c0a171c0d681a10e69083e3fa810f19a2170c643820f1fc21df2107c2a9021e1b7c17a8cd10fea316c3b585d707be083c2e18dc70f9d0aa6154829706d50f7e2e385c30b9214cc795847e84d3043c36f8c5b07bd038608786df05ea316c78380e1015609ac07b8ce90291038608782f50fea172422f845d0c0a316c16b8d910bae03843db8cd104d11ede2e385c30b921d523cdcc9d06d51dae0d0835e8eab159c2b682910ea909a630280490b8e07ac2b382691989136614b835e87d306c43fa85c3190e172408782f518b627543b5845f11da379c25587b719a2079404b83e913ba271c43f89cf13a6243c1c5841d09b201f45c18c3717090fa608787b719a21fd42e4876b08be12ac2488de711da275462d88c912ea17342a7841d10fa27344868d490f36136419f83e892eb153c4e248c98a9e27423dbc7f50b86321c62d87af8f6e153c2ad88c88ed7316c08787f50b86321c3b58cd10f5e1ede4ee855311951ebe62d810f0dbe153c4ba476b821e0bd402489d518b61b7c3b587f505ae36443db8d950f5e00aa6cac10f070a1fd42e18c870b92316c5b089c5034e24344ee841d10fa17343cd47b7821e0bd462d87f50b86321c16b8d910a9e1edc070853d1ada229c4ef49d598b61fd42e18c8713ae153c4ea4d9185aa1fd26c7c4d108c535fe10980b1052a0a1c7df4d778c02167a60dcc1b12cd35b62a589e09a1b153c5afc55513691df63be854f1a1a156c477422d845a31c22abc3b70aad1c9e034806f16bd12a6393832309511b4653186d1149134c60a68f449a3702cc18a835a8a6b17c424585350b922ec246ec8dd143e153450d4d178b9e174451a4bb19e4e2ec2681c8bd134a0c2c4bf4d019742117a67bc2d105fd11ae4db88c1061626121bfc37f08d525164a289e499eb064c2844a25944a29a452784931471339653184dd1491338612386e099a3078417a4c3998723de2662c36b035a18b265bc5130a2a2e82431c32f10c5036e06d8432900301b40348b708817132c21285a5081603344004ca78b86171c2974801881620042024c9b9cee2212649c2450a2a3f22629c3eb0a6d19966298d42854700cc33282a2990710f438484ab16922e841b8845a86330d0c18c4c7181a233a23aec00f0eb931b626d8318813f139404f4c61852e0d6a46ac54f11a931461d685348633053418c486b9d1e21aa620c1db03c600aa3a3c0b506b503060608746984310f43af45ad86861b7465186d30b5a2cb260dc54f1ea91fb63f686bb083a127c27b48cd91e228041828968915b233418388ac8acb15942e546f78dee263a60cc0dd1b711146631845097fb27fc707896697e70d0c6104bc18a9e2272076c0ed02c12e8e21d8ba297770cbc30d4ba789560eaa5d1c4df08dd2e86080810d00552e7e0928ba0972312547124b638bc63ad20b4c5d702d1166606d85988f2317b43c84b61899e3d625a5c1c30d712d262558b9092f70a2468146398bda18e2453c571114d1d260348748832b10f44bd4163832a058a59fc0551fbd) (ReplayFast.packedGroup 6 0x118a4f4c5110b8a143c3e7845c91d3156c2a78a3b11d1279e136884504dd1b2600b8afb12b5120e19c886486b3120c36484e505a20d646a946c9802e13943648775040e14a46b184430f251b263c884e5002e1b2410387928d931dd4272c11b11aa0c2c1838f90890712bc00884830b0e1b2400b84e513d11b265828010890712bc00889e709ca2bdc10484828a63065436444838a62329c241492f925e1172582c587002e2bec05e8131013e121c29483b495f7035c21485810ff923562ad88d495ef005c4f4c1af0179279e096801718723b64104842912b7068c05e478d8ab6153c25188de8bef005c3c6411b802217dc08d478d8aee10943c68ea48edb18142cf473d832a129c364c39b184112062e284811e2117de101812d1e9e3df43b68eab194e161c32d411b93ce00443b689e90bee3c4c08d8491092e1cf4364411b93ce17dc78982030236153c4ad49e780221db44f4830715ee124439e89e695ef00443b683071fda080c08d8ebc8e7b080c2f78127002e1cf23b6c2c108ae005c3b681a100c60d3405e49ff8a5e14c428783aa93d327a4008876d0bee0d0478989ff15e7153c4af49ff89ba126c7ab49f5867231ca4f4c3070a9e17cc604820313e2046c4fa46b782121ada4edc06104691db610185ef002e0bf417d8ca70252161c05e878700c6115a2fbc2030bde049c00b85f68023153c00845f78bb20b443ca85f688df03940b0411b887617bc08d84df0b8e11ba112c43b09be089239ec8071bf21d7c08687631fa217761b88f1088df17742f78f110a5e0e8c2be846f192a370a05cc437017100462f9801110810b760d7862c80230b7400885f30efa005c257876c85bb17cc16e88408beb041401542dd85ba06c400842dd8aaa27fc2f78a490bea22742f9877d0406127452c84df02360b7416c89da88e310ec26f8b04863317bc10181270bb21e5439e42dd86720c6208dc4df08760bf41808341023611c2144c5ef05120a2c4f4412785ba049a4eac9fd13a731fc4e645f5802206ac2aa8c7f1c66259a1e0c441078100460088c7f0aaa259c00881a70aaa38ca2a8ce1112ad00462aa85f500221544477830b0eb627fa008c5550bea17cc4e98967002221024e9c5f3060e27fc1a38e9510811d6e2f782d9068e38f474b46d186720cf44a44011987e079469d85d905b2005c2f782030602004402c8763192e3c42092c7950eea0c0409285f78ec63c4464b8fd08beb15542f988410bde14343be82030a5e16242be8f110bea17dc00b86d113a627fc3ad830712cd274e10185ef002e275403086d88da30e8c4e98ccd0756339452486d106e2106c1e4841d122e28645198573099e10124eac0170406115c15682bf13aa0d3c05e49d5802e08dc17d82bf025202f23cac1e50f29274e2aa8a628eb70b44180875b05f9274616886df0cfe0bba4e7c9fd139b0c1c4b249c79aca0b4c17781dd03ca17644e2c0e701fe1d42398c4430ea118be16987311a9a056c31749758582356c2d185770605251e2c18d5a91eb075457c42f3896a0bca333c5770ccd23262538c20916b0ccc63648b18af20adc1364855838a3ea2428c4cb19d9212e2c480bc908b01040f6483d8092195241bc5d709a21982107c2bf055a02f2070c10f01c2083a418c43d0ea1207608786de854f0a9c15a80bc845f02c4117480d89a211742208f7e90130a341cd46b79a721ada403c5c5100d14d62e285c918a5000e0018534900b000c5d847f7800634023f9c003196d083e001820e8fcf000c641471b80061c6a3eac00318811f3e0018ba08f93000c5cf473580061cd23cec00315ed1e4e0018afa8f1b000c579432180060c823c3c0031d450bce00182f28ef7000c3bd476d800622c2073c00301cd1d8e0018df28ea3000c7ae419d8006067236cc0030db11cf600188548b0b000c2c2462d800618b235bc0030d6d1ca60018ff68e4b000c7cb472180063c12321c0030c851c7e0018fba81fb000c07e471d8006251a38bc0031f450d2600183488e1f000c7c6470b80062d1a383c0031f111c160018f528e07000c77c46f580062d6a365c0031af91a9600188b48d47000c66542b180060ac233fc0030d9502f600180bc8057000c01546558006304a317c0ad1a55145e2ec82d107d513de2ec8820894b31d479886de889b0d0469044318af60234138426984061dd2081c1e105660bd40a08238816f091c76686cc815b000c664405b81fe01660018f6a80ab020c670401b86723d9200cc39315e1003600181110205000e0018c59001a10c462a8002801b145c056800380b2211402a84910036173c0018019001a1ca4159873d0e1e0cfc160885103621f2202ac019001a0164394805500060b0402d851701b6310a02cc00300b2003413440598aaa153c00c82c11079000e78080030836003439485170f0e36cc7de84a5190a1c7438f843909ee1aec34d8bb70e41015e2b984cb1aa1000e28b80590006015c00680b704d3153c39040b784d2006202cc00300ae003400c82690e51000e02b844d00ae043c001405780b6015432a814300aa015c28b8149097612443c3862f001a0164780871705f602dc1a084d71ead19566e082bc8c5f015402c800d046e1ca2006c55b001a1564428400d842a0032226c4ab089a30b2307c1151a6a172422e422586662c1210dc5771aa1))) (q (ReplayFast.packedGroup 6 0x83e13e84d91082034c03181e103ba08b4286867704d608ac1078fa8845714341b58349189618b42b7420f8342212a0f9c37503e633fc1778c3f05aa083c160835f13fd083e1ba81f304720dd443681f319fe09ac177870f05aa0b5c2e38c3f05ea0acc1568fa7041e08d41098143036219d415e8ccd0a5215ba107c3970e2e33e20f9c3750bb207740f985710cc20b040d881ad054a0fec7ce85a5041e050c1d7840113b107ce1ba81f3046e08ac13581ad03420dac14980bc8457077410784571081083e63d8c55140d07ce1ba822b0d0e1a3c0d0836903e60bb4504826b041d282671f884093b328847cf468f9f2a1a1e0d8837510da31ec13580590cea17e42df8c5514120e5c343857315e919d621585991bdd195e33a868e86eb28ec4ec8a5705de30fc32b85c306ea0aa252bc9d907f603fc0858571035a06841798a570b0a00840f542a58ae2160c45382a50b41295e6fb8a3c94a3162c2b44a4381ae3f52148c291049928f62b4856b00ee02b250fcbf707ae2cc24baca0f09b3034c638814103620dac36f8d65034209ac4ba84d90b4525d63ce897487f70bc42e185f9034206c425d81f2854b0fec21641f38dbe287a02fc2a503e6017a51dcc71141d287e7ec8148942f18b41b546778dbe0b442f7867693b327643be4a0f82820bd2504c3af074d281e11b8acd06d527fe568836a808f011c02482f493b317f42fc85c302860bc24bec3af07051cb651e872c92e3107450f492d81e6319a396ca4309be1cb2482cd750ec61c9247cc8f9120a24b243ac97d10ea25c44c9814d16591ece03a807104e10c36186810f0db21ecc415449b9412126c50349d58f0e168239cc4c9021e3e8422e43298652189c39c49d38e1e0bba342cc1f0e2e1a1247cc335066e23e24e6c4231425271e1438212938319541218da68f6717243d9405b85a6016a144c287051118be18a862e8f9b178c5d1477b86621f32307c4d10c1d1c9e03587268e53173468b46d9887e2d8230bc73b0c2d07b63bd81ec8c4317c436c404d809a1882140c0710e5100261408008923b15d47fa4307860e26ea48dc91b12391c8677d8720920b0cec482491b8946246a3bbc5790eed261e2bd808517bd0226044804a92ff02d468d49418866101a49ec10f1f4237e249dc315138d045e08b870505e91ece16a81170f661c3a02cc70f00b124364ab833513e1218679b8f4083fb07f443048ff91fe21f419c89c0921727e419a895e91ff0cb4199888287470e8c38a48fb9cd224f202cc643004a016202dc05b1ac921b60f28d8a90c3090c0e747818f022184198886c89db28ec2764811810e20421efc5bd07bd048609082368a8b00442a288c2860f261c183893a91d30b0411c82371bd60a4c1b5454580221514184893a901b363c6c6880c801b23640f281dd0019236617782f502221c3a3c6c78d12820cc447f400d8e1e003417848d5860e25fa45ac5af0a351e0619f833311f51db63b6836b0f3a1692155c78103dd03ee15581e1056e03ea1a6c34d04d921ee2aa8011136920c62eb8830874f0e9c6ec4867895610f426780190f9e1c22432c70f022e0bc23fac0110a9e39523e6c33f067621b224ec49d0946288a1afc35f1d591e4e1c48a1886bf0d5c0d881a106be161c4ba478d865e0cec48646f180223952364c7630a5d156e008855b0a9e23022fac36b056306841584523851608da097c445025d12863e78df8892f128424b8a0e89ff04a41a982fa86b30d3c1ac42098bde161c104852e825f17c4097444b832e3182205cfa518f90d36748826e85e7005c7f087cd0f3a371a08dc427017900462a7801109fe112c1a6811b002e0bcc20585431399023e19b833910cd00462a1852302360d342a7840b002213fc2258a4713a628c421b84a311360ce418389651a761e540478f21142d148e2a1852302360d342a789d48a47150c08d834d0a9e102c27f8011113628c419c84a30a46285c1c48ec114ad148e25785f68817150c4fe408f8cce15dc212840b05860f8c047839d1869145e19e8e1289ff150c28b854f023613fc4ec834d18b6273a28bc54f023613fc4ec8a61069a28c474289650de2295a27fc54f02360d344fe8a6106863a144b28c7f113622d452b448390ca120c199833f12150d36008811b163e06841a68eac89db3b3c528444b963e046e08d81a10236112c1a6c34d002e13960d680bc8897046c008801705620daa1e0c6550b950dd6479858304523f8439d435982520bea17fc35106a602f217ec6010b49046e27282d10fea0bf427283590bde046c63484ed033633da08dc11b06b20bf427282d10bb217bc28b82ff040e17cc25d878d002e1e4c1ba88e917fe0edc5fd42ff802e3c442888b2285fb139416885d906b217bc00b82ff0896132408784b505fa37e46aa83c108c5112e17f84fb13fe0d6427282ff0022046c3c684d70afa235417e820718fe370c377830b05a22bec27f869b0bb217342fb88d90a4610d430d844b10f50bf616885ef19320bf208bc1170be90bfe27286c913fe0b442f78017027a0b7417f49ff89ca0d6416885d90bde27fc59c83eb0a592ce610380171647143c3c94afb8bb2359461f8ee5021607aa364c011002e2bec364858712b51b2600883590bde27fc10486c8960b133c57b845d08b60e4c3e74af7899e10fc32a87cf072a) (q (ReplayFast.packedGroup 6 0xc58a810b01fe0d5c106812b188a1c5c4db836917ca2fa41e18a21197e2c921b4c38b071a283216bc00306ae08340958c450e2e059c7878bed076e2fa215ec2f501e6045c13e800309063c3c01d41c385de171c2e185c905ea042c09582ef05aa000c1ab82f50b92170c2e38145022e12ec0e182bd162a0e5c16b42ed802e190a16bc20d043611647268c2b03e50af60a2810b01fe000c1ab820d043604ac22c87171c9a30ac0b381f28387045c17a80f3038609f64de854b136d070e0018491090600ea0b3c54f042104ae2ec822b0ae61d5201dc5cd0dc61a742a785550075045e001848306ae043c18e82f103ba07942e485c305ae070c6438b151392045c36c8e9f01da04ac7c184e715a62ef45cd8b8102ce22447338892825712ac13e88b70916121409584ea8417059c45141c3821e0bc42e3831d03ca0774001835705da12ac0e1821b041a191411582bd199a0da4108853b04150da62b883690f0e3f2c205835e86d302bc0a381f28387120c0e142ed85e2171c2e185c90bb2117413e8605057a1d520e1c5cd0c36153c0e186ef04223202163c22d06550b1619f833711090aee2e281550ca90ac6322858514790ab653384dd14990a965f78b2b077e2fb2143c5cf0a96185433c86c50a3509ae105853d0421086e479850d114e160c7d74213930a153c4c5420d8ae22cdc2b341f3885a0d7a0f6c0bb015e0b220f5c15d0e19071e1698323064a092434641c38e5a152427641b7988e289c4468a2908e2272a0c0c3e319f1040e289856e807728cc3b88a588007000c0db803b12ea000a01dc0030076040c51d403b8006070c116803b054a07cc62c81c705e2060438741c78282000a0e1ca0f0005060631c8840820b1e4c51940e794560e245094003834e06c40014047894e23241b88530808b3da4493400383e6316400182f3008a33fc00181df020a15ec69d81f30be20b4437c85d901c2187c06d80470419036e03881811b35011e16885d91e9607b2001c1f3008a17c416886f90dbe33fc08285d9008e036c0738cf3028604d430f800300460eb41e540e7808a07cc2f882d10df21b7c67f81050bb20774070861f1abe04b41a780e700e201dc055894081cf17c407381431e59060603b80ab0c46101a06dccbd0ee9011e02282d10df233fc0f985d906d232f40f58ea909022c82022c105008a15dc10d804701b61db20afc76b11b621fa06dc315082e057a023c04505760a941584045838e038408280db030238e402282870ef9011602380450dce14aa023c1c305de011c71c852a8303041406d81c3038e07cc1d4818105ea359417885c70e1e079c1d481a1035a212c30b8d84838701d4038831502be2cec135418183e6071c06d80e1055a01143738e3905da011410983a90bb219fc0f581c303020f62156c1f3075219d2109c5d90472011417681dd0102149411b40db838e038408281f301b60ab410982f505e2220413385c705ae011c203837908b21c141638f788427041407081c701b60ab41628212855b003c03880770dce101a109c77d08b20ab41598edd042607943738407082a1b0a162c1c7020a07cc2ec83a901b60b1433a804505da0e640ef860e8733011441a87630ae6290a162c1c703e617b407085d9058a0bbc52981dd03ca1a1c1ec42c583e6071c1d4886d0e1d071e07083a70732071c15481f31d5a064427582c4874f03841cc81c710810e662ec800f004602ac18a815f1f6610bc1ce83a6838f07cc2f68399038e0f7c178804508ea070c0de853287bf0f7c1ccc1f312760e640ee81e508ea0bc4195888104021e6a23ac5d905da27121ccc1f30bda0bd417785c91e6909ae18a826b02bd084e17782d5140e0ab4109426b8af6366a0e3c3df05dd04160f9826b19fe17d423d820d03e6071c215826b19fe1b7c37c85f5020a0b442ec87750a4e11d41cc410585a217c42ec8c97087a041438d83ad0eba149c754847d07b111ee16881f30be2176464b83ad06d309a40f9426b84d631640f9426b88f60da413582ad057e19da343c5d903020df43214677834202f2109c2ef046a0b54109467585de042c38745f5838e10ac07084d8858f0a2c06b81a1058e131405e447b838e03841b4847b0bea0a1e14382f48beb10ac1cb852b82860f6223dc36904d603840e3842b03e611ec17a82f103ca0e5c38783a9074d11ee13581f30bb208e402282ed03ba27121b4c1c70ef90a1e0ee8a06838f07cc62c81f3050e0aec0e385f106d21d02162c2c505e217242e18ca8858b04d40a18486838f0a1c15d82a5038e17d46b2897a838f14ac14382bb054a038416282c103e6176426a8597072e0f6423d8475021603fc0e386c9055114ae07082c509b30e5c1d34047808e22da162c287058a10b2143c5d9035a3e743028660800717c418081bd0006039c64b852a838f0a1c0e3439998860e641ecc4d907b20f341e98b2e87973e7c66e8dd086bf19d41af83b907962faa33acbe7164a0efc5f2460f8a1a02067118731005501960328081173905a62868168822b10041cb875d17660454307883d08b9136650f83c907a22d02200c4d109a60e5a1fdc79d06d50dd62c188a710aa23ca1afcb2707662ca20f9c0e103e50af6023807706e62192152c31502bd09f67d0845e841f133c20641f383e6283c0f9820f06e908ae03b83e300b1) (ReplayFast.packedGroup 6 0x221419989c281e312cc63a405b84920034078884101f6077418a805b06da003467f81e5045613dc0f58a2107ce080410a82e509ce3e0c25d83af18022ffc20983e10cae0c3a105c247065107760068d3b01f6093410581dd03ca03fc00b811481f703ec63f800c8577107c4e6426d8812210207dc0fb049331ec00640fb81f60b4c7ed8d650652092418a82bb0c0a09b426a800d10820b141a9870b05ba1672162c2d31aca0ca43468c8885771764330884084db316c07d41b78bc6178452340fb81f609b400640fb801a31ec2ec800d1a760aec420824d0ae203ec1cb860709aa06dc28280da836f003469d80030402120c39480f3092203b40db42bd8b9e30f215dc10f04990a5626f86d6852314f4533428786720cb443f403f923a00fc413427d8bde080c1144023801e008a136c0031abe1dd40ff865a826f0c0409b823484d716142b440f185a2000c6af8775025a09ac4bf81ff004e03fc22280f100b6397a011c023073a3f4a08ac0ad022a00aa135c79505a2000c2ec8d5f0eea25fc0fd80ad1009093636f800c841b30bc118420b99fe0032100c0110019033e067840483d715cc64240e7858a245416280e6838f13243af892f180d070e28881fc828b0c8c313835c820f11746ab85c11ebd040e0d7858513a903ee22c83ad018b00a40f5403b85761182006c00d035200ea006c03b1e52003200ec4431d71003601d81c7003a00342b88513018a159c7ed814501f5031600a8027005237bc2b88a3d049a3e9c05888d2803b00346f7801d06fa00ec100800d002a009c0148567020618142ba824d0162024c083401d801a144c00e85670aea040c39d802900763e9c11b8147038500761b9803b003a10ac26c814701b5003601d80c50402082c006866900ea02d43028cef114e0eb2105c03b018a0804014837d04163fec106420b818a082c62a8c59075d082e01d88410046162438e420180ee0de400641f38c2a311c6c186c508910556289811590760602062c03b018a134c2ec8cc6820f041c7bf40c5818a00ec41585c90b8e055408a81f282ab00ec06281551056171c2e485d903e61d742008597028e08dc14a871c83e70e0c0e3c0170019055601d8155038710ac08a80da82ab00ec7b1882b018a05543ae8147038e0cac100871c82ab171c2e483830386055400641c3803a070a0f5c5130419078614582c8838f162c14a8522818b00ec0e381070189071e01d8077001a0dcc0e3830301b5071e001803b00ee00341b98357012e051c181835e838710ac16384d880b333646a3403b80760c5402d8fd70006016401382d303d5059e24a8a34825714f44f640e7867221a206dced10aae2fdc1de8bf480b306440e3403b8076078402c8aaf007607846688fdb00b2315407340598076036c428803b03c2016415b85791d11016601d81e101b63f6c436857506aa016442085751d1215d40958d0f028b0de423f412b856a068c42541219fe609b206dc03b01b60484436822b114e03ea090c0030076078418e8cd110da036c7ed857b06aa01644c385c70b9208ac0c08def086604843738841070a03cc2e185c9109604ac13e854f11fe311c4cb412b892232ec51041218706101c60a8265046503b61b483a71469036e01d81e1063a15d426a8d50812f059c58a403b81b634cc01d80db0bb2208407680971fd226da04bc00301b624f41cb80ed10da025c1ab826b0a9e14f41b48b7b143a24a403e88a081db086c01dc0db007624f4436822b172a04ac02c81dd0a260a4201dc0db1a6600ec5af89b6807704842fe884101b6048439c8ccf072e00ec0e8800310da025c2418357028a0a1c2d881c303e60bc407682bd09460e345bd8b991772152c10541f383a20a1c2d785cf0dc61a740798e4303e500ee0018121199e036c39c85cf09060bd417780f3059a1b8c34e803b057a128c1c6844f087226aa15ec0030b9e17fc33e887483e7153c7b341c38b9e17fc33e8b15094621d201dc39709060d5c01d8b1506d22fa2090c00301b612e425a8491090604840e881458a9e0a1c1b485af1b063d9a090c00301b612e425a84af0922173c24182f501e600ec1b481b6822f13b463b40e7828a0b5411c89c70469036e0738117024204ac0ee81e501b608ac2fc85bf041904ae17a82ef021617242e185c70255048609085fd01cd048607384b10242045c1cb80030bb2070c62a83af08560d5c1cc41c389aa1982090c0e70006315413540e7857a039c0e181e503ba0484115820d0a261e843214121857a000c58a811701ce070c0f281dd06ae048417682d68243070c08b839701ce086c00182bd162a07940ee83570242171c28982f10c860eb40a280ab03e5048615e8003022e070c1cb80e704362c540ee83570bb2083422c84d502420e660a3835e85db144c17642d7872e086c0ee85d9041a116426a81211da22fa41e48bee857b039c10d8fe8824310b42cd80b100c60482073c27d0006070c08b835702ce036c15e842b072e3c3c5f48bef0a9e041421180e681b707940ee85d9045615cc14885c70b7e144c1788a5301b6190a148c57319f20a442b342bd822e12ec0018167072e10ac0e1800306ae051c0f281dd00060d7c62289c9045e016412681030752162a0e1c1c305de0b542e385c30b920bd408580ff022e0af416b8398874f0e241c68a1a8733))))) (q (q (q (ReplayFast.packedGroup 6 0x2f146488bb4834b022400881bf10820404086800d033a1d8c0d281ef03db00a47e841a5801a1d8c2eb81a505b2241421f8204837f0224008800d037e101c420800d0c6a173c36e8a2d04923e0c2f7820303da3a541a0824d0c0a08ac2be8610849b201c23041ed840617bc12485d704b6093400a8061046e3f440f68cad0c79096e21f853a837f210400880890bae00342f78203024e06740d282d9100e08d40308904833b12ac0ce41a58c6a173c36e8c4f145a3e0c273842b0a9204240ec8bcb180a228c5348a4f13c22f6c52f410992c625344ac8879128503ae2eb8c3081133bac04480eb106e2102075cc5f034a17bc10184a7094102260d3808881bf297450e8a4d083a16ca044c01101be02240df8ef1001a3b8462f8f83021203aa0dfcef118be1444148410983a2042477885cf0c2a3f7436e86c50d76313c79d8c2507b606fc7698d8f100e12444208577162d06fe0068b4b0d7206fc67c40898212037c36c8ef1002200347708c5f01121c1c7c1825b05220ab42e285350ca90ab627c881884b7317c28840eb9de2317c29e851114b9037e7788011001a3b840848c5f0b9e03ac06f81d11f06185436e86c5189e3cec12d85c9055a27ec5228a551cce13041a0834302960c944eb42ad801a096c2208c4f00223bc47708fdd0dde317c7c1810909a2067c0bf814b098225744fb8a3f0daa0d041b284a9047611d212dc109080e23b2075cc5f0a61037e7788011001a3b840848c5f02ca173c27384e91f060ab421a86150dba28544b189fb105e291452a865d189e399c0ec8c0b09820d945cb825b04c20f7406f807b01d50ab627485c90b8a10d462f84d10bae00342e78ee11f060ab418a865500c208e427182990b2e15c42b3856907b608ec612847512b90ab60068ee109d20b5432a8061046a080c03082391fba1aec62f810910820b0c2298d8f092214f415644538212114c40644e998be003440c886f1dc23e0c27484f98922173c63944e98a7a13e453342ad943a0ab42744549922a247c4908b01121d151624c8e7c8a7717242e285c10406305c37684831f8d02260848061072a022216ac1fb1b4e226416a83b48a6b07ec6d384a711320c5469e4531922a3b844908923123e399c36e83410686313c4878cb105b238c224dc2031d51125e24b849a8a5717bc10186c88a4f00345384103895e040a1efc2db07bd14962eb88208a470b64482451182121b642f78203100e3f4409385110d6d13e62688109040608d40a3810689ef18b451e44e3846a08e40ff8c2e89b301d4038826e840f07ec6504195832a132431082070fcd135626585ef096a00644f48eed040e2c1225ecea70d4613e42de8d528237078c23f40fd8f0a03f40ff828f1ef903f615b84e303b620442f884bd0fe203f408d80270d0912f632d8d53097316f425e41cd899e0732259cb3503260bba23fc06108fd0dfe1bf88a686031b3c180409f840612bc0968f7d1f72305c04f87470339129e094819105f5128e2de8f76894315d4262884b045507f625a8019099e080c2f781270bae27a43ea84810906196c16c81fd15ee172a241c2971c290d6e0d1835a8903080c376889905b6128223fc08b021a0e54025447d87260f8c4be447b87c600aa238c0291cb50d2615c834888bb117438f4103899615cc2128cf50205033612380cd08e210ca23ac5cf03b23072238c18105c21f52066c2471b6e209c0c0807101161c0c06687208503091c0c08f871a4e0c9c2cb8280828b091c0a2445d84961c82224c5850ad5110e2bd84cb172a181c2de82471a4e35cc1a44433848e054c2c48144885f07ac479441585a6091c6a683730c4e009c0ae43299aca07ac1698328880f2ecc35c440587b61e2a200c6d1066a21c21efc1fb1e9d0afe15f854f0be60f7c0068cff08d50f7e15f87f4877f06bc1df8287895e17242e3809f050e2d121e5c391089d011e0238b48877f3d3c6a982930cb50dd6286872486d308ec60842c791aa24ca15fc011057e0b1c0018368858f004400182bf058e152447d42c7857e0b1c2868374858f004415f82c70a76151215fc0111a1a06c415f43a78ae2251a15fc2c1057e15c47ce429d853a23d217aceaf05e90e66160889686d33b5449c427f86d209fa15fc063057e08e2163c5f3058d070e0ed81c2803b175400e41fd8a2207f2097c027025d06062898180803310fc00c40b98ba202e21c1c32d0b5909361268cd283fb0b7c0fe437d915a2512190c5e316250a060398320819b0334140437387ca1b321b6c3471b8d0da619e832f10f90d562eb835486bf15d41238d2b0c4e212c52843558aea1f4218ec57d0f2d0c6621e84ab0fed0c560fd8ad6840b1c1c0158ad7049608143138cf0861f04b4257814885eb1e043bd833d10c50bbe21e84ab0be204b479642ed98522d1216ecd691d2e364c07482fa818332cc06042d78292063c09942d5825234f2163c003001a153c23542c586ea1df2143cc450e6909a60068a90849b00342ec8cd6849312ac6ac403f807e359a115c50d1fdd080621b869e83d700345f1417f82fe3c520f2c14b1e3104960928a1483bb247c03e8a10824b124c508405b8caa37e2006c5d900b6077418a82d3001a17bc101812483bb016c006826900b6000c2ec800d05a217bc1018ea91c7e04a44bf835b06320a5c29a40fb850e) (q (ReplayFast.packedGroup 6 0x3dc452e8a1d07e20fdc5f982cf18222ea40a8814f07ba01ec11e8122840b14f452689df0173178c24a82cf017107de20481ca83eb068c3c341c781be102442081a5802200ec06f809f0a9610247b3800d0b9e0694527892b01d712540f940df81be071c07541ed85b20d1c79e41c798f607b400881f5038e0db442041c7801a071a0fac1ed001a00440e18eaf108107b600680111d7e31540e3c1c305e600346b6832f1ea9070e0e189030662250a0e1c33b065e243a075c01101be00ec00680eb18f6071c1ef81ed03ea0bcc0e141f587be07b463d81ca83db0b0400682f30732115c03081ee838714f40fb40eb81d6316442080df01d625dc101835909c904a621b851681d703ac63d884081d700ec008800d0b9e31545108f670dc61a7470b838d019e2562023c42b072e12ec02340df8022003406f8c7b01d604a40fa80c482530044006803b01d6037c63d81c31dc20adc25d8a210252031629e80c481d714f407540fd856e03f2075c1ed071a004406f81c718f607d40068a6701d625b20fbc5cf14ce3dc41c6849f03e507d609682031d563df47f282090cb507b6008803b03da037a0f1c2b7040618840f1823283db31ec13e81cb8a7a28da0e3c1cb071a071a094c2150a3a17bc1018457024e0184031852b0ec6161c29980bd0dce04a427f8bcf17c22eb417d827719c6397c5df41e185b2349a0e5c03b038e31ec00680111442173c06786e512c62e444ac41c7807631ec0088a2f144e28842e78e7c83870e3405f41b5886e0b9c06e40df98f6037c01d80110a9606920aac7d502a906961c68a3883071a6c35d816189ba13ca0afcccd19ce10320aac233046a01843b186c91dda14cc2cc8371160504562898c5081bf31ec006801101be041e2a5808881bf152c06f40eb893e033a06fc01114d200ec51c849f001a25bc067c5cf188e0ba40f940c594060cd44b640bf93de0cd44aa4089940a0cd44b74085883a352a02dc49f086e26fa025cc751081011e0768a2102422fda01dc03b036200ec02585250076012c25a84c9008e021404482b7040e08dc030814100b5021601d84b50992011c042808983fe068c27787fd0179021625a800d010a0504044875f080e08d2044c1350769021600684b5099237e4231843f080e276c1cd404b8076012c04284b5160a0f7c20481fd1081021601d804b04da132425a89e90406027c044810d010a096c0e38f108113132425a8203020d012e01d804b04da12d458283df09a9012e01d826d009604340808763040612d406785ef01ae34240f08899038e14da025cb0d0812012c26a8840809710244208df9087e17142e084b50992118c5868203090200341cd840709060184106403b8022022401d80bf00960bcc06285770342043475781010fe604540fd80df00c6060c36582b081bf3abc08a81fb10450316062800d05ea068477882ef01bd012e05f803b1de2012c42082b3019f050422b404b817e00ec044801100963bc42e788410ae6043477885d71d7e06940b0815f02aa033c7c186dd0e0e0dd41ed8a2d189e1bb421a84bf06823e0452a40c58582068400685ef04060e641778127046e01840f7876303d902fe01d8011011202fc17983a719e6003417a8ef1040a037a05fcef1017e210426787090db214347e840bf8076012c77880110856048442081a11de208541b083110ce618942f7820305de3e0c25084e7174a02fc0318ceb1685012e01d8ef1085600440908841042a0d8418886710ca614741018ebf06b20bbc7c184e717aa07dc64681f517e22f740da8c4a8077031401d804b01d6070a09bc10d0f9e1c1c0fd813681d707343f980eb087e11f20e1c04b011200440068c7b1c6a12cc06f4121980a25c4534410983960482075c101021a1f3c3ea87071925012e0448011018a012c01d40858bde175c16c81c30781012e2e7804b05b2082a025cef3001a38d40d282030dba28b4371866b0202043407985d704b6042448282cd05d607440a082348077083c36c84cf018a012c0758205056e31ec04485d7002200ec1ca8707010a14f44508a67149a277c52e84990876053411040858af20a041238d4d19c2065c0428da50891083e062804b01d6081463d8089001a004471a80de81d70adc2bc85ef0406049c11984570faa018c36c8f9c80970314075804a837f076c0fd89c105a900ee36c84cf1bce172422087d508fe324c01d40eb899e03aa025c1bf00223bcc044800d1c6a17bc1018127033a03142e785750a1a08ac2be820f0096093421f853b0faa2702126cf8308be124436b85e3112229144fa89f2809715d400a81e300c2012c1f2823104ca15b2107c203033a143410785dd0735083e28680151fa1058608685d70726115438387c90935033e26780cf041d03160b08cf301890586008808902c203120dfcef11081058677888410bae00340ce8ef3100e0a240b086d91bce2d2c7e841a587be2d241d487ce818b3bc40448011001a06941268289037e17c41ef8b4905de1f3c1bc87f101890a26080810d0bae00340ce8763100e3f4401481ef02c109360d280110112003413e81bf040b10f425582ed049106fe31a80df8b9e14f406f8a6682c33e0c273800d0c6a173c36e8a2d0bde080c0938215046a08cc030806305320a243b18fd11cfe02f40b08549021204a40ec84751756) (ReplayFast.packedGroup 6 0x21042118499064215540784225913e192c50042218aa2292a0d2cdd514c901fe7a3807f0a82291a03fc4dd0846072c03f8a311136377c4b241038016040c0cec6190076210475f801102df292c44f89dd044a296a08ac54114d9040e01d85eb190e31d462a8d2102b612440f68341013b09fc0d2404b89ba108c03f400b8022027400581b100761024466400b8442027401d8861001612b430c84ad0076296c1ef816f146a10e4257812d035e027c232804b0206286c07686e51e421a842278571022a03cc3808287061e0184402404b813e12bc025416f89921f9a078c03b0339002e04e81a90076002c63d89691496227c0788a35092a04a2078c03b18f608844b4889f1496249c30c8a01013a21842928a1b00fa17fc328816f05d22be452d83651ccd002e01d822110c203c40ad8229140225a44238843124e292c537800b146908a6204809c81e300ec1108861013a03c45008619124e292c44f8a6f0452135450d807d083e2bfc1fb86a7079a0edc3e68a5a845302740788840844306c404e419d86823a541414035806a0c2c1848948813b004404e40f591de0c244b3409d98f600ec53280f5007631ec0ce821503d218644b4892714b6074c182833b09b628041108a3500b2319450d857704522a6c4ee8219013a227a10cc0f9043108a627384bb1799088601d82210966292a110c9270676083c6798a1a8433350458740f581ea31ec01d8a6e841f12647db419d98f600ec0ce8968813b10e47608c77184a0e1404e419d98f600ec47885d3041e31ec770803b14b6086424c805914960bbc2f8819d0fe239e41418e74843331ec770861b0d7635ba107cc7b00760684107849900b20bbc525420f8076296c26d89270676174c63940f58ab2004407a8c7b0076299207ac01101ea31ec01d88f0841b26044f54107913e317c51a40f5802203d463d803b0846186450089270a821654536857d0bde080c10c40f598f600ec07a801112d103d607a8c7b0c3200ec6e48ebf04061e3408382ef00760164211855518ee136c52d40f598f600ec30c8423041a126407a8ebf0f1a3a1a07ac20d0932108c07a833b1d0d08362aa8a4a81eb03d4492420792a60c144f541f384aa2f6202dc95300b625920ddc9fd13d6016e26e805b0d4e1af427941b592be3d244fc40f589ba01fa04dc95713e20c14471407f89e22134716400b892a10dc28b85e3053e3c846c186e50c2a17fc0da80dd071e0e1c354865d0d0203d417486c104c206ec00586130c7618a403f8c9f01360d9c2ca8c8f0c120edc23941618d4e1af40b041cb893e373a0d2c6dd145a06946398e2f19c906965318d8914c1056e2e885d312a500ee00b815b007606944e8837f0395069601d815b05a21b7c29381351d5100ee01d819598f60aa20adc01718f600440ad803b1fd5056e0ad81a90349056e008803b18f607cc64d8e35034a173c3be815b1cf603e40ca837d0dc61a741e5843911cd06562fb8491095e0374468415b807631ec3be81a5055206540ad4205887630920f9c1b10349072e63d803b0ef9069663d803b00223fac0d281f305b2072c0968fb91aba0a4c38e41cb8aa600ec63d81cb115e23440f9820718f600ec00888d7066a173c36e415b855217bc479815b114d07ce01d8c7b039622bc0d280110b9e39740f98c5f0aa623844658e0d0dc61b1434e8a6a83e7154c0e58c7b0076234401d8c7b039622bc26e85e3002239742e7820511ad072e0d381a598f600440d28e3503960b641068553007631ec45785cf00221b8c34e8683055205a40f9420d98f606940088e35007631ec45788d10b9e15120e5c03b18f61df400881a51c6a0aa4479823b0aa6173c46b8317119506960d2803b068e072a0d2cc7b00761df4179803b18f606943be42099fba1bba103c2d918f600ec0088a2d189e1b541a08325029632c447342059f9a232a0fbc0f901b907ce53588e083971d6c16e41c79bf63b8a0d2c2a90bde23cc39d822882b733346d4413982b604e462b415b85a20c0467b414f8926053a0a8c3350a89053e73e83631a5904c62e781f2820f0d3c09882fa815b0b6415b857919c2349c6a6824701060d4c056826a80ab0b646938d4d06a202b41af82b500a903ae196832f129902b6289815b015a1f54043882681bf1344089837b11d9033e24c8c78818b178c14a407b99b60e6c22f403b802e037c0d8807b0076037c204800d0022031203dc0df036200ec06f8409001a00447708e3500f615e415b85a50946167c214849b0dda161c645407b8022003406f8409020e00ee06f81b100f6037c01d80cf056e02e62bc82d90b4a10a417f8d26807702e403d82d901be102401d800d002203ac6a981af05fd03ae0e5838d0b9e14f45268f7101d5033e06780b980f602e406f809f040614343668ccd1e2102e613e81a480f701ec0a782b70af2037c05c8409007600440fb85a50b3e10a42be8151095e12f20a8c53d140629344ef83430bc6367470b414f8172033e13680de817301ec06f80b90af20adc2cf84570b0e018c4ad40b981be027c204803b001a00440678d6d0812152c4b780b9149d033e2048f6680f7071c06f8409001a004410d8eb3002200ec06f81c7043607dc204800d040a119409683df095e0aac081839701da033c2e786150d261b74369853d07a60e8450189df1252))) (q (ReplayFast.packedGroup 6 0x1a5a0f6c00b1f9d078e4b08af318aa258a0edc1db03bb002c45f41db8016260c182893683730cb42ff867d07062cb434b84e1037208fa0ebc5d318b9074e00589bc839f065417280b0839b002c4b941cb83ba22420e3cad5001625e204fc09f121107061468d80837f025449f41bb80161bda04fc09f136d06d62ea85d9020902c600589b7001624fc00580b0835f212c0a941a59266003445e419d8926174473e419580162bf20b7c5cf1849059e043826e82bf19642a9821082b7002c4ca410798aa041a0aac257018105462ea8aaa829f002c4dd41458b9e0a7209cc4db1c4e0c7436b4127828a349c14b862e81b7002c23540d38ba62eea032c065001a1edc7528a3b01b5016e152812700b5019675287b7072e3a94284860500ca0afc06983d88233002c72b40db872e0f62069c0d30b49025643b80f91339019603285fd03620412032c5fd0a1213347528119056e02543db839701b6311403281f4823316042844065801e007c38987e50ece1fec08c80f900c904de00582c7134904ce2e7815a825f20fc0148216825b002c4da412787aa0f0c5f54125937a153c4da411b8f52046c0e981d71205046e47881d3124d045e0e38dfb10e504562e8814e821717ac0f68c748213002c1ab41078bfa051c474410580160d2a081c00b026503fe0928a0c81fb235c1a188ca81eb061c29140f19f06153c27640d780160c1a067cd4d0b8e1b3205dc5b106d2282a05cc4471e1d02c60068553118d027e0ec81d5127e0034463408f863e35e203fc0bb015e0b2a02dcb2707762ca202cc38107c900ee06b82ca806b02c4216400b802e00d400582d10bb200ec7a5877513a2149a01dc03504d2002a01ac00b0bb201642f7803b006a3a8404f810f05a231fc39480ff02161d8c1f5852d002215f45008a4b00fe296c04780c480b3002c63f800b05a200ec01a805900b61b7c008807f913e292c52d820b050634c44ee405b802200ec005800d00b2016c04f80f3019e00d405c807f0e52176444f8a01053603c40e88af91436132c66340f199fe002a067c01111e102e601d8011149628d46378a64813f1b7c005409b801a1f0203fc911114a0c2c493405b903a002a02cc00b0bd6003436f813919fd00d6001800b80760164204800b00b600d4466405b8362016602d800b0076016401a8c55119901660d3805880b7002c0ca4059801600ec04f8035119a17ac62a8ef118b2315c04d849100b206d40dd805b060a01fa04fc0f10016027c62c877c813f002c01d809f0aaa03d204fcc7b0076292c01d8a6509ba227c4b4833d14de1864067409d8382042203fc85d01f231ba02cc20711bd002e005807f02060adc2bc8059013a06ac2518f4f1aa602e40ff835a813b040c02c800b0af201fc0d884af013e04bc0d781a302ba04141df82871a990166008805918f600ec53281a7020631ec01d807f001603f450d841d02ca041c24f81e3015a0a0c73c8b0714b5016663d803b14ca227c08b89690c3238d403f811b1436049c04e805901da0452093cc7b0076286c20e812c823700ec0818c7b001601fc0f18a6512d2073404e805901f2296c09b8d6e822f040c63d807f00763abc5328969024e016408b410380fe040c256811b013e210208dc1b102070044081411588a23e12081c07f0206045408d803b17fa299450d8421007625a450083351436186409687ed013904b659a84d709e90456081811b007601fc0a8800b025a2ff425c849b0229054601d8103023601fc1ef88670c322ff453280590846089209bcc630ee104a636884011105040e01d8103023625a450d8129026e069c44f4137946a299419e87ec825301fc093c1a105dd046e62c807e820700ec03f8c5914ca25a40818a9b00b2069c08bc9dd146a227c10c8a5a82070f7c433407f802201fa078c2f3001501fe03f8c7b007625a40818a01066a002c0788a4b0eee02740938437020a3c8450d4105856e199a081c1b101e301fc63d803b12d2002c525861918f600ec53280f102a22802078cdc70bc60d04075c4dd09323d0a042c0eb1cba250a03fc07f081206c40d4803b04422104008803b0c3203c471a8e6714b501fe03f811b0206021204ec20d14690216008804680ff040c01d811b010a00ec03f81a70206046c0ad809d1482288c48682bb093e045a04ec03b00fe069c081811b02b602744858a1314561b8c34e8f1a813b01fc0d3811b020602746678491026d027603f81a70236072a03fc11b020600ec03f808594c6292450c8105010a28ca03fc11b0206027401d815b00fe333c2488129148227c444782bb0c9504a601d813712be22540948a2a826f178c01d84dd05760c8427883410d7a3a543dd86a70746088a04ec03b0236056c0058c7518aa34842488341068e027208dc03b1de2046c09b81a717f904de08d8ef10076069c09b411b80763bc408d822a826f088411481a482373bc40ce4103823606a4081411b8076040c0d884090442046c093801112d2227c71a81f71469049e24e81668237002c08181b103fa002c08184b5160a076c0fd82db0032046c01d81b108122ff430c81bf1bf204dc2df81cf048605bc29f89ce8207002c081857b09a602340af8c7b108217bc1018533024e143c0aa41cb8076056c0e58423064206ec1b18e7c820700ec0818c7b045706941108bfd0453) (q (ReplayFast.packedGroup 6 0x32c0bc8cfb07e60ffc049817f00ad0026035806d0f8e073430685e1000f31541d04005810600ec393806900de01b45b98059000a39845bf400580de00ec0348083000a01fc5c7400580b2020c01d872702c6023c037806908962dfc00285e9000e123c2228fc2800f119403780690e4e058c5a8806d16e6001c2b083ad003a12c42ef40078132029c03780690a3a14a40048b6a800b020c034806f00760164393844b16fe058c5a8808f171a02342368b87075e01a40378007000a028c052851d0a522dac68381f880ff023c06b403b811e016404180d101de1d240a2806900da019c2258b6f021e10c43c2803b02ae01fa087c06d00d21d240b18b4d16ea3114087880108da023203fcee707c61f5403f403b854e1a9401d414585161b82077c0830e9201640778caf0dc103be041808f02a503460478059010601a42b180ef0bd217ac2f3835707421bf4607814901a2058c0a240ef80b2158c2ea819f1a7a05246bc80ef0ac90526047808300d601a45ac4145828a02340348609171611b45a9414580d22e045be8b4f08da200c26d87fe811f064c275405982a2051412380830e9205640a4808f0baa016467085eb1ed9054e034806d16ee2dd43048b6e8293019c4138ce1048e3e1c69287490abe05641b982a708e10516041806900de01b41238b7281af18245c640a187e6181a046c7c306861eaa041c0d7011a020c5888ff902fa02840a281530ee505160a2806b00de01a40a4881302b605de68983911ae105262e7806f00d205243e287eb07220fd43498615066a353c3ab414980d601bc0348d430d621a4c1fa83911a9a0b643bc414580d620943e588150fde1e3c26d86df0d160cd43ac40a181062c440468087024e1a6405087c50f5a1fac19685d10db90286035806f1a861ad433e80a10f461efc39b84390e9612943b740a180d601bc6a186b50cfa01b434b87a51e1a1e9a043c06b00de01b43e38813039a056c72086968107035c046824f0132028405180a500d601bc03681490106021c3e38813039a1a5c0dc867b0b4e34a2043c06b00de01a403681270d22347c0a287bc8107035c041808700ce35342ba824705c213dc1934149905a05243cc815385b235320a2c7a5028a1f620a4c06b00de01b43e987b5103605163328696824f01ac03686d3024e1f1434b87ac824f313c035806f1a85043e0b18c450baa17a46e9805881af05dc41c40d196da2e4c2908b8880af005446c403f81a234cc06b871101a200fc39f810f0eca003402b872b0fc6049c2b88853028a211a093c03f0e7e0344087876501ae1c4419f806b00de3544264881f0ff2344c2e88c22821f0b941f9803f0e7e043c06b871101a201ac03780690c0e132440f87f91a261aac071410f80d201b42ec85d70eca1fe4423810f0cbe097a01fc0d701a20d543fc810f0cf6049c3dc82070fc61c44035806f00d2207c68986b50ca2038c3b28415007e142c0e8884707222ac2093c0d70e2201ac034806d06260ccc39b831b0eca0d043cf8cff0dbe11bc1b5826704c62d5a087c06b00de1acc689881e821715d4123834881af06ac068c0d7021603443dc810f101e2a6c3cf410f81ae042c093806f00d6207c08787f91a261abc353869d092636f470e83b30f990346037806b01ae042c40f810f0ff2344c35a867d0e6e0342093c0d70216136c40f410f81ae042c07087650ba6207c035806f1a86313c0878711067a1b72087c0d7021603843b2881f00d601bc6a186b50cfa1cdc3dc86b30de6136c62f8837101e214c65281d71c5a15f439f81530741042e001810f0eae17f425b87eb18b21ffc5c8867b0e6e1eb40858782821f31642fe84b701ee1ab435d84911add043607b86af0d3a1d4c3a7843b176e1d6207bc06b00de344c60687e881af20cc40980d718b2200a06bc5fd00d601bc26386af0d3a12dc0ad8e1710490356005879e81a3000c3b240c980161bfa059c2d3024d027668e86fa80f701d403b80b50dd5007e62f801f021e04a430c81bb00f607b402786e50d2a10741c583f107b6007c087807b009e317c080810d095614f4059809d01ad02ce36685c7041502762f68c5f001610f42eb81c108b6181404e82e3106202cc07b8f2c80f7007c087800b021a175c464873d1d920ddc3bb81950a82035c2f686cd1011016e06b853d009f1bc40cb8968803f09242558b0d18be10f400f803d01a204ec03d81b306e2064c243401f961a317c117840b04922ecc3ae84ab003e0324005843d01aa05241ae815d09d6013c12d807b06e2121472285c305e23c7c06b853d0422016a064cc5f04ba317c0648849109e043c0dd82331b020dc42558c42846712ac46481ed185607ec26d841d0466300a12ecb1d0491096e255843d002a24bc18c86051bd1095665a8272825338d42a78128849b00ac3818bc2848701dc23d423f80260bf211ec1bd108908de2f288c2846b11147008488846708cc1e783c7168508ce5fc83d51665007e00f874281bb125406e41ff801a07fa115c5791d0508a6483854f1211089600589b68447002c4d4422189323a1a00fc025003e2c14661421989b63c7210bc00b11890836005886a840f0d542214203866e09720ffc00b1a0507f60058eee832f002c732408f832e023a0fdc00b126907de005895081770d0c05d41f582ee33820a6c14d05ee) (ReplayFast.packedGroup 6 0x30ec0a1830314ea0f9c08f863b0c8218ac0f880331506001c06c803b00260dac0d0811b017a29f41498c8d14f500ce0098a7f0bae1c8c1b88e2114e600cc53c406f827a2a2c03784650e02029a037ca8d00de029e09a8a7480df04f4545800b01e61c0416b8467004e0eac542405b8022004c17e40498baa175c3808465144100e65738aad15d610440c5806e802300e400880130462175c024805b1506029c5448e2106e20ef4542405b814e0324024c0a707ae03a405383d701aa175c008803900260dc47108230807317543be40118baa00443e080130472002c00885b90c02303c36d85688023029c009801114fe0f5c5634011814e004401c858f0b262ba429480d48073004405382270bae03441e283d715c22b643738529072e1c8c0248ae907ce2a5401c8ab48023029c2eb8a890b26004410a80d1077a2a0c54283970e461b9c29483e714e601245478a79007309ec1514011814e2a242c980130c0618042ec8217043e29e40de8039047a07a4024840f14e6279c54181c507de004402d411b81b21bd2087c52907da20fa053c5d50bb203dc053410d8baa210207fc0490026175c30085d903d211c4688839f0806095207bc1b11c7103c62ea85d70bb2001a077c01307f503a60688ad881c718dc48c405d80ba035e06b8ddb1509035e1db83c5150503561e28ae081a30f44064c3c91511029628384ba8147046c55b405b8baa2372022c5d501e1004e009805b058201142a7887a808b004c02d82c1014601146ff40a38baa0892022c01300b60acc2ea82c1036217641c680451ec2152c24f8c1b12560cec098405b8baa002c02d85b90589004e0da80a500260abc1618017017a17542eb85d9009e046405181a31dc207dc1c68ec103f502a62ea8908814f013c2a58194814b17642ea81950baa17642a5804e80b7175402d8840814717542ec854f009d016e2ea805b05820aa2050c55b0235016e2ea85d900b5027612082850dc1026616f83e88127125c07f40838316020a047c00b1345013602689ea811b186c2da404d82560134006803b119d013662a8118800b00140264087800a09e2041c005024501fe002863080df0014054406d86c20b9409b406b936212644d240698076002c46340679866053a02cc05913a6077c321405983ce362a021c4990306385a01dc043042a00ec2ad80b080770c2401d40579016321a021cc550016154c2a389b2807f26bc2a589ac8077002c2a989b6803b094c12b8bc68013002c4d54007809e0e3408c4005801600142a7878e800b001401f876f00ae00fc00380050e660cfc035806902d6191c627803f000a035420487c700d601bc6a187c4800b001c002800b0e5d001602b806900da001400e8202800b002401d800d01aa00140218e0303c61d8404e85fd0c92316424885b50ea5010e00580571a3a193432e806d00d2097c3c7403b8076002c38c403b801600ec0ea878e8077015c14d833900d201b412c801d8cbe193c68e400780760354035806f00ae001c409801d02b6010c3238c4f098e0162021c03b000e015c00e815b102600fc3e380d500d6010c0e683431e8a01660e48802808700ec0038057003a056c06a803f0f8e01ac0348339102612dc0b680f3000a019c0378059098e130c3f0880309ae336c22f85e9090a08d42448c4506e203a4021872680b3035401d800700ae00fc3e3806b00d20ce40b680f318ce078c2e98c22803b204c01f87c706720354035806f00d2111c68980870d6a1944071816d125a078a003c057000e205401f87c5067215d406a85d51a2a391c26487d9003a1faa003c0d500ae1754035806f00d201b403f800700b20ce40418d1509921fbc68984390d6a053432887b101c605b4496875881070ce403780690b9e381202cc03f00d601bc03487cb02ee0162003c0d50baa00fc035806f00d2131c35886931a2a132400387cb1ad61efa003c06b00de10ec036814d1e8a32941a0857d1f0e001a03fc57501aa00fc03f8e470f7901fe035806900da0ce404186b50ca219f40b6869701e615d406a806b00d2391c03f87a501c6319c3a6408380d601bc689807f8aea03542ea8d151c8e13243eb405981aa00fc3df81c90f85015e00580050dfd00ee00280c9000a00fc01d833306720cf43d1874b05a6082c02b40438086093201dc03b00d601bc02c8d1d0c8e313c6a1800b0f05016601f806b00de1d2c3e285d31846350a01dc03f00d601bc034803b0f8a350c35a865102da03cc02bc6df0edd00ee01f80051a3a191c1948126803b01bc0348e92801334cc06a400788121da2002c0d5007e06a40058783001235ec0058007000a01bc3c488f90e8a1dfc26d85d30409002600385d50012134405040098922001c002806f09620544004801d0fd61ffc10087d8803b03dc08686b30ba6348c372400980d601bc409815b11fa1f6a003cc6b00161da4003876f06ae01bc1a18acf00d601b434b867d065a17fa003c00b0ede001c26b800b00d601b43b48cab0bb617e2003c06d000e00ec00e806902e62dd2003c00718b2015c004806b00da13742f087ab0c1a1f0a02bc51d0dfa00ec00e817300d201b4400852116d218243198b6e807700742ae817519a9007600e8563003a1574002873b0baa01ac0348c5519f60e8422c8b5516ca14845ae401d8e9200142ea806702f6)))) (q (q (ReplayFast.packedGroup 6 0x892011c02f0045049e01789aa824700bc0df406b805e01aa090c02f03a5027e017809e823f00bc0e3411d805e072a08dc02f039d02c601780b0812b00bc04a4117805e053a07ec02f01f9043e0178f98810b00bc042410d805e3972081c02f0385011e0178046811300bc04440bf805e02fa07fc02f022d03ee0178ef481ef00bc07d40e7805e039a07ac02f024103b601780ec81e300bc7b040ef805e3b82074c02f1db5036e0178e3681af00bc4fd40d5805e263a068c02f129d03360178a10819300bc4f240c7805e2852061c02f10bd0306017893e817b00bc4ce40ad805e23aa054c02f14d1029e01789b0814b00bc4bc40a3805e272a043c02f1195020e01788e4810300bc459407f805e235a037c91b071a07647464055815a0152017c00b005d019e2d482bc80c7002c484406188762d8c65286ef02961ab420280ce80bf136c73a86dd0b563c9202ec5d31ca501460288c5513e2016e29e808e80a307fc09b4001800203d2027c0011a2901260008080808b00047a640438002388a01ec001155500e60008750806f000477240338002309a018c0010a0900be2a7802f0be61bc400680da805f153c2ad85550a8604b41d389b2804b15ec0668d2b013a162a004c68900fd001e0038d33001600244c980070446269c62c8043133d00266a280078012002c00340238afa15fc033401380022082008c391116a0f2a003c54f13510016012824b05be39c404c4001800e000400985d50bae180400285a10046004401e86e71d6e2102011c005004600041e380f1036205040248aa08023001c0098601000a16842ea85d915b22b7c56180310b2206c40ca40058baa175c2ec802f000a004400380130c02167c07b4031804600040248141153d008e00380130c02167c0118001027e001c00080130b7216dc2ea8aed00662b22011c0070002004c2dc85b70baa008c5768ac9006200ce420858f0a5a14bc002822d15b62adc28c812c8063001c0098d768047008c017c0071d6e004c300859f0219008e0118bd30c02001c2dc85668047001c00986010b3e008c00085d50bb2051c5768ac90b1e03dc0ca402d8076156c46340238046001c00986010b4216dc30185bb15da2b24244850915d62b9c2c8872c8047051c00040078baa176400381b1009e153c00381a9000e17542ec85d703620464000810500c2002c2db85bb0046330c373802d028e04ec2458137092a06fc5514023800e17542ec85d70362004608c80f10002051c0a08030800f00040a3800b0002004c2db85d50bae17642dd800700c6004451081f706d63ed43518cb88023000400380630016004c2ea85d90022153c0278fb5005d0046000800700c60044038802f01e2008c56d86e90e462b9c1de8ae2805f004c50b40238baa175c2ec80f1009e2b6c2a58397032a100c11f401180262b24000800700c216e42db85d50bae18042ec8a9701860044139822d157e014413b802301e2013c56d853d0dce14cc0a740238026180426c824f15920004003806300760d841b580ef05421a8c09d80390cc500460098ac90016004455b8257015100462eb85d9076207bc1ce802115b60f2407880ef15cd001e01d8001002617542eb86010bb200dc714855b04e63e6c05140058002175c6df400180b6001400580010baa175c2808f0e800b0014545800701ae001454580010bae330c0088a77033611e40814011800a175c3008603072e008c5458007150a014c0098a7f000200442c685a50b3e0fe42018427150e29cc351841301862a040c48086800b004c2eb800507a2001c5648adb072e1c8c1b883e7152e38841138155156d001e00080110026001c27e82fc800f17542eb8477097500162eb8005072e0172002c05d07ce004c2eb85d9078a2b1402d840315260014060824f04ae147c559400580262b1410a821d01fe2aca000c00100b6004400986010016361c00280ef0b3d00162ea85d90bae04640088007000200140178397027a04d4018cadb153e1254380402f8022016c00080130baa175c2ec842503ee00bc09e8ac8805f175c2ea85d900b6004421281f7084e001c00080050076031c1f3813d031e04d456d8aa30366100c0178ded02ca33f454b400581e200c40058d87007616341b081ad027a00cc0028275198100ce00983cf15910006003805b0022163400985b70b7600cc23284891bca01140008031007630ec078836106d606b40d0811b028602f413a8293000a2a9455d8a9d1582062c08f863f1a090016063805e8003016c00385b70b7600cc2448de5008a1194009806f1586031c01d800b154e062c08e8abd021e2b7c13d841901060004002406f8066379400985d50bae0dc4710823900d3156c03440458026175c565803b15de0f9c1e88add0e460dc47108a9902aa2ae2019c00700b60044019804515d601bc57285d50bae12ec1dc8425072e2b72037c3af199a229a022c033000e0f0c5728ce7079e2b72019c007008a00cc03783c3155101be67383cf154d00ce022805b00662ab2022c00700b60044009860103160114234846d001600cc5648ae3023a2afc097859e808b01140d885d50bb204da003c5b70baa175c2ec85bb151a01bc53b8007151612242348a21036204da003c05b000e00ce2ea85d70149001e0378a8d00b63794257846514ee062c2ea85d70bb2) (q (ReplayFast.packedGroup 6 0xcd401b8e0900821b743698e0d0d8a034c3778045005a00bc021812a808301140208039006e0054008811903fa045409b4045800a005401b8039066a00b470486dd0da6186c37782cf0af20cd4608823b020a22c409581d101760af2020c037023200dc02081088087076428d85710175010601c8335005a00dc70481a90dca1a840128fc5000d00e600582128063002c04b402d827e00ae01b8118804b03e406c401580160292002c005006201541238327031a3e1c77d80390b0900160058025002a3dcc02a82470aea01ec095802d1b6e0d34020800503021c0c0158d4d0866039408b8d65021214e44c4402d9d620052012c0151d62338200ac055048e02dc7c38323064e157c170801519c21234016882719c2220404e857500f6009200ac24706460b7c17080b7007200540458242802b024400a83e48073091c19182e1064e00b6057815c804b0b2c01285c7048e15d42b68c450655007e2e7861d0b56390a009c00d0059004600080350072004c095800b003e0b9407f801701aa048c05e809f072200442d882bc80230e4417586c70cda1a840084039802e007c17280ff0016048c05e85d30256027c37286e30d4219ac0378e3a806b038c090401f8212007c04d810905a6143402181eb05a639ca00fc109085e042400682a8802f12ac0e4812b0a96002c09280350392002c095854b024a10f4267892f0032007c0e48135002e05a4381821a806b072409a8583114e1e441f2401f8392005c01a877d003e0bcc00c8059020900d600b843d007237145788019160a04043ea803480730724095854b0016007c09240358af61ecc12287f304e20ff42b640298206000407f4027806a134426680070052009c01c8e09023201b40f64039806a134c0dd4035800e13440138029006a00e40068343008900e663f8212806b00a401380070002134405185d1007200d2022c0350ba2018a01acca3025a1b745168ca30b56011a014c4cd000e136c014800d006900a62668029000d009e0008085004e00040224027865a00040138084808f181461286110afa2f5a022c00d0f5d00e663f8096804f003403f40018172015409581a9034e00f400080071e5203bc013803903da044c2e786e30d063cec26d811309a21b9435f8f6502960dec7998d8e807304ac07785cf03b201940f184db083a13d2013c055034e3ca40778027000e02e4095807300ee011401c82bd03b2017405040398b9e00e2022c0731e5200f40d3812b01f60e4405980c880731b943598088804f000401381111ac9009e02a81a701de009c0d48571000200f409585cf000e03a40678137068210ec7b2814b064a172416c80df01823bbc077813709ba39f427a8a250842024a013c0071e52069c0d4803d00aa15c462f80268053136c0f64027825603d42e780ef0dca1afc0f681f70bf500060d4803d034e015409581350a1a3ca407780670ae203447d6800108ba0d040138049008600e40b48099086a001c0a5805f01da360c24f80f0804f03447d68055000211741a081a71e5204ac2e780cf000d00060688fad00aa06a40d38f2901de04d409585cf0052009c0228047000e195407480010dca1acc09b82f902963c7a023c0d1026a01140d480670ae200f402340d1800e069c2e48f2900aa06a4033860501de00f405c812b0b9e1b8c372869d0d66035c06885af18be03bc2e780e91eca3b4c0a58efe81af06ec0f681191b2e10e40f283ca80cf01540d38f2901de04d4286803d017204ac2e780070dca1acc0dd81051a1601cc02e807707220764033813880ef06a40d3812b0172035c03b81e281a30b3416c8ec70181033e0778e67026d02e602a802e816701540178077801601da044c50b0b5204e203bc03d03b20cdc06a8391026206a405c4073801602f2036c1f7163101860368f3880bb003408440558352001c09585cf00aa017412380cf1a9a0c9c03b85c705a60d040188d2b02160224054857d0431017601e812b0b1a01542e78575048e033c6a6807b064e008c2e382d305b20d04695810b02120f9414b87dd1dde0de40cc80610432374c19a805080ab017402a803b015a0acc01e8575048e33840b38b1a80ab034402e80a902560154084800d0a9a02b202ac05d01ae3bbc18280550159017605981090016136c0ac814b0aea091c03980b71f0e0f6c2be8d4310521acc02e86f30c16178408b8213057204ba039c00b02b201cc0278f6d03e901ce039810a8167002c03982d30166042c69340d182960bcc06880d709b600c43ef80b71f0e045c1ed857d0bc239246a140d185e600c40688f8703c204242be8eef1052017209fc38d025504f6047853d149104ee047853d134104d608b853d025502762ba809c825f13140d74055830e0152062c5d1018904b62f081168213002c06040e38a9604aa05fc4b51609007605f801d16e209445bc401d803a07ca06cc20d1c3d03460188d2480ff00ec03f40cb89263a1a05fcbc716ce094c5e4406581a20764071401f85e6007a02fce0902b602fc02f4037801a01a201ac03b015900c617981910062002c7b6403185e60424018819105e600d40d980cb19c100d601a8037052e168a01bc4170e3900d6018819105e603640d98037051e1e1401a403780160d72018c579006e00c427d850300c9018e01d8c4c805f00bc031412b805e) (ReplayFast.packedGroup 5 0x34cc0f140118002000c29e854b18aa25aa006cd450001000e005800118b2000a003cc550001000e004800d0076000c0038001001a00ec02b8009117a22fc24988ba800f22fc68c88bc8007001c001800b001a057a007cc590001001e0008c590012000402b8d6501e6001a004cd330001001e01d800b001a0b940d288bf18de22ea002c5fd0003004c0038011002e002400080cd0bc603aa000c009000a00dc000812b003e173c0088017010a083c09b40058256154c2e7801f0022005c004800f000a03dc1078040801304ac2a9801f001202b400681ec80270054009801f005200040738009000e04ac2e78011002e03342a280c6802b004c0148001026a04ac2a9854b0012003c05480ad04fa029a009c01f000a00a2007c12b0716007c07380070b9e10740114009801200040138109003e001400080e7000e00d4095800f03b206ec06c838b005604d2007c01f000a00ba004c1a90011001e0078025003e004c00781290022005c003812b0b9e002c0f6806b1cf9003e0098026800f004c00f8007000a00260168014800f004c01380110012007c00b84b5003200bc003802100ea003c03880ab016a205c0f782c907560072003c12b0022004c00f80e7002e02fc09b8515005a00541258cf907b6001c21d84df02dd004e0098011061a0422009c0010352007c08682e50022005c005813703da025c00d812a8013002c00980110012007c000800b012e005c09582e5021a06a409b81ed0037082436a4009804e04240038011002e007c013813709be10ec0168015000a00bc094800b1c9604ac06c821303b2014c2e7801b194618540b7818506ca0d1432e836f08262be413083e100f20022016c011002e007c013813700160c4c04b80071a620362013c011003e00ec0068c5b010e03f40138006805701f445388f307b608ec6978e9a8053007c01840278022005c0418d310185009600f8011002e04da00fc1b1003d008e0088017044204741fb401f806a007c6798010803f008c1798029003e00ec00880170102020c056810f0ba60882011c0e1002304ac2a580690242004400fc3a702690046016811b0072009c05880db0ba60b94015801f002200142ff866f004a047a008c01f0056009c05880db0ba60b9400580d9005e0254371829f15f219ac60e80d5023e08ec2b981270022008c0628060803f007c005809e803f02c4172802701b202c42e9802701b6001437286a10bfe19f42ba802b01f2002c04b80a519be08ec011801f02550106041800d026d009e0058001005a004c17281950026025c013821304520a7c59e4027804e013a009c013018100b601b81090072))) (q (q (ReplayFast.packedGroup 4 0x215a013c335067a009a014c02b071a0e24014400f801e076a000c4b1000100b600780508057003c0264029801e278a013c00f10b5009600788828047003c4a54021801e22aa00fc00f1291007600789128037003c4c14019896e000200bc03b001622ea00ac00118f62632007c001001a002400785d30bfa124400a815b003a0cf4717800d0036007c00ac001003631640038015027a000400a801b034e003c2fe8491002e137427986bb0d3636f469b838d1139005e0058009135d005600b854b0029005e0008c59000e006200ac001002e002400385fd092200545308021089a346200ac0010bfa124402580148043069c0078ed70846174c065401f8016266a00ec001003631640068007034e17f4248888b1112012c44340198a82023a00ac001001e069c0048171067a00340ad801518b217f42488018803700040058107002d006606e8c47071a290200bc001007634cc0ee8001002e00ec00381a7001e17f4248800d001622ec4618859046e13741d288f71a6d005e000803b18b2002c45e40158362069c007800d02b603e40b840138bc2178c0474011801600ec45e400f800231540088003001a254c0008011001e000c4ab8965036e0e9400980010bfa124426e81610e2900460008011002a31ec08340158006002c01d88a88027) (ReplayFast.packedGroup 3 0x560078011000e001400080130012000c00a838d002e078c02d80050922000c26e8c491e06245c20d8337074a08ac4804017866a00140088015071a000400384911e06016a00ac011000a00040048003134226b449c8335033900460028001001200340ad80110056000c0998005092226444988335011a083c2bb801480230034004815b000e0014000849113222664025899a801f001c0108009000a00ec018800100220e9411b803d0006001400080110032005c0078491005e0e245844021800a00640028491000600ec00b80270042000479f8010806300ec461402f807622e2013c03b1181008601380210672)) (q (ReplayFast.packedGroup 2 0x140008013007e001424884dd001a012c1d28917071a26d2006c9b3000a12441c68c49084626e2001c011000e00140008013001200340078491002a00b4001801b002e0e3401485770b6a1a6c69b80330049005e26e8c491e06245c20d833b074a08ac00e4003800a124400181e30046007c26e83a51615) (ReplayFast.packedGroup 0 0x1600140038001027600240018011000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22002 : (runProg 6 (evenMask 217) (s22002,get4 s22002 0) p22002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h52 h54 h63 h64 h76 h80 h94 h100 h103 h109 h114 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22002 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4594,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z950,(R Z5641 u114 114),Z950,Z950⟩,⟨Z1961,Z7837,Z1961,Z1961⟩,(R u126 Z3204 126)⟩,⟨⟨Z270,Z4981,Z270,Z270⟩,⟨(R u7 Z1146 7),Z5994,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2230,Z3619⟩,⟨⟨(R u76 Z470 76),Z5203,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1391 u92 92),Z6760,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u80 Z2489 80),(R Z4064 u27 27)⟩,⟨⟨Z705,(R (R Z5435 u27 27) u109 109),Z705,Z705⟩,⟨(R u65 Z1704 65),Z7006,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2848 u53 53),(R Z4336 u27 27)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4644 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 (R u28 Z985 28) 52),Z5754,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,Z2044,Z3351⟩,⟨⟨(R u7 Z307 7),Z5049,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1203,Z6150,Z1203,Z1203⟩,Z2254,Z3713⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5290 u109 109),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1490,Z6826,Z1490,Z1490⟩,Z2632,(R Z4166 u114 114)⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5475 u27 27) u114 114),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R (R Z1764 u100 100) u114 114),Z7155,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R Z2928 u128 128),(R Z4364 u27 27)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4684 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1053 117),(R Z5796 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u121 Z2119 121),Z3428⟩,⟨⟨(R u7 Z335 7),(R (R Z5096 u27 27) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1226,Z6450,Z1226,Z1226⟩,(R (R Z2318 u46 46) u61 61),Z3763⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5334 u114 114),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1553,Z6874,Z1553,Z1553⟩,(R u52 (R u36 Z2672 36) 52),Z4248⟩,⟨⟨(R u65 Z845 65),(R Z5515 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z7380,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,(R u121 Z2956 121),Z4434⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4921,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1102 u54 54),(R Z5838 u114 114),(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2187,Z3534⟩,⟨⟨(R u1 Z398 1),Z5155,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z6634,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u63 Z2415 63),Z3875⟩,⟨⟨(R Z650 u109 109),Z5398,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1606,Z6928,Z1606,Z1606⟩,(R u117 Z2758 117),Z4303⟩,⟨⟨Z901,Z5584,Z901,Z901⟩,⟨(R Z1894 u53 53),Z7708,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u63 (R u57 Z3029 57) 63),Z4543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4602,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,Z5710,Z961,Z961⟩,Z1973,(R u63 Z3231 63)⟩,⟨⟨Z291,Z5016,Z291,Z291⟩,⟨(R u71 Z1163 71),Z6010,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2238,Z3663⟩,⟨⟨(R u76 Z479 76),(R Z5220 u27 27),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1409 28),Z6772,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R Z2501 u128 128),(R Z4100 u114 114)⟩,⟨⟨(R u7 Z722 7),(R Z5440 u27 27),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1723 36),Z7019,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u117 Z2864 117),(R Z4343 u27 27)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4654,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 (R u28 Z990 28) 52),(R Z5766 u109 109),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,Z2076,Z3372⟩,⟨⟨(R u7 Z317 7),(R Z5073 u27 27),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,Z6206,Z1210,Z1210⟩,Z2271,Z3722⟩,⟨⟨(R u76 Z525 76),Z5305,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6851,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2658,Z4182⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R (R Z5482 u27 27) u109 109) u114 114),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1805,Z7207,Z1805,Z1805⟩,(R u57 Z2939 57),Z4386⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4688 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1064 117),(R Z5804 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2145,Z3452⟩,⟨⟨(R u71 Z361 71),(R Z5109 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1232,Z6518,Z1232,Z1232⟩,(R u126 Z2386 126),Z3783⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5346 u114 114),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1581,Z6895,Z1581,Z1581⟩,(R u52 Z2677 52),Z4258⟩,⟨⟨(R u65 Z853 65),(R Z5545 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z7515,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,(R u121 Z2963 121),(R Z4446 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4935,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,Z5850,Z1115,Z1115⟩,Z2196,Z3550⟩,⟨⟨(R u65 Z424 65),(R Z5172 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1302 28),Z6686,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2449 u103 103) u109 109),Z3879⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z5406 u114 114),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u80 Z1640 80),Z6959,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R (R u117 Z2767 117) u125 125),(R Z4315 u27 27)⟩,⟨⟨(R Z912 u114 114),Z5610,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1925,Z7772,Z1925,Z1925⟩,(R u121 Z3047 121),Z4555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z968,Z5723,Z968,Z968⟩,(R u7 Z1986 7),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z295,Z5027,Z295,Z295⟩,⟨(R u71 Z1171 71),Z6070,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2242,Z3671⟩,⟨⟨Z483,(R Z5241 u114 114),Z483,Z483⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z6803,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,(R u121 Z2548 121),Z4115⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5464 u27 27),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1729,Z7031,Z1729,Z1729⟩,Z2888,(R (R Z4348 u27 27) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4666,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1017 u92 92),(R Z5774 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R Z2080 u103 103),Z3384⟩,⟨⟨(R u71 Z321 71),(R Z5082 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1217,Z6281,Z1217,Z1217⟩,(R u76 Z2278 76),Z3738⟩,⟨⟨Z538,(R Z5317 u27 27),Z538,Z538⟩,⟨(R u62 Z1509 62),Z6859,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2662 u116 116),(R Z4196 u27 27)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5492 u27 27),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R Z1817 u103 103),Z7275,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u57 Z2946 57),(R Z4399 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4722,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R (R Z5817 u109 109) u114 114),Z1077,Z1077⟩,(R Z2162 u46 46),Z3458⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5118,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1265 121),Z6586,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u126 Z2393 126),Z3830⟩,⟨⟨Z618,Z5375,Z618,Z618⟩,⟨Z1590,Z6911,Z1590,Z1590⟩,(R u52 Z2681 52),Z4278⟩,⟨⟨Z864,(R (R Z5560 u109 109) u114 114),Z864,Z864⟩,⟨(R u52 (R u36 Z1834 36) 52),Z7614,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R u62 (R u57 Z2971 57) 62),Z4451⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4946 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),Z5866,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2212,Z3581⟩,⟨⟨Z436,(R Z5181 u114 114),Z436,Z436⟩,⟨(R (R Z1337 u92 92) u94 94),Z6715,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R (R Z2475 u46 46) u64 64),Z3883⟩,⟨⟨(R u80 Z679 80),(R Z5421 u27 27),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1689 65),Z6975,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 (R u117 Z2800 117) 126),(R Z4320 u27 27)⟩,⟨⟨(R Z916 u114 114),(R Z5619 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7788,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z3060 121),(R Z4568 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4631 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z978 28),(R Z5740 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,(R u7 Z1997 7),Z3326⟩,⟨⟨(R u7 Z302 7),Z5040,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,Z6090,Z1182,Z1182⟩,(R u36 Z2247 36),Z3707⟩,⟨⟨Z491,Z5266,Z491,Z491⟩,⟨(R Z1470 u61 61),Z6812,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u52 Z2576 52),(R Z4131 u27 27)⟩,⟨⟨(R u71 Z748 71),(R Z5468 u27 27),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1760 u100 100),Z7137,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2914,(R Z4359 u27 27)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4675 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5786,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R u57 Z2089 57),Z3422⟩,⟨⟨(R u71 Z328 71),(R Z5091 u27 27),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,Z6390,Z1222,Z1222⟩,(R u76 Z2287 76),Z3758⟩,⟨⟨(R u76 Z576 76),(R (R Z5321 u27 27) u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 Z1516 62),Z6865,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u52 Z2667 52),Z4235⟩,⟨⟨(R u1 Z828 1),(R Z5500 u27 27),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1822 36),Z7362,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u121 Z2951 121),Z4415⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4906 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1097,(R (R Z5825 u109 109) u114 114),Z1097,Z1097⟩,Z2180,Z3505⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5138,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1274 121),Z6610,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2402,Z3866⟩,⟨⟨Z628,Z5388,Z628,Z628⟩,⟨(R Z1602 u127 127),Z6923,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u52 (R u36 Z2685 36) 52),(R Z4291 u114 114)⟩,⟨⟨Z882,(R Z5572 u114 114),Z882,Z882⟩,⟨(R u52 (R u36 Z1838 36) 52),Z7636,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4523 u109 109)⟩⟩,⟨⟨⟨Z261,Z4966,Z261,Z261⟩,⟨(R u7 Z1137 7),Z5974,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2222,Z3591⟩,⟨⟨Z459,(R Z5193 u27 27),Z459,Z459⟩,⟨Z1384,Z6748,Z1384,Z1384⟩,Z2482,Z4058⟩,⟨⟨(R u80 Z689 80),(R Z5429 u27 27),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1698 65),Z6985,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2813 126),(R Z4331 u27 27)⟩,⟨⟨(R Z943 u27 27),(R Z5632 u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1951,Z7809,Z1951,Z1951⟩,(R (R (R Z3119 u92 92) u116 116) u128 128),Z4583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4595,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z952,Z5645,Z952,Z952⟩,⟨Z1963,Z7843,Z1963,Z1963⟩,(R u126 Z3205 126)⟩,⟨⟨Z287,(R Z4985 u114 114),Z287,Z287⟩,⟨(R u7 Z1149 7),Z5998,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2233,Z3620⟩,⟨⟨Z472,Z5206,Z472,Z472⟩,⟨(R Z1392 u92 92),Z6761,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u80 Z2493 80),Z4082⟩,⟨⟨(R u7 Z716 7),(R Z5436 u27 27),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,Z7011,Z1706,Z1706⟩,(R u117 Z2852 117),(R (R Z4339 u27 27) u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4650 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 Z986 52),(R Z5755 u114 114),(R u52 Z986 52),(R u52 Z986 52)⟩,(R u36 Z2047 36),Z3353⟩,⟨⟨(R u7 Z308 7),Z5054,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1205,Z6154,Z1205,Z1205⟩,(R u36 Z2256 36),Z3715⟩,⟨⟨(R Z519 u27 27),Z5296,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6833,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2652,(R Z4168 u114 114)⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5476 u27 27),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1765,Z7158,Z1765,Z1765⟩,(R (R Z2929 u116 116) u128 128),Z4371⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4685 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1054,Z5799,Z1054,Z1054⟩,(R u121 Z2123 121),Z3443⟩,⟨⟨(R u7 Z337 7),(R Z5097 u27 27),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1227,Z6502,Z1227,Z1227⟩,(R (R Z2319 u46 46) u61 61),Z3778⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5338,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u63 Z1557 63),Z6875,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u52 (R u36 Z2674 36) 52),(R Z4254 u27 27)⟩,⟨⟨(R u65 Z847 65),Z5519,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1827 36),Z7392,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u121 Z2957 121),Z4435⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4923,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1103,(R Z5840 u114 114),Z1103,Z1103⟩,Z2188,Z3545⟩,⟨⟨(R u65 Z415 65),(R Z5159 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1282,Z6638,Z1282,Z1282⟩,(R u63 Z2420 63),Z3876⟩,⟨⟨(R Z651 u109 109),Z5401,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u28 Z1607 28),Z6929,(R u28 Z1607 28),(R u28 Z1607 28)⟩,(R u117 Z2761 117),Z4306⟩,⟨⟨Z902,(R Z5602 u114 114),Z902,Z902⟩,⟨(R u117 Z1903 117),Z7727,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u63 (R u57 Z3030 57) 63),Z4547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4603,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z964,Z5714,Z964,Z964⟩,Z1974,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z292,Z5018,Z292,Z292⟩,⟨(R u71 Z1165 71),Z6014,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2239,Z3665⟩,⟨⟨(R u76 Z480 76),Z5222,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1412 28),Z6773,(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2507,Z4102⟩,⟨⟨(R u7 Z723 7),(R Z5441 u27 27),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1724 36),Z7021,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R Z2876 u103 103) u127 127),(R Z4344 u27 27)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4655,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z997,(R Z5768 u114 114),Z997,Z997⟩,(R (R Z2077 u100 100) u103 103),Z3373⟩,⟨⟨(R u71 Z318 71),Z5075,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1212,Z6214,Z1212,Z1212⟩,(R u76 Z2272 76),Z3733⟩,⟨⟨(R u76 Z526 76),Z5310,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1499 u125 125),Z6852,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2659,Z4183⟩,⟨⟨(R u80 Z800 80),(R (R Z5486 u27 27) u109 109),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z7212,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u57 Z2940 57),Z4387⟩⟩,⟨⟨⟨Z87,Z4702,Z87,Z87⟩,⟨(R u117 Z1067 117),(R Z5805 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2157 u46 46),Z3454⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5113,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1233,Z6522,Z1233,Z1233⟩,(R u126 Z2388 126),Z3823⟩,⟨⟨Z599,Z5347,Z599,Z599⟩,⟨Z1582,Z6896,Z1582,Z1582⟩,(R u52 (R u36 Z2678 36) 52),Z4263⟩,⟨⟨(R u65 Z854 65),Z5549,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1831 36),Z7558,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R u121 Z2964 121) u125 125),(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4937 u27 27),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5854 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2198,Z3566⟩,⟨⟨(R u65 Z427 65),Z5176,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1313,Z6690,Z1313,Z1313⟩,(R (R (R Z2451 u103 103) u109 109) u127 127),Z3880⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z5409,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6965,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R (R u117 Z2769 117) u125 125),(R Z4316 u27 27)⟩,⟨⟨(R Z913 u114 114),(R Z5611 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1928,Z7777,Z1928,Z1928⟩,(R u121 Z3048 121),(R Z4559 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4623 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R Z5732 u114 114),Z969,Z969⟩,(R u7 Z1990 7),Z3317⟩,⟨⟨Z296,(R Z5034 u109 109),Z296,Z296⟩,⟨(R u71 Z1172 71),Z6074,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2243,Z3675⟩,⟨⟨Z484,Z5242,Z484,Z484⟩,⟨Z1447,Z6806,Z1447,Z1447⟩,(R u121 (R u117 Z2550 117) 121),Z4116⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5465 u27 27) u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1743,Z7035,Z1743,Z1743⟩,(R u52 Z2897 52),(R Z4350 u27 27)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4667,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5776 u114 114),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R (R Z2081 u100 100) u103 103),Z3385⟩,⟨⟨(R u71 Z324 71),Z5086,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1219,Z6374,Z1219,Z1219⟩,Z2280,Z3739⟩,⟨⟨Z545,(R Z5318 u27 27),Z545,Z545⟩,⟨(R u62 Z1510 62),Z6860,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2663 u116 116),Z4203⟩,⟨⟨(R u80 Z808 80),(R (R Z5494 u27 27) u114 114),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u36 Z1819 36),Z7287,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u57 Z2947 57),(R Z4400 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4723,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z5820 u109 109),Z1079,Z1079⟩,Z2164,Z3498⟩,⟨⟨(R u71 Z366 71),Z5120,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1268 121),Z6589,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u126 Z2394 126),Z3833⟩,⟨⟨Z620,(R Z5376 u114 114),Z620,Z620⟩,⟨Z1591,Z6916,Z1591,Z1591⟩,(R u52 (R u36 Z2682 36) 52),Z4279⟩,⟨⟨Z875,(R Z5564 u109 109),Z875,Z875⟩,⟨(R u52 (R u36 Z1835 36) 52),Z7615,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,(R u62 (R u57 Z2972 57) 62),Z4459⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4950,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u94 94),Z5954,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2214,Z3585⟩,⟨⟨Z440,Z5184,Z440,Z440⟩,⟨(R Z1339 u94 94),Z6725,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3885⟩,⟨⟨(R u80 Z680 80),(R Z5424 u27 27),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1692 65),Z6976,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u117 Z2806 117) 126),(R Z4327 u27 27)⟩,⟨⟨(R Z938 u27 27),Z5623,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7798,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3071,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4639 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 (R u28 Z979 28) 52),(R Z5741 u114 114),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,Z2030,Z3331⟩,⟨⟨(R u7 Z304 7),(R Z5042 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1193,Z6114,Z1193,Z1193⟩,Z2248,Z3708⟩,⟨⟨Z493,Z5270,Z493,Z493⟩,⟨(R Z1471 u61 61),Z6815,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R Z2585 u54 54),(R Z4132 u27 27)⟩,⟨⟨(R u71 Z749 71),(R Z5470 u27 27),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7142,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2920,(R Z4360 u27 27)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4676 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R (R Z5790 u109 109) u114 114),Z1023,Z1023⟩,(R u57 Z2095 57),Z3424⟩,⟨⟨(R u71 Z330 71),(R Z5092 u27 27),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1223,Z6406,Z1223,Z1223⟩,(R Z2289 u100 100),Z3759⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5322 u27 27),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u62 Z1518 62),Z6866,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u52 Z2668 52),Z4243⟩,⟨⟨(R u1 Z830 1),(R Z5501 u27 27),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1823 36),Z7366,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u121 Z2952 121),Z4416⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4908,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1098 u54 54),(R (R Z5826 u109 109) u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2183,Z3519⟩,⟨⟨(R u71 Z370 71),(R Z5142 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),Z6614,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u63 Z2404 63),Z3868⟩,⟨⟨Z631,(R (R Z5391 u109 109) u114 114),Z631,Z631⟩,⟨(R Z1603 u127 127),Z6924,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u52 (R u36 Z2686 36) 52),(R Z4292 u114 114)⟩,⟨⟨Z891,(R Z5574 u114 114),Z891,Z891⟩,⟨Z1871,Z7670,Z1871,Z1871⟩,Z3018,Z4527⟩⟩,⟨⟨⟨Z263,Z4969,Z263,Z263⟩,⟨(R u7 Z1139 7),Z5978,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2223,Z3595⟩,⟨⟨(R Z462 u12 12),Z5194,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1388 u92 92),Z6752,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u80 Z2484 80),Z4059⟩,⟨⟨(R u80 Z693 80),(R Z5432 u27 27),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1700 65),Z7001,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2818 126),(R Z4332 u27 27)⟩,⟨⟨Z945,Z5636,Z945,Z945⟩,⟨Z1952,Z7812,Z1952,Z1952⟩,(R (R Z3120 u92 92) u128 128),Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4598 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z954,Z5650,Z954,Z954⟩,Z1971,(R u126 Z3207 126)⟩,⟨⟨Z289,Z4989,Z289,Z289⟩,⟨(R u71 Z1158 71),Z6002,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2236,Z3645⟩,⟨⟨Z476,(R Z5209 u27 27),Z476,Z476⟩,⟨(R u28 Z1405 28),Z6766,(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R u80 Z2495 80),Z4086⟩,⟨⟨(R u7 Z719 7),(R (R Z5437 u27 27) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,Z7013,Z1712,Z1712⟩,(R u117 Z2855 117),(R (R Z4340 u27 27) u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4651 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 (R u28 Z988 28) 52),Z5758,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,Z2070,Z3355⟩,⟨⟨(R u7 Z309 7),(R Z5067 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1207,Z6190,Z1207,Z1207⟩,(R u36 Z2259 36),Z3716⟩,⟨⟨(R u76 Z522 76),(R Z5298 u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6848,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2655,Z4170⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5479 u27 27),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u36 Z1773 36),Z7164,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R Z2930 u116 116) u128 128),Z4379⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4686 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1056 117),Z5800,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u121 Z2125 121),Z3446⟩,⟨⟨(R u7 Z338 7),(R Z5099 u27 27),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1228,Z6506,Z1228,Z1228⟩,(R (R Z2320 u46 46) u61 61),Z3780⟩,⟨⟨(R u76 Z587 76),Z5341,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u63 Z1562 63),Z6878,(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u52 Z2675 52),(R Z4255 u27 27)⟩,⟨⟨(R u65 Z849 65),(R Z5536 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z7498,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,(R u121 Z2961 121),(R Z4439 u109 109)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4924,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1105,(R Z5841 u114 114),Z1105,Z1105⟩,Z2189,Z3546⟩,⟨⟨(R u65 Z418 65),Z5163,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z6642,Z1288,Z1288⟩,Z2434,Z3877⟩,⟨⟨Z652,(R Z5403 u114 114),Z652,Z652⟩,⟨(R u28 Z1611 28),Z6931,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u117 Z2764 117),Z4307⟩,⟨⟨Z904,Z5606,Z904,Z904⟩,⟨(R (R Z1919 u103 103) u109 109),Z7769,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,(R u57 Z3032 57),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z966,Z5715,Z966,Z966⟩,Z1975,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z293,Z5019,Z293,Z293⟩,⟨(R u71 Z1167 71),Z6018,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2240,Z3666⟩,⟨⟨(R u76 Z481 76),(R Z5229 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z6775,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,(R u121 (R u117 Z2544 117) 121),Z4103⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5454 u27 27),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u36 Z1726 36),Z7024,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2878,(R (R Z4346 u27 27) u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,Z5771,Z999,Z999⟩,(R (R Z2078 u100 100) u103 103),Z3375⟩,⟨⟨(R u71 Z319 71),Z5077,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1213,Z6218,Z1213,Z1213⟩,Z2274,Z3735⟩,⟨⟨(R u76 Z529 76),(R Z5314 u27 27),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1504 62),Z6856,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2660 u116 116),Z4184⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R Z5488 u27 27) u114 114),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7268,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u57 Z2941 57),(R Z4391 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4703,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,Z5809,Z1070,Z1070⟩,(R Z2159 u46 46),Z3455⟩,⟨⟨(R u71 Z363 71),Z5116,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,Z6570,Z1235,Z1235⟩,(R u126 Z2390 126),Z3824⟩,⟨⟨Z609,Z5350,Z609,Z609⟩,⟨Z1584,Z6905,Z1584,Z1584⟩,(R u52 Z2679 52),Z4271⟩,⟨⟨(R u65 Z856 65),(R Z5553 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z7561,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4448 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4938,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5855 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2207,Z3569⟩,⟨⟨(R u65 Z430 65),(R Z5178 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z6698,Z1322,Z1322⟩,(R (R Z2452 u103 103) u127 127),Z3881⟩,⟨⟨(R Z677 u46 46),Z5410,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1659,Z6968,Z1659,Z1659⟩,(R (R u117 Z2770 117) u125 125),(R Z4318 u27 27)⟩,⟨⟨(R Z914 u114 114),Z5612,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1931,Z7778,Z1931,Z1931⟩,(R u121 Z3058 121),Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4627 u109 109) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,Z5736,Z970,Z970⟩,(R u7 Z1993 7),Z3319⟩,⟨⟨Z297,(R Z5036 u114 114),Z297,Z297⟩,⟨(R u71 Z1174 71),Z6082,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u36 Z2244 36),Z3677⟩,⟨⟨Z485,Z5245,Z485,Z485⟩,⟨Z1461,Z6807,Z1461,Z1461⟩,(R u121 (R u117 Z2551 117) 121),Z4126⟩,⟨⟨(R u71 Z742 71),(R Z5466 u27 27),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,Z7064,Z1756,Z1756⟩,(R (R Z2902 u54 54) u64 64),(R Z4352 u27 27)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4668,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5777 u114 114),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2083,Z3388⟩,⟨⟨(R u71 Z325 71),(R Z5088 u27 27),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1220,Z6382,Z1220,Z1220⟩,(R u76 Z2281 76),Z3741⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z5319 u27 27) u109 109),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u62 Z1513 62),Z6863,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R Z2664 u116 116),(R Z4223 u109 109)⟩,⟨⟨Z811,(R (R Z5496 u27 27) u114 114),Z811,Z811⟩,⟨(R u36 Z1820 36),Z7317,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R (R u57 Z2948 57) u61 61),Z4411⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4724,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z5821 u109 109),Z1082,Z1082⟩,Z2171,Z3501⟩,⟨⟨(R u71 Z367 71),(R Z5121 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1270 121),Z6602,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2396 u109 109),Z3854⟩,⟨⟨Z621,Z5380,Z621,Z621⟩,⟨Z1600,Z6919,Z1600,Z1600⟩,(R u52 (R u36 Z2683 36) 52),(R Z4282 u109 109)⟩,⟨⟨Z877,(R Z5566 u114 114),Z877,Z877⟩,⟨(R u36 Z1836 36),Z7624,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u126 (R u121 Z2992 121) 126),Z4462⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4956 u27 27),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,Z5958,Z1129,Z1129⟩,Z2217,Z3586⟩,⟨⟨Z450,Z5185,Z450,Z450⟩,⟨(R (R Z1340 u92 92) u94 94),Z6728,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3886⟩,⟨⟨(R u80 Z682 80),(R (R Z5425 u27 27) u114 114),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1694 65),Z6979,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u117 Z2807 117) 126),(R Z4328 u27 27)⟩,⟨⟨(R Z941 u27 27),(R (R Z5626 u109 109) u114 114),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7799,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u52 (R u28 Z3080 28) 52),Z4571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4642 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,Z5745,Z982,Z982⟩,(R u36 Z2041 36),Z3335⟩,⟨⟨(R u7 Z305 7),(R Z5044 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1195,Z6126,Z1195,Z1195⟩,(R u36 Z2250 36),Z3710⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5275,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1472 u61 61),Z6822,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2613,Z4150⟩,⟨⟨(R u71 Z751 71),(R Z5471 u27 27),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1762 u100 100) u114 114),Z7146,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R (R Z2925 u116 116) u128 128),(R Z4362 u27 27)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4682 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,(R Z5793 u109 109),Z1025,Z1025⟩,(R u121 Z2112 121),Z3425⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z5093 u27 27),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1224,Z6418,Z1224,Z1224⟩,Z2310,Z3760⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5324 u27 27),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u62 Z1519 62),Z6869,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u52 (R u36 Z2669 36) 52),Z4246⟩,⟨⟨(R u65 Z840 65),(R Z5506 u27 27),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z7367,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R u121 Z2953 121),Z4427⟩⟩,⟨⟨⟨Z141,(R Z4915 u114 114),Z141,Z141⟩,⟨(R Z1100 u54 54),(R Z5830 u109 109),(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2185,Z3531⟩,⟨⟨(R u1 Z389 1),Z5146,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z6618,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u63 Z2407 63),Z3873⟩,⟨⟨(R Z647 u109 109),(R Z5395 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1604 u127 127),Z6925,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u117 Z2755 117),Z4294⟩,⟨⟨Z892,(R Z5575 u114 114),Z892,Z892⟩,⟨Z1873,Z7679,Z1873,Z1873⟩,(R u63 (R u57 Z3019 57) 63),(R Z4531 u114 114)⟩⟩,⟨⟨⟨Z267,(R Z4973 u114 114),Z267,Z267⟩,⟨(R u7 Z1141 7),Z5982,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2224,Z3596⟩,⟨⟨(R u76 Z467 76),Z5195,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1389 u92 92),Z6756,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2485,(R Z4062 u27 27)⟩,⟨⟨Z696,(R Z5433 u27 27),Z696,Z696⟩,⟨(R u65 Z1701 65),Z7002,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2825,(R Z4334 u27 27)⟩,⟨⟨Z947,(R Z5638 u114 114),Z947,Z947⟩,⟨Z1957,Z7823,Z1957,Z1957⟩,(R (R (R Z3123 u92 92) u116 116) u128 128),(R Z4590 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4600 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,Z5708,Z958,Z958⟩,Z1972,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z290,Z5012,Z290,Z290⟩,⟨(R u71 Z1161 71),Z6006,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2237,Z3649⟩,⟨⟨(R u76 Z478 76),(R (R Z5216 u27 27) u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1407 28),Z6767,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R u80 Z2498 80),(R Z4098 u114 114)⟩,⟨⟨(R u7 Z720 7),(R Z5438 u27 27),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1714 36),Z7016,(R u36 Z1714 36),(R u36 Z1714 36)⟩,Z2858,(R Z4342 u27 27)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4652 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z989 52),Z5759,(R u52 Z989 52),(R u52 Z989 52)⟩,Z2072,Z3357⟩,⟨⟨(R u7 Z310 7),Z5071,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1209,Z6202,Z1209,Z1209⟩,Z2269,Z3719⟩,⟨⟨(R u76 Z523 76),(R Z5301 u114 114),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6849,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2657,Z4180⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5481 u27 27) u109 109),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1791,Z7185,Z1791,Z1791⟩,(R u57 Z2936 57),Z4383⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4687 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1058 117),(R Z5802 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2136,Z3451⟩,⟨⟨(R u7 Z340 7),(R Z5100 u27 27),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1231,Z6514,Z1231,Z1231⟩,(R Z2321 u61 61),Z3782⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5345,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1580,Z6893,Z1580,Z1580⟩,(R u52 (R u36 Z2676 36) 52),(R Z4256 u27 27)⟩,⟨⟨(R u65 Z851 65),Z5540,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1829 36),Z7505,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u121 Z2962 121),Z4443⟩⟩,⟨⟨⟨Z194,(R Z4931 u114 114),Z194,Z194⟩,⟨Z1114,Z5845,Z1114,Z1114⟩,Z2194,Z3547⟩,⟨⟨(R u65 Z422 65),(R Z5170 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1291 28),Z6674,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R (R Z2448 u103 103) u109 109) u127 127),Z3878⟩,⟨⟨Z657,(R Z5405 u114 114),Z657,Z657⟩,⟨(R (R Z1630 u16 16) u64 64),Z6952,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R (R u117 Z2766 117) u125 125),Z4308⟩,⟨⟨Z907,Z5608,Z907,Z907⟩,⟨Z1924,Z7771,Z1924,Z1924⟩,(R u121 Z3046 121),Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,Z5718,Z967,Z967⟩,Z1976,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z294,(R Z5023 u114 114),Z294,Z294⟩,⟨(R u71 Z1169 71),Z6026,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2241,Z3668⟩,⟨⟨(R u76 Z482 76),Z5233,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),Z6793,(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,(R u121 Z2547 121),Z4114⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5462 u27 27),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u36 Z1727 36),Z7026,(R u36 Z1727 36),(R u36 Z1727 36)⟩,(R u52 Z2885 52),(R (R Z4347 u27 27) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4665,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1008,Z5772,Z1008,Z1008⟩,(R (R Z2079 u100 100) u103 103),Z3382⟩,⟨⟨(R u71 Z320 71),Z5081,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1215,Z6262,Z1215,Z1215⟩,(R u76 Z2275 76),Z3737⟩,⟨⟨Z535,(R Z5316 u27 27),Z535,Z535⟩,⟨(R u62 Z1507 62),Z6858,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R Z2661 u116 116),(R Z4195 u27 27)⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5491 u27 27),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R (R Z1816 u100 100) u103 103),Z7274,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R u57 Z2945 57),(R Z4398 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4704,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5814,Z1076,Z1076⟩,(R Z2161 u46 46),Z3456⟩,⟨⟨(R u71 Z364 71),Z5117,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),Z6577,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2391 126),Z3829⟩,⟨⟨Z615,Z5371,Z615,Z615⟩,⟨Z1585,Z6908,Z1585,Z1585⟩,(R u52 (R u36 Z2680 36) 52),Z4275⟩,⟨⟨Z859,Z5557,Z859,Z859⟩,⟨(R u36 Z1833 36),Z7608,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u62 (R u57 Z2970 57) 62),Z4450⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4939,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5860 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2210,Z3570⟩,⟨⟨(R u65 Z431 65),(R Z5180 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6714,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R (R (R Z2453 u103 103) u109 109) u127 127),Z3882⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z5415,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u1 Z1672 1),Z6973,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u117 Z2771 117) u125 125),(R Z4319 u27 27)⟩,⟨⟨(R Z915 u114 114),Z5615,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1937,Z7787,Z1937,Z1937⟩,(R u121 Z3059 121),(R Z4567 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4628 u109 109) u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z976,(R Z5738 u114 114),Z976,Z976⟩,(R u7 Z1995 7),Z3322⟩,⟨⟨Z298,Z5037,Z298,Z298⟩,⟨(R u71 Z1175 71),Z6086,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2245,Z3679⟩,⟨⟨Z486,(R Z5262 u114 114),Z486,Z486⟩,⟨(R Z1469 u61 61),Z6809,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u52 Z2563 52),(R Z4130 u27 27)⟩,⟨⟨(R u71 Z745 71),(R (R Z5467 u27 27) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7092,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2908,(R Z4358 u27 27)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4674 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5781,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u57 Z2086 57),Z3412⟩,⟨⟨(R u71 Z327 71),(R Z5089 u27 27),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1221,Z6386,Z1221,Z1221⟩,(R u76 Z2284 76),Z3756⟩,⟨⟨(R u76 Z574 76),(R Z5320 u27 27),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 Z1515 62),Z6864,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2665,Z4227⟩,⟨⟨(R u1 Z823 1),(R (R Z5497 u27 27) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z7328,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R u121 Z2949 121),Z4414⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4905,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R (R Z5823 u109 109) u114 114),Z1088,Z1088⟩,Z2177,Z3503⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5125,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1271 121),Z6606,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2401,Z3861⟩,⟨⟨Z626,(R Z5384 u114 114),Z626,Z626⟩,⟨(R Z1601 u127 127),Z6920,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u52 Z2684 52),(R Z4283 u109 109)⟩,⟨⟨Z879,Z5570,Z879,Z879⟩,⟨(R u52 (R u36 Z1837 36) 52),Z7627,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R u126 (R u121 Z2997 121) 126),Z4515⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4964 u27 27),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z5962,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2220,Z3589⟩,⟨⟨Z458,Z5190,Z458,Z458⟩,⟨Z1378,Z6731,Z1378,Z1378⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z4050⟩,⟨⟨Z687,(R Z5426 u27 27),Z687,Z687⟩,⟨(R u65 Z1695 65),Z6981,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2812 126),(R Z4330 u27 27)⟩,⟨⟨(R Z942 u27 27),(R Z5630 u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7808,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u52 (R u28 Z3091 28) 52),Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4643 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 Z983 52),Z5750,(R u52 Z983 52),(R u52 Z983 52)⟩,(R u36 Z2042 36),Z3341⟩,⟨⟨(R u7 Z306 7),(R Z5045 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1197,Z6138,Z1197,Z1197⟩,(R u36 Z2253 36),Z3712⟩,⟨⟨(R Z515 u12 12),Z5283,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1485,Z6823,Z1485,Z1485⟩,(R u52 Z2623 52),(R Z4158 u109 109)⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5473 u27 27) u109 109),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R Z1763 u114 114),Z7147,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R (R Z2926 u116 116) u128 128),(R Z4363 u27 27)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4683 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1046 u53 53),(R Z5794 u109 109),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u121 Z2117 121),Z3427⟩,⟨⟨Z334,(R Z5095 u27 27),Z334,Z334⟩,⟨Z1225,Z6434,Z1225,Z1225⟩,(R (R Z2316 u46 46) u61 61),Z3762⟩,⟨⟨(R u76 Z581 76),(R Z5325 u27 27),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 Z1520 62),Z6871,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u52 Z2671 52),Z4247⟩,⟨⟨(R u65 Z843 65),Z5511,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1825 36),Z7373,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z2955 121),Z4431⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4919,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1101 u54 54),(R Z5835 u109 109),(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2186,Z3533⟩,⟨⟨(R u1 Z392 1),(R Z5151 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z6626,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u63 Z2413 63),Z3874⟩,⟨⟨(R Z649 u109 109),(R Z5397 u114 114),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1605 u127 127),Z6926,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u117 Z2757 117),Z4295⟩,⟨⟨Z895,Z5579,Z895,Z895⟩,⟨Z1893,Z7682,Z1893,Z1893⟩,(R u57 Z3021 57),Z4535⟩⟩,⟨⟨⟨Z269,Z4977,Z269,Z269⟩,⟨(R u7 Z1143 7),Z5986,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2228,Z3616⟩,⟨⟨(R u76 Z469 76),(R Z5202 u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1390 u92 92),Z6758,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u80 Z2487 80),(R Z4063 u27 27)⟩,⟨⟨(R Z703 u94 94),(R Z5434 u27 27),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1703 65),Z7003,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u63 Z2830 63),(R Z4335 u27 27)⟩,⟨⟨Z948,(R Z5640 u114 114),Z948,Z948⟩,⟨Z1960,Z7827,Z1960,Z1960⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z4591 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22002 ok22002)
