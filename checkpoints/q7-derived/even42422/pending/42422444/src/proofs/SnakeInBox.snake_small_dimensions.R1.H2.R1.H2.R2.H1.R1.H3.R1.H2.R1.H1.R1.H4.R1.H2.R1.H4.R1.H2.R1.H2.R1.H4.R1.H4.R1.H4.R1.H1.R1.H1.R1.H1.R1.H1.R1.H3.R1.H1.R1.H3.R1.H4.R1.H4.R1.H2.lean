import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s25675 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 900814488306286603) (lf 286725) (lf 286725)) (node (lf 10846892702916925472774) (lf 1116987273641558060) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 972891882211819656) (lf 7305649320498383061004) (lf 972891882211819656) (lf 972891882211819656)) (lf 1859763)) (node (node (lf 81000833945388945089052676) (lf 1035937874518523976) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 1035933474257289280) (lf 7449468967) (lf 7449468967)) (node (lf 14564237461) (lf 828750302432985110) (lf 14564237461) (lf 14564237461)) (lf 3211535)) (node (node (lf 85771907383428) (lf 1035913683047612444) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911211163) (lf 74775045931016) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376054815) (lf 7305793446681575456800) (lf 6376054815) (lf 6376054815)) (lf 3178821)) (node (node (lf 4228112407) (lf 1035930175722176552) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 7010510420318724866056) (lf 14161584323) (lf 14161584323)) (node (lf 1071983720075411622) (lf 8191291225207982391364) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3383707))) (node (node (node (lf 1597587) (lf 900822184887795723) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 7379562422871689527354) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947140) (lf 891789699013197836) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2039929)) (node (node (lf 1695889) (lf 139646433067015) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681310224) (lf 1144024264971223112) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511432038939215052822) (lf 972878684648833046) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3473693)) (node (node (lf 1261056276323008520) (lf 9150422815860589019164) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 69823350956091) (lf 7453115184498247565320) (lf 69823350956091) (lf 69823350956091)) (node (lf 6376005665) (lf 1071944679627227168) (lf 6376005665) (lf 6376005665)) (lf 3359067)) (node (node (lf 2214830097) (lf 1117002666804314152) (lf 2214830097) (lf 2214830097)) (node (lf 15369576645) (lf 999900281473581064) (lf 15369576645) (lf 15369576645)) (node (lf 16040878251) (lf 999913473465630800) (lf 16040878251) (lf 16040878251)) (lf 864776899422322716))) (node (node (node (lf 11074183301) (lf 1144016568994218042) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 1035930175722324026) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 7010456383720266088468) (lf 14966989007) (lf 14966989007)) (lf 208915397443676)) (node (node (lf 5435957257) (lf 1117012563415990362) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 125351037157452) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961290) (lf 7453205266386399789082) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3457325)) (node (node (lf 8043618171440365453450) (lf 981870486714155036) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325103) (lf 7969669054559328321544) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 891802893152731172) (lf 15504007331) (lf 15504007331)) (lf 3457381)) (node (node (lf 3422871587) (lf 1117018059967332392) (lf 3422871587) (lf 3422871587)) (node (lf 1646665) (lf 909801898499457032) (lf 1646665) (lf 1646665)) (lf 1958119) (lf 1116978478555529244))) (node (node (node (lf 109960357789828) (lf 1026926274868150283) (lf 109960357789828) (lf 109960357789828)) (node (lf 103915460059301) (lf 9372062984415078187066) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912791167120) (lf 7305658332095684329492) (lf 114912791167120) (lf 114912791167120)) (lf 3162371)) (node (node (lf 1543675923) (lf 1117019160754192486) (lf 1543675923) (lf 1543675923)) (node (lf 1107986675349635222) (lf 1035953265466703958) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1810525) (lf 7231862355198526914592) (lf 1810525) (lf 1810525)) (lf 3506491)) (node (node (lf 103914386186381) (lf 9372062967922403770396) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691389105) (lf 7305631303900850290696) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369535652) (lf 7305703380186586021930) (lf 15369535652) (lf 15369535652)) (lf 3408249)) (node (node (lf 3020234789) (lf 8043645201829859950636) (lf 3020234789) (lf 3020234789)) (node (lf 57729259970569) (lf 7305577262904345001996) (lf 57729259970569) (lf 57729259970569)) (lf 15973613744) (lf 119856096297000)))) (node (node (node (node (lf 1106053) (lf 981879282806915079) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 1035922479141011500) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175256455500754599946) (lf 7305658327697637818380) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8523817079)) (node (node (lf 95118293049477) (lf 1144024265575612488) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 8486484164185122619456) (lf 12819243183) (lf 12819243183)) (node (lf 118761350267028) (lf 7969714098252183502870) (lf 118761350267028) (lf 118761350267028)) (lf 3326223)) (node (node (lf 86871553228934) (lf 7084324429206577840156) (lf 86871553228934) (lf 86871553228934)) (node (lf 846779546229620890) (lf 101164466003980) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140202699612367) (lf 7674737335355692335136) (lf 140202699612367) (lf 140202699612367)) (lf 3342663)) (node (node (lf 12819112095) (lf 105558217064488) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 7674593206973476683784) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 909835983359918150) (lf 66527500755045) (lf 66527500755045)) (lf 3539327))) (node (node (node (lf 872488965) (lf 102263910137914) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 8412580091001303466042) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114897932) (lf 999876090070286348) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 206716307046488)) (node (node (lf 1302663) (lf 125353386082390) (lf 1302663) (lf 1302663)) (node (lf 12953460909) (lf 1117002666804428872) (lf 12953460909) (lf 12953460909)) (node (lf 8120901719) (lf 7674737329858134196246) (lf 8120901719) (lf 8120901719)) (lf 3227941)) (node (node (lf 85232590831888008332066826) (lf 864776896133988380) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893935505438) (lf 7010429355525432049672) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1585318751787155488) (lf 747687705076613156) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3490139)) (node (node (lf 4362346513) (lf 126450682921000) (lf 4362346513) (lf 4362346513)) (node (lf 1026930679425286276) (lf 7453367386077380771848) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15973761194) (lf 900805696709787676))) (node (node (node (lf 73735) (lf 900825483422728203) (lf 73735) (lf 73735)) (node (lf 59926403964941) (lf 1026922976333447226) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040714443) (lf 6272613642368306118676) (lf 16040714443) (lf 16040714443)) (lf 69826438225983)) (node (node (lf 9731940489) (lf 1144034160575987723) (lf 9731940489) (lf 9731940489)) (node (lf 169328146415636) (lf 1026940568519524428) (lf 169328146415636) (lf 169328146415636)) (node (lf 104576584825607806998102042) (lf 6493992588950267789338) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211569)) (node (node (lf 18143888236557) (lf 981870486714236956) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325167) (lf 6125012661583527231496) (lf 17114325167) (lf 17114325167)) (node (lf 59930162520133) (lf 8781650068370359042084) (lf 59930162520133) (lf 59930162520133)) (lf 3228009)) (node (node (lf 11476967587) (lf 1144050653250650152) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 8191327221019652587528) (lf 40136939708425) (lf 40136939708425)) (lf 17114718439) (lf 94560953106443))) (node (node (node (lf 106507) (lf 1035933476740448320) (lf 106507) (lf 106507)) (node (lf 103915728511117) (lf 8412616123096857378880) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839151123) (lf 7453367392674450538516) (lf 5839151123) (lf 5839151123)) (lf 3318163)) (node (node (lf 10403094675) (lf 1144050653250650119) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 1144040757645852758) (lf 16644571321) (lf 16644571321)) (node (lf 761933) (lf 6494001599448057430048) (lf 761933) (lf 761933)) (lf 3277119)) (node (node (lf 8117288054694580748428) (lf 94563100622888) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557105825) (lf 720650714149552136) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731273252903) (lf 936857586492899398) (lf 57731273252903) (lf 57731273252903)) (lf 3506553)) (node (node (lf 6778363941) (lf 9371810775139363586092) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745161) (lf 7231799293808627335180) (lf 57730333745161) (lf 57730333745161)) (lf 974931) (lf 126450682626059)))) (node (node (node (node (lf 1597573) (lf 1035922479140667403) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 8486484153190006341676) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 828755799320117260) (lf 44535388921925) (lf 44535388921925)) (lf 8523800663)) (node (node (lf 139275) (lf 5771984907) (lf 139275) (lf 139275)) (node (lf 16040452267) (lf 9371972915721065496640) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470535) (lf 6493992586751244533782) (lf 52232641470535) (lf 52232641470535)) (lf 3490073)) (node (node (lf 2214780937) (lf 8412490002516081475612) (lf 2214780937) (lf 2214780937)) (node (lf 12685107357) (lf 1071933685383413772) (lf 12685107357) (lf 12685107357)) (node (lf 139652943790238) (lf 7674755349754201849888) (lf 139652943790238) (lf 139652943790238)) (lf 3391821)) (node (node (lf 14966579355) (lf 1035933474257109032) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 6494019600652427411464) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 8781587036667273412678) (lf 66527500754985) (lf 66527500754985)) (lf 136348502523915))) (node (node (node (lf 2483134469) (lf 1026922976333217803) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 8043681238323460374586) (lf 11745468587) (lf 11745468587)) (node (lf 7449747535) (lf 7674521155976508391444) (lf 7449747535) (lf 7449747535)) (lf 136905708208312)) (node (node (lf 1695903) (lf 126453166162006) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 9371927884122838220872) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 936831192845123606) (lf 8120901719) (lf 8120901719)) (lf 3309863)) (node (node (lf 120407060603027) (lf 9371810766343270563868) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405487) (lf 8191020976244990836744) (lf 106115691405487) (lf 106115691405487)) (node (lf 6778806307) (lf 828759099465662500) (lf 6778806307) (lf 6778806307)) (lf 3375457)) (node (node (lf 88521290514576) (lf 126450683002920) (lf 88521290514576) (lf 88521290514576)) (node (lf 56630687883331) (lf 882780300735184904) (lf 56630687883331) (lf 56630687883331)) (lf 7315693613) (lf 981870489734168604))) (node (node (node (lf 1122439) (lf 105562176667712) (lf 1122439) (lf 1122439)) (node (lf 59926403915789) (lf 8412697184591615311930) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 7305631310497920057364) (lf 1712209) (lf 1712209)) (lf 14093884496544365527102)) (node (node (lf 10805715081) (lf 1117018059967332359) (lf 10805715081) (lf 10805715081)) (node (lf 12819308711) (lf 1117018059967332428) (lf 12819308711) (lf 12819308711)) (node (lf 122610245066955) (lf 8781415875692177211418) (lf 122610245066955) (lf 122610245066955)) (lf 3424565)) (node (node (lf 51129505521677) (lf 1144000075715493916) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738356162593) (lf 7674539163777948139528) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134568226422340206628) (lf 999900283486847014) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3285391)) (node (node (lf 12013854883) (lf 8043618180232095678508) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 5682263784414951669772) (lf 57730333745223) (lf 57730333745223)) (lf 17114718383) (lf 105562176487464))) (node (node (node (lf 1155211) (lf 1116998270033264704) (lf 1155211) (lf 1155211)) (node (lf 846771849111306380) (lf 105558888251456) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728707) (lf 891794097059708948) (lf 1728707) (lf 1728707)) (lf 3514795)) (node (node (lf 14161240211) (lf 774704900767809564) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 9371972930014716657754) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832853149) (lf 8191102054232423186464) (lf 14832853149) (lf 14832853149)) (lf 3375425)) (node (node (lf 8117414157133615890572) (lf 1116987273641295912) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305052832) (lf 7010501413119470108680) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 108203214782563847118798918) (lf 114361558171728) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375485)) (node (node (lf 125905692565667) (lf 8412616112101741101100) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614661) (lf 7010456379322219577356) (lf 114912455614661) (lf 114912455614661)) (lf 811091) (lf 136347495235595)))) (node (node (node (node (lf 1204363) (lf 1144008871808172043) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 9371972904725949218860) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551710733) (lf 7305703363693911605260) (lf 59928551710733) (lf 59928551710733)) (lf 2040055)) (node (node (lf 1187979) (lf 125353654517836) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 981894675969966152) (lf 1450033) (lf 1450033)) (node (lf 65427317907479) (lf 738672809240461334) (lf 65427317907479) (lf 65427317907479)) (lf 3293467)) (node (node (lf 5972860937) (lf 837755297698627612) (lf 5972860937) (lf 5972860937)) (node (lf 864795044787617948) (lf 6272523563778688778248) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6376104025) (lf 936836690403262496) (lf 6376104025) (lf 6376104025)) (lf 3178833)) (node (node (lf 1318945) (lf 109956934729768) (lf 1318945) (lf 1318945)) (node (lf 55530505150469) (lf 792708308187611144) (lf 55530505150469) (lf 55530505150469)) (node (lf 57731139051561) (lf 1071965570348154950) (lf 57731139051561) (lf 57731139051561)) (lf 774704900767711243))) (node (node (node (lf 13221568645) (lf 1035930178205564986) (lf 13221568645) (lf 13221568645)) (node (lf 12550791339) (lf 9371846811632964010042) (lf 12550791339) (lf 12550791339)) (node (lf 7449731143) (lf 5903651739295679725588) (lf 7449731143) (lf 7449731143)) (lf 1007675)) (node (node (lf 1140957193) (lf 139647037456470) (lf 1140957193) (lf 1140957193)) (node (lf 1532083) (lf 9150620998433449492552) (lf 1532083) (lf 1532083)) (node (lf 16711885001) (lf 6051252716781923729434) (lf 16711885001) (lf 16711885001)) (lf 3195179)) (node (node (lf 120409073868947) (lf 8486403079600620503068) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575583) (lf 828744803935240200) (lf 12953575583) (lf 12953575583)) (node (lf 15369789635) (lf 792723701350400036) (lf 15369789635) (lf 15369789635)) (lf 3514795)) (node (node (lf 1335331) (lf 1035947767908483112) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 8191246156226359771144) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 69826438291535) (lf 1026906483658555403))) (node (node (node (lf 4899282953) (lf 981890277923356683) (lf 4899282953) (lf 4899282953)) (node (lf 11068532857727317475340) (lf 8486529196882861523002) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436416017) (lf 8191075026037589147668) (lf 5436416017) (lf 5436416017)) (lf 140204243271902)) (node (node (lf 14027071633) (lf 1144039658738401380) (lf 14027071633) (lf 14027071633)) (node (lf 16577405095) (lf 1026940568519524438) (lf 16577405095) (lf 16577405095)) (node (lf 999920078253867210) (lf 936833391868379162) (lf 999920078253867210) (lf 999920078253867210)) (lf 3359035)) (node (node (lf 10478164982626875768844) (lf 8486529180390187106332) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1441187619047604256) (lf 6493974564656153624584) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 125909316706469) (lf 936839988938145830) (lf 125909316706469) (lf 125909316706469)) (lf 3391859)) (node (node (lf 1351717) (lf 9371783753541599313964) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 6272559594774731063308) (lf 57729796874309) (lf 57729796874309)) (lf 16040730801) (lf 109960491499560))) (node (node (node (lf 1155085) (lf 109960223178824) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 1116998268757835840) (lf 3154468903) (lf 3154468903)) (node (lf 14832836819) (lf 8191327227616722354196) (lf 14832836819) (lf 14832836819)) (lf 3178765)) (node (node (lf 237589) (lf 85767007567900) (lf 237589) (lf 237589)) (node (lf 105016045559979) (lf 9150621013826612281444) (lf 105016045559979) (lf 105016045559979)) (node (lf 6376087631) (lf 972878685319921696) (lf 6376087631) (lf 6376087631)) (lf 3522881)) (node (node (lf 6375612447) (lf 102259682132008) (lf 6375612447) (lf 6375612447)) (node (lf 6644359235) (lf 8191093033839028895752) (lf 6644359235) (lf 6644359235)) (node (lf 135805726941351) (lf 891820485338775620) (lf 135805726941351) (lf 135805726941351)) (lf 3473789)) (node (node (lf 125355399856260) (lf 94563771973676) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311039013001) (lf 7010483400919983849484) (lf 119311039013001) (lf 119311039013001)) (lf 2023651) (lf 139647305891880))))) (node (node (node (node (node (lf 548869) (lf 900814492802809900) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 1144008871808434220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972891882211803272) (lf 8191093036038052151308) (lf 972891882211803272) (lf 972891882211803272)) (lf 1728691)) (node (node (lf 81000834017446539126980612) (lf 1035937872303685643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 1116998268757917760) (lf 7449600047) (lf 7449600047)) (node (lf 14832672917) (lf 7010483406417541988374) (lf 14832672917) (lf 14832672917)) (lf 3244303)) (node (node (lf 1237015) (lf 1116978477548240924) (lf 1237015) (lf 1237015)) (node (lf 855787295844221098) (lf 693631316683603980) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8523604047) (lf 7674728328156437577760) (lf 8523604047) (lf 8523604047)) (lf 3162439)) (node (node (lf 6375858207) (lf 1116994970222805032) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 7231871349203642138632) (lf 15235326147) (lf 15235326147)) (node (lf 1108012517094375590) (lf 936856481612562500) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408255))) (node (node (node (lf 1597603) (lf 102259682131975) (lf 1597603) (lf 1597603)) (node (lf 57727649128457) (lf 864793388137316410) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344237589254090412032012) (lf 8781541968785162420236) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1693419988264484952)) (node (node (lf 1302667) (lf 139647037456460) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 981894675970048072) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038389123694614) (lf 999900282413105174) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3490077)) (node (node (lf 1269787) (lf 9371783744745506291740) (lf 1269787) (lf 1269787)) (node (lf 69823350956079) (lf 7674476113383164837896) (lf 69823350956079) (lf 69823350956079)) (node (lf 1585318752055656528) (lf 6494001601647080685604) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3391835)) (node (node (lf 4362346525) (lf 1144024264971190312) (lf 4362346525) (lf 4362346525)) (node (lf 13490495621) (lf 101164197412872) (lf 13490495621) (lf 13490495621)) (node (lf 16040681643) (lf 1071978764487688286) (lf 16040681643) (lf 16040681643)) (lf 864776894657298443))) (node (node (node (lf 13221666949) (lf 1144016568389681163) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 1116994970222952506) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 7453178241490100633620) (lf 16040730831) (lf 16040730831)) (lf 1810621)) (node (node (lf 3288604689) (lf 1117012562409111563) (lf 3288604689) (lf 3288604689)) (node (lf 3422855189) (lf 126450683002956) (lf 3422855189) (lf 3422855189)) (node (lf 104576584825608357357961242) (lf 7674566195271317061658) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3506477)) (node (node (lf 8043618172539877081226) (lf 1026906483658948636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 8191029983444245594120) (lf 12819325087) (lf 12819325087)) (node (lf 1859779) (lf 936838889426518052) (lf 1859779) (lf 1859779)) (lf 3539301)) (node (node (lf 6644097059) (lf 1144039658134208552) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453701) (lf 7969930263337716285448) (lf 44535120453701) (lf 44535120453701)) (lf 2089199) (lf 1116978477548142603))) (node (node (node (lf 109960827576454) (lf 1026926277485690944) (lf 109960827576454) (lf 109960827576454)) (node (lf 95119232770189) (lf 900825483691229248) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 8191102047635353419796) (lf 1728595) (lf 1728595)) (lf 3187075)) (node (node (lf 1812111379) (lf 1144040758250029158) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974287171734) (lf 1117018059967332438) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 761947) (lf 7453223284083444187168) (lf 761947) (lf 761947)) (lf 3522875)) (node (node (lf 121506572230797) (lf 837764092583575592) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691389089) (lf 7674566185375712411656) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892455) (lf 792726999885283370) (lf 1892455) (lf 1892455)) (lf 3424633)) (node (node (lf 55528357437477) (lf 8412580083304722071596) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333810761) (lf 7453151215494289850380) (lf 57730333810761) (lf 57730333810761)) (lf 1704112) (lf 125351036780555)))) (node (node (node (node (lf 1138821) (lf 981879282806915083) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 1116987273641639980) (lf 15503515811) (lf 15503515811)) (node (lf 14698537163) (lf 7453232280287582666764) (lf 14698537163) (lf 14698537163)) (lf 8121147495)) (node (node (lf 702640716170477700) (lf 1144024264971190283) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040468655) (lf 9150566950839874437184) (lf 16040468655) (lf 16040468655)) (node (lf 120960373522580) (lf 8191075027137100775446) (lf 120960373522580) (lf 120960373522580)) (lf 3227927)) (node (node (lf 2214780949) (lf 7379472334386467536924) (lf 2214780949) (lf 2214780949)) (node (lf 855786745484361882) (lf 855760903269236748) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202699612319) (lf 7969885240535582031904) (lf 140202699612319) (lf 140202699612319)) (lf 3424585)) (node (node (lf 14966595743) (lf 105558888153128) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 8191102041038283653128) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 7969930297422576746566) (lf 57731273498697) (lf 57731273498697)) (lf 85770966892555))) (node (node (node (lf 2483101701) (lf 102263641784378) (lf 2483101701) (lf 2483101701)) (node (lf 10994466657705893576714) (lf 9150449853951027707962) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 1071933684510949388) (lf 1695823) (lf 1695823)) (lf 136905775325369)) (node (node (lf 1433735) (lf 125351037157387) (lf 1433735) (lf 1433735)) (node (lf 11879686289) (lf 1144024264971305032) (lf 11879686289) (lf 11879686289)) (node (lf 729175) (lf 8191246163922941165590) (lf 729175) (lf 729175)) (lf 3162407)) (node (node (lf 85232590957989897410068490) (lf 8412580074508629049372) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732696719620923834398) (lf 7305577260705321746440) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1585317652275527712) (lf 6494019616045590200356) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3539291)) (node (node (lf 106113677910173) (lf 136347495530536) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 7674728314962298044424) (lf 1630279) (lf 1630279)) (lf 15973564586) (lf 85767007469579))) (node (node (node (lf 188423) (lf 900825487919087680) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1035930175722405946) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 6493974571253223391252) (lf 14966972615) (lf 14966972615)) (lf 14093884496544902529118)) (node (node (lf 10805715085) (lf 1035953267681312868) (lf 10805715085) (lf 10805715085)) (node (lf 20669825044) (lf 1117012562409111628) (lf 20669825044) (lf 20669825044)) (node (lf 122610379350219) (lf 6272640667264605274138) (lf 122610379350219) (lf 122610379350219)) (lf 3326257)) (node (node (lf 15944730714125) (lf 1026906483659030556) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325151) (lf 7010456377123196321800) (lf 17114325151) (lf 17114325151)) (node (lf 59930430971941) (lf 8191147093527231856678) (lf 59930430971941) (lf 59930430971941)) (lf 3342701)) (node (node (lf 12013838499) (lf 7379535393577343860780) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 972852293282758664) (lf 48933703852103) (lf 48933703852103)) (lf 16040911055) (lf 94567328481320))) (node (node (node (lf 221195) (lf 1116998268757737479) (lf 221195) (lf 221195)) (node (lf 846773498580123812) (lf 8486403099391829803072) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107586627) (lf 7674728321559367811092) (lf 6107586627) (lf 6107586627)) (lf 3326211)) (node (node (lf 14161191059) (lf 1144050653854679160) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1144050653250650198) (lf 1531963) (lf 1531963)) (node (lf 761885) (lf 828753601639006240) (lf 761885) (lf 761885)) (lf 3309887)) (node (node (lf 8117414157133615939732) (lf 981879282806915112) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288670369) (lf 6125057697579801018376) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808365639) (lf 999907981276201030) (lf 61029808365639) (lf 61029808365639)) (lf 3539321)) (node (node (lf 55528357404677) (lf 900814488574951468) (lf 55528357404677) (lf 55528357404677)) (node (lf 99135754527527676485877828) (lf 7453160222693544607756) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 974899) (lf 126453166161960)))) (node (node (node (node (lf 1204359) (lf 1035922481624170540) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 9150566939844758159404) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162635) (lf 7305676342096147333132) (lf 59928820162635) (lf 59928820162635)) (lf 7986798679)) (node (node (lf 385041) (lf 119852807847947) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 9150620994035402981440) (lf 12819226791) (lf 12819226791)) (node (lf 47834326425623) (lf 7010501420816051503126) (lf 47834326425623) (lf 47834326425623)) (lf 3162395)) (node (node (lf 5972959255) (lf 9150359765465805717532) (lf 5972959255) (lf 5972959255)) (node (lf 12953559213) (lf 720658412006014998) (lf 12953559213) (lf 12953559213)) (node (lf 1144036915530023070) (lf 909815092638990368) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3457357)) (node (node (lf 12819095703) (lf 1116998268757737512) (lf 12819095703) (lf 12819095703)) (node (lf 55530236715075) (lf 7010528434717234380808) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731273269289) (lf 972886378143219782) (lf 57731273269289) (lf 57731273269289)) (lf 139647037456395))) (node (node (node (lf 9463472261) (lf 1026922978950807610) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431523) (lf 8412616119798322495546) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 7969669061156398088212) (lf 5302214727) (lf 5302214727)) (lf 16711876792)) (node (node (lf 1695919) (lf 136348502523990) (lf 1695919) (lf 1695919)) (node (lf 483379) (lf 8486529204579442917448) (lf 483379) (lf 483379)) (node (lf 8120901705) (lf 8191327228716233981974) (lf 8120901705) (lf 8120901705)) (lf 3375401)) (node (node (lf 120409073885339) (lf 900805692481929244) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 666607518621007880) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913024067) (lf 7010555471708161441828) (lf 6913024067) (lf 6913024067)) (lf 3408225)) (node (node (lf 105563922088092) (lf 136347495612456) (lf 105563922088092) (lf 105563922088092)) (node (lf 98530627489893313900199942) (lf 7453376393276635529224) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7315497005) (lf 981870486713761803))) (node (node (node (lf 1237127) (lf 105558888153099) (lf 1237127) (lf 1237127)) (node (lf 11068262641749675245580) (lf 8486484160886587736122) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465229) (lf 7453205263087864905748) (lf 5436465229) (lf 5436465229)) (lf 140204310388959)) (node (node (lf 11879456905) (lf 1117018060974129252) (lf 11879456905) (lf 11879456905)) (node (lf 12819308695) (lf 1144039658134208588) (lf 12819308695) (lf 12819308695)) (node (lf 122610245066907) (lf 7674728324857902694426) (lf 122610245066907) (lf 122610245066907)) (lf 3473717)) (node (node (lf 10478164982626875818004) (lf 8412697168098940895260) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1441187619047604256) (lf 693629116385280008) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13134550210374361710628) (lf 7305766428382346068006) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342703)) (node (node (lf 15235080355) (lf 8412553061706957799468) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 5903624713299868942348) (lf 48933166964745) (lf 48933166964745)) (lf 17114718439) (lf 105557411561483))) (node (node (node (lf 1269899) (lf 1144019867529101376) (lf 1269899) (lf 1269899)) (node (lf 846773498580074636) (lf 981890277923455040) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728659) (lf 7674755343157132083220) (lf 1728659) (lf 1728659)) (lf 3383707)) (node (node (lf 1220629) (lf 837755296490520604) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 9150621008329054142554) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810589) (lf 747685506053357600) (lf 1810589) (lf 1810589)) (lf 3408193)) (node (node (lf 2214846491) (lf 1144008871808172072) (lf 2214846491) (lf 2214846491)) (node (lf 869298094524989600) (lf 7231862342004387381256) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 108203214755541699262988326) (lf 999917876880851032) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391869)) (node (node (lf 125905692565637) (lf 8486403088396713525292) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013063) (lf 7453178237092054122508) (lf 119311039013063) (lf 119311039013063)) (lf 811059) (lf 136348770959400)))) (node (node (node (node (lf 1335435) (lf 864793392096739386) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 9150620983040286703660) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 792710507210866700) (lf 59928820162629) (lf 59928820162629)) (lf 17114783975)) (node (node (lf 1187975) (lf 126450682920971) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 1026930672914759752) (lf 35737416605737) (lf 35737416605737)) (node (lf 65426780905495) (lf 828753600967917590) (lf 65426780905495) (lf 65426780905495)) (lf 3375389)) (node (node (lf 5972959241) (lf 837755298369716252) (lf 5972959241) (lf 5972959241)) (node (lf 1564735) (lf 6493884492663606050824) (lf 1564735) (lf 1564735)) (node (lf 6376103969) (lf 8191327234213792120864) (lf 6376103969) (lf 6376103969)) (lf 3342673)) (node (node (lf 2214846493) (lf 981894675969933352) (lf 2214846493) (lf 2214846493)) (node (lf 11953832472922519257092) (lf 891813890416492552) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500509225) (lf 936859780147445834) (lf 66527500509225) (lf 66527500509225)) (lf 837755301658050588))) (node (node (node (lf 10000375941) (lf 1116994971229945914) (lf 10000375941) (lf 10000375941)) (node (lf 12550758563) (lf 102260353368122) (lf 12550758563) (lf 12550758563)) (node (lf 7449862223) (lf 6051225691885624573972) (lf 7449862223) (lf 7449862223)) (lf 1007725)) (node (node (lf 2214731789) (lf 139646433148939) (lf 2214731789) (lf 2214731789)) (node (lf 1466531) (lf 9371981927318366765128) (lf 1466531) (lf 1466531)) (node (lf 16644776136) (lf 6272613645666841002010) (lf 16644776136) (lf 16644776136)) (lf 3260715)) (node (node (lf 6862900449933387776138) (lf 9150485866255372320796) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114341567) (lf 7010438362724686807048) (lf 17114341567) (lf 17114341567)) (node (lf 15369789603) (lf 855785095276511268) (lf 15369789603) (lf 15369789603)) (lf 3539297)) (node (node (lf 2617548835) (lf 1117012562409111592) (lf 2617548835) (lf 2617548835)) (node (lf 1035937878814244998) (lf 891787499989942280) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 69826438291503) (lf 1026906486276390940))) (node (node (node (lf 79791760605864921497911300) (lf 981890281211904064) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532859376786243596) (lf 9150611983537613340730) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396576851988690042896) (lf 720657311219318804) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 140204243271870)) (node (node (lf 14027202705) (lf 1144039659006836836) (lf 14027202705) (lf 14027202705)) (node (lf 855785096216887446) (lf 1035947767908483158) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 999920078253867162) (lf 8191327230915257237530) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391803)) (node (node (lf 88521223397525) (lf 9150611967044938924060) (lf 88521223397525) (lf 88521223397525)) (node (lf 1441187619047604256) (lf 828750301493461000) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369781444) (lf 8191327237512327004198) (lf 15369781444) (lf 15369781444)) (lf 3424627)) (node (node (lf 2751766563) (lf 7379562415175108132908) (lf 2751766563) (lf 2751766563)) (node (lf 44535120437257) (lf 6493920523659648335884) (lf 44535120437257) (lf 44535120437257)) (lf 1949904) (lf 9060401192))) (node (node (node (lf 42333143965709) (lf 109960491614280) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228243499) (lf 1144019866924712000) (lf 4228243499) (lf 4228243499)) (node (lf 14564352197) (lf 6051252714582900473878) (lf 14564352197) (lf 14564352197)) (lf 3195149)) (node (node (lf 172037) (lf 85767678656540) (lf 172037) (lf 172037)) (node (lf 105016045559963) (lf 9371981942711529554020) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523604059) (lf 999900283084193824) (lf 8523604059) (lf 8523604059)) (lf 3547567)) (node (node (lf 2080595991) (lf 102260353220648) (lf 2080595991) (lf 2080595991)) (node (lf 97322144410151951708749891) (lf 738665112659066888) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 135805189808295) (lf 7674755369545411149892) (lf 135805189808295) (lf 135805189808295)) (lf 3506557)) (node (node (lf 1026915284114751620) (lf 981879282807177260) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7969930299079227113608) (lf 7305631306099873546252) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2023635) (lf 837764092583575563))))) (node (node (node (node (node (lf 548899) (lf 94563100622859) (lf 548899) (lf 548899)) (node (lf 10847144904496058220550) (lf 981879282807259180) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663051) (lf 738667311682322444) (lf 1663051) (lf 1663051)) (lf 135255098540210)) (node (node (lf 95117487743109) (lf 1117002667811340360) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702699) (lf 1144019866924793920) (lf 11879702699) (lf 11879702699)) (node (lf 120960776290500) (lf 7305631311597431685142) (lf 120960776290500) (lf 120960776290500)) (lf 3260687)) (node (node (lf 5838659603) (lf 1144000075715117084) (lf 5838659603) (lf 5838659603)) (node (lf 855787295844221082) (lf 720652914447876108) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364451415) (lf 8191237162221244547104) (lf 69825364451415) (lf 69825364451415)) (lf 3227975)) (node (node (lf 10805829787) (lf 1144016568389681192) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 7305658325498614562824) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720617126) (lf 972885278631592004) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3441023))) (node (node (node (lf 7158066364012550996100) (lf 102263641702458) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940892388331913224) (lf 864793388808405050) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 100344827939109294114947084) (lf 909804097522712588) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 206716307161192)) (node (node (lf 1433739) (lf 139646433067019) (lf 1433739) (lf 1433739)) (node (lf 12953460911) (lf 1026930672914841672) (lf 12953460911) (lf 12953460911)) (node (lf 1777753) (lf 7453367393773962166294) (lf 1777753) (lf 1777753)) (lf 3522845)) (node (node (lf 50031738724379) (lf 7379562406379015110684) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956063) (lf 5903624711100845686792) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585318752055656480) (lf 7674593222366639472676) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3440987)) (node (node (lf 270353) (lf 119852807847976) (lf 270353) (lf 270353)) (node (lf 125907571875973) (lf 855758702970912776) (lf 125907571875973) (lf 125907571875973)) (lf 15235375275) (lf 864776899690758172))) (node (node (node (lf 13221798021) (lf 1144016569262653498) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 1144016568389828666) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 6051252713483388846100) (lf 13893198023) (lf 13893198023)) (lf 1802428)) (node (node (lf 5436088337) (lf 1117012563684425818) (lf 5436088337) (lf 5436088337)) (node (lf 20669939748) (lf 136347495612492) (lf 20669939748) (lf 20669939748)) (node (lf 104576584825608357357895706) (lf 8191075029336124031002) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522861)) (node (node (lf 1286173) (lf 1116978477548535836) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 675614717875765256) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 8191327236412815376420) (lf 1859747) (lf 1859747)) (lf 3359079)) (node (node (lf 87650737709102135901454371) (lf 1117019159478976552) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 48933166964805) (lf 8191291192222633558024) (lf 48933166964805) (lf 48933166964805)) (lf 1958095) (lf 1144000076319801372))) (node (node (node (lf 109960827576452) (lf 1035933476472012864) (lf 109960827576452) (lf 109960827576452)) (node (lf 103915728511141) (lf 900825484362317888) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 7674638249566820237332) (lf 6107619411) (lf 6107619411)) (lf 3195139)) (node (node (lf 1812127763) (lf 1144040757645852683) (lf 1812127763) (lf 1812127763)) (node (lf 1107989973884518550) (lf 1144039658134208598) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6241869901) (lf 8191093047033168429088) (lf 6241869901) (lf 6241869901)) (lf 3211583)) (node (node (lf 103914386137229) (lf 864785690750451752) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691323553) (lf 7969714090555602108424) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616135) (lf 891809490222497840) (lf 61029942616135) (lf 61029942616135)) (lf 3449251)) (node (node (lf 2751766533) (lf 8486367059599694495788) (lf 2751766533) (lf 2751766533)) (node (lf 48933703852041) (lf 7674512144379207122956) (lf 48933703852041) (lf 48933703852041)) (lf 1007735) (lf 125353654517800)))) (node (node (node (node (lf 1204357) (lf 1026915279751708683) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 1144008871808516140) (lf 15503581351) (lf 15503581351)) (node (lf 14698504387) (lf 747674510937079820) (lf 14698504387) (lf 14698504387)) (lf 8121147479)) (node (node (lf 774698310208405636) (lf 1144024265844047944) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745452199) (lf 8486529200181396406336) (lf 11745452199) (lf 11745452199)) (node (lf 120960776175764) (lf 720658410730946582) (lf 120960776175764) (lf 120960776175764)) (lf 3408153)) (node (node (lf 1543675913) (lf 774704902915325980) (lf 1543675913) (lf 1543675913)) (node (lf 12953559227) (lf 891789700288266252) (lf 12953559227) (lf 12953559227)) (node (lf 139652943790286) (lf 8191246169420499304480) (lf 139652943790286) (lf 139652943790286)) (lf 3457353)) (node (node (lf 10671579287) (lf 981890277923356712) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 747672311913824264) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498665) (lf 8191291226307494019142) (lf 57731273498665) (lf 57731273498665)) (lf 102263641554955))) (node (node (node (lf 4630585349) (lf 102260353220619) (lf 4630585349) (lf 4630585349)) (node (lf 10994520702000933650442) (lf 900822185156345914) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465223) (lf 6493929535256949604372) (lf 5436465223) (lf 5436465223)) (lf 16712122584)) (node (node (lf 1695879) (lf 126452897726550) (lf 1695879) (lf 1695879)) (node (lf 12953460881) (lf 8412697192288196706376) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882121) (lf 891795196571336726) (lf 66526426882121) (lf 66526426882121)) (lf 3211559)) (node (node (lf 102815008792731) (lf 8486367050803601473564) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732696719070832476190) (lf 7674512142180183867400) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1859683) (lf 7305676355290286866468) (lf 1859683) (lf 1859683)) (lf 3244383)) (node (node (lf 106113677893777) (lf 139646433067048) (lf 106113677893777) (lf 106113677893777)) (node (lf 47833655337027) (lf 7969876220142187741192) (lf 47833655337027) (lf 47833655337027)) (lf 15168258218) (lf 85770967367708))) (node (node (node (lf 319495) (lf 105562176585792) (lf 319495) (lf 319495)) (node (lf 59926672416805) (lf 1116994970223034426) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714439) (lf 828750302298767380) (lf 16040714439) (lf 16040714439)) (lf 14093884496544902529086)) (node (node (lf 11879456909) (lf 1035953265466703883) (lf 11879456909) (lf 11879456909)) (node (lf 12819308723) (lf 1144034160575987788) (lf 12819308723) (lf 12819308723)) (node (lf 121510733439179) (lf 7305676349792728727578) (lf 121510733439179) (lf 121510733439179)) (lf 3375413)) (node (node (lf 51129237069837) (lf 1035913683047989276) (lf 51129237069837) (lf 51129237069837)) (node (lf 9371810785588751483038) (lf 7231817306008113594376) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57731139018789) (lf 792724800862027814) (lf 57731139018789) (lf 57731139018789)) (lf 3211631)) (node (node (lf 15235063971) (lf 837764093791649836) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 999873891047030792) (lf 57729796874311) (lf 57729796874311)) (lf 16040911023) (lf 102258474024971))) (node (node (node (lf 352267) (lf 1116998269764829248) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 9150485886046581620800) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586579) (lf 7674737328758622568468) (lf 6107586579) (lf 6107586579)) (lf 3350935)) (node (node (lf 10403111059) (lf 1144050653250650123) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 8486529214475047567450) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241755165) (lf 7305658338692754096160) (lf 6241755165) (lf 6241755165)) (lf 3326271)) (node (node (lf 8117414157133615939724) (lf 1026915279751708712) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 869299194305118384) (lf 6272631650169745866760) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 56631493189671) (lf 108864000032838) (lf 56631493189671) (lf 56631493189671)) (lf 3187075)) (node (node (lf 6778298373) (lf 900814489246040108) (lf 6778298373) (lf 6778298373)) (node (lf 99135164195684672269221896) (lf 7674521151578461880332) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1007715) (lf 136347495235591)))) (node (node (node (node (lf 1335431) (lf 1116987273641295883) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 9371927868729675431980) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 7453250294686092181516) (lf 44535388921869) (lf 44535388921869)) (lf 17114800375)) (node (node (lf 385035) (lf 119856096297036) (lf 385035) (lf 385035)) (node (lf 16040452263) (lf 9372062987713613070400) (lf 16040452263) (lf 16040452263)) (node (lf 65427317907527) (lf 7231862349700968775702) (lf 65427317907527) (lf 65427317907527)) (lf 3195163)) (node (node (lf 5972877321) (lf 7084387479601361141788) (lf 5972877321) (lf 5972877321)) (node (lf 12953559197) (lf 6051162634893771505672) (lf 12953559197) (lf 12953559197)) (node (lf 139652943691934) (lf 7969930276531855818784) (lf 139652943691934) (lf 139652943691934)) (lf 3490125)) (node (node (lf 14966579351) (lf 1144019866924613672) (lf 14966579351) (lf 14966579351)) (node (lf 55530505150531) (lf 7010555456314998652936) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500738633) (lf 999907975907491910) (lf 66527500738633) (lf 66527500738633)) (lf 85770966990876))) (node (node (node (lf 10000343173) (lf 1035930177937129530) (lf 10000343173) (lf 10000343173)) (node (lf 11611234467) (lf 8486403096093294919738) (lf 11611234467) (lf 11611234467)) (node (lf 7449731147) (lf 8191029990041315360788) (lf 7449731147) (lf 7449731147)) (lf 1040507)) (node (node (lf 7600842271574581133446) (lf 136347495612427) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 417827) (lf 9150611991234194735176) (lf 417827) (lf 417827)) (node (lf 729161) (lf 972859989864153110) (lf 729161) (lf 729161)) (lf 3408169)) (node (node (lf 120407194820755) (lf 900805693153017884) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200686117051) (lf 5903633718300100444168) (lf 140200686117051) (lf 140200686117051)) (node (lf 15504023779) (lf 7305703376888051138596) (lf 15504023779) (lf 15504023779)) (lf 3440993)) (node (node (lf 105563922088080) (lf 139646433148968) (lf 105563922088080) (lf 105563922088080)) (node (lf 98531217785703672605851654) (lf 7674737322161552801800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1639370194458083372) (lf 1026906483658555399))) (node (node (node (lf 1368199) (lf 105562445103168) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786292772) (lf 9150566947541339553850) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436448841) (lf 7674566191972782178324) (lf 5436448841) (lf 5436448841)) (lf 140204310257855)) (node (node (lf 14026940553) (lf 1117018059967332363) (lf 14026940553) (lf 14026940553)) (node (lf 16577454265) (lf 1117019159478976588) (lf 16577454265) (lf 16577454265)) (node (lf 122610245001371) (lf 882790196339834906) (lf 122610245001371) (lf 122610245001371)) (lf 3506485)) (node (node (lf 10478164982626875817996) (lf 9150566931048665137180) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 175926223028272) (lf 6051252706886319079432) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134568224772871192612) (lf 855775195645329446) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3482023)) (node (node (lf 12013887651) (lf 8486340038001930223660) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 6051198665889813790732) (lf 57729259986953) (lf 57729259986953)) (lf 16040911055) (lf 105562444922920))) (node (node (node (lf 1400971) (lf 1144019866924613643) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 1026926274868248640) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 7969930269934786052116) (lf 14698569923) (lf 14698569923)) (lf 3178761)) (node (node (lf 172051) (lf 864776894657396764) (lf 172051) (lf 172051)) (node (lf 11585104751532957843482) (lf 9371981937213971415130) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826911) (lf 7305676353091263610912) (lf 1826911) (lf 1826911)) (lf 3440961)) (node (node (lf 2214846487) (lf 864793387331960872) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 7305649318299359805448) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 891817186803892286) (lf 131407143526567) (lf 131407143526567)) (lf 3416479)) (node (node (lf 94569074278532) (lf 9150485875051465343020) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311039013061) (lf 693631315408535564) (lf 119311039013061) (lf 119311039013061)) (lf 679987) (lf 139647037456424)))) (node (node (node (node (lf 1597579) (lf 864793387331960843) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 9371981911925203976236) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 101164465848332) (lf 44535388872717) (lf 44535388872717)) (lf 2089207)) (node (node (lf 1302673) (lf 136348502523980) (lf 1302673) (lf 1302673)) (node (lf 35737416605713) (lf 1035937872303718472) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511432038939215151174) (lf 8191102048734865047574) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3391773)) (node (node (lf 1261056276323024916) (lf 8043618171436002656284) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 35738356244527) (lf 7010393326728413020168) (lf 35738356244527) (lf 35738356244527)) (node (lf 6376071249) (lf 972865487422292000) (lf 6376071249) (lf 6376071249)) (lf 3359063)) (node (node (lf 4362346525) (lf 1026930672914726952) (lf 4362346525) (lf 4362346525)) (node (lf 13490495683) (lf 936849886690279432) (lf 13490495683) (lf 13490495683)) (node (lf 13282196222757367775272) (lf 999910174930747466) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 837755296490422283))) (node (node (node (lf 11074117765) (lf 1116994970222805003) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 981886979388571706) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 6125012668180596998164) (lf 14027448523) (lf 14027448523)) (lf 1007709)) (node (node (lf 3288473613) (lf 1026940568519524363) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 9372062992111659581512) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 7010483408616565243930) (lf 1794139) (lf 1794139)) (lf 3391789)) (node (node (lf 8043492070650799079562) (lf 9371846795140289593372) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200686117039) (lf 7305586267904576503816) (lf 140200686117039) (lf 140200686117039)) (node (lf 1892579) (lf 8191210142822503530532) (lf 1892579) (lf 1892579)) (lf 3391845)) (node (node (lf 2885984291) (lf 1144034160575987752) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177416278150) (lf 8781541966586139164680) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1648378493358686254) (lf 1035913685262712860))) (node (node (node (lf 79174032212100) (lf 1026926274868150279) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292645) (lf 9371972912422530613306) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448521) (lf 7010501419716539875348) (lf 14027448521) (lf 14027448521)) (lf 140204243140798)) (node (node (lf 7674638256168252833928) (lf 1117019160485757030) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989974287270054) (lf 1117012562409111638) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 999920078253801626) (lf 6125057710773940551712) (lf 999920078253801626) (lf 999920078253801626)) (lf 3440955)) (node (node (lf 86322065875085) (lf 9371972895929856196636) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926222913568) (lf 7010483398720960593928) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369781412) (lf 999890383721447462) (lf 15369781412) (lf 15369781412)) (lf 3252619)) (node (node (lf 55528357404707) (lf 864785691555921964) (lf 55528357404707) (lf 55528357404707)) (node (lf 57730333745221) (lf 7010429357724455305228) (lf 57730333745221) (lf 57730333745221)) (lf 1949872) (lf 5771689995))) (node (node (node (lf 42334217805837) (lf 981894679258415176) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 981890277923536960) (lf 7449468971) (lf 7449468971)) (node (lf 14564352149) (lf 6125039690877872898070) (lf 14564352149) (lf 14564352149)) (lf 3326221)) (node (node (lf 10537312403) (lf 981870486713860124) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648923) (lf 9372063007504822370404) (lf 103916399648923) (lf 103916399648923)) (node (lf 6376054863) (lf 101165808025632) (lf 6376054863) (lf 6376054863)) (lf 3359043)) (node (node (lf 4228112411) (lf 981886979388424232) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 6272640657369000624136) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846534) (lf 909834883848290372) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539325)) (node (node (lf 125355869642884) (lf 1026915279751970860) (lf 125355869642884) (lf 125355869642884)) (node (lf 936859236700815496) (lf 7453205258689818394636) (lf 936859236700815496) (lf 936859236700815496)) (lf 2023603) (lf 864785690750451723))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94563771711499) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794660253702) (lf 1026915279752052780) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 50033081294923) (lf 6272640659568023879692) (lf 50033081294923) (lf 50033081294923)) (lf 2023543)) (node (node (lf 95118293082253) (lf 1144024264971190279) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 8412697187890150195264) (lf 11879702695) (lf 11879702695)) (node (lf 120960776290452) (lf 7674566193072293806102) (lf 120960776290452) (lf 120960776290452)) (lf 3293455)) (node (node (lf 10256777031044682629126) (lf 6862963500321660567580) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844155546) (lf 765688910721662988) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 105785658223678075989245982) (lf 882793494874718240) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3293511)) (node (node (lf 10805829783) (lf 900825483422728232) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 7453232278088559411208) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 999906876395864132) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506559))) (node (node (node (lf 1089541) (lf 102259682131979) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 8043645209526441345082) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 972854492306014220) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 206716307161176)) (node (node (lf 1695883) (lf 119855827861590) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 1035937872303800392) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973401673) (lf 7674728322658879438870) (lf 5973401673) (lf 5973401673)) (lf 3359011)) (node (node (lf 85231410240267290920763402) (lf 864776895462899740) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705567) (lf 828743704423596040) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585318752055590944) (lf 8191102056431446442020) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3473755)) (node (node (lf 532513) (lf 125351037075496) (lf 532513) (lf 532513)) (node (lf 15369543813) (lf 7305793433487435923464) (lf 15369543813) (lf 15369543813)) (lf 15973761226) (lf 900805692213133323))) (node (node (node (lf 1105927) (lf 900825487650652224) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 981886979388653626) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972619) (lf 6125039689778361270292) (lf 14966972619) (lf 14966972619)) (lf 2089087)) (node (node (lf 5436219409) (lf 1144034161180262490) (lf 5436219409) (lf 5436219409)) (node (lf 20669939732) (lf 139646433149004) (lf 20669939732) (lf 20669939732)) (node (lf 104576584816600607743361050) (lf 720660609754202138) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178801)) (node (node (lf 18143888236565) (lf 1144000075715411996) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866527) (lf 6051225685288554807304) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 999889284209819684) (lf 1876069) (lf 1876069)) (lf 3457383)) (node (node (lf 11208532131) (lf 1144040757645852712) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 936823496263729160) (lf 57729259987013) (lf 57729259987013)) (lf 1958063) (lf 1144000075715018763))) (node (node (node (lf 1138699) (lf 1035933474257109003) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 8043681241621995257920) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 972878684514615316) (lf 5839151171) (lf 5839151171)) (lf 3227907)) (node (node (lf 10134659219) (lf 1144040758518464614) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 1117019159478976598) (lf 16711688377) (lf 16711688377)) (node (lf 6241869853) (lf 738678306798600224) (lf 6241869853) (lf 6241869853)) (lf 3244351)) (node (node (lf 6936696433977169445004) (lf 900814488306286632) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557171377) (lf 8191075019440519381000) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029942616103) (lf 8191327243009885143088) (lf 61029942616103) (lf 61029942616103)) (lf 3473785)) (node (node (lf 6778331173) (lf 9150449846254446313516) (lf 6778331173) (lf 6778331173)) (node (lf 57729796874249) (lf 5903633720499123699724) (lf 57729796874249) (lf 57729796874249)) (lf 974947) (lf 126452897726504)))) (node (node (node (node (lf 1335429) (lf 1026915282369413164) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 8412697176895033917484) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 8781397853597086302220) (lf 981897982089117834) (lf 981897982089117834)) (lf 8523800679)) (node (node (lf 774704907278172292) (lf 9060401228) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819226795) (lf 9150611986836148224064) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 8781370837496880168982) (lf 48934106488855) (lf 48934106488855)) (lf 3424537)) (node (node (lf 5972877333) (lf 8043555121041219354652) (lf 5972877333) (lf 5972877333)) (node (lf 12685107373) (lf 999876091345354764) (lf 12685107373) (lf 12685107373)) (node (lf 122610177917086) (lf 891800694129475616) (lf 122610177917086) (lf 122610177917086)) (lf 3342667)) (node (node (lf 12819095707) (lf 1026926274868150312) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 8781397851398063046664) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755017) (lf 936857581124190278) (lf 66527500755017) (lf 66527500755017)) (lf 105562176487435))) (node (node (node (lf 1409392645) (lf 981886979388424203) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 900822185827434554) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 828744804740546580) (lf 6376005711) (lf 6376005711)) (lf 16712122552)) (node (node (lf 1433759) (lf 126450683002891) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 9150566955237920948296) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973401673) (lf 7674755344256643710998) (lf 5973401673) (lf 5973401673)) (lf 3227943)) (node (node (lf 102814874558611) (lf 9150449837458353291292) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575611) (lf 7969660047360073564168) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 765702103586127908) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 864779649745649808) (lf 125351037157416) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56630687899719) (lf 8191237149027105013768) (lf 56630687899719) (lf 56630687899719)) (lf 7315693645) (lf 85767678558219))) (node (node (node (lf 581639) (lf 105558217064459) (lf 581639) (lf 581639)) (node (lf 59926672416781) (lf 1144016568389910586) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040845519) (lf 7010483405318030360596) (lf 16040845519) (lf 16040845519)) (lf 14093884496544902398014)) (node (node (lf 14026940557) (lf 1035953267949748324) (lf 14026940557) (lf 14026940557)) (node (lf 12416606375) (lf 1035953265466703948) (lf 12416606375) (lf 12416606375)) (node (lf 121510733373595) (lf 7453250302382673575962) (lf 121510733373595) (lf 121510733373595)) (lf 3391797)) (node (node (lf 18143888187405) (lf 1116978477548617756) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 7305604282303086018568) (lf 1581121) (lf 1581121)) (node (lf 13134568226422340206660) (lf 891813892429758502) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3260783)) (node (node (lf 11476983971) (lf 837764094462738476) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 1071931485487693832) (lf 44535120453641) (lf 44535120453641)) (lf 17114718415) (lf 102263909990440))) (node (node (node (lf 614411) (lf 1116998268757737483) (lf 614411) (lf 614411)) (node (lf 846773498580123788) (lf 9371846814931498893376) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1794259) (lf 8191246162823429537812) (lf 1794259) (lf 1794259)) (lf 3449251)) (node (node (lf 12013756563) (lf 1144050654123114616) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 9150612001129799385178) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810651) (lf 7674593220167616217120) (lf 1810651) (lf 1810651)) (lf 3350935)) (node (node (lf 8117414155484147122316) (lf 1035922479140667432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118368) (lf 6493992579054663139336) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029808136231) (lf 999913478834339920) (lf 61029808136231) (lf 61029808136231)) (lf 3219847)) (node (node (lf 88255274378863047984037892) (lf 8043681230626878980140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485877768) (lf 6272586616372495335436) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1007667) (lf 136348502523944)))) (node (node (node (node (lf 1597575) (lf 1144008872412823596) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 9150611975841031946284) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 765688909446594572) (lf 42336231399437) (lf 42336231399437)) (lf 16712130791)) (node (node (lf 81605370723245044590002182) (lf 125351037075467) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 109956934762568) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 8191093041535610290198) (lf 52232641372183) (lf 52232641372183)) (lf 3277083)) (node (node (lf 2214764553) (lf 7379535384781250838556) (lf 2214764553) (lf 2214764553)) (node (lf 12684992669) (lf 6124949611188743929864) (lf 12684992669) (lf 12684992669)) (node (lf 1144036915530023070) (lf 8191291205416773091360) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3539277)) (node (node (lf 14966841503) (lf 109956263641128) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 8191147077034557440008) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738601) (lf 8781650087062056714310) (lf 66527500738601) (lf 66527500738601)) (lf 85771235426332))) (node (node (node (lf 11074084997) (lf 1035930175722176523) (lf 11074084997) (lf 11074084997)) (node (lf 12550774955) (lf 9150485882748046737466) (lf 12550774955) (lf 12550774955)) (node (lf 6375989319) (lf 675621314945531924) (lf 6375989319) (lf 6375989319)) (lf 1007707)) (node (node (lf 1187857) (lf 136348770959446) (lf 1187857) (lf 1187857)) (node (lf 417811) (lf 9371972920119112007752) (lf 417811) (lf 417811)) (node (lf 991321) (lf 999881587628425238) (lf 991321) (lf 991321)) (lf 3457321)) (node (node (lf 120409073901723) (lf 8412616103305648078876) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575599) (lf 6124994647185017716744) (lf 12953575599) (lf 12953575599)) (node (lf 1876195) (lf 7453277329477995986980) (lf 1876195) (lf 1876195)) (lf 3490145)) (node (node (lf 105563922071696) (lf 1026940568519524392) (lf 105563922071696) (lf 105563922071696)) (node (lf 927851487757353094) (lf 7969885227341442498568) (lf 927851487757353094) (lf 927851487757353094)) (lf 1957999) (lf 1026906486007955484))) (node (node (node (lf 1630343) (lf 981890280943468608) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292748) (lf 9371927876426256826426) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436448785) (lf 7969714097152671875092) (lf 5436448785) (lf 5436448785)) (lf 140203773386943)) (node (node (lf 11879587985) (lf 1117018061242564708) (lf 11879587985) (lf 11879587985)) (node (lf 12416508055) (lf 1144050653250650188) (lf 12416508055) (lf 12416508055)) (node (lf 120410684874907) (lf 891797395594592282) (lf 120410684874907) (lf 120410684874907)) (lf 3522869)) (node (node (lf 10478164980977407000588) (lf 9371927859933582409756) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028256) (lf 6125039683181291503624) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134568226422339960868) (lf 8191246172719034187814) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3359091)) (node (node (lf 15235113123) (lf 9150422824656682041388) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 6124985642184786214924) (lf 48933703852101) (lf 48933703852101)) (lf 17114718415) (lf 109960223064104))) (node (node (node (lf 1663115) (lf 109956263641095) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 1035933474257207360) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 936830093333495828) (lf 14698569875) (lf 14698569875)) (lf 3211529)) (node (node (lf 1946329107) (lf 900805692213231644) (lf 1946329107) (lf 1946329107)) (node (lf 11585104749883086422042) (lf 9372063002007264231514) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6376087639) (lf 792721502327144480) (lf 6376087639) (lf 6376087639)) (lf 3506497)) (node (node (lf 4228128799) (lf 900822184887795752) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 7674584199774221926408) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 7674737355146901635140) (lf 127008828350631) (lf 127008828350631)) (lf 3441021)) (node (node (lf 125355869642914) (lf 9371846803936382615596) (lf 125355869642914) (lf 125355869642914)) (node (lf 119310502109321) (lf 6272613637970259607564) (lf 119310502109321) (lf 119310502109321)) (lf 13651140118577370775602) (lf 139646432772107)))) (node (node (node (node (lf 1335443) (lf 864793392365174842) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 9372062976718496792620) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162573) (lf 7453376395475658784780) (lf 59928820162573) (lf 59928820162573)) (lf 2023655)) (node (node (lf 1433745) (lf 136347495530507) (lf 1433745) (lf 1433745)) (node (lf 11215841098488869093392) (lf 1117002666804346952) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151126) (lf 8191147084731138834454) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3440925)) (node (node (lf 1261056276323024904) (lf 8412553052910864777244) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 35738356244511) (lf 7231754255613330292744) (lf 35738356244511) (lf 35738356244511)) (node (lf 6376071201) (lf 999887085186564128) (lf 6376071201) (lf 6376071201)) (lf 3424599)) (node (node (lf 270365) (lf 1035937872303685672) (lf 270365) (lf 270365)) (node (lf 15369543875) (lf 972878683709308936) (lf 15369543875) (lf 15369543875)) (node (lf 16040878283) (lf 972891875701358672) (lf 16040878283) (lf 16040878283)) (lf 837755301926486044))) (node (node (node (lf 13221601413) (lf 1116994971498381370) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1026922976333365306) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 6272586620770541846548) (lf 14027448519) (lf 14027448519)) (lf 893021)) (node (node (lf 3288473609) (lf 1035947767908483083) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 119852807929932) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 7305631313796454940698) (lf 52232909840411) (lf 52232909840411)) (lf 3440941)) (node (node (lf 8043618172539944263818) (lf 85767678951452) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200686117023) (lf 7674521149379438624776) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504007363) (lf 8191246171619522560036) (lf 15504007363) (lf 15504007363)) (lf 3424613)) (node (node (lf 2886000675) (lf 1035953265466703912) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 7674755336560062316552) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1648386740299874350) (lf 1035913683047514123))) (node (node (node (lf 900799099506311300) (lf 1026926277217255488) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511147) (lf 9150620990736868098106) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027399313) (lf 8191093040436098662420) (lf 14027399313) (lf 14027399313)) (lf 140203706269886)) (node (node (lf 1204243) (lf 1117019159478976523) (lf 1204243) (lf 1204243)) (node (lf 1107989974287270038) (lf 1144034160575987798) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 990912328639266970) (lf 7010501426313609642016) (lf 990912328639266970) (lf 990912328639266970)) (lf 3473723)) (node (node (lf 103914386186389) (lf 9150620974244193681436) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421881) (lf 7231844327605877866504) (lf 106115691421881) (lf 106115691421881)) (node (lf 125909249589412) (lf 8781650069469870669862) (lf 125909249589412) (lf 125909249589412)) (lf 3375481)) (node (node (lf 6778298403) (lf 864785692227010604) (lf 6778298403) (lf 6778298403)) (node (lf 48933166948361) (lf 7231790286609372577804) (lf 48933166948361) (lf 48933166948361)) (lf 15973613744) (lf 119852807553035))) (node (node (node (lf 80999653353768227677749252) (lf 1026930675263766600) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 1026926274868330560) (lf 4228243495) (lf 4228243495)) (node (lf 14832836805) (lf 6493974572352735019030) (lf 14832836805) (lf 14832836805)) (lf 3162383)) (node (node (lf 10537312389) (lf 1026906483658653724) (lf 10537312389) (lf 10537312389)) (node (lf 103916399583387) (lf 9372063008604333998182) (lf 103916399583387) (lf 103916399583387)) (node (lf 8523604055) (lf 8191210140623480274976) (lf 8523604055) (lf 8523604055)) (lf 3457347)) (node (node (lf 6375596059) (lf 1026922976333217832) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 6494001586253917896712) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846502) (lf 7969930296323065118788) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359103)) (node (node (lf 56627600613411) (lf 1035922479140929580) (lf 56627600613411) (lf 56627600613411)) (node (lf 972888033719779464) (lf 6493992581253686394892) (lf 972888033719779464) (lf 972888033719779464)) (lf 1859795) (lf 900814492534374444))))))
set_option maxRecDepth 524288 in
private def p25675 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c463ba87108d7b1dd435e469d8eea1a72333c75d0ccd1ce63ae87488d531d7435446fb8eda1d62330c76d0cc11be637d86f88dc71bec37146d78df61b5a362c6fb0d891a9637d86a48e6f1ce439b47298e721ca238ac7390e291a8e39c86a286f71d541bd47458eaa1d1a389c7550e251c363aa870c8e831d543a045f78f0217da335c7810cd507163c081c48ddf1e043a245b58dde16d23a9c6ef0ea51c6e377871a8ccb1dbc33246418efa19023a5c77b0c811bfe3b986408dfb1de432046a78eee19022fbc7570bed16d63a585b486f71bfc1bd466b8dfa0dea0e2c6a70389001e33580068ccf199c00346658cca001a330c661000d06fe02681be9ceb18dc73a464f8c6a193a6efc6171c6d11b603a846c881f01dc207408f80e2023a107c055041d08f603a823c9b8b01d46e243b980ae0ee2031c05100c50426029810880bf014402f413d80e604f209dc0730275050603981408777015c1dd43bd80ae0ef26e8c6170c59314e1c28dde97fb00dc6e846c18a86009234bc7550d8105a6189826a82cf05a43218166845b08b40a4814717c508b65fe814b18a5049e036817d05de08b409343bf80ae0efa116c69704591cbe18783068d77170c32f46978d761a5a375c72f0dd51c6627f8a048e1f1bbc38746938eda1a4a35cc6b904591a1622085de812f1a1404b405d8066014402e470381b6110405a40658072019233fc7030ce909e604b87190cfd081e1038096837f09e40df4e8d80ea0a1405a4e8b855602d2727c17d00d603947274e898052020a722ce45012d1a2634480969d0f192419647598cfe025a3a8c7750eb217da334c04102010d46154837085430d4415042078cd2081a195c64906551ba63a886e88d03001c04b86810cc93a16029819502113a060be806b1d013a0e0e4826e8e131bbc3844e818652049c375872f0d3139fe7328e7d9c5a396a73dc1c903e939e614585da9cef39b41ae422985de08a273ac4e308ca13dc2614e7385360d72738c32106a91b6e3ba86da8d771d4435d4e6f9cca0acc7174dfb80a200d46fd43b780ae10fc1be83b684cf033413382ae9cdb1d8c37a4e6b8c4a39a632087610eea1dca35bc7550d6d399e70085249ccb18243124e638f061c8e3ba87229cc316dc2ee4e5f8a4a397670086268ec71d943b146878d0e025a711c2b3058d1b661aa8e230db1193e30884ff0c9d396e15982c48eff1e043bf8e309cb3110c05a4e558566395272bc22b0d73025c34086b88d5f1d743574e4f8096025c72781069cab0b140e982f29c9b1e0436c46c9858a38b4312408d80e2023233dc6c90cf5390e35c86c98d920a7a383c76f0cf51ac6721829e8d5719cc32746798ce638c2336c76f0d7119a672686ae810305cc0a48097010219fc3b686788cc71c2404b866d0d11000e35586b10cc619a433a870700051a0e34180968007000c02d47058eba1c12364c76f0d91394e03b8e51887a02d2345c75d0d15393e3458e4d8eba1a0a001c0030769392e3a88696811701c40454e498eda1aaa34ac76f0d291c0e3b687028d031dbc3404e459c8a1a1a09fc073027d391e04e82ae80bb032402e4e45840207f633486b083ef07dc00781fc87ef0fdc03041bf837e0802721c0970d8e1db433f406180a20182720c60d141938fe6db86229c7b015c1be83ba9c77004401181f48ce71dfc33987718ee219020a1c073028536e63048db89c7302c41a64e158b92196a0e9ce150db107460e881d30c0938de25c862c9c6b13ac0cf85249c6704940a94e318c123862706ce0d0db138be1638e2d8ec21b3e3ba86ce8cdf1d8c33786f506a938ae14c83548e33198c38c845a9c531864173862e9c4f184c1d7849c9c4b11442ef4e1d81661452293c6410a4e38743b946318c320b9c31846718e6e19c437b83569c4719cc3784e218de2387e0d383569c3b1dd43994e1b83460d5a70cc6350c9d1b4636883570cde1bd270bc77f1c2b1e043664e13858e378e3208de30da11d6e3ad85f68e431c843c0869a9c23185432d46918ce21a42707c7810e4138363c0875e9c17035c157471d8f021c72704c69f1c0f1d943684e05855a0a9405a4701862a1912236c28f04790e6e236839b000e1c043b686609c07148c700c7630eca1cd26ffc1cb03920c226fec335060937ee069805c9bf30c4c18689cc9b9f0e146e74df79bee2f0c1e68bb69bef37ac5e383d1176937d6080801f03f137ce18783089be30274050850e9bdf0c4c3224ded814202c40d84deb87c60f2c5dd4de980ae0eda6f3c5571bcb190439f8de38eca1dda6f0c1cb039a18126efc057088a0eda6eec6150a19376e2ed85e30516376622780b49bab11046ea4dd798f230d42478c6e9bab062c2874dd389f6149a0dbc05100b906ce0db809d0365374602880d300bd373e03b8445081d373603b837f1b99144621f805707e20df41dc450d8a2202c42864dcd887a103a6e5c64106aa1dcc3ba86f29b930c5c3224dc78982190439087810ee137160e7823c9b8718942a887610e7b1dd439e4dc18c6e13942d98dbf84aa36f632086c10eaa1de26ddc4e3098536e6312864d1b6f1d7c6dac7810efd36ce30684b10c4d36c62cd84b30c5136be2388473004936b62f582c49b57138c31b84f708ca13026d4c4a708aa0faa6d3c4a9096629926d2ca83094e29b21f5c3af07d5) (q (ReplayFast.packedGroup 6 0x1cdc3c348af8c3218ba3dfc31b0c9d108e77584230f7e3a4c472806b00d23c8425288af09fe067c71a8155117f1a7439948678a6e3c9a211c4231e411fa62ff855a88471fa445f842311be3a4c472806b00de12947718867062a138c27d8f230e521c8c3c387330a4a0664457864f06360b9c1b74ee39d262394252806b00de138c27d8f230e461ccc0d38524906f11bc24247e98fd2204627886448fd301ac034806d062e0c44408883705660bdc36f86971dc61fa279dc38507713ce63518ee69e4b18d437e4f218846237c780c6190c59397627d88cd89c6149244dc4ef08de121a211c4230ec23ce2211c423119a3c047758e9311ca18d437f44c98a0a1322441c46f09150bd619082f488473ce43b087230e22397474988e500d601bc0348eeb1e423c8c45f84ef09160e441d08883113611542114ee589fe12a42924e5d9cba3b9479d88bf08de397427080f31d2623943048f37106e0c4409984db09ea22bc6d987610ebe1b3c6da8f251e52386279dc0f31d262394035806f1e721d843678723058e17d42648505115d3ce66d988ae9e6f3cac36e8e071c453cd62fa82c69e6708dc6f94f3189ea136a797c5370b4d3cb618886449e5701ac0368eec9e530c6c1824f1d89e23ca2745c6a30e9539767458e9311ca39742378f21117e22bc39184fb09523c6e39985229cbb3a2c079806b00de01a472e8f2b0f7e055c34f86a10d361d8c3898e0f1e36129428f84c51e393cae74580f31d26239430484f3096e189c3b087690d9e1cdc7118523106e13d427d88bf1e5304cc26d4e5d9d163a4c4728609096e39742954f1d917e13bc242889b0722108a745ce8b1e393c9e1d0855a9e4b0ac41634f1d9d26239478e84511d26239430486270ebe36d432585b70bb53c8e27d84c49e4301ac037846308de131c45f4f1f8bea0bda78ec4ff115d3c6e74988e51e3318243134f17834e14aa78ac0ff09153c3e29d853900493b9e2758ee69d1712a445742a385463a2a77dc5d101693be673683568e2f1c5c36282589d273a4c31f8ef91df61b8427987bf00d21a8c035819f02a93bee78788cd1d261874035806d113616cc40885370b86196c2d4831b046e3bea788c31b06ad3c3e7808e929df33c3c41b8ef90f7e3a4c31f806b00da3c444088def10ce0acc77382f71e27393434d4f119dc63a4a787c61d1e1e233432285370b8616a417c865a9e1f3a4c2d888111e1b0c3c3224f07846e16a2780c5af11353be67498645062e2044771c5b311353a4e035806900da3a4c27084eb0f7e191418b8311102220dc15982f71e0e1b7a749cef91d26219c78088371dc61912785c69f0d4a1d8c784c6410bca189a771c06900da3b8c18786a110223c1e34b87e984b207843f44f058a6e1572780c63900d601b47804f038c723c063b882b31c9a0bda77fce690c453bf611b83029df70bd441b4ef99df213cc3df4ef99d26219c77386a10e2601bc034889b084a114477bc5c30bb53a4e30e8e93106e3bd619a8eee9de70aa42ef4e938c721874035806d1d260bd4778c31b1ddf170c32d4eed85660bda775c4e911353ba673486269dcf01ac0348ee09dc70c447718ee589d61efa771c06b00d20c443df8ee18346055276fce751db21c9276ec30d1db713bc3224ed98ec6189a76bc071019602d276ac00d03e93b4e01f808a9da30bbc196467f876a19fc02d4ecf8a7a169a766c18d01da04ea765c6051bc2009429c81fa9d9304ec09f80f109b13b1e33a805a9c8b01ac026827f02fa39121fcc3f900c51b062a286c09d8b110428a4ec388de137a760c4f30c893afe30e86589d7b0e241c386049d7701b413d82ef0d710da61b486449d7313cc0b64eb78eae007c0804eb586ce1912759c5d70cb13ac629b855a9d5f170c2d54ead869a0c447544eab81661182754c2b906110cce19980b49d4f0a240cb87029bb3065c6ec4ea58a7a16b2751c37507653a862e280b49bb30a5c6ec4e9f88960ef274ec5370b593a6e15982f0983f307c2b48c249d3310fc6f44e978de60d5274ac43f08c13a4e72687709d230df46f44e8f80460ea2744c145020139561be83be9c9f13b43bc4e43807a022a6facde103f537ae226837d077136ee38483b49b7300cc0454da79bca15526d2c0cb01191e061e084608efb0df41d4477b819e0232115c27504551de632086f906ad0e061c183810c091dde13a8241045706f4721822a8eeb1d2c39b85228ee7036423046ab8e2a1d2a073c0e7021119b63538e071cb511ae1e084ba85c719b437242db85b617f41714207809a081a05dc6350d55020605d8080873711ac1cd4003809e000a093c27b024d08a60368228854309dc150476f84fe393a33cc6350cf11db631a8db88ecb01046fa475d9b4e36923adc0691d111d6631c8e548eaf01040fa475587ca37aa02dc04900b5132631b84c8898b18dc26244c18c6e1302100c04d0401020e0348082845701b4115412980d604a2095c06b02550ed602783b480ff01a403f43b3809e0eca102c04d0409082602682088407013410141078096041a204c06f0811192e31a864a85e318e417844c78c6e131a261c63709851d2631b8dba85ef18e417b42f58c720bd2179c63905e5193631a864c8ca318d432847478eca1d6a38fc7650e3d1c2e3b2870a8d1f1d94347473f8eca1cfa37fc7750dfd) (ReplayFast.packedGroup 6 0x160600080ad0152015c02a8c6118de31c410d85810fce21fc28a45818b1e1fba235c5850bf21602060c0c107ce0f9423583c11f77000402b84bb1b25323e2fa85eb0939320e304864a8183000406088818966129c45940c180ae11ac02880c1176d11ae0008051079a0f3c1e5846b179521fe30d8fba8fa30c84718467f80aa014c2fd860305c90d6e3b082818d9e0b12101c1e71cb503061e08001097500163688e228007015c0288b33079a2caa000c0a91c52026c0da8f0100aa1f4444080010222043425c88471f7a12043eb887f05961b3c379835d0532088c67b400191021f440548e29013606d4780835b1fc2030405680a900ae01540298c8b191a321463e8515043610b42b4800300020a041014001800a000433f4281850209fc6478657190522063e880a91c52026c0da8f01015a01447f78b671fa614540288b6900ae2d8402a8b570ad23eec25c88809fdf1f447148f011fc312e47e047d1815238a41ad80ad00ae01540298fe11fa614543e885830b0a180432b82e49fd7015c0298051168a0f3459e4da3995a044468747d18152026c0da80570fa23fbc3ed87e71b460ebc7f588649fdf02a404d81b500b2069c432c05700a22da41e68b608fa3015c02887d110a2219402c85931fdb0ebc5dd4feb87ce343a43fc1d903ce158443f4fc586223f127f4c31305520dca7e5c05300a23f2a7f3c4e301753f9618a88109fc713c46f74fe180ae01447ef8d9507ce2ee27efc3cf079a2f327eecf5f05893f6e18d82e49fb312ac25a88789fa702b40548fd29faf044468d4fd580ae014c0288bc91686123c5dc435b86b63c027e9c6150a2935be5cf811316710d6e05680a906b614546b74fcb989a3f2c593805300a23f460858b389f97014c626805116b531366268111022e30ba626cc4d021a32027dec05718a2316c7de8fca9f9f2cfc7dfc10b165935be054809b1ade3efc7e4c2e703693efe25c80511f7e3ed45e24fbf80aa014c7df8fc919393efe02b8fbe9adf12e4056809b08c235ba7e6c0a9013606d418a81b09f7f04447df8d1f1a1a3f2e1ea87d69663014c0288b4316622d9a7e4c05700a632dc65583d504361f5a598c10b1661368e0d387d09abf365c6ae8d570aca357a6cbcda31b2a159c6cb4da38ad215bc6d14ee39dc61cc27e3c4e10c892e6637c8788842308445cc4fc589e204cc0b54fc1834e211a618c111022e30c27dbc2c716b3381c39a435b9ef2129425c82e70c2a3f141ad81a7015a026c423805908c2015c02a8051176a2f1c5ac8b8899df08645b7435b8152026c0da861500ae0154028835b108e01645b08b5716d22d662b4859910ca3edc42f435b99de14a439d86f900aa01445ac8b6919e63f0410b835a96b301540288fc716ae08641ad8b589f8f088c674835b86b6176418d8e109f8b02a404d81b500ae01443eb87d1034e3ed45b18d0907aa34627e1cb5704322d627e0c05500a233dc5b44ce98436088c6744fbf80aa01446788b670436347a7dec05500a2316c623821b1649349602a8053068a0ae41724cef80aa01445b18cef043634625bbcd2504362dda7ddc05700aa17242c24fb984262f1a7dbc05700aa14d42c14fb5815a026c2304fb3899e103a7d8c5a30b4a15f27d7c2b91f5b0c3c1824fab831a04227d0c4f3090900ce0198fa087ef00e41fb43b9889a0ee267bccf7042e33ca7d4c0b1014206d27d3c5d51f4b14f42be4fa386fe103a32dc61d0cb5134e26981429d0f060c1418e86820f06040834fa18192017a7cfc3a70082157a7cec1a71f373be43144f998b3e18127cbc10905c93c861868f209f2b1d8439e854e9f27130c390c72102a93e4630a862c9f1f0c343224f8d8b92186c32c4f8b8c16188a7c4c5b3084100d601a80609f0f187419d865c9f0b18243114f838a6a156a7c0c537046216a27bfc5b300fa10a637e871308513df627184fb09813dee2d881e30536096a752c03f011d385603b80751d49329e3538e0705892fb630d8e1497d3329c5f6841117d1329e20a8417194d3de630a862e9eef3d0c2924f758c821b5c7b9c0f91c453dc636b8f6f83d2396a44cc5b311313db62db864c9ed717042ee4f698332054a7b1c07700ea3d8a7b3c2c71ecb1b5c3b586269ec716bc74e880e9ec301c40058075003607e41384f5f8e821b4a7aec31300e201d4154826e97ab31140a48bd497ef1b3c72d4bef83c207a43f24bd980ea2fbc5ec8149029631225eccbef00e201d45ec814717ed226603b80750b6222627adc3151d813ae603b807309de3b0a65ec07100e63ae265dc00b003607d261fc6fd0e82153a5f7c07100ea01cc5f78cbb029e30fa44cce9d11312fe631c86fe97e301dc03a8eae97bb2fc45ee8c4f02962fe25f8cbf119793d663a387849883170c2ef4bf19882053c5f84bdd828e05245ee41cf851a073c1074f57850e3d422f8c5e70be21272128c6cf0dfe094416541d583aa075c3024f558e461ccc2924f5380da09d43434f51838e083a330c04d037619827a7c60f0c993d360c480b49e97035c0c580b49e9311341de4f47850a09747a2c1c904791dfe3bf875e97bf10542088bde9cc7398c261428985120aba7a1c7370e953d0633286769e7f187c3024f3b888a3cea79ece070de93c8619782b906053bae6db8e189dc736d43254e938a5e1542472c52511bf))) (q (q (ReplayFast.packedGroup 6 0x38c67188f2982463ca285ac29b1b9542ce15c86190c0919be3378624a1630ae418550af8b621bfa4b2c1e903ce2592856c6d71b5942ae39f86f4a15301f40ac50a78ec203e42c250a589fe192a377c6ef0ebd3e462528f909c570c6c7154e799cf2178a851cf3d0595428630a8658a107182c841509f807a023a84ec2990bc1403e2788311201d426e0ec8fbca13307a4165438d804600441c6509780fa109a84ac0db055d389614c8e24a1270c3415c832f060942466de82589f9301f43a58715084d0e361c6837f1f91423e0d18778a11b16dc14c85dc9f1716247c543598d4a1be40d1830f1be60c0c091831b1dc20d6403c829904dd422e18d865e9c5b38b4311503b887a40ea844c4770272136a843c1e71d25421603c8272a107162431250818b5e030283fc5af1eed41f627f8f769d5304f4754507b857241e61a18302a0ef37cc181818f027937966f285509e273c4c79550758b36163c4df507384be177a838c7550c4d41be03b8daf090a121c1bf80fd004941b628284c0a0d7184428280baa0d3237c29150678c6a3d0a832c19f1255418e27f8ad89db3182476c506180062222442c0031109211e0018846a0bf049477650118c1a404282ec18f069932a6654835c9e371c8c78d505b803e050a82cc0f3058d39de73b8626a0af17d416241d383a63a6a82ac3211cca383474d5053871a41461bf855aa04f409c3c2504f9c2e19320c6c2df01db0634076813ca09b07641c8855e86b70d6c31450218c6a4082630c6ff0d4e1d847038c610c49412e0d18158a093185c2be504786363eb23aac5850ec10f4e1e98754a08b13ec7f950439e7a0d72820c35d1cda189281fce0f0e6140f600881f8a07711242ef5039815e06d2700ce010c5140de77681d31cb540d63bf8626a0670ebc2b8503189fe1492817c32114b540b638f849ca05739b470d502983e6157a813c7631cc9409670382c6a047061405a50218dfe1d84732501f86421d6280ec6350dfe1d847c2501b8346054a45fc1a30a5622fc0a950198c2a197280bc0c70d61405631a86091dd1404e7348628a02312a47744f9d83463d0a7c9c4e71f253dfe2768f7e9da312dc7ce4ebb82fa3aea060c589018133de068806299d333a467b4df784f63b42041c4511bed00c601880828b030f542c044c988ca1322791c4e31e4508a613d82288543030c1504409886a10226e9c4e31ba5400e27790028a2706442894fab81da3eaa3adc0b90eb537f61868dfc89a706442694f638b663d8a6e2c28d1b89403e099900d89b6180c184500b8c6a18dc464500983d20962803c0f3059540163b18624a00704cc7f842579b7a095a800c2b905b93ffe19d865a9ffb16340f185b11d253fe600f800d03f13fde309860d0c222bfa6fbc3cf0385220630f85350af90f4e1e98df68eab0f4c5e3875517950f4e1e9888089a703c42694db9819236e27fac23504e13fc623784da9c67139c7194feb8c0a0e047e9c541004938fe3048e3f0c953ed607884d702853e5675f834c8a27111c26a851281af035c0da4d77846e09aa432c06300c202840088de88f0316bc2a740c18c1614bc7ca86248007014c028800301820f04056809b0f0221942308b3e90cb000c7f5478180a60f3c1ea8ff71961000e001810d0f0203041e080511f6a35da3c0c86507821e0400180ad013601447f8810d1fa611845b14ff18216000a7ecc64b1b6e189a432c003021603041e7878110ca3f4e7e6847f0c8919ee33d80829e873d0c2954fc983ea157a6bcc2170fdd32b61ae852b19531cdc37b478181820f047da8ff481830f0400180c11f6a043402b80530f01070e0e183db07c2363a5dbc21b1a1d1e0665483e719590306028805700062e6c028805700a62cf41e080a901363f645db84bb02163f245b04003878202b404d84610006030402b80511aee1e045d34d778b022ec41e18bc68f032ed41ec8bba8b030f347e940c1815a030404d8780818316041f083db0182015c6c740838496020a2c0c0c10006015c7fb81c39aee0f9c6bc40c187aa0f3c1e48003078202b404d84611b05000e06083c1015a026c2c08481038601441e08481015a026c0018ff08b03015c0288ff71ff231b42c08b2a9ff706ec1004ff98902030228ec60d0c4d03060608ff71ff23fd402b8051176a14745db4ff987a6015c4404e2f9c5e18927fbc3c11f693fd602b805107a637dc7fa83cb178d3fd602b80511bee2f2a65ac1111969155e7af855687a70f4c1ea83cf1b3d3fce3bf8e649ecb092c3584b23977e105c5914d9382660ae41824d258c3a34926c5cf651c4531862f582c6910322041f283e71b2522066c583e91b1d16061f38c7083870f3c63041c1838607042fb40c1878202b404d8051018216044408ff188c22cb2440c58101820f0402b805111023ed45da4fef802600247f0c645062a04027e9c3c717553ef629a855c842308445c64881878202b404d858108c2030400080511f7a22045e14fbd80a203042408bab078e2f1a040c06b01013eee297854e8b03160406083c1015a026c02b8fbd1f760fa41f08fd300ae12047da8d769fa711846c54fbb878200044408fba9f7b0f0400083c907aa0f4c7de84bb1b093ef61e983d50b0203041e080ad013612042308d9e8b0303041e080ad01361604630c3d508c231da2c2c6cf0595) (ReplayFast.packedGroup 6 0x2bc72352019cf647ba8ffcf0523fb47bc8fdce7b23f314dc62b51ed81420aba8b6d1bd23f247b20e5c601039645b28fcc5c520763cba8fbc18f02853b5600f8ed4a3eb14dc2788f0523de47ce73d8c57808a156a619c37f00492cbe5a08c57165e044461951f18b7e1d4c37651ef8a6e16a42d685c523db0e342074b65855209ca5a0cb651682045c6444b65821604345b251eb8716103a8f4c5ff0abd45162799144a34714dc8d151e788de45128f2c4fb09fe2b728f1c29b13751b4636882c4a3a7058c32251999fee4662149c293041d32d668e8cb5179545468e981e122a1478619083568e4f1c9c34b8252a3bb47748a751bd8a6e3cbc2d681c92379477e190914aa3bb2fdc37951db81fa44d60979134a3b346fc4b351d78b2227ca8eac9a108aa26aa8e9c4fb1319474630f91b70c09473e2d9825aa39b2aec2c889a2a397069c73951c983c240da8e3c70b0f09469623791a4a387078472d51bfa37e166c8e151c59b2a3f7c6d04b9b879a0f9c5cd51c38b1e25ba8e0c9f5237f286c2c98970a37b16b42e3823c93ab14dc2d68e7b0ab9273e4e589d5139e36a44e64eeb8c123e1418d8eeaa36f0aec8db477b807e1dea8ddce9b1c1a18a28d1d1a30b5146de15e80249a9746dc2f14b97972e352c1118b8a972f086410d8b96a3730a5410751b788c2110c2ee4db78c1236da7ecc6091fb146d60d391b389d2115429551b1862e3b028d7c8c709ee22e28d6c4f31b5e009407e8486a357180c16e51a986420bc28d3c2bd05b9469627884d883a7396c19081d2a3470c5c29b85ad0892156c1bf8811081d4686190919f89fe20aa8a5c6d11cb53c6e27d8f1aa1ab014c054834d05b541463068ac6a04f18344da500d88ee136a7f1c2e922953ab63128e6521a90c1e3058ae8802f0c5c29b82370b52005c641813309e2403418382970cae065c7564c838a6e08dc2d485ad089241442074333a04e320a00bcfe3046e14dc2d685a9089201dc2078017046e0c5c1538331060e04b42e380b486630cc419942a7862e021c153826ea33b112c20045578aae0b12880c1e92201466e09984dea333183c573519783d2286a081c6110205465630f857ea0af1b5c82b5169a2d21dc28bfd17f04b543f65cc864c9cc7184428284651cc6192a7edc311068e04b41824fd3a1fa154229fc53f1fa5040e38e8db508ca141424f8e1902063f6a8c9c133060938c62828e30a32316c48c84e318ec21d7c3918db51c62130a13cc0c504f140d630490349db3193c76c8784a32307a435385558e7e381c16582c501e617cc2aa848a9dbf12a476f518f8c9e2b8a8c6c64f15b9462e35e86f2a313069c3bc518783d23ba28c2c5c91f1a177475385daa2eb40648ba850ea307129431650d983ce4362472c8e51c3109560f4829b04a93d5627184ab1eaa36aa8c0c5e90e9115561c885549dc73b8c292471989f61c62891c4fb224545fe362874281a303440b8517d9c3e45ee79e82c6a2f30b2c8bbc6cf0d1945d6708844f203145ce223850ea2e3162c7494f11834e3c42761c4f302663b0a8b7c4f51e2240628b6c55b008a07d26dbc6271b6e193276fc60d1dbd45ae05884609e37138c78d84c0a2d3383c2615167834e3dda8b2cda522c700fc0b7516185a20c0a8afd14309bd45763078aa6a2b71bfc3c1864aa2b313a481051578b9e11742ed515589ea19728a9c1a706b9380e70186269b4b05ac6d2816e9e7f14d479f4ee99e121b5c77482c4a2a313ec4f0514f85360d528a6d137060545262719148a297042416d51499cea13dc78d5147888e11248505145897612128a1c4470a2940b68168734a26b0c4489a8305031205aa8a0c305060e01d489b513f8956282a89ec07300ea0c1a89dc4ab15b944e604c80a3036a32f289bc2bf0582009289ac16b02de032c0da513386361972784c76b1e113ba62f785eb1dd144c636b84e90c81385e70b82c6a25f18247b34f898d563e22896c4551f1144ae27b8f1b1b553cd679a84c2a25313cc7965127835a0dc2892c4a50919416623185f520b1448e27f8a7ca2430ac4162511f8bf611ec3164f97865e0ae47cb511d83c20b1288dc5830afe44662268de89c7f13fc2548e3ea0b3416424551179bc207d2836c46520d9445615c83450609444e15c83450605444637f910f8de60d72886c1a3221743c40ac510989fe38d2883c24b0595441624e91038e3e1c92812d0250bca17bc7b351019cca43fe6e187610be60a0287ec5eb1fb943ee07984a521f31d5431450f7833e054a87ac4a511350b2634f86a51c0e19042f782c8a1e718d430490ef8b5e43ba878c69f0d4a381c32085ef058d43be2748ee8a1db13ac80d48bf89d622fa831c4fb20c543ae27484e3159143a627184e91595439e2718aeea1cb07a40f38970a1c7138c2758954a1c3016409050df88aa148a86ec4e309d229ca7bec5f51ef9436e2ca8986a1af182486b50d983d225aa86bc60d15bd4356305860d15d141060d190409d533fe475450d38c020c0a864ce070e7e0b248648554a1a313bc23784851136433e1bf80430751433603e8ee0a04b3ba435385eb2049432e629846aa1930e44079848aa18f13ac2748944a18b13a42758942a18703cc44d50c189d213ac4934feb8c3e3faa85fc4e909d6251a85ec4e915a542ee277846f2173011485bc0410915)) (q (ReplayFast.packedGroup 6 0x14a4063835c81c30384234849e8f271e4c054802b0c42015400990351aa30c6c7f14c9b8b52089c77647938f261ede30e88b88f2700ac04d80a9036a181c056805700aa014c028861f0c3a238c43985150f26069c0018c8b19e234345b38e77020a15a41d8810d042e02fc33090f88f630c44182402b8c0e326c015861d0f6e35443d888b9118e138c2328db31dbe1d843af876902461b3c38e8737093e149408590931c4621023d8cd510f6e00ac64d86070f62189c3b487371c6a3d6c3d647b19b661da439b8e35206a3f64141834f0c0e3a047ad87b09d0336cc3b487371c6a1d7c38e87610d9e138c2328edf0a4a127c082810b1c463a026a8c4b719351ede2778f8f015213bc3db80131aa143ce36d88a298f332cc5e4810d18f11ede05680a90c3a14542fd90f28f2b1edc0f38794904b13a441250f389de136a840c1251ce900ae30e802a8f171e2c7958f1d0f1932ae001887907220e8484088a891470acc179402b9936181c2fd88a7005622e40018cab1146467c15984b71b763d9c3d680f309e2122c1d0888f21e622a2451c02b114e13d464d86070bf63c744514dbb896e4702451c7ad0152026c02a8051002600243ed8101036212dc07c819f164a41c41098c46805713fc64d84a9114e17ec001851d19561d84367802b108218e471180f301f21f14278875189160e8445188d90adb13a42d7901080573b7445340078d9e0acc72d8e230ea200ac07a856d06f236ec00351af9f9a20440d84d4f8792360a453d1af09fe13ec4534cb7800632aa64dc619193532ae43c84ff1111326e05680a900aa014c4598cab196e326c6a7861d0a2932ae3f78cab015a02a402a8051196e187428a920b171635740888b9706d633c265bc8b30c0e02b405480570956187c30e88dd0a2a23ac9058d970b6e192c3c387371c6a3d6c3e04cab815a02a402b805500a6187c30e88dd0a2a482c64e8cab0ad232da905c8eb09fe22ca6a8c645062a04ea6a7c05700aa353c24b8d50a40304340858b68a3eb18e415985f69d8f1b3c31c82b30bee1bfc27090588cc300ac3308ec69e833d0402d51ef8c3238da8f3c5c323bb0aa42ee519b80ae0154029861f226218041724efd861e3bf2869cf07046e434a887c3a11f0537de0be8df6a20f13c48cd4d77861e35da018c0bd006104c627881309b5318d46d4483789de20da821c24f220d09468218e22849f18ec1278251221d441e37f86a70de6381c883835c91bf148c46f8e18a3b713943534e5981b239628ebce33238f38247114ef99df218928e0c0f91ecd3bee2e78efaa2f70cfc19e80b49f0b45ec8f04c67834613ac2924b9f98ce2e7c0868ca08eff1dfc7c251bf9e420cbc12e8370a34b00fc0218166a33316a46e28586a2db0b5430245398a720e7c2ad51598c0217e416f51518c1246622bcc5790c0944d60cb834ca263187c2c1508da26e4232895c4e92021432e23784730285072e2798dc90395423627991db0049418629d81f10ab940e604f9038a09f06140a1500f8312059a7fbc025025e4502183cff7060d3f4627f87749f130c848278e5a8e1b164453541cb8e1a3d6c0e584a523ea11bc44d912d02be137c26d840b0a2a352e04e92031a951c3638691f51e5931366268b5b1fa22c9a4f2d08d06a9273e159920a8e1b14dc4f2855c83cb079472d43eb83c247720e5cf5b039647d41f590611f060e9c1cf85350b82432c4c491351e5d157e271912a839714dc2af83eb23ea0e441d38f2d139e1c340e589c915ae29840f085b31d9713a4506c6390cd9072e386846f1d7214dc830855d03b23b540e58ecb0c0e189c3b086cf141a396c5224a0d8b6613a4774470d943e280c8eb8a1d13ee18a43b3870d141936a631b863914ad28366d48a0c87d70fac7c18fbd0a6a0e9c73d89898b8216a24bdc1d91cb519461208e9a87d714dc8fa916d12f63d6c8fa89d50c6a3cb44c483910a6e10144e7846f07d618d4807865103c226847c489aa8ca30c840e9901f1cb6089c09186cd0b52136c6da85b709ea1942807ca3714863e2622a85b309d23e221f5c9f51436470450089d708aa0c84505864f238e0faa4e7c3a722a1262651589e714f2484472d85b3226125ee4bd85370abf157c8fa900e92f73d6c8fa8f2d139e26241d385370aba076473d85a90b6e3f646db832109fe45644bd859b145d456678c875f0e3a46942d99158a34b29045168a3b06b613fc1d78c8ea2a34804782512da3ea19124c4c3911eb647d44e78f190ec21b3c3b186351e5a26242028f2f0b6e3f6427a91a521ba1a9c2d98a2322a2396a4c4c711237e1c443678e5b03c226248968986a37f288c510912d89d244b24e7c537139e45b62af900f9e5a479c4f2d1ef1e8e45b24e7d1bf1e321d9c386853707220e9c4f2855d1cf648042d485b71fb236dc27a900f139d48561138e9a939f0c844e7513580ee08ec89b91ad1866120489a49e593ba276c4f28da913bd432e29b8fbd0b8246f42d48dc52195484e0398075061148460f08992a41f0c848a7505ba0b608f2906c4ff150530ce03b8c32a3b3065c18251d792e6166c4fb51bfa37e475c8ec520b86420bca904c03700c140362cd858f138d04c6098900ca3db02cc8f6428b850a0a2c2d452078a6e3ef42e08f470b51481601c8060a2d702748b549d58a6e157462b89d4a407) (ReplayFast.packedGroup 6 0x1fa049c4b90fad0246081809b015206d42c3805300a22cd4048821b19190246081809b015206d402b8053190a124424a8051166a2c4c2c384ab0006011c3308e1f0dea1bc434781c1023a03ec07a809100b619d47248201040a02541d88f408123014c58981c100a22cd402b8c850156011c0498091017e02e41008c7f17ce1ab4133866518f60de416185f68cc3039401591328b0f015c02a805318fa125c676456b8b0e3e1c25584f70152026c0298051002600240da8b2f020215ac0d3881b2006215a2b5c05700a615aa2c3c4ab0152026c02b805300a20d8c7c381b516820dd443681a70ad7322424b8d0a86eb18346c54363805618b20adc4a51b1603cc441410381ca00ac054809b00a612ac081815b1faa32cc0888d1b036a0d8c32e41038002000c07280a90136015c02a805300a2011c08187911f0e349443681b5102e20ec0d380f3090218e41288c8b16ce33c46868d051c46085c05f8493020a126c01683750d9a07047a041038956147430687610d9e000c054809b00ae01540288f871a4a06d443980f30902362c40d878d034e06a416382cb1cee2d9c6788d0d1a0a0adc10e83750cc103962b5802b01ca040c3c58699094a14743b487370ebe36d43b086cf0c1a1884054805700aa014c00984bb05d23e5c3a884ff0c9e3f6418d85b705ca19fc3008587106a1f9c71a8d8b1cb61ef407981e709e6232c1d0848a8ea31fd442088e31cb6079c88788d88ad700ac07281030f161a64252851d0ec21b3c3068621015a02a428a8055002612ec1748f970ad61fd442086390566362c72d8dbb01e607640f387c511b213cc1d091e90ea115ae252851d0ebe36d4306805700aa014c31a84ff0c9e3f6418d85b705ca0ac46cb856a8f270434163456b80ae01540298d57193a15ac24985f68d33129434c80030c1a02a402a805300261e4c4448f9705c2210430182b10c72362c6dd80f30f8a13cc3a847938a3a1d7c6da805500a6193c18d82da8d3302ac02a80530d3243523c5c10301ca1294015878b01e61e4c45c8609015201540098d8b1f2e20aa3dbc53d1e0d1e4e45c84a500aa014c428912f1e320ac43b582e50df23c423c5c0e5020622e405680a90a2a1e2c25288731e3206643b487370a4a13a4447478b800621e445c86090c6a1294453846f09de122c1d0888f21de22a2081c103116600043db80e48207040c07280ad01521454015805500a601443e0920b102e21cc3c5879316863274651836b0fde085c64f479390e60154028810d17420dac3f78b9717991e2e43988eb0c22015c02a805318de318c3c583630f260b92439c053166221cc62c8111186921ce08681171915205e054809b00a606d44368b31034e31640868c8a8f831edc000410381ca040c90587b7897232da081c0e50026002408084f301e6129405680a90a2a00ac00088eb020620ec71186cd1b6a193c1908fef10d9040e054805500a6004c8018f970572230443682e502060c6c710479380ae015430082b91076388c3668db50c9616dc2b7858711b91e2e475805500a60b6c170831b0562385c327469985720b82072c69901ca02b405485150f16226c453478b80a6014463c4699896e1a64255802b0f251a6634c80e5015a02a428a802b0f161e4e31688b28f17015c02984ff1faa32cc0868dd68d33039401588b900a601442558b2f033218b4475851d0ed21cdc44d88a7119a231a072c02b0026002407980e5117212ac08086990c5a23aa34cc8b9015a02a428a80530c1a362c28e88410ed2400c39b88a7118e3f5465984e302221492072c02b0f16229c00080e511661824079805500a6123c18d82e5057220ac25b8d8a891f12dc81a40e58f16229c05680a90a2a039405680a90a2a3f54000809b00aa014c0ad84ab1ab632cc0888d1b036a0dac6bc8d6682b7015c0298ca31ae6123c6b540e580260024744801300120404254805319663f540888611095201546ad8053196603cc054809b1a3606d40ad834f19b605ec072879302521a6481a86eb1b1609fc1944793895218442718e5e8f1702b405485150f261e2c7ea800108de13bc26d8053102e1edc3e084ab02b63f5c65948179faa12a423784ef09b6014c6598013001204040ad8fd68f17000423780f311661edc3c584b7056644ba3dbc01300123a223c9c0ad01521454079802b002600243db8e8908de13fc3c582b3225e1e4a3dbc4b70f2718b490544699c12054a015c619005612dc01584ab116510be5cc91e080571874015842f0f2602b40548515000211a404d81b5034e0ba467d47938c3210bc30e920a88d321b4000861510e613fc428442f805610bc428802b085e1e4c27f861d10e510be3c9842f0c3a229a217c4ef034e1e4c27a86070c4e1dac37c8357085e13ac23485fb0f6e0c843c544698f2613fc30386270ec21b3c27a861d0f8a11a43fa478b8f5a3c74415442f8c0e189c3b586f90ed21cdc29583570bf613d43b0869d09b6048c217881701f243b2217c6070c4e1dac37c8357063613d435d85fb09ea181c313876b0df20d5c1ae8277030610bc06380470ec21a7436d878b012e1ba436785fb09ea3c7413b818323420cb42348e5b0eee3bb240bc31b09ea1aec3e284ff0f591e2e773878a893f13a437f44698bf63c7427888412386372440b41a98ed61be43b487370352)))) (q (q (ReplayFast.packedGroup 6 0x10cc00e800b092e12fc283872d0e0a0ecc1e083c707522e0a28bc07700ea16b202dc61f0a7a160c02d82d10c5e172475c851711de231427d8ba08a2f172428b405b8b92209430b862f00e601d48588e2901460264005801b03f2016c40d871b10661f3c40f81e7036a069c5aa471b8016006c0fc807500e60c84431871b0fa9206e005801b03f201d403988db108a1fe438dc1e71035016e005801b03f201cc03a90b100e22c745a58b9316e2091438d805b0f9d1c6e03a807116e2029405180990032002c10a821f17022e5416b82af01ae2cec1388b5d02160c5c0808b2880b701c403a87e50faa1f2c02d854b05321c6c138814d062e1e5a412c07300ea42c441f88d70016006c3f981f903ce2dc440dcb4705de2db2397c07500e61cba3facb1916da092c5c847ef9c2a1fba2e4c61b0b923e9228bc0a70146145a3f7c7f5102e1fbc2c680a3013238a43ea81b5034e2d823f7c0a50016006c3f787e4902f235c2c687f28feb1fac052800b00361fbe1078b85042a07e45ba47558b2e079c3aa8e648fcf170c83980088fb718fc356c5970d591f5e27184eb123908ce18787d7046645323ebc025027245023e2c537004208dc1608f071d3a37cc2248139081d1f0603a80771d391ef61d39028819b08dc1878d77011709c4066808a8f5b0c8487e91e081ef0adc07b82c68f4313ac37f479b8642004c8f042818e7a0a042f9855284a316bc12847958be60b123c8ce6921051b2e2d886ca8f1f08dc790478d88be178a3c5c61f05c91d460f38e7e8cef170c2ed86770bb91c6e31c8dca8e070c6c17846cb83d20942007c00f1d1d1ab60f382508d33174c7ff421783224762108c21704222dea10bc699042e084c69c46999a5208746a64693856a0b1a33fc6090b62440233bd0a11d4e384233ac64304dd02b627980ac8ccb010c24246618a7a2622075c0e901d6136a2c3c4f3091515ce2e08ece8adb17ec8d5456b887e0ef2280c4fb1b6a383c8c0864a837f0e5c3c041738046136c207414982922f5a026cbdb17ae2f445e98be117c601340df8173018610cc0fe8f52829330f40a48c46893335bc08d81111941074610782d903a1125629b828b0e0512460ea823c88b712f409e438387060ea21fcc1d508d90ede0888c36874b0fc41db43859d1a3c82100c045004a0e7c10043798ab208021b1c0d507f10d460d3892c858711141c283be853f069c0cf8928851b069c0cf893084cf16242b9425184a2179c7e94251a1fe1892094c4f71199040e0948a0112d216442cb859b13fe27f44f585351f063ef41d28e7b0205081672d89cc840301140fd4129825225a425c8dd11c6e27fc2fc858d1e4e27f2094c9eb025225a42c98dd113fd04a64f588af0c5604a44ff89690b3227f429a8fbd1f0638ec0ebc0452236082c0fa415b89d63dda094c9eb0b2625a2082c4a91db1040e4c489fe81f73d6470c40f5888e103a072c53d0afd02b66d78484815740ec2e285a68153103426c409b89ce1bfa04ac4ed2041024e189835081230114619407f830a01cc06c8e5080b701d4038826d0f95015e063829f08b61c6c365405380ea0a3405a4051847a075c2d34047822e0444616402d8a6e16a2015c5c30bb9004e87986f28013170c2d4400789de3fc2001c0070152026c02a80510006002442881b5034e33f45ad8ceb04361f6a004c0030152026c0048fcb1f9a3b040d84003800e000c45980e5005602b4054805500a6011c004833b0cba143c172919b056222b43058dbb0f5a13c40164009802600247ad8100808f000c174402d80aa014c172919b0c0622b42458cab111d000e003800310f212e41b1401586364552003c0a9015a001c28784f50002039400a809b036a00b423784ef09763494023886d1036183431c815b074221342b6885e808f069c25280a900aa004c023883b0c720acc02b848b01e635448be40578742227446984e920fd011e6d9876b0df2354470f402d80a601442558b411a4a12ac016886d1076069c71186d5113a1cdc2748524805b12ac6d983750ed21cdc40d81a7104a149200ac00709ea02a4056850f01ca00540008d2500560154029833b05ca0ac4016883b0c1a36ec3cd84f1008d00b602b88850fde00b441b4057895602a404d805300a20dd48d78b40802b02a405680070a1e13d400084ef01ca00ac00a804780aa014c692833b10760b9430682b11b761c043cd4015815202b4003850f09ea000423784ef097600543f78013001200b47f0848a805b18e41d0889d11a613a40f385af0cd9005615984ef1b6618346dd815b0ec20e843678e5b0e021e52003c0e51f0e0394081856b095613dc001805300a2001c290819f034e3f043d0885709e2349440d84b910da18341ba815b022e042c1fa8b3e800f0394081856b013602a40da8015108e349440d802d0972001a016c05700a6014459a849716c1001e31c88470f1e13dc42b809b015206d42c384ab09fa000c02b8053008e21b42778db30c1a0dd40ad8761021a0e843678c8510be396c24881df000d0056081809b015206d42c380e50ad612ac27b85010006015c02880130012024424c8497020a2d840868c5102021204680802d176e024c6928015017e39dc128883a802b051402b805116c202ac00a805b0cea19dc3498e490e0e04a40df8cbf19ea057411e8bfb047e) (q (ReplayFast.packedGroup 6 0x42bc37f81038b5e27aa069c29906ce29bc00cc1a719521492000c5db0b8a01d40e080750a1a034c00085db0b8a39e42f188131e9600e42e085b709ea01d423f814d06fe167c26884810a2a02740ca8197189a120432284a5000201d43158eb50c0a0a6415790b3236e46c413482650f7a040c00c89a3051a2aec55b858d03ce339a00cc61102ea192c3c48019122e25dc51981e7037905d631a8a63124a4304534819f20fd040e49a8aab14ca28bc1908bdc81a701942f140398bc6034c03280010bb6171473c85e30b823a7c081803901a6204c7a5818b02ea0f541e68b6309023efa0c5c1bb0bb6170474f810303160f541e68b3e831706ec2ed85c11d3e040c0c583cf168906ee2ed85c500ea065428a41758bb617142e08e9f0206062c1e7807502ea2e940dbc1970a2905d62ed85c11d3e040c0c583cf1746178c2ed85c11d3e040c01c80010b8a39e406988131e96062c1e78b6902ea0314580842d053201d40db8b8d03762d4c0e0c1910a2906ee13f804f00d61dbc34183af0926126c3578207041206ec0e086b30449062e00085db0b8a39e42f188131e962f1c68c818b1bb606540888cb08317176c2e28075013a1452069c5db0b823a7c08181b50b02017c6c183c9178d017e1e783c3176100e61e980d300be00e40c583d1078e0f346bf418b8316360c1e28d9e83170f0c1e58d848207176c2e280750a2a040c0da8bbb032a062c6d141b788f607420dac1af0bc5040e2f181af020501960698064835f034c031410380160f4c0818bb507b22e9c03a85e30bb639e42e280011e962d842408515165606540bdc10b1679053688f84de820700042ed85c51cf2178c0058f4b07ce34240e18481022e31b2051cbc507aa3632000c075196e000203acbf100e3170c00ec677214213d4000401b834638ca00cc6f91ce1002e0058eb90205002e03a80f9003a002c00c81450202028c0a6817b17b20264038819f204a2f4c1248419003616d433e875b036e2c9200dc00b0036151c2a581f9188905ee25b801c829b01dc0388073045a0534660814f17e501d600e84b70f82028c038807302f6059c30b80f3003a01d4812417b803a1eec2cb8796829b01dc0388073045a310a0a4c0f92049040e27484e31129028e0518099036a3d6c0d8407591323d8c0814047861a484a00ec0750cc2011c053801d077d02e62fe86010af90296275908e80b70acc7c2404d87aa070a023c05b00e2002c03a801b0fd6011c02682710f8207e2026c04d1c52026405282af0442088c024807700e2019c0058075003601cc0fa880f1a6234dc6648d3517fe34ac10782d705a210cc1bb83d50172158c6488d33076a05ec13d8662808f013411082230c3238a40528099001601d400d80730c5e053402382af03ea203c6648d2b05a20bbc69940478c3218bc111821b0146026418b81af06a60994023862d044619b400580190202067407c8c4a808f028c04c81af00160064080807100e61e9407c814918960b5c0234353814602640d7800b00320404110807100e60d4c3d280f917aa30ea1a9c62d04420d4c336c05909721ea21a9c00b003204040dec19d01f231120a6c2210446028c04c8019001605342c18317103e04040d7879f033a03e4625826518890536052801b101e3854107404d9c520294051809900ee01c400c800b00e61f543ab88af05a20b341a9866d0f9e0c440de85830f2e04040d787f9055e1f2c0ce80f917b218d40268c39029a410a336ce290eae029405182eb17e20d321a9c31b24261f3c15987d5014601c403a86450cda09c433a81d90532035c1628cbd0d9e1e5c379819d06a519b632284e10c721f2c3e087e517de16c433647579c5201cc03a90b10f9e18e430c80a30132006400582b3102e03cc08082c71d7244e436b87e1036a0c5c271862d0f9619043ab85b10fc9205e3ea80a3013201c403988170f2e06d40b348178146026403a8073028a067407c81af187231241778c4e9027029c0518eb90a1d203e05280990016006c15781f50fe7086c11182211a451fae3f587f28feb13ac31c87ef834644423f5c0750f82235c2c6866111c11d5e038801b00e6059c30b87570e5b12042b0471b8ad22ef230bc3171979160e03a8073092f0ae46f942e39c9604aa114c7f504522c541208b1a8453090c1228b6e843313ac7ce405b8f82016c04c800b036d06f603a80730379016e03a80730b06016c0dec3452161016e2c1805b0fde086440b85650ad2191c0528071001601d400d80731ef2083c0fc8b6b16fa2d2458b8b8f037a091424b8b811bee0b8c11444978c8e0b4c32b8b37092e2e2a10cc0a5001601d400d8073119e238441c8e2910d2083c3f581f903ce396c5a38b6d16d61b3c17782191d2d160e02d80a50146160c30b88e111ce20e4714834d10d20c84052800b0036083c3f581f9170208545b846178b06016c3f785690c2e16343f980a50146006c714834d041e1fe43e7871b1701185e05280a30036235c46d88331c520d344318321041e2e022c1c05b0fde02940058075003601cc15c8df303f6160c2b48617101e2fbc1078b6a8c2f1fbc2b4800b003607ec02d858d014a006c10787cb03d22daa2c1c00b003601d403982b91be607ec79080a50132233c40981e9041e1fac157850799de2daa24bc073169205ec03b8b8706ee) (ReplayFast.packedGroup 6 0x2e661898317172f069c4974b958b6e2cc23cbc317061e24844a7910f1276129c86389450f2e1ccc86f84f509fe3e344b04b938c1e13ec70c4b918d9e005200dc0f900352e262e190a08037471c00d4b87833e03e47119177170712d48704b819c5a388a5bfc65d0e6e13d46334b7d8c1616443124b7786422d9200ac7330de6069c70f80150a49004e009835696e301e43424b6f8a6e18125b6c2e919f12dae07c891696cf11242074b6586ae39b47324b5d8b5e19e25adcb5b0b2e166c5344b5ba1b6263a5abc4e702a61a7c34d8e071c1e3cd25a0c0f91681099e305826696ab13ac48c4b4b8d5a26125a4c1a323c12d1e62d920119192d0e0d1815a9683067402d4b3f8ae63ec43304b3d839e070a59dc1a712492ce60a391e0966f048c79841418282137a24ec4650a0a127259ad1e515ed1d5e06c87568657060c19548e7834e239a598c6112149017e1e6805e96530c5489347518b2e1d4243fc87f17d91a162758ee086f310b43424169839a0de202ac2a902d1014e02a8052964f191c8a843078c420c1a592c0cf1da52c761888ff696370c4c8df4b198b62402243fc87f23092c5e25b913a962b13cc83743078c120c1a589c31316c92c062ca907493ff0df41c3848a93132a8c27f8ab08ceb07dc0fc81c90ce91fa626a87e8926304040218836925b00fc1bf83a891eb02f47b2432b85060caa319c301013a027c8fb905b01d218ca29fc0ff01fa14fa475c4b71c0238d2473d1e11cda22ca44ac89504e509a60d1826891bf13fc46f446b874a11aa3c6c2ad0f191476733851c91c70aa444a8b648807100c72a840091bb3ff48558e7291b718441908e711732386246cc4e7024a45a23abc4430ead0db6189836c91af03041c890830ec23b1c3af477f82f205dc3bf48d38a123aca466c07d09da36f412d45d38ba63b3a401c31109e204cc6d247ff8b661e82396c06d1cad19de33b89f70e5a18643168e2913b603cc23e90b3034e016c4e5467790061ffc33b472d8c3218b4466872d13e123364b388cd0a7a27ca467c4e10d4d233607981e70b1a0b2c369874102063a4a465c4f5000d006627a80188cf3079c463451b8c6a1bfc33c90150de6147c1ab45199fe6146428d8f9a918f1bf432087410dae22e2462c5b103d21cf4460c6cf11731e542a8411f8a5a179c7b685a88097012c024811e916712dc78c48ad8f123862454c4b31e31229e190864e913b13cc0b881670622432a44cce050df522560fb8e8303f1223e36085ac911313a486f45578566155a0a0c13b0282064426c4415975610545d4488597d2329243ccebd1bd121ce29b91f30ab921b62e18ffe90d3069c5104863887a103a42fc041007a05ba2a7c6a70bda153a42bc30f046e1f1400b907690a30c4c76d484d9d1638ca423c9a30b2e2ada422c4fb1dc521062d985af141d20fe56585b3142520ee2d6883988923e8a419c30109a51b268bf855084e308dc1878270843f079c15986c8842747e478242118426084410f821b0a422dda10dcd2704362de2108c211044208545c585211711084e1098ce71a8e14846a14213906620d41098cf30a42357241acb690a422f32419cfb91ab120ae2b986611b9e3ec23dbc5c10f6d209615485e28b8f171c750481f8bda370a40dc19d1c9d205e0ce8f9a82d70c5c0b5481383ce26f2407c0f91c251fe6010801102011fce27b8f548ddf1bbc60d8c050482305a3f5c4ff15b51fa60c8917282332e7c3f48c2f02322ce23f4c115021e2c9a1b6c2a906d9126e30c8fab05bd0e0e79783830b4d126624c849a8fc316cc7e447d58b6601f427690908f970e843f484888f7717e479347a58b6e00b23cfc4651c611dbe188876e8f2f1b3c84d8e5a8edf3c743b791068f0f0c5c76d476f842e450a3adc2370b590b7630085f905b91d5e14b8f4c8df70c541b846ef8dde358c1228d388ddf092c1218d2e8af7063c80740f181de03c42bb45798ac60b0a2bbc5770af618122bac5750af11ace32c85f90b4d1abe06a80628d0b0f0c751467d87e615aa336c3f318a5198e0bb82770df5192e036827b0d0506260c480d68c670c5c04381708c5f453c79e911c8c2f02d477d86851d6516d62d885af1405099e84186ef04cd141e8178a8e893733e45ad81151901099e297826684930c3c124449397be31aa1e2c3c518e6105c5f243c5883a10445f1435381861dda177c5c10bb50abe22683be84ff2b9c2cb89b084d313ac65640e58b820392124cdf3031e0c0a116cce91f862da2111c3630385087e66e821b16a90846110821516ad082607c8fb6840f069c0cf88f4838708440e187f30a0d07d64b2898e8003000403a814c8387084410f8221042a2dfa0e0c5b304b106f6232849c83770a2c0c5c5c70bb90536220916b0a29000603a85e30bb639e42e280010c5a18cc2fd818b029a190c6ee8515013a064426f90d11e0a0994157418b86ce053676d8ddc81a718d431c8a38807316bc54b400180023ac425280390bb617042e285b70bc613d403a85150a1a065c0c884ef08de3b6c24584df0b4601d40a68aa1156e13a42d780d30c5e17f41858a390c723ddc0d3819f14de0c5449e414d82ea192c3c187870d9e1cdc0a680f309d613a449983111c4628b20bac61122b90536292814d1c6a069c49b831514d1053631a814d1bde46c40d38174829b))) (q (q (ReplayFast.packedGroup 6 0x3bba63ccf5f0fcd31ce5ae8a969837163484340038006306a23bc00308ed064e00181928a7f000c29f475780061d5a447c003111d226600188988b8f000c2e34c6f8006394a048c0030121185e00186168467000c1194c5b800647425f5c0031e1d0e160018384892b000c24a420180060802056c00301592fa6001914c973f000c8bd4b6f8006396203fc00300fd2c760018b1c962b000c846433180060cc2588c00323592c3e00191b69617000c89b4b0980063faa583c0031d190a8e00182a29607000c76b4aa380063762537c0031d4d299e0018e04911b000c6ed40b5800602d2012c0030049221e0018dae8d73170c11b86b88e9b162443f89388d83170c78382370c0217e47578df30fd2196235fc87f14d51ae621b86588d6706741ae451d89ee147233bd18713d9040e2d881028c7b170c75f4005833a03e400245c98a7a466226ac28f00a206e41fc44379d5e2e7c00443098b8600ac18485da86e7165c2c4899e866b000c2e185db00562fc435985a71d4e17e477743098006187432d8ea70cb10bce18d82f284f717246e785d2837317ec8f58beb1d65037e189837281a7361c6be84bf19a9010e00186350c6e18e40698043110e22344458ab10c7a14dc550846f09de0dfc06f8133027204dc49e82f90816103426a9137004a06e411d8de9005a171c05b830917d227dc19a807d161e2c1c5858b0d030609ec21b86b8861318d402180d30c6e2ac435f80de85f33a7417f8eda81bf000c31a804301a618f431b8ab1111a13bc29b846f06fe2a8426f8f0d081a27dc89b80df06160c241888193127a0cd458440df800618d431b80431562034c446863d09de11bc26f840b081a14dc1bf8de91e1a27dc55086390476168c17c8b1d004a24f419a80df00fa2c0c5888b0b161a10e414185bf02fa1d3434a812a8c7b18d402180d30c6e2ac42778f8f14de18f431d8aa10cee048c099893d1e1a27dc07c90f121991afe27782fb0c8919de0698677216218d402180d30c6e2ac42778f8f14de11bc55b85ef0c7617b4113823713ee07a486486bf04aa268a33bc6350c6e010c55884ef08de137c20581b7000d0be627782f886ff0e9c7cf848a811f023c752803b09150cd60478ea5007a1582054c00308ee02a401242f985f21912021c07514ce010c62d42c99c36319c160c31b09ea1aea0eac5370011010e360861501e60cd4069863d0c76010c252848103aa0b04020803b0ac209c433b837f124a29a4531807d033e0b221bfc63d0bde2e4416342c983d20b22160ca670d82075406984ef0c2a11bc1608605020204e426f85a5068a0c2a160c2c10201075600186c114ce185475c846f01a63b0c07e80ff03aa1814206913683ab3ae432a40438006299c277846f01a612140218aa3062204cc8018ec3162a0dfc15f81d49547299c277846f090a010c06986c10c2a2a8c26f813912612a8e00184ef08de121475c837f226e2dbc86846c18006299c75c84ef08de12ec242804301a61b041bf913721a214dc30e86048d83299c277846f01a6441c26f8139097624c232ac0030d8107560019141061219540ea4a678c6e170c19a8a670c7a179431d802b0bb601d414c8451155e2a8c2548f091c061be427a908b06a92c2603e8b08973f150c07a4653810e2f7219ac33501a62e7c2fe85f90ca637f4631c7e90b4d2e7e77a80d290d312ac5cf47a5844e1e9219ac0d3066a1aea069c63901a621a44368a2090d321a431c80d318c628dc30a863d002a12ac51748698c6e18e451885ef0d9e0b1c079889b094a18e46318a37069e034c4348c6f09ea2e22637c0d30c72318c51b86150c7a149439d86f91de2387a631c6370c7228c42f785e50c4212dc7b380f318b712ec44d46718ce214aa1b2d04f02e10c0631b8dc6827f0c0409f418986ca062258fc20b2329105620a8b1e98a316bc61c4c4f89d6380a625c4570d01312631b8e6a988f13d471a488389de220a622c3111b25310e25e840e987b069c2944c3b862e09aa61cc63723b530de11d8308986b010c8b14ab9986a30dc57c8599157130de2c9858d156930d64d089c10b16271202fc05f178e353c6c740838b4e16b4148849080bf020c02f8bba9867073c80041c78a76071c2ae4c2f868a3bba616c1251e05306e0399022980b34640858c7697ff13ec5774bf380d201bc5f94bfb8c0a2fae268844723d52fa6187830288ef11dc23a8024910b2fa44428beb083a32ba5f7cd211a1e15bc6794be78eb611247834be5807a07e25f1c6350c7229825f0c4b70a392f7e2a282350b512f761878bdb846e09ba3f3c52f03ce1f9a5ecc4fb09ee2aaa5ebce7d0c452f565ea89030b1224025eac58d0b2e257a0c9d1b722d9061e0c9818706de480a5e9c16702e213c48fb427580da09d43414bd180da01a460942c9859205625dbc23700592e8687684eb1d151b262d8829b03c61b225cfc4b7096a2aa25cccb9915a216cc50b4b998b6216bc50041bf8b1614bc0df47e78b1a154a3cbc1d90da10fbe18b830f124218e4863894507de256c2d786410dae080c48143ef862e25143f386f90dae14dc18b879712be2e64189892f061e24844a78f27120624ec2c984a7075e115472d835d2366087439a870b07dd1f9e18b90c717320c4c497830f1242253c39d8789114e258429b87e71e4e114449d84a70a55) (ReplayFast.packedGroup 6 0x71c6f6855b0ee6120c1b485e2893f0dac6f687730bc511762cd858f08aa26a21b0c31b06c239846db41c78c02071a1c2d209240a1582152c2e503a246e415285dc838f17e40e3436d9fd2002c170d1dd104a1d5c1b641c785c2071c16f436f89fe319a143c28703a10d9e80691cc838f071c149433980a6002c30f8f831f7a14d402285392236082c1f94291864241aa13fc00b0611085e11387d4830f0e7458841738b5e127a0a4c5c70bb5014e148884b05220ae4029827f02e60ce42c8814906222b840828db30636311457684e30f3d0526029814902e6085c19c859104fe061c4ac433980a605cc13f829105720ce465f8311159e04146d9879f063631144db433980a609fc0b98149042e23fc0c3c4eb0346061c5f08ace82e7014c13f863502e633d2148c29100a60ce42e1827e8673014c19c82910b6e2c0219cc6090c6a052414885b700a616242cb898113220c843268db506ce05cc3b842918bb6014c005837305222d6c13f831b02920ce42c4859706ce05cc28d899086730414567429180a611440a4865b04fe12dc148856d116613a43b487370a56069c10b42918b12165c4c088e71321061e0c384ff159d061e27f8186842f2a342c8898e8363073c7a8826a82e716242cb85af1351052610b814902e63c84849830d065e014c1b98291036216dc19c85cf195d0ce60058a670bc5085e0a485b700a605cc15c830d042e3e1c65741b18886176422f800306e105262ed805306e605cc19790931e42002c22e845f029208e40968003113105260b9830d065e014c1b9845d08be05241c281b106e105260298fff06de05cc228827f0c1247748498137029212dc8318e0282930ce40a4427f84fe27ba0a4c187096218842c4859717aa26a4276814882e7014c0b985b70b8632ba67ac5890b2e061c89589a8995f33d413f8caf030d33d64f78b01995e2b3e4d7859115c10ce62c485970b6225ba0b9c17300a6002c1b983390bb527be4e1859115f505ce0b985da8adb2b3c2c889a686df43141b3c5890b2e13a44d4427f8b12165c4e341878c42162413f417380a60dcc22e800b19f21774057805302e60dcc22e91dd06ce3b6c0c385ff0bf2150c248840f0b55061e2d385a9081e008c11e41738bba0a94029800b06e62c240b9831503560dba0b9c00b0bba0a940298373161211748ee89ef05b60b742b68ecd032a061c2d385a90c8605cc11e49ef841e073c2a285a88bab121c1fa848a86e72c041b98b0113de2672028c0510b5502e623784ef028203a426f405399ea0bbc05c861f00a645ac00585d50b8233e653385dc80a73c84849832f0572187c22e845f19ba014c09b882a99eb02e430f86610b8203948ee8dc491c70c4c4714cf38b824772631c62109750ce619c833716112d6e1a5834916112c8e23786048173170405c85da87e7221c62d40b98c3e3e9405c861f07e60fc441b882a9613117422f80b48a7f0d2405a434186820d0c05a40b98b8202e21bec37d223102e629f80b918a615ca2cac5150322137a29fc61f0c42165425d853e908f068c48b453f8c42002c17484b716b614fc591857c8a7f13cc2ff853f090d16567c6862100160ba425d84b7108e2d6c2ca84f3026211bc41b86651611211e31082e9097612dc6b94595908e318c2ca906297cb09ac5f2826e96b706cc67c81a716b5211e423859b0b2a270a332c665090d33be30484e309f6380a676c43f10f11476271851c831b0ae4197818d212533ae2798603161e0e8c78a48cd8b662332674ce5b1e7a39c266ecfab05c9336e1a28c4499ab082c8984cc98a7a316a660c31b020932fe27489a6997b12a44d74cb7a02226ba472c4ff11c932ce19c80b4995f13fc2548fd8995b068c655c4ff17c132a618790d2994b242c27689ea994703cc2c34ca19cba0c6c648c1990125322e21d86b098c713ec4c44bed89f63f9a5c8c4f50246001a2eac5d51f4e1114767401980ea00620adc4f702b517f62e18eef0d7617f42fc8c6306092e0604985c30d763754779401990da00625b6c0f917012c8e22588788a3b12a428e48d78a5e182c46b4b21964227c24f7c5911565006600c884b8c3a30ba35fc5af14c5006600c86bf14da28dc00287a986361d362e1865a8d7f00643a6884b144203e425b8d8b0c161afa3a6c19d028a06cc43484bb16d91c865c88e2286eb1c8426340198032107400c84e10e9a3cb41ba84e9153d0dd68d8886909760dd43d489ef0de61d846d98f8b154e2fb418d8e1f14c927be3678f6e8f5328bc0f484e30c1a41c48618a3086eb27b44e584e306ea430c4f7474d803213a454d44d586363a6a00cc019127624dc492861d0f521d347788ed0803346c426a912910d2006233bc31b1da1006600c85b113b627d44e585c30c3a005432d86cf0636396c2a58ed0803329a44f88a330c3a00543678e5b0c7a093400c44d590d213548d880430dfe1d8430e8677192229b233bcdb30ced13560218a690c3a322a21bceef0cb2135421b4b218b662a6a498c39101e64492075c0eb1261107627584e91265105620a8b2308221074590436586ca05ba642c4f31136121c246847308e20ea4642803f06c9327e18882b9068a3f6c8c99174993b13dc2934c918086322e37f8014991307a44b34c85986a0ea2640c4e9132d31fe01f83a898fb12a45534c7b8c2a)) (q (ReplayFast.packedGroup 6 0x163c5d380530d961ab44b945e18bc22eb4735458f883e3c147ad80530cfe25b43a8858f1bf2273484981230c8a13bc4fd8edf13f1163e2d786ac883f3d6c782841f1432270c0f08ba70b1e27bc7744b1198a62c4220fcf5b1e0a107c0298e650ec21b3c31a8d23043616cc4a181e11a4b03e4165441f9eb627f402984e91cca1da439b87610d3a18d46918911033e03e425b841f0a5525b62b6896c9a47431437f49698966222210dc96904353376039807709b90c1615c8cdd060934862548ac2883f107c0ac48398a6e20e268dc637142920e62d68839005930ce30e830f068a30cc8894561807e1582686c0b31c711fae2ff87eb0b0d342e7909093039e342a1b2c4f3001a03fc1b24d0b81da0b6a67ed1a71d0a0b6a67dc9bd185a241267cc193012533d607c8918997f18e44c24673846e19ca657c64304e500fe066803f04e13266276842698fb17948024c6989da425a631c1cf22c125a62d785b112d12e2e27d88ea92db182431a8e651cd61d8410d90af0b5e25a2110c4ab2211086e4b685b3134d085610d8221042a2e2a5aac4e916a9313e25b913e8a7f0d2c29f40f58a86170c07a8eae87733cec1dc85aa855f0b0c1574bc7a316094a35cc237178e1ae2124c24902790abe15785aa90bf217c6d24b81a25626ba19fc1e31bc90cf65c085c3067a0cfc625cb091de530c6505807d15892dee6738c9902222dea5fdc95b03462a3a5f9c0db08c1056e0d1815a8c37186c29e8f8d17f6174a5f4c4eb12b5198e273866297b30a648424403a33a100a26dc95f09da2b5214bc5f90bf60a5c26d45078a0e2bf25eaca290346247a1c7c38f00492f4e31b8639144d0b7e30e82df1d0a19725e5cc311f9d2f1e2fc8008978716a42d58543081d0d9e066803b04e1022e04585ad0b5200441b34b0196020c1223bc5c70b510e3e23b838e974f16d45d344dba0ba44d426d4bc1804a10344474bb58b62243207ac0f5081e197c0588f94852f0a5c14785a8976318343058ae0975b179c6f244378b8610da5d5c5af0c8119c60d386708173434405c4b97833e2e5a5d3cad30b662862442c6350c6e2bda20ac5af0b62277212bc4ed00fa095a1e2c3c5082a04344424b1f9e7637ac2d343b7876e2c7c5994b9d9e922e6e2b585da971f16cc4a14475826613c423a840d09bd2e162b385651aa52c8631a915a8147028c1f38fdf1771040e0818b20871f10341c7408b811609aa0a0c5ff0a2e221a010c02109de10340a04b478c6e18e452a4b3989ee2bc259bc4470b552cd68af84da931318e452e44938afe2bd427b8ae887d3479459a84f715d50f9603e91ce87c712fc5e043dd9a320f3c68743b7968e045c1db43d787ae26241f483dd07c62eaa1e2c3c5092631a21efc5b3132d0f5e4c483e507be0f5c5e343e597620f946c14b2f97a60dc24c4c989165e0f641ed8bca965f2f0c1f08d9e963f48045a24b118b821722580cfab05b50b861708fe8959f314c7a48f2e957313fc4d14ab78a1a2ada38dc71b170a15945c74ab780be35ca537c5a90b5601dc32a49899b0a35fc1f38bac85c33d74170471b8ace1c6a02fcbd913110136026805e8d6b2b8c577850515f911ae2358ba31ae20f3c6b642258d6a08924f7c4b115c926a64d484ed09ca243a4d4c90d09ce27ea12dc63f1ce60a6c12d48f58c1a12a477f48d9939e2ce4711454f8c4a1d843b1873d0a9d22661ca8c4a908b03cc422484d98ce2cdc87648458722220a41dc4ef1e19096e0a881e104b5207e359821d81f2087416546b78c521dac37c87670d6e0a6c73981e1044a045c87c421d843a0482068c063006600d406847eb81fe03f45f547e189c625022e6c5cd033a41921b9c37315711276308849c8bc317942f0479f8a822c7a09fc18f027d1d5e00c8ab68e5f01ac5f9470d8c722362339c83b0b51126e173849a8cc718e442640fb8c6a03ea1acc4eb06b1087e2cb821e8c7713b43f0462789c621122f0c63b103d1766061866284ab16c412a45d789d64332119c72f046512563e084948ba344f45f445cf830a2c0a2e6c1a71255172e03488f48b1f2b4c276895c88bb119428288d887e7117427683f28b0329bc32c457f89f61faa2b6c4e909d623e22acc1a31ce514ee0ec855c854b0a94135451b819609ba05cc0b91135127e0929036893324f42768aa08907172c2f0404d809a16045d383d9176911ae5cd8b9d07aa35a222ec95309ca250a1f9c4e715910db623585da80a709fc029420b8a6a002c29c855b2236082c0eb41c78ab2071a1b3c5d7081d0d261a485d10cb5075e1cf81d686c313a43398b3086bf0d7c32241d78a6a0e9c1f941198a72187c7c18fbd0a6a075a029c11910ce014a107c20f23723e02106c61f0b9a08342bf4339834646ca169c90b0b6624ca0e3c47b0c09046619c862100a6072c1b3811906c2182431382d30ed2071c39b836d0b222a9c1b7893886db23dc1b7899886c312cc1b0859118f90d86254899885a718242cd858f08ba26c448084ff189d0a96721826e838f1c344c3411986720d9c31080530396318c08c849f054a0b4c04981c6854b014c1b685ff0c0217e429d84b706c20a921b6c053070a156c2ae83a7096e0d8459780931d6d0466029862103960ce4631811906da071e29b855b0aba0e9c76a8101113604240588fa313a904661c281190932) (ReplayFast.packedGroup 6 0x153e275858e8a3b2c442b943658e6e0882054c2350151061e04483648263171c62540ad830e02b2054c4f1026202a228cc023207907b60f68b1c89fb479c1a544c38a8e0d2e0fb80cc867f16c419f41b989f606e426142c1981a15bc610426d9aea15bc6aa425f8b6207a46df41ed847617420dcc1471cb902d611b835881170334782808b016a29d44a181a3218a014c0dc8ad3158212a45f082c11f3506e602980cd1e0a022c05a8a751286068c3048b77208228fc15c81b913fa0a6c4d340b59e0a022c06680b5218a09b4029834b0c1a18943b487371cd618e412f81ed05921874617891e83db3c1404580cd016a43141368053069618347358637204225740f68af086973c1404580b5019a431413680531296097c70d831b20421d34572426d80a629fc25488f5203a18e4548884b145107b631a808b1e0a431405a80bf007e068c2548a1917c23c2c5c885d6816b16cc05a826d1e0a07b2136cf05019a022c02982b904da39943b586f9091a18fc0458f050dba32b4503426d94fe278c77e84a909fe3baa05acf050116033431f80530a3209b428e854f0b6a183431287610ed21dac36d87370df20d2c27e861d019a0d2405a8eef01ea0c6c90a434b869629722dac08b1e0a2924572861d03463bbc18d80b50026049456c454f9e0a0334045863f00a61464136831912da2e9a28ec0531296257430e85c31dde196418d84f5102d09b6732875f1b6a14741368bd51956292228ec94b114e247a28cc92b14fe28a430682b31b7513f630687ba86972924164c4a9059109b63b0876b0d9e1b6c37c88d884571d7c3b58db50df2279432640bf8c6a262205cc2b90919022e029808b0d9602fc05c803f0fc213ac2a78633072203cc441822a84bf1bcc37a8c7d0dfd06e60d1830f0c1239945b290410ec20c6c14c869d1f5a09cc0918b70817f02e42d8863f019a022c0298f05007e241c3f08415034632ac4fc40b9819a022c05c8053017e097c356826d0c72235c2b6854f202619ec3198391094a13bc07984891a4206e42e9426d96aa186c2a788450c65097e52290bf0c72404456340bfa04243045aa83210a3102e605f80cd011616d448880b909de097c30e826d069618741a48eef01ea0c6c1138e9b0db61bcc70d434b84f63bbc520831b2056420a136ca2314e609ec777812514ee0c6c4518e0d2105097e53d8acd0346147205cc63f0116033449884fd017218741a48bf10b86191477780f50cb20d2c12f8df10c2d02e630e808b00a6228405aceb90c3a014c78283490b863bbc469831b06960a8c05a85df019e2d6c13680b9044e12948dd48a18b863bbc31e831b09ea205c51d44fd819a022c31f89310b62068c27e8acd0a3b147456344fd81162914029905103460acc45288a10c4a38bc82087610ed21dac07986cf0e6e1be444d820306ae2b1c252831f063a2f8429584fd202d24c60298a7b1446187415985c31dde196418d84f514e218346d98be11c5e1d840a390f29223014c0668927128e18742e18eef0cb20c6c27a893f102f18fc30684a90cde389470145b5863225b42da467ba026153c49886328c371f5c30d8637147908ae4fc860d122107b601f8906817f022c11585b10c7e014c0668973033a02fc5bb84b1147502fe73287690d221d84367869d0c12067440b8e77064603e410e82cb024205640f680bf0cf525ce51180f91cdd08ae2d88053019a08ac01f87e0920f212c5d3479180322a82246cefd1c5635da124c2990cdd08ae732876b0df21d843678927123239c48f090550ea2396c061822a812b078c12c408b812a212c045409589d2022c02985af007e153c1c8863301e6220c36590211a36241a045c5af0d5a15b412485af012a014c2a78633072203cc44187910c72235c73590130c1a129424684890c8617fc13d808b129a2b6c1138c2c8f23014c2a783910c6603cc44186ad0c3618dc4be461b8c6603cc2a783911cd6404c3c8860d094a1224301861b1495092627485af0d5a014c810854f0c660e4407988831b52092204ac5af0d5a033418c809512db18744b6409580a616bc36580950c72241c27688f0920f1b2c8108e411cd50256483809513b125b676d84368bcb089c8d440f581ea00222a7c54f0bce179461f49118d9626a462489fa91bf1d0479247e18d9624323ddc95d13de2db452e46dd971e2442319cc610bca17bc717402188de00822c7c4e90fc1147e3dd8e368417443c105449f862e32121bac4e706e9093e31f824e8153337405442e58c22237a09fc633027d03ae27780eb11350a1e14382e4819b21b4066441f88ca1c32066c053019909268138e6a819b107c1898ec1019a42fc124841f055201546bb822710a2127c2d78b4b0d5a33ea24fc9ad128e291456681e7093d0926066841f1e0a42f41548055162635dc113807914ba09247ad895c8493214457881251dda1b7437087630d461ca4314862502aa17a428f8748819b163c8d8841e807f08dc066803f06ce003400888830b9e18041248f328b9f1d6c5f3840e8b1f39943b086db083e3c1402a8b13044e173c4b9885112da16bc2c7875119ea1d524b9ce650ed21cdc3b086db10a225cc48f8953096e328474d49739cca1d843678f73171629422e7c22f065e424c0498ded0b9d25b681086ad0ad9163e4bc88f920be269220fcf05083e))))) (q (q (q (ReplayFast.packedGroup 6 0x28bc72d86d70ed638a45be8aa882eb007453281751c522aa20bac01d14ca3e3c270803913da2aac1248aa70b2240842d98a96807305d449a801d14ca09245538999043e2aa45be87610d3a00e45178f0d21260cbc2708123012603e47b440399556087c5548039154a26641248aa70b2239fc169c1d91e09087e00e8e2914c905d68d88039154a00745328315225900760ba8aab0b8600720bcc76103b22fda00ec039154a00b4113817515560924553887b003a2aa40bc8a2f056626645be87610db61c0c32d417980722a940168bb7047611b20bac039154a05e451781750b6e2edc439802c82eb05e451782b90c8e00e455281750636087c55481cb00a624d454b84ed204216cc77e89ec843f05e4517821f02ea0c6c1248619115e2664235830506220b4a182c2b918c60c12235c29b0ba627b20bac24902ea19341b4c7890df2387a10fc1d900723c145524179849205d4159832102f23e2432681d90f061e2436d86f904ca46a47388935044e0a641208c3b13d905e601c8aa50b6e14dc01682270a76074a0a8c321043e16245bb90550d961db47f9866f018605e413e8c8a807300e40f38998807305445178249154e14bc72d86d30e8226642c680390aa105461248aa7133216341b48a65008605444f68f0d09c231ca0a8c249154e163429780430b622374364867902a21384796893487730c6c2e9436993320c342a3801915560924553887b0c8a138418c89ed1ffa16c446f4319861a08dc154805517ba2f947fc8519007a07346ff888f17ce3eca16dc0530cfd0b4e49a80f921461aca124c5c10ae6314c4408249051714f42b98c53209109264cc8aa9154a00645558597051627b43048bdf23ba29943a88a2f195208dc187831b04922f92145c5970d95099637c86d70dc62362119ce5b1471052655e8a6d064228da09ac2d3204224f2075c955122625140f08dc0814701dc07590530146103c05080b10291028e07585e320a601dc16d84d70996028c7c18535008a316a077c1f303e20092051c4cb03b20b6c26784d7092a144c091829920a603ac03b90bb01de2c2c84482331f1e04dc5f580250ab63c9c30281c900ca0ee414585a91c1616dc0848f1d04ca121c09a80a3094a181c235862b06320da429090c70346244c4a7896111ea25121b4c3690a43014c290893086330c641b4805307bb0f745b44369a41a2a5218cce7706ba431c37986f10dee1b3c6da8737058a17bc37f83190b662b5c5988ac48633280419c8912826b04d407c804305a624cc49e836112690996079848107a604d620e804305961b5436b86a30c820b4c0a981a30086276c4668a6281df132c85d82db099e135c24a80eb00ee18f42ed84490b3e156c79380ef17fa09947f28eb506d2299c766813502023132132c265063218640e5463d85b6133c32244cb81d615742cf85da850f17e4300828722b10b6e00384cb1e0a03ac2ed85a30cc23d5c31e81950cf63ad416d467b89963c140758e790c8a0994723863c86172c2c185463d888e125428a40eb8a6e3c9c075443d9e8e17720ddc1bb161103ae782863d087a3ac47d1853708de001c0778619092a072c25d80ea81df18146f080ef012118f631e84951d8918f629b8f2722d515d64c989830642272224ac6bb0b86111c75885db0bba3e8c2858494852b024c189851a83a30a540e882cf0ae91726027806f08661a0a2c0c1a703eb25940fa81e113c5042e62e810b19250d460cf83508a3b079c644438ba252187c2e085730a3a0e2c20691b10b91147630f853d0a2e14746758b23050914768d8861f0a390d1e33d812914250a1630f882a847b27948318ae4822b47ec0fb4113822604545b4418ba252072411e8f47031505c60b883c707c22d820fdc5c317e20cd40158ef701b610f40fd8285001217e42c08eee850b2c1c285863c83f70cd477b843d0056036c2e188631786008c008838d050a2c1c11e81fb068e022c18885fc8bcb3ccc300875a823f17cc2f2811e93f71e2445349ef98f2080a12ec53d0b5209740fb49e5a0c62ce20b8cd0107aa2d7a0b7cfa90ee5035e0b880d702dd276604f8eaa8913221c244410d98aa2d8c0868c869353067c59d498985be0eea4b9c0530ed925b649d89f512970a6c46647eb87421fac2ad493f852646e47084303839e0a4c1814931980a32c2495c5ff0f7a221a28dc51b0549035e0c280d6922318dc64e450f86360c846228a5e870f3a7c16183bb070e13620adc63702b51346268850e920f3d1423b446d8c3a3bbc0ea834508d923d625385b308aa175a051c0a32389229623790bb222d228658781c686ff09146b0402188de13bc29b8b2300420dfc587489d913a161a422c30f2229205e4e4858d15fd1d1e11b8efd06b20c6c3c4864e8e4b0acc30884eb0c6a04942328e63210216dc392872b0e8e1b8c2968c9a8fc339d481f8128831b342c30f818c81cb187c3308dc501c91eee31a863913b107fe3078611136107160ff81c48deb18d465f46dd8c6a41f216fc7f913fd0aee00f82bb05bd126e15c832f0936424a33dc19f122518ce5938e188c3713cc07f8c350b0d172629e80831b9e172230bc4e915a90e3e44180ff01fa19541c745d78c6a3f422e9c2b91df9107e562894514862b2c27b841e886f187461784368ba313a456b45b5a176022a2c7c1471ce9) (q (ReplayFast.packedGroup 6 0x13563f581ca881f219c0e5438d8a6e46f41c6840f016602840588906892b170c0ea8f2f044e135424a463d82ba0922319c83721f6220a30bc1d9011508960f3829b118a0892160c2c1185517f6618894e8bf3343c68383c916d1176627491908b7f2bbc0f389ba8b7b438c40789548b4b07a45064347868e107e8d88436868f12e425290e3068e169420f895501f2187443690f11516054c00a812317f2211452a441f89720d1c2d290e3094a107a2d2c86d172d107e31b874b0d461bfc39985a501f2198c0a9841f024621122d2c129129d107e0948a4c868f12e487184a510da2e5c4258b470dfe1d2c7bb87330d46107c1a385a509ee2a0c526801b129d16964aa80f921510d1e1a38a0a8b3f05cc3b0428b8b820a2a2cbc17b16c1165684a85da8b13183c3098aea8af3315c78245518d9e14ee4bd8f04887b10f40164513a40e3daa287c9d7143e0c844f344db952a068c4b044cb81620284053888c888b000c6e2415d8a6e1d6c0f881f30f8a1034012410183463e6c314831b16fe1da201dc03b01d2057408043e59392264c3d6898287bb1414543436b864225ca198c4f11e190a8615085d90d8d0bce2ca850c85e312f46e6427fa1563ff212fc0530d95095614c86d905e102a618b827304d60224054411589c23722085c1a30df21a941ae8bd92095004e12f8aff0c6a042c12a8a93022a257c0098a5f15aa09fc57c85af0772029213fc25504fe07c40f982f28607190436b8d2485e709540098a5f11c208dc3e28bc1190509fe08a8255002600fc52f425f84be095400986b914bd097e12a80131076297a12ac9c5143604544af810b15260a6c3598a1b03c2042c549829b022a257c37986bd07ca2b5208ac61704fe2bfc31a810b15260bcc50d8255044e04547828af904be0a6c4e2425585e6286c13f8aff04aa2bcc27d86170c6a0cac57c85b103d20c0c3b886410b6e383c36b85ab058a10147be432b90723ac2181c6350b6207a432090ad16410bce0098a5f0622238411b907b05e617142e382a30ca50bce0098a5f04fe2bfc0858a93002e2be411b83110ba60c6c30b863517be2f9456a82990b5e372a12ac01314be13c412a8f0d143509560098a5f15aa04cc278861704fe2bfc31a8311047e16cc32086d704aa2be478281d9200e217a12ac10b1526185c13f8aff0c6a004c52f8ad50b6607a4287825485bb21cc0ea427f8026297c18883450bf909563bc864103321b5c8038fc4843f18e432086e3141a07646e58e9b0532089c61d4013802646c412a401384fe0c6c10f8aff0c3a042c549895f0b8619640d184f506ae004c37986f7024a1b3c39b8af31c46319c07990f484ff087c3a68afe84ab271410f8aff05ba2be48cb8e5b0da61a5c3a08a1b0b62042c5498255044e0024296827f0aa10b7650d821f15fe0acc4e2911d04771b3411cc5c303aa39341138e9b0636196a10fc21f1cb61b5c11d421f82162a4c190821f1d361b8c11d421f83b208e414c82270482286c61d821e8473042c549832106aa1be43c4810b15260c8431c835519d21bcc36d8e9b1146089c09182390c82091c50d8ad50b5e2be48d1821e8473042c549832115aa139411c423b82162a4c3c488a715cd08e657988cb0c65087e0858a93064200144af4215844e07640e9419185520c4c41291dd08860cc40678bda831b04e45e0418181f2067c885412d8b661a9a085cf5b0006297c56a812d143616cc26d86391bc604b450d800314be0acc085412d8006297c15984db15aa257c07c8e230d9a1b5472686a3025a04944288af2825b0bcc096414f96062c4a096c15302ae066403e80931435042e88e89c481db36ac881849c81d712ac3f040ab93560784500402f805200bc599407f89fe41a4598405d87ba01741ea83cd16c5017668483e716c1011e25e850c80071e3c2b081f7019a02ac790823921260c3419780030b4601fc15c804714ce04dc43685131eb61e3c2b081f70476126c1a7852101d601741f48d4881d734ec32284cf01da0dac66f840f0ff2042a03fc5df00fe0dc202ec2eb00ba0366141843b1d0e19248f8405d85060bac32284cf01da325c0c083290dda1d4c02e84391b9e34fa02ec283057216f42bc805c81573d6c79080030b4616943c7856103ee21b411d832f061a0ae424d834f085602ac2228447081603340c6852106d60fa46a48d3d05d60a0c02e874f0dd20ca4195817719c9017614185bf0b7a19242b18d3f060615bc69340038572011c849832f000604b402e85c50b8e299c594405d861a3c8411d82b90ae60c0c197853b0b4e17e410f4003861a3c8411d82b90ae60c0c19780030bf2087c16e4003861a169c76d85c50b6e0c3479082b90ae61e3c2b081f710da08e4113804721260cbc24d80d90b8e000c0c883710532085402e8dfb019a2e64290888503ee0fa42658ce51806317c0a780ea842b0c3479090930572011c2e3819104760c0c2db856110da1e3c24d81f7019a22141f485211732351c10a84ca81b30ab41b880d90bc515863c789d5065e028a29dc32f061a0ae45804521a1ca11b226bcf270975132e4e489b306c226aa236c9c103c2285a235c6510cdd10be32090ad1cd5092600b8560807310bc453401d803a29944368038843f0c34182417581f2067c8eb4039933200e44f6801d14ca092455381e102ea) (ReplayFast.packedGroup 6 0x230c1fc872b0dc60a4c795883c8527020c0cb88c309c618dc149881507f21ca43a5801711aa16bc44f43f980d60c1673a88b4832f020c1498815032e0cc441e429381060a4c461856710de01ac037806900da0c1441e884b11da1fc4791829b03c21c9a182c06b00da0c12149c08300d601b4149883d060b40dc0f087f08527020c2b3886f19b6311444f88ed063616cc2748635216a1fc20cbc08300d601b481b889f03b213a478185af1e0a2352041c5670105058630c8304810744a40cb8083236201ac036829302c20bd419086db0de6387a0b0c06b00da058440c4293a3621fec034806d0f9a069c14d81e1178e39ca0cbd1b10ffa2074035806d032d0a3e36d8f2a832f40dc0f087d282c347243fb4083971218547778083236205840cb865700da01ac66885a900d601b429e854508460b0c666856f0526332a0cbd1470c2a168c708819709a20fe20b0c0830c2a46c40b085a32142384441983f882c3020c0b087e90c2a01a403690192142063c7da8c11059a3e62041d1b10106058463d91b100d601bc0368ccf051e170c028416182c2474a041c61500de01a40368c150e5e1b8480c8e1109a6168404146e18c2a01a4037806d182a1cbc1fc828f031e20cc2e18f948dbf3cac40e456980d601b4726856910b2232417a882e8ad33934707806b00de01b479184c71e3e210a04ac06900da02522b3c6df0ace15a40cf8f5b0f8515a636f8567118601bc3f988b48acf159c271806f00d615a426284f51b563c8c7c388ba8ad301ac39586a50dc60f7c795849b1eb61e722b3c06b093620bc79586e10d460f7c7ad87b28583108c034806d0582159c6038c090b46159460742c188461d34034806d182e168c160456780d2159c2b48c230b462f423a6c06f00d2307c605470389d613a43d546df80d601a47148edd107a3cac36f86e10e261a8c7f287c309d6055c07988830e0613bc6f788148e070e440378589113d1bee03586ed9e260f7a2e7c1a71cb9061e2ff847308de11c42d685cf030e00922f2cedf1b56048c20285e48db3249c8e588f88d930c44237847502661dbc30d8b0a8ca7194c4414337866e32ca363c945034629e20fcc5ad03f104365e5810c8a370aa428d8fe88b5b008c2a285ac839b07e40e685ad846a0cfa14ac2a905290fee85c81f8867f16a45b385ac855b264c0d189028237264c48189c90c6a0292089ccb50226046a01bc045006e0fea04fc52f0b1a0cfa04cc09d013e02641568b0918811aee0d586fa8d331abc2f1411b968a046c64643d7833e2e0a1e9c3d31c7a0f5a33ac273006e19d2341cae514920c8453f42df85be37a2258c4b1003919fe0d3819f121119ee22a88f88cdf19046d386638dae1e5232cc8a3028e388a2ebc4a70bad163e2c781288c47014c312427f84fe453a2fccdcb141a190414c81d90dc6485413545bb8b5e13a433c42798c1a188c3b48737206238fc27f877f0b7616e413c852282e305c42fc4653862213cc0998f0d22c919460d380388c7b2d6472d45178f8218f20c3c317030d11de28b84768b1316cc63444b5896a46d22a0c54119a911ae305858888bb114c44c442f862a2cba1f5c63708b9082e30f820a86c318d41b0424d89d6092c126910c87bf03e427590f6817302e427983df0e02261a1efcc8101520fac4bb801d0c32069c01c89a3017246c44b384ab002a0f7c5fc43eba25202e61f5801d157210bc4c388f7008602e42558b42817302e42358f0502c511ae217898711ee068c1f589a3003a00e44bb82b90b621d1c4b3442f87d6268c47b80a9003a03e411087330d9e126c711897687d702a43ec8070817323dc0ec80b907d602a4173898701f2067416586d50d9e1cdc37983570636406427a8f9118cd0fae05c88f703b202a44d183eb05ce261c07c819d0596016c36a86cf12ee1a8c379830f06ae0c6c7d781231f8e406a1f5ced5134602e447b80a9003a13fc30c82e7114a081c0d986690a1a08e607c8c58817322bc054c23903b23c140b18c89132e268411c81d91e0a058c2d780191346022c1f5898711661d7c3b587631b6a1be405c89770fa239c461c84f5053202a44cd40b9934208e40ec8f050032268c1f588b30ed61be405c8986823f0c8408f42399342265c3ec804308d609440b18f05190210bc2d9896702ba25dc72d8e7f0d9a08e44d1415d8572057442b446b80a626821f5c9a1019a07641f5897700a6396c36b876b1cfe18944d1860b0d32267a1f5c3eb0ac2058a1f5c9a1019a07642a3801900a6268c73f800312ed058e2358a6902c627c41f58a33133a2a6c0818651225224da328c29b008613b43f7419185520c3c11b8191057e2f920c8c1911df9058e235816314d111ae1f580031465058e2358163156504f67fc813c82c70fac519830f0c8a0ae411b8efd1e660c6c32887890df20d641aa89370532058c5ee46518eae3d3c5c985b7155a133c2d5446b87d61edc51943eb88d60fac7148a6887d72674328875706420fac8d889f08ca31d5c49b8651168229a2328ce2908d71d5c55a80531cfe07640458757156a014c73f81d908d60334534446b8eae2ad430480530c4a1dac37c87610db639fc0ec832120aa39c42358227053230ec4f8443d887a3c12048c5370eb61f14048464d8682174a289c7b70a25075630985932065062e782818b03a9))) (q (q (ReplayFast.packedGroup 6 0x4fc3114069804a1b6c00a86230c1a3cac41640679b5a188a010c0250db61a7400a806700d601b4037806904be020c78281d9011a188c2f486070bd60db401082f7105d02360128015011a108c3058622811b1a74037801500d2097c0418fbd011a3e0a041c0831dce1ee209fc60d117501be0378025002a04fc6d988aa827f0054841838b084501be00a86210316103a034c0831dce1e62012c0250db63cac04180150ebe1c743b387450e461b3c1a7806700d601bc41380690ff604fc16582c501e617cc2fa82b100a6094441682530a6e3c143de81f10f9a221c3028f3f0c3a108c1078843099220bc277863311360a5c1d08b1f094a208471381d501b209b209fc6db1e5600940ec8f0504a6079c3e640698db61af4034806d1632065c1698252804b1c8c36786bd00d601bc034806d06be04fc01281d905960b1407985f51106055c0cb82590382224a0abc06b00de20140ab880a804b04fc1af80150ec61c8c36786bd00d201b4782808b09e64164012832b16322014628880a804b0c440338883026611d407f80fd161630dc012413f86be1c4435e806f00d201b41c8808d1e0a05a458c88050b5e04fa0b4c71100de01a440688970b6604fe2748426811b0e4400a86cf0d7a019c0ec8169008a0b2c16280f305620e1c1ba839f07420fe44008807095a071c046909f019613cc188880322ca07b409f833e838f005402983a100de01a41498c25184e3074629888105820b640e343f98d7a1a7404180150c42065c0fd840f1dce1eaa1c3c0150d9e0b142f9873d00a6154a1bac80d032e225a1b6c7230d7a01ac037806900da131c31f84e704b21e621afc30f1db6020c00a876b0df21b3c1af81d9091a022c30182b10c020b1c3398ca286bf1b3c00a82f50e460b142fa832b06be22442f2889286bf00540298250865701ac037889702ae22f217ac24903b20b14158828f8a2e215a0e0c63f098d065e034806d0381055e27284c6812b019c43f4083812a00540338157032e020c04a80151166005403588c91dbe22ea0abc083002a01ac3ef8edf0fb9020e04a801502ae22cc041888b1b621fda041c86d0105055e041801502ae014c17a87e3051e3c1217ac01504be21443e4429380de01a40368c250b46305a147c06b00de01a43c68fe51c86309460e8bf50146133c1af419790fe2df42114157802a020c04a80cd16fa108c67986610b8214f40fb844506da156a04ac0830ec2065c0ab86db10a213bc04a8f8f04a5025636d86bd00d201b404a41578ec21c8c035806f000621b40ab882f1e46210a129cf2b1061025658c8094832f15843b0872300d601bc0ab8197062621b44218f231db620ba0cbcf050ff61af4034806d03b209642d9882682af0a3c3b0409580063cac3fd408381060b4c04a88608107020c3d1806b00da40dc894881c812b079c3e94083802a02543b080830952214a041c0830029025600a814501160764427806900da1af436d809503821ff204ac0150116076442780670dbe014c0ae825110c1020e0298628802b020c07c82530ace1f4c04180150ffa065c035806909d6055c34f86a10d1e1a5c149809510c2147c1eb88488527094c2b380150ffa16cc427425384a6020c00a81971dce068c34f86a31c0e1a3c37b91530c321f248c1821c84a7094c0ec8f0504a607a40f087e284a7094c0cb8619010601ac14c85e30c5a114425280f9117d094e041806900da094c79c86c28107020c00a8799032e019c037806905261ecc23784ef05ea185419587af10fe38dc3d5808f08460e1c3d385b308aa0ebc2128b0d0d550cae041870285eb020c3e38703010600543cc81970f5e1eac47a91ef0f4d0a4e2b38083002a1e64035806f0c6e138c14987c71e461cac39486f90e9616cc36c4293832e020c033806f0c2a21fc71b84230f4e1ebc27b8dab08ca184c1d784a722090056041806f002a0a4c17a87b30f5e36ac39586e31e561ae43ce42f5852600542b382f510b23b9c34d8e4d1e561ae441742f58ace01ac03482f510a613dc232819f1f250bd6149819709ce01ac0378ee703461a6c3518e0f0dee45bc2624293802a020c2b3806b00de0bd43d187c70f663c8c39586f90dc60a4c15c8f111df90bd62b3801500d601bc03482f5119221d40d1837508ca22ea17ac01500d601bc805856705ea3b9c34d8e0f1e4613ac2b486a5002a402c320808300ce224c01f85af02ba22f217ac4eb002a159c035806f10b23c8c39587290dc61d2c795881d046e213c2d7832b10c1005617a801507f220ec4214015832e185426883f90ace13ac2778f0d105a2074773869d09560052268c3f9010620ec3ce43f981060bd41fc86fb0f8e3cdc0798f2b0db6065c30a889b094a1c0c00a43f98106159c03586ed0f450bd617a8eda860b08dc7998efd099e0c6c7b685aa85eb020c187830505ea1e7414987af0dc627ea17ac06b00da3b9c34d86a51c9a1cec17a822110590c16041856700d61e8c376881c8527020c2b3806b00da1e7417a87a2832f159c43780830f8601ac773869b1c1e065c18288c2832f020c3e1856710de3b9c0cb88d5113e1a6c7268f2b107a1a84389869701061f0c037806900da145c29b88150b6609648268588832f020c3e1856710de3b9c34d8e4d1e5620f444f86a309d616bc3a58635109623b2041c083032e) (ReplayFast.packedGroup 6 0x2abc36087b7157a2c9c27d806c829327d45368125008602e40f0896d153d04960348aaf09c601ac15c8043062204944fa884b157a072c27d81630b6207a43a58ca70e5217d42f587491e522fb2092c06b00861edc00b837302c602e42dd8a9e8123418412480911d6101ae03589f5146e01a4557814902ba29b40f6893b024a068c3cd833b157907b61af814980d22abc0b184e303da2a7a035ca37047e01a4557806b05ba2af40e580b9127607848e181250d9a14043d2903680d701a455781630b6207a450684e5153d01a60359129029227d410b816303d228dc72d86cf0de6006455e806b1fca01a4054421786be01ae49d84eb029227d405c81e100d629b410b8a37141a16cc54f4217829227d40218f21042e2a7a035c14913ea0fe416e80b903c22af449d806b153d0fe649d814913ea058c021846f09de46442768a9e82931e1c0a441ed8b5e0fe20a4c423146e0acc49d842703da05747828a6d0292068c3cb442788462a7c49d84ed146e010c00c8163157a2eac132885114d90fe651b83f91419108e54f851702c616bc3db801300860cc449d84ed0dfa1d0460d80a887f3079c05443e5818e0a2a1eec91f073f185c72d439b857e30da1c3c63722d10e1627e815d0709026e31b809a870b0b7427e43759c0214921b7cff901990db60d98b0486bf03bc0e5433b85ba1b040f642e18b22166c4f940958e36025202ec05d0171084e78088af0c56082629c8f051d62084c3e088a083e71104265416996aa05a400e8a39108e3b920b4c4b302d2246451d836f148905a625989690672246c27f892282c30ab41f2415d90ce3d7417091dd104a110c8308f0503e614dc3b98539125633e2080c61d00a60402077d1b105b9019e0b08ae101de004c78281d900ce22c417387610d9e396c0ae8a4a81df0584570806702d207641048a81158622c428f8539003a03bc3e28a4b1cb61b5439b84b482d305847828ae082c3058400989b106be1ab20b0c9b102c22ba431a91ef003a16642dd8ac282c326c403381690676292c187834502c10cee03391ef23620db400e416984122a040d389b103ce019c619816914960c6c8a5406780ce2b8450489b10676231437982091502472c4d8433b80ce2b842cc801d23de019c5708a09002616c419d40679412019c1048a81141226c414d91530dee1cdc28f801d096a2b0a033c067002508264d8838506ea00ac5748631094a12e400e838714120c4c6f78edb09e62b0c2bf894d041222221c3c3750c6212e400e8385223a1b543488f5b129a03e41eb438586ea0acc24d8a4a86eb0dd457080131eb625341c2886d15d10e161c280530c8e124c475438590a2019c504437580260b9c3b086cf1362079c72d800314950db65c3894c86bf16bc561406780ce0b9c3b086cf1e0a076472d91291495019e78281d9158616cc4a684ed047e0b74574863500ce1a9a136cb8504d908ee0f4823a84cf0ebc13342ef8a7a15cc2e08dd1209219b4177417b8b2a177202ec10d076e01741f383cd02f62caa1a3c043119d07c6887811905ce1d8436785351e0a07643e0861f03e224ac8908604867f0b9c3b080530dfe408431b815686771ab44d8433593be1b04512432b865a1bac14b42e780a612dc31442d983ee022a169c82516de477213cc9cb146e00640b182db1471019e703876300cd005600a8278854300541504151802a0542160c01508b90aee00a8680856300543444097802a025a14bc0150d0d0a4e00a8666851700543584259802a0e6a12ac2331cfe272a129ce9101620422128c3dd152108ee2d888c683ab069c4f041c78b32162c4dc41bf806619d207ac07502ad01c66b281af177500ae173833b02d1008e0ab80f500e2006403a8bf115de3bdc19a802b159637344318dcf0b5e008c0088347091237ec1ff418d8fde2a2a038c07122ae063419a407190fa01c455740f590da06fc07a8019038e28c207ac0f503aa29440f6c5c30879075607a81d503b23c140458ac921d609ec57681ed0b2226da0f6caed0c1618e473591b11081075672d86d70ed61b3472680f51b66125456c41c79e0a076411d8e5a81eb03d453985af17a6216c02990dd10fe39ac3058a8881eb014c07a8a3d0d9609444e881d92362022a07ac2b30c3a0d245f88eef01ea0c6c5ad822704aa31020e0c1e7131906fe35c81fa827b04f48494197941a29520c6cfa31d6105a630a865d057624fc67e415782d22bdc0ab91ef156105a60b48a15031a097c578418d82ae219c558416982d226f42c8828515e905a60b48af115be435c6d984a90ec23c140ec8bd714ae062e36782f482d3204c0c54157937a05a457b859b02ae2bc40f3818b84a22b320abcf05137a05a457b859b02ae18a43b086cf03b2396c52b8561137a05a457b859b00b20f0490482e9174505a60b483c1051505a60b48af1137a079c0b48af115ea062c3698741037e2b320c5ce5b14ae0b2c89480f912ad05a64de805907820e144de8af50b260f0456f8acf1fd9055e2578ade827f090c1258d2c812b2e345dd856f179d0236285865e810708dc0c68f3280df16bc506406d9dfa08dc18d8359115901ae31a894a80d328dc9078a6c804b46c471d40218a0616e41994015802a00843b086230c1a22cc45d801500421d84311860b012a108a010c021004a005403486c11166)) (q (ReplayFast.packedGroup 6 0x21e043802305de2a241098a8700ea055c31a898d0b1a16ec5394023810e008c54580b9150e097c17389e10ec21b3c53e8103144e070472d410380aa174c66081568173021c19d886702ae3c1400c81d909663c643b0875f0d9e1c741628a7d03e2448c2fa8e271511008e011833b020602e452a90e310ce006408a833b02ae25540d1812506ae1bc46da918c824b0c6c2e9883e822b055c4aa81a315ba129c36e402382062bbc05c8a550046284c08a86c102ad04564aa82b90e8e2b72011c10321c6255404385b10046478c0c6402383d216c431a85ef110a008c162827b0da6004c3a09170820702e4081811500aa055c173875f1b6a04944a9825f121e174c3df8948824b0b9c3b586f90ed21cdc27581a31c360c6c2e98ee515b2097c502411585ce1dac37c87690e6e24743eb81a3148e12a4164903102ad040e05c833b02ae040c48e87d70346219c00c84b311521da439b9031148d040e19d815710ce006445487610ed21b3c39b82f50966153c08181a3067240c455f41039282243c47a894881730acc05c81d91cb61b3c37981031cb61b5c3b582e68173022c05c8e5b0d9e1bcc159810392aa068c5a486d10f52055a05cc08b0b7e255405c833b02ad02e60d1803915b9021e05c8e29010e0b9c3b0838502ae18d408184ff02ba2b640b98abe820702e4714808705ce1da439b838502ae014c2478333063616dc0498ef30332114425b8528817338a4043800301721f041c6808a817338a4043838502ae02e450789d10ea225aa05cce29010e0b9c3b487370ec21b6c1c2815700a60b6c1f98a5112a62b6419f82b31cde39fc2549031028e091c17b40a984262942043c08715de02a452a82b3168e16f42d78aca810f057404340a9810e25548498123065e05747c7809315de13844dd819903ce03e423482ca810f000c52a90e3142626ec0f0883f141901be43384b3003101b64a085990b7501a61098ad880bf2ed44a1405581161b040fb402b818e069429540278e120ac200ec3210ef10066013805f00d20064535849b146a0acc00e8f5b127200ac07c82c715760d9436a4019804e017c054816300aa0062021c46f0edd00660548163004e006402f8a35008644a405c893903ce13ac1814019804e01a4109801902c602e410186cf034e1bcc8f082ef1575017e177806880ab16bc54e40278152058c01387910b5e01b402186fd0e82306c05c402780da01a4021821302c614bc02a81d9017216346f2806900be084c0b185af004e2a644288102804f12f4034821302c616bc02a805f0a32040c7ae8def06320aa418980b903b214bc3078043145a21dc2d681cd0566396c5f280270da61b3411387410bee1f9c0e2825880bf01a4109816300aa017c35f8069020601bc786821302c602e42c6805503b23a4c39f834680df01a4109816300aa017c0ec806d144201bc5314055817201a410981630b1a021c081806d0ac6010c02a8b5d14c5015603482131bde0c4c1548055037e2cf2043c0b900d2084c0b1858d0206079c8d8834f036626a4673405f817201a41098ff900be0764034821302c61634297810300da010c321830f04c237942d78a2d03b214bc307820313de3e2436683910b6e47d45378463216d017e03482130172058c2c6852f0206021c03691b100d2084c0b181d9008637942d7893300d2084c3228519069e13bc0e680410366017c28689a90471040e034821300da058c02180b90b1a040c33c40a9842601a2043c06904260062036c06d0c7e01a4043821302c602a409280b91836079c3a186d7059604545b5412580d2084c0b182b3017218fc60d81e71fb902a6034821302c618fc4e582b3017214747ee8c1a810f01b42708f0d0c8a0c44652406d80d2084c0b180b91ffa1d0c36b81e309c2470c165806d010e2884322831516d5021e2c6808680db01a410981631ffa1d0c36b81e305961b1437c858d09c23e3c322831100da2494043c225022e2372036c4e11f1e13b412d8a6280d7021c04485d305720d047998be7025e1952034c06b02c601a402182e70ec6049405486a70b5e24cc035806900da04b41738763008602a435381630b5e1dac09a8a6304ca28b209ac06900d6058c036812d05ce1d8c02180a90d4e16bc30481030ba60c6c1158a62815301a40b187db015104b6092806b0032126403580690086058c173876302921a9a036c06900d60b9c3b18163008601b409a86a7025a05262d78790826b13846f7412d80d201b400e810509fe0c6c6488be080db01a4035801902c601b400182e70ec21b3c029812c802b12a400a412d8a3a0952092c06900d601b4173876102c600640218125000604b40b989ea825b01a419884bb09620ba455b412580d201ac0b1838b00da0b9c3af8db50ec2010c092831709763d8400e849f030e03fc7d090cf02e60e0c5ca8790824b058c034810313e6235c13c406d85ce1d8402988c502c501ae034804300a60b9c3b0876b0ec61b3c37c806b047e0cec0e580b9238610740968135145a15842ac8a6280d70cec0e5806905ce1d84367805300d627dc48584eb1e0a076412a856113b632b400e406b8676072c03482e70ec21b3c29b815d0aba076472d801d00da01ac510406d80d20b9c0c5876080d708cc48b884709fe13ac5f0406980d6000c53681251276052403582b900d2) (ReplayFast.packedGroup 6 0x15c1c880c10fce0a0431f8ffb04ce005202bc05f00a618840048a3b095239943b4873709fe319c48c838b148200844148187020a0c8c3b586f9047e161c8a280f30782454c61e875500ad017e02980090ba60c6c3b685b717be017c822801680bf0ae42c180eb0b6a020a004c4c30011014626c8016800f001c00b4009822a01445f8800880a3097c0a4805f0f7601440b989cc80a3097c0a382e702a20522004c25f05ce1dac37c805302921b6c39e805f0b8618741a48437071611bc32d88d300a2124418d853f0586002405b852d0a8a0e3c1c887810aa627744e681e706aa1ddc74d41518d9e151c1598e5b040601d45d388d7071628720a4c76105cd051e02f825f05ce1eec2cf89dc822b0b9c3b086cf0e7a014c04581d9022a16bc45c411580a6022c0ec82e70ec21b3c39e805f117216c4102405f84be017c27484e309d6005c75c890d01d7336c364405f8a8e097c07581150b5e0b9c3b4873700aa017c501822113f104560758115002e0b9c3b586f90ed21cdc348805305d6105409ac4b71e2e3b448a981a70b9e031c13b83750096060c27c832a822b014c6228677082903ae173876100a6097c81086ff0bc218dc0ec80170116336c622867713d1026e2ff8286800b00145478f5b0136296c0ab895a813700140018a8e800b045450b80eb000a005c0a4895b069e2fec5cc809b028d04560a48135022a08dc4ad80eb000a005c1a78afd17fe2fec5ab8123092d0526075800515fa2b8c35a861102920da470c414981d6052457e411581d600141a78afd14b6141c1598ae30d6a184446d8e1905321e0c3c486cf0db6099472d91a912b6076411382411876285a075cae30c3a05444ad80f910da2a3c5f484ab01d61c8452d40eb81d6005c255815117d2256c07c886d151e067415c8345031a43c40c585ef09de11bc1638b59109903ae0a88be912b603e44368a8f033a18dc08a80eb025e0ae41a281231f5a285a0a8c1512252296a0a8d1b102a104be0b1904322190016002812f15f9062e3bc90f10636054c0ac812320863ebc50b412f85d60d3c097895b11a22fec5f4818b06360c9419182b915c6065c09a818c832f13fc3088635097a1e8436e85271642190437984a508621b5c1ae889b01ee031c079809705c62e820c6c12f12b6058c77e8a16828f1bcc0a3418b825e0d3c5fd83570de236d48c74005869e296c2838005025f0514097912902a2296a0bfc145025d058e31f824f20961a7c3518e070dee0b2c126835c82af0acc07c82c70daa1cdc351817507be005c0918ae30956311c003415197322b44274846d141905263238635069e0c6c28382b9188a1ec400b90e702462b8c73a87290e962e641a786470772141a0a3ce73138104d607c895a800b00144ad412f87de2042096cb4d097e2ea2026c04d003104964c5812505de019c09a812d14fe29c42d7812f03ce306c3a187410dae3c9472d8335150904d609282ef047e04b453f8a710b5e04bc0928067131607d47fe87430e821b5c7928e5b05962a145128c9f01f224a2097c4e914e104b61098125950604940968a7e824b049442a862101df03bc26a412d824a13cc42a825f13be0b9c18b87610d9e04b42c28e5b01e6289411b806b01ae09ba096c1e713150496494806d81160764036411592b62fec8eb8a5a82170acc530410399ca32e425f8ce281eb12ac36e408789d64642038c0e7021211cc24540698b06174c11b864d15462cda011c43f05bd005e00b8e29010e008c4c6806900320164544859314fa0ebc07a807117760a6434c40f580d22e72043c2ef002d01a68f78016804701a408181a7010e03d400b81e923be008c73986f3118a16640854103810e01a40d380f503d2477c08188dd0047008c894897c8207008c8948a5280d301a407a4087810e040c07a8647069e008c50781d50a1a281438c84ab00722744188811521b207dc6a24115804613cc5078017097243640fb896b01a2006402c8b788217377c00c40f581ea005a054c3210bf101a600b8069002e008c0d38039225202a2081c213002f008c00b841f02ad005e0858115010e040c00b812505b62782092c017004604541c580870c12049440489d102a22842092c01705b604563238125010e005c173810b022904962078022822b1d843678103141e2a1c52891c31cb60acc03a410ba252008a061ce650ed61be43af8db50ec21b6c4e7905516ee1f44738836b02fe09f4061843b0e59040e0818f0502ba47f2081c017010e0d2a00bc087002d02e62d786351b4e198c5d54017a1d22b2c00b8aef0b5e284c0f480b91516283452a884b110a0fa458b91668173005c5778a1303d243a456585af0006065a043d1b10045005e8ff8023002e47fc0118a5502ba0cec54591a31e0a08540ab40758ed61be43b086db23c239c41a991a880db429c173405b81f2185c165402380b6008c47e821312a601d40ab863523de01b400c405b833e01d40ab8023010e02e4081801900b60bbc0e3405b8046067c043807502ae03e402d80b90206006408a897d09d618d411d896b061e04940ec810b17562692092c8c70b5e269208ac0f903ce45e41eb4103a3de008a05cc0f900b618d430c8213136e02a415c80b9170638dc00c40b989d603e434686910d3a1e8437b83df2096093c1ab8123208e283a03ac0750045)))) (q (q (ReplayFast.packedGroup 6 0x9bc04282a70a360a5413586451eba05745f2851903f23fe42a28193099a223a01bc15d05520c4c32280c908be177c2d0823501962c4c06e81ad0eca057415483130c8a0274064845f19e6026411a85df0b42032c06e8b131ff2238c0cc85190b4616dc0508851008a004c00b846b02120efc1e2803701d6129431340cb8626032c04280df06e20b5416681410c09032606486748127175c00c40759f1e05747909093065e08bc04980751bda06140a741f5894a459a0f8c1e70279020e18b80828013068c0974005801200120bfc00902fd042e004810a82c300240b041ed80120ab208dc0090235079600486c683c300242fe41db8012143a0eac00909b5004e0048012839b002429041cb801215d2055c0090155071e00491d4838b002440b41c1801217420dcc00907d106ae0048be2835300245cc41a580120fba0cfc009218d067600488b6832f00244354191801221c20c6c00911dd062e00488e8830f00245264183801228aa0bcc009140105a60048ac482c7002453c41578012240a0a8c009128905260048912828f00242ce413d8012272209ac0090fd9045600489e6820b002450f410180122a52075c00915ad03860048a6081b3002457540cd8012290a061c00913ad0306004892e817f002449040b58012260a045c00912c1022600489aa80df0024505406d801226ca02dc00912e1015e004899280ab00244a740538b160062010c46f002d0026004805b01161884207400980b6015c18b806d00123d741548fe5019a0dbc2d681f917ca02240208231085e06ac169400980a6030400b80c309f60024875860900da022c05f80b500aa3ab48228e6b06661d843b3875f05061b3c38e80d914522a3442e8a751cfe39bc19381e50042076c037868281b3022c05a8ead0ed61be43b487370d224114190813481870304004808b15a608f400b84e5011600245488ae5034e2f82060c05b0f0e015a037c4e90952038470184130836115c15d84670a660ec41bd405f89fe049202bc05b09e61c0402d86210116103c03682e70ed61be43b086cf00a6015425b806f00ae017a05bcbf10611022e0fd91b100b501b6894805b816e016c048805b0676022c0ec80c105ce1d843678e5b0ed21cdc05b805b00da05740b489148183219c02dc2e70ed61be43b487370ec21b3c02d80b70d820e14004808b03b2396c5148a490592247a02dc05b016e002417380030ec21da436787230e6e030404581d91cb60b2c4288a490952163c00b40c180120f7202dc2e70ec21b3c00480c101b2016c1cf8a2880b70b9c3b086cf00b60b9c3b086cf00a602dc11f805500121ed448f8e5b03b6030a06cc009073e2972060c2e70ed6002405b8237057203044ae83591521030605b85d306360c3c15c823705ce1dac37c875f1b6a002405a8bb112e6123c2db8bdf17ca0a641aa8a7f04a20c1432240b785b2030402a81e105ce1d8436782cb01e614dc31080b723fa022a060c0b500aa030443382e08183022c0ec80b506763ab43b086cf059603cc29b862123fa02de26b889a816b02dc15c80e5016a198406085c10c8a3dac12e808b09e20a12060c261062e022a05bc0b50a7a187c302846305ce1d8439180091646005c875857304f6101411e84c0816b14f47de86610af2144c73d4083a27203ba037c00913a61adc514405f8012470c4f140578012239c0d38e731431015602a833b00be01bc00c84b300aa015c17586210396241402982e70ac23c143b387690ed626540ec81f1136a1d1439b86f906b6386c4e3830718ce17cc1d780d90ae101be02a805700de145c02a806f1906015a037c05f00aa3c1465d806f0032020c00b801900de191c02b846f05721dbc2b688f111f223d447d4083896601543108cef01de19ea037c6090c8e01542758f0503b2017c00c84b305ce1d843b486cf0e461cdc83882c50bea01bc0dc801680df015402b84ef08de3e3c76d8d4b166a0bec05182f880bf219c02ac009134e13a402a89c30c6a017c10d8cb680bf002402f87e50322015a02fc00900aa270c304805f11fe269c2748057131e068c02990211df20ee410d405580be015402b405f8012269c274805700be01bc81280f30ca6005c31b80532025017e0048cbc80af002402b897f0c72017c4d38b8100df46c410d405f80ae002402f897e80af015c03782e70ec21b3c29d88f3010626141c2810112e9020e02b886705ce1d84367853b11e61da439b801900de18d44bc87ff0672258c0ae897480af3c140ec862105ce1d843678e5b0f9e03ba004c00900ae022a03ad09309de2c6c0c2813c801300242d7805305ce1d8439e81d91181010e07980159106005a004c009002a010c03a808314f629c466085d28107000c03ac0092362022c0ec82e70ec21da439b87230012010c00a807510a2005c02f891914761614254858e80eb022c0ec805314f639fc5114043802a00241c291b10086017c5114015802a01d40048083147646c425481011231020e00a80438012151c8d88054802b01d400a8053148a002456382b90c1a18943b087230ed6020c00b8043016a251a041c5e5001101d602b805f811605e41734057a362002200ac053002a39943a882b300ea39fa00ac05f00a628ec2548e650ed21cdc27f8c6712320e2c5208021020a0c9419188230ec21cf40d4829703fa) (q (ReplayFast.packedGroup 6 0x112063c42d046608e40a3856506c1015e1218635014a06a40cf800500fa013c0018641013e3dfc31d86f90d4a10b41bb815502b205f4071824d03d6077414980c706ba015a063c277018e1722126cf7f0faa23346d380c70a623aea121c0b701160414075807d0492000c08081d50486233414d813c8487000c31b81750042023c1b640a58352000c05b81bd020203ac045810500fa0924121839103aa02941ab86370de6005434e80f3029d092605b810503d20012121c0b7000604040028201002609fc09e420180fa15cc3308405044e1c5c2c441bd837a18d40d48003033e1dc46da82010c9e0492100c635033e06a485a806d0c6a067c002906b038f05d40109190837b18d40d48003022a05e440d8148831f187c59f413b89d20332072c19905c900de0cf863501260784214401f89d20222001c003003e00dc072413581d6024c0b440ab82ea00842aa401f806e007a02dc05b027a01b404481c70b66024a042c03d015500b60d681bc803f00b465d801e805b3c14042401f810a02dc75883a106be0e9c29c8ed5040239ec00f89d5005a17140518135036e001c0c7813a803f0c347c7801f02e900e60108038810b004c7ad819f000600dc0e680050a5e06a4042803703523d6c0cf80b7000606ac6f28004815f02bc70e422989fe01ba107c63501b1027e04f82430c75074e0e98ce9044e0a648d18be48417048c202819283ff048c27a8006839333646d084bf1b3507165968c77040a31b203fc1c700fd007e00f82bf1bfe072483c845a830307346f34161977e12fc5e2415d9a2e344425f8cc282af18dc3209057070d01de03b8192822333845b981111929051602082c4826b112462141338332452208dcdab024902b6188913909e604cc01081930736186c0c08b14807f00fc2e94087810e0eda048cbcd07c62d4a046c08d1a1234641028b62811b0234112823316d102365b082151a1d021e10a82330b2d01a62be8012803308a410280688017002c177801880f700348d29129028501460cf86fd00f61c4c2108040807305d4028400b803200e41d1839d07e2002a03dc19f0cdd002e0058541110e3322033c1e7000900e6033800503f201ec0028089016e015c09e8451072213a401c80b9028a13cc0e681a50c8901ee033800503f211441c88037016e04f431a8f5b00fd019e10580198032004c03380b7027a07140fd83a10009019e00c801300ce01ec1b981fb010e057402b408786e60d7c00981fb0c6a11441c8807f8112016c7bf815680f718d400c801307220e84002858d0a5e01ec0d4808909d2023203dc3a100ce006400980050b1a00dc02b4079833201fa033c34f0032004c30786470c6a1444228839100ce0dcc0fd808906be45ac4ec81571efe016c8308091041e072c0b0834d04d9019e00c863500261144005839107ea0e8c1d080050b1a022427485af017200e421481d9039a02b403c83171fe900e62d784e9026a0d3c323863502ae046c0f68f7f064a0c8c21481730a4e01ec379850305160d7200cc03908a20e4405b82130c3238a48f7862d00a607ec25289af1386263c0ff81ad09fe30f439987350d9e1c2c38f80190942323c3c940399c52019c780847b08fe092405b8213132226fc4e38635034e00e44c08f0d225225bc04389008493019c78084b9094a38a422881f9016e084c57d8a8d034e13fc01c852914b21ccc39a873b22521b3c34786f9103e2562123c4fb09ee036211dc17901d618d411d4243880a15cc009424189fe0664633423d87820ed211cc3c10765051e1e0814680330fb400c4237875a006211ac3c3003108ce1e680188463116400c422f87960062115c3c9003108961e78018842f0f6c00c421587ce0062102c3d5003107f61e8801880b3016400c41fb8b2600620fcc5990031070e1c98018837f0f6400c41b9878e00620d8c3e1003106b61d780188333129c00c4143897a050a00bc4dd002d064e26f8016830b102c00b4137826e005a0c0c40d002d05fe2848016827304e400b41338266005a0bac4ef002d033e0678e9482e3084c207414f89d6412a077c21301dd05061cc82c08263138c488412f82a2067c0b181e5026204ba09fce73011104c631a8109816e03aa034c0690212304c1208c18821304fc1bf40df8292068c08a40dd8c320d8c31640cb872e0062064c1710031026647f817512fd02360e68da680eb0f4c00c406b9bc20fea034cd2d1802090c69a40458cc2004a020c1e902f100fe11b86c10cc2004c2c18343007e2f7413882ab05463d5c03484770b8e150c2d582af081606e46af403f861e3b6c11b858300d600fc15c828f061e0d0c754403d88aa006201bc851006e46c403a886d0a1a06e400b815d06260aa432281bf003212ec434804500b22f2201bc037007a08c406480b11eba0aa402083370d75011605a817502ad01060208b13062619146dc803d046201e467984e102ba001415481b1038602240ab85af0301010601b803d0462032404682a904c6011402080cb013102360588f5d067a170c5cf808c819715ec35d40c99eba04c204cc03d19e6076411b801306261914270815d000a214400b809901d603340a8872502d102660d585af118e0216506858d0169011601e826302ba238a01ec03706260aa40ae826f04d600f4152817f03f100de01b82a90626) (ReplayFast.packedGroup 6 0x18d40cf81c6801f02dc015808b033e001407585af01b202ec02b8105007e06ac07087711c1e42040ba8021001e005424280f303ea07fc5d0400f816e000c02b8105007e0384015808b01b2067c00280eb0b5e06ac3b88e0f210200840ba80bb0fea0a643a586a303aa003c02d815301e617542f1405b817602dc07580050b5e00ac045819f0006015c082803f03561d2c351871501c203643b88e0f210205d4010839100b607543bc814b05da384a02dc6850416326202bc23f048600ae05d80b7225203840d584f3000a03ac2d780d9031613a40b986410de61ccc36b8057063e0c7402d835d09563c5c015812908a6008410191910515016e0d380ba80af02dc89481ab000a03ac2d784e9003f462405d400f816e001400781f9027a007c0018057033e016c0b481e50c220664472405b80ae067c0338635017600142d780cb015600fc320877100d2369c3718db5023e061a02bd129001e00140fc80b70112015c274805a80af06a400f8169019a18445f680568113001400781f9011200142d780c280cf003c00281f90112019c8948005001e15342a58635003e13a401e80c30c8201a421486e3030e01bc1228e9a818713a4894801f017601a410f818680cf0014007854b03f2067c034806c803f030c062800300ce44a40cf801f02d2079402840c3818a030c03391290155031606180672252007c0078373000a02dc07581050492022c065820080cf030c00f80b7000a000c0d581db00ce07a40e0810b194d030e007800503f202dc001803f0395019e03380b7017602e400f8321027601a2033c0bb016e030a00fc00f000a07e42d78088801f02ec05b8005003e00fc033800f0b5e030e07583210199003e05b8003003e00fc0338005001e138c31b86790395019e03380b7003e003c12384e30c6e009c00280c30ee230fc6da871d0bce386406c81990be1030e05b803f017600142d7816901d6030632880cc80cf007c05b803f001e091c27180bb000a032c0b480eb019a1844232829106420acc2a480fa803f06a405b800f09c618dc00f8004801f02dc00281750042003c01f91290352067c11d80cb00ce379c12480ab800a032c0d4803d006d019e001819f035202dc00286350bda17bc10781d5049243240cc803d0e6a14aa007c00f016e06ac0108175000a019c09d91910185019e00781a9016e06ac010800500ce45141c88181001e02dc0e084e900af02ec19081a9000a05a40208056815313a40bc4067835202dc0d58005033e007e11d80cb0301003e05b81ab000602ec002800f033e02a40608321039616ec075400f804245140078391016e06ac00f8067015302ac05a4067816e0c5c05d8005015216bc075808900ce074a054c0bb016e001433c80a90279007e002863f0276007c033855680af015c3ac40c1833e02dc0d580bb000a030404580eb0b5e013a060c19f016e06ac05d8005168206f40a881a50b5e17e2055c0b7035600145ae80cc80af02ac091878500ad02ee0018125016e040427f816309d2030401f8183000a16bc3088635175602ec36b8e5b03ce072a060c0050006058c05b81010c6a04540609129030613a47b88baa8183000c0028163016e040400180c1022a16bc31a812506c216dc062845103d2427446640c5800603040cf8115000616bc09284ff0c6a149c0cd819703420d8430880bb050601f43a58715084a10d404b86e905621c3c7bf839508120fac19440b981b20c840c340a58c220664816824080a3066436e4027804e46c40284069807a024a028c027225202dc0d5800500a20294070818703d216c427983ab019a04ec2ec8361118e17ec2ff85b70aca01a2052c051000a07a405280b70b62070450640a580a200140f485b10006027c7658162813f396c3668db505660c8480f862f024601b402bc6111c3213d4282800680a3000c0139129016e06ac0028115018601bc08282b3114e1e0c36781730289009e0138003016e00fc0d5819f000a01440608163030616bc7ba4051804e02dc01f81ab033e0014028808b02a2069405f85af015101460cf8051016e00145a080eb0b5e07c45064051804e02dc01f81ab033e0eac00280cd0b5e1bf43a080b51836063c009404f8c821b8c3538e070cb21de2013c0a50352000c0028243004e045419183250006067c31a86410df21a9c703814902f2045402780f7008a077c02b86b303ce05e40cf804f013e10a402884330b95027e027842d07c9015e31a8003033e08a406f81410a4d011631a819f00061dc470786a700de19bc055906d0822037c0984027848618d405281a9033e0014013805502a21bf435387710d2e381c70781e901560b14022906d0a0a0adc15a841702ae049c58c404583d202e2013c0270486000c0cf81e5035218d400186410df204fc0b14027848618d405281a90006067c027800500fa01141c880cb072a1bf432087710e821c4c37c86a51c1e027c212842d00ae05540ac817d01e60054836811b06f20c8c1ae829d004d027e002819f048618d40d480450dfe1ccc32086a50dfa1d041ca80cb072201f405284330822015c0ac80f31ba6005202bc003009e05dc0f68ffd03c608f43ea88cd03421c1413a4045848618d405281a9033e013c002805702ee1bf404f8f7f0c761d0421680c506ee0a8412b82270c961c1439c80c71f76))) (q (q (ReplayFast.packedGroup 6 0x3eac04340378902059c04e892c802b002402d8037002a01f400380391f56314c0528481010d01f601081750116005401b800900b605d4010807d014a12042238515032a021a045c1f305e501f62258c5305e500560a6802717e600e46298007006e0084004805b002a1204074807d019219a403382230166177200ac0071f5600dc00a808380160eda03ec00702ea023a02dc083008a01f42f191b100b5021e04380a30219021e0468087179501b60fc80668007158c2db85dd000602ac0e780ad013616a2001c02d000216dc2b18b9b0bba176c06d80030116357c324826d031201b48d8806717de002c064408b805a16dc2ed80030ac62e6c0fd800100b202545e680ab0c922e9201ec08b007902ce0e8803c815b0b5c01e40ab85a200f2054c2cf00790146028803c814b0ff4026405780ae120a006c00d0147028c11982151655028e599822518e1027e11982051789025e01580971b4208146c6401980321bba04ec04f041100d601983f700c633dc01a809d1139025e0158225042a36246ca84bf19ad005e0078016812302c422d408f82be1912045c2cf0aed000e06e8002803f007c2c04089803e352a042c01f02f5020e00f816e80ff007c686407d803e40e203bc01f0cfd01ce00f835080df007c84a406d803e0a22034c01f0b990006000800280cf007c1034065803e0a3202fc01f053d016e00f8e0a80af007c8f64055a23e000a028c62b0005013e30c8002809712e40014045803e06ca021c2ef0005003600191ef18ee01140218c65001a31ac0d881af16590036022804318ca0014032877d001a007c74882531f520432022cc6d038a07f40dc8c7507ee31aa021c04318d606c44328b2c80870df484e40418c5a000a01fc01f024900f64578002804f02c405080b30882009a018c01f062e035c1394029800618641098e371386007c4ca89ad0b5e26d40cc81a709d200f409880291e86241405686f4805313ac07c852b0ce209a445f87330e6a1cc413b817d0d3a1b3c347814f01ee0b2c16386931c4608740258121023a02f4014832d049617cc2fa86e70dca1ba434586a905261a543838097020e07bc0e182370cd604ac2038030806f481401a8014805b47bc001402b812200b4119802a805b2ee45d984bf169d009e6378038803f38a4001401396f604440d881b916e9003e0078013003e009c0d8802b82c22d42013cd7b097e334a00fc215037e04b2009c013042a06fc5d74013978a06c46c0400f8122034c10b81c880133c0400140058426000e00287c1000a219c004800f007e00140778f05033e144c0ec80130006007c02a8151017e00f419080e48007000c004800f007e058c3ae805f030600f431e8522803f00240078647007e007c05c81870346452a00fc00f035a007c36782c509fe17d4052401f801e1ccc120400f801200140018083004e04240cf80030012001401e80b7007e03640ea80e1033214ac2a887328013000c00481630006002408a8125032200142d980b7020203bc0cf802a801300240ba8021003e023c05b8003004e00b4075800f020a03640ea808b033200f403e836d043100b6004801f004e00140cf802d006e010429b806f033201e417285b70636028c2d34037833e02dc09a819f0c6a19043528093006e078402a83910086053a016c027008a01040164045807a05e2020c6350012007c01380030b6605a409781e502a20904079873b002a1be41c88e7300fd00b631a8009003e009c0cf86ff0e6600b400a83910082000c00f819f0c821be4013807f1ce600f40f2404180de09040a4402d803e067c31a86410dae009c07980850595009e4338004803f00240ba8021003a03bc002401d80e601da004c009000a02dc0b88867048e003c00f85b300de00740a4401f816e0014123816902a20076308824103321cd438f8119005a004a007c0b7020a16cc0754009801e007400f80b70c6e00141239129004e05a402a800903462d0c0798527094a1f2c01e4027801e0014894801d003e000c013802b025e07940a8815b01e6014425287ca805700144338068804f02dc002808b02b6219c0cc401fa252067a00ec0b7000a01bc0bc810508ca139428286110039003e0078005003e02dc0c680d9048e03bc232870d0115007e05b80e0801f0014271800f030e18442328505003b2c8418085b7080a3cba007c637000a0c84148819d009e03bc02a4005800a02ec007801d003e0114894802709ca01040bc809f0199009e007801d00ae141423286110006007c0229129005618d401380b7000a1dc4835871d00b6076a02bc01f008a44a4015801d000a05a4037818709ca1692022c00f003e0014015805702f207340224057803a00140cf802b001e015c28284650c6a1dc438e8611004e016e251849d0c821b5c087909880af02ec007801f000a00ac31a819f0c821b1403781e11ef601b200fc03f00560074271801e805702ec007802b0009007600780bb000a0074015c5af035205a401f80c0803b00ac0cf801d007e007a015d1b10039007e0078635017602dc0d3801f01ea02e200ec00f0c6a02ec00e8c4f015208a48b3401d8056007489480bb001e00140f4809f0275007601591290176003c31a86410df2069c05d800f0c6a007473980b48057003c31a819f0dfe1ccc015806f04420522015c00f000a) (ReplayFast.packedGroup 5 0x433a00fc0110012121c0288bf30c8a177417e8f98801b01d400080390586005c00640038002061401c4001804a005c000844b004e05fc227801f011a017c0328073035a000c6cc8d91042a2ef200fc04b080500060088175003a002400f830f0042064c16180b7015e06dc000804b07fe19941ce830b0b460212010c009026e02dc28a401f82ea191200bc02500890046004801122520112008c5fb008211e4025802100aa02dc00f8025002e008c00280110025005e012801f004217ec05b8047008211e4025847300aa180c0528c5310f2024400b4025a252002200fc5fb0082012c35785fb0082012c0da401b8142018a004c0b7001100562408083010d002601680088027011c064805f09ee36546c3822b17990046357800b019201b4034400d809a120403e80068013016c0048015008e0034009801f0022006c0148067004a001403481f903ce361c6a3821724122f3200dc4f709f600fc527801b12a100a668b8d1f037e3412008c01309c6129402784510d5e0094064843f1d32008c67680110712190c054855b019e2fcc11688950052086c833402589c6017c03280790b6e000c7678072803f016c0048015001a004c02384e3094a1204902847f003e11440118b250016009402f806509ee0b9403c809318522f346ca8d9d02660a0c21c8419005e01240404025808e2da468f84fb00b200a200fc00908fe481423d848100b600540068013008e007c4c482df014e02c4215807f089a3b243cf803d03ae0fec10880290132019c27d815d020633c467f8cc50462077c722401f808e023402f84f700fa025a009c047094a10146298013240a0bc4046805f00ca13dc23280ed1e36027c11288348027314c00980a500c2018c00880a11885004e6298405094a114435780c90abe017a006c00d001200d400a805b00263eac00f80830b0e45ac865401f81fa00aa009c00d22d6016c279800d001200d43228317004a007c0b3877b019201c42c385ff0ab607dc009401f89e60024322848108fa03fc0738165001200d402d8025019213cc027816d062e00146fa8013803e004a012c00d08a2002400a84e30c6e129433e83a51d3211c41c4855b2362009401e820d00de088c014821b09f61dd2015d16b02850036004803509e600540238037001a12040478016801b0034279801500b627fc1dd8de9016201fc015816b00ad00ae7d5814301e20af43c5400d800a002401a80a508f6120402d808d006e13cc00a8047009e01ac006802b1f56017410880a9070231fc018402b808e045c0154031809e13cc03580a50062022403d83a8806f002401a805b18a60294240803700fb)) (q (ReplayFast.packedGroup 3 0x34741fb8d06800b014c0028068800f00b400d8000800700b40008009062213cc0684001805a2e7400080171f56000c003808d001600540894001800202dc023802d001a15ac6298e3d001d003600080b7008e00b400b8003000e0234178800b1a3e344c25f8cc6800f000405b8047001244a4002802d00be01cc03484f7035a014c6ca4003801244a405b8005005a000400b8013019201cc0298068800300440048175003a00040038039027204dc161800300960ffc1d184010caa06ea001c00100720b0c0048007027200940ba8003001a007c334801f004200ec00b80c900122fcc1b3864500ee0bfc00c4021800a) (ReplayFast.packedGroup 2 0x86001c0168001000a06bc001400581aa1182001c001005a48240198007077a000c004800b00be01cc00281ad1a8230846b2824b00ee32bc786400b805a001c1de8001002e002c0068d0903fa06e468a83f71a05003600b81bf04664814680400b802e3464687822f046a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25675 : (runProg 6 (evenMask 217) (s25675,get4 s25675 0) p25675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h48 h64 h76 h84 h90 h91 h102 h106 h107 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25675 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4207,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z938 u27 27),(R Z5266 u102 102),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1869 u116 116),Z6952,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u121 Z2962 121)⟩,⟨⟨Z269,Z4494,Z269,Z269⟩,⟨(R u7 Z1148 7),(R Z5620 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u106 Z2177 106),(R Z7192 u28 28),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3384⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4916 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1487,(R Z6023 u116 116),Z1487,Z1487⟩,⟨(R u48 Z2408 48),Z7461,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3632⟩,⟨⟨(R u7 Z722 7),(R Z5110 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z6809,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u116 116),Z7809,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,Z5509,Z986,Z986⟩,⟨Z1945,(R Z7020 u116 116),Z1945,Z1945⟩,Z3071⟩,⟨⟨(R u71 Z322 71),(R Z4549 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u56 56),(R Z5662 u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2214,(R Z7253 u28 28),Z2214,Z2214⟩,Z3455⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4977,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1557,Z6725,Z1557,Z1557⟩,⟨(R u48 Z2463 48),(R Z7488 u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3733⟩,⟨⟨(R u48 Z773 48),(R Z5136 u84 84),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u106 Z1752 106),(R Z6845 u28 28),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2758 117),(R Z7846 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4418,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R Z5537 u102 102),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z7059,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4642,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R (R Z5719 u102 102) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2316,Z7301,Z2316,Z2316⟩,Z3531⟩,⟨⟨Z650,(R Z5004 u102 102),Z650,Z650⟩,⟨(R u91 Z1590 91),Z6760,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2548 121),(R Z7550 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3780⟩,⟨⟨(R u1 Z825 1),(R Z5181 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1818,(R Z6872 u116 116),Z1818,Z1818⟩,(R u120 (R u117 Z2852 117) 120),Z4114⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4447,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1107,Z5586,Z1107,Z1107⟩,⟨(R (R Z2078 u102 102) u112 112),Z7100,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,Z3317⟩,⟨⟨(R u1 Z389 1),Z4704,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1391 91),(R Z5802 u107 107),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2348,Z7403,Z2348,Z2348⟩,Z3595⟩,⟨⟨Z686,Z5056,Z686,Z686⟩,⟨Z1637,Z6786,Z1637,Z1637⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7636,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3859⟩,⟨⟨(R u26 Z875 26),Z5239,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1834,Z6894,Z1834,Z1834⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4221,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z943 u27 27),(R Z5280 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1897 u53 53),Z6964,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z3019 57)⟩,⟨⟨Z290,Z4510,Z290,Z290⟩,⟨(R u71 Z1163 71),Z5627,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u106 Z2186 106) u122 122),Z7198,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3390⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4924,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1498 u125 125),(R Z6063 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2441,Z7469,Z2441,Z2441⟩,Z3651⟩,⟨⟨(R u71 Z739 71),(R (R Z5116 u84 84) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z6813,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,(R Z7821 u116 116),Z2668,Z2668⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4380 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,Z5515,Z1044,Z1044⟩,⟨Z1950,(R Z7034 u116 116),Z1950,Z1950⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z327 71),(R Z4598 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1223 120),(R Z5678 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u48 Z2248 48),Z7273,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3491⟩,⟨⟨Z621,(R Z4982 u107 107),Z621,Z621⟩,⟨(R Z1574 u27 27),Z6739,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z7499 u116 116),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3739⟩,⟨⟨(R u48 Z778 48),(R (R Z5143 u84 84) u102 102),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R Z1761 u102 102),Z6857,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4076⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4423,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1086,(R Z5553 u107 107),Z1086,Z1086⟩,⟨(R u71 Z2019 71),Z7070,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3231⟩,⟨⟨(R u71 Z361 71),Z4647,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5726 u102 102),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2321,Z7309,Z2321,Z2321⟩,Z3546⟩,⟨⟨Z654,(R Z5021 u107 107),Z654,Z654⟩,⟨(R u91 Z1597 91),Z6766,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2566,Z7565,Z2566,Z2566⟩,Z3795⟩,⟨⟨(R u65 Z843 65),(R Z5192 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z6878,Z1822,Z1822⟩,(R u120 Z2856 120),(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4452,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1116,Z5592,Z1116,Z1116⟩,⟨(R u57 Z2099 57),Z7146,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3326⟩,⟨⟨(R u65 Z418 65),Z4729,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5810 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z7412,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3610⟩,⟨⟨Z700,(R (R Z5062 u84 84) u102 102),Z700,Z700⟩,⟨Z1646,(R Z6791 u116 116),Z1646,Z1646⟩,⟨Z2623,(R Z7749 u28 28),Z2623,Z2623⟩,Z3863⟩,⟨⟨(R u26 Z882 26),Z5246,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1838,Z6909,Z1838,Z1838⟩,(R u57 Z2940 57),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4235,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,Z5287,Z971,Z971⟩,⟨Z1925,(R Z6972 u28 28),Z1925,Z1925⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z302 7),(R (R Z4519 u102 102) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),Z5642,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2200,Z7204,Z2200,Z2200⟩,Z3437⟩,⟨⟨(R u12 Z551 12),Z4931,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1536 126),Z6099,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2450 u107 107) u112 112),Z7474,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3672⟩,⟨⟨(R u71 Z746 71),(R Z5122 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z6818,Z1712,Z1712⟩,⟨Z2675,Z7826,Z2675,Z2675⟩,Z3967⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4399,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1053 117),Z5524,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1987 7),Z7048,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u71 Z331 71),(R Z4604 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,Z5686,Z1235,Z1235⟩,⟨(R u12 Z2252 12),(R Z7285 u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3505⟩,⟨⟨Z632,Z4990,Z632,Z632⟩,⟨Z1581,Z6745,Z1581,Z1581⟩,⟨(R u57 Z2516 57),(R Z7512 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3758⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5160 u84 84) u107 107),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1779,(R Z6861 u116 116),Z1779,Z1779⟩,(R u62 Z2790 62),Z4090⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4434 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1095,Z5560,Z1095,Z1095⟩,⟨Z2030,Z7075,Z2030,Z2030⟩,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z365 71),Z4685,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1372 91),(R Z5741 u102 102),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2332,Z7342,Z2332,Z2332⟩,Z3566⟩,⟨⟨Z667,(R Z5028 u107 107),Z667,Z667⟩,⟨Z1614,Z6774,Z1614,Z1614⟩,⟨(R Z2582 u58 58),(R Z7594 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3823⟩,⟨⟨(R u65 Z851 65),Z5227,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,Z6885,Z1826,Z1826⟩,(R u120 Z2860 120),(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4464,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z5599 u102 102) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7156 u116 116),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3337⟩,⟨⟨(R u65 Z431 65),(R Z4904 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),Z5827,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2384 126),Z7420,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3614⟩,⟨⟨Z704,(R Z5071 u84 84),Z704,Z704⟩,⟨(R Z1656 u128 128),Z6797,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2634,(R (R Z7761 u28 28) u116 116),Z2634,Z2634⟩,Z3873⟩,⟨⟨Z897,Z5252,Z897,Z897⟩,⟨Z1845,Z6923,Z1845,Z1845⟩,(R u57 Z2945 57),(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4251,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z977,Z5302,Z977,Z977⟩,⟨Z1934,Z6985,Z1934,Z1934⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u71 Z318 71),(R Z4532 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R Z5655 u102 102),Z1182,Z1182⟩,⟨Z2208,(R Z7213 u116 116),Z2208,Z2208⟩,Z3447⟩,⟨⟨(R u12 Z561 12),(R Z4968 u102 102),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1547 u90 90),Z6719,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u48 Z2455 48),(R Z7481 u116 116),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3689⟩,⟨⟨Z758,(R (R Z5129 u84 84) u107 107),Z758,Z758⟩,⟨Z1731,(R Z6837 u116 116),Z1731,Z1731⟩,⟨Z2682,(R Z7832 u116 116),Z2682,Z2682⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4404,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1064 117),Z5531,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1996 7),Z7053,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z335 7),(R Z4618 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5700,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2282 106),Z7293,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3519⟩,⟨⟨Z644,Z4997,Z644,Z644⟩,⟨(R u91 Z1585 91),(R Z6754 u28 28),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2541 121),(R Z7520 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩,⟨⟨Z811,(R Z5167 u84 84),Z811,Z811⟩,⟨Z1814,Z6866,Z1814,Z1814⟩,Z2842,Z4099⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4439,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1101 u30 30),Z5572,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u48 Z2048 48),Z7079,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z369 71),Z4690,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1376 91),(R Z5790 u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2342 u125 125),(R Z7390 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3589⟩,⟨⟨(R Z678 u30 30),Z5042,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6782,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2596,(R Z7625 u116 116),Z2596,Z2596⟩,Z3835⟩,⟨⟨Z864,Z5234,Z864,Z864⟩,⟨Z1830,Z6889,Z1830,Z1830⟩,(R u120 Z2914 120),(R Z4144 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z4478 u107 107),Z247,Z247⟩,⟨(R u7 Z1141 7),(R Z5606 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u106 Z2163 106),Z7167,(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z3372⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R (R Z4910 u84 84) u102 102),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1475,Z5855,Z1475,Z1475⟩,⟨(R u48 Z2403 48),(R Z7449 u28 28),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3619⟩,⟨⟨(R u7 Z714 7),(R (R Z5104 u84 84) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1675 1),Z6803,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2657,(R Z7801 u116 116),Z2657,Z2657⟩,Z3877⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5259 u102 102) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1862,Z6937,Z1862,Z1862⟩,(R u121 Z2955 121),(R Z4188 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4208,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z940,(R Z5267 u102 102),Z940,Z940⟩,⟨(R Z1870 u116 116),Z6956,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u121 Z2963 121)⟩,⟨⟨Z270,Z4495,Z270,Z270⟩,⟨(R u7 Z1149 7),(R Z5623 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u106 Z2180 106),Z7193,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3385⟩,⟨⟨Z493,(R Z4919 u84 84),Z493,Z493⟩,⟨(R Z1495 u125 125),Z6039,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u48 Z2409 48),Z7463,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3642⟩,⟨⟨(R u7 Z725 7),(R Z5113 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z6810,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u116 116),(R Z7810 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4377 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,(R Z5510 u102 102),Z989,Z989⟩,⟨Z1946,Z7021,Z1946,Z1946⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z324 71),(R Z4550 u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),(R Z5672 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2215,(R Z7254 u28 28),Z2215,Z2215⟩,Z3456⟩,⟨⟨Z599,Z4978,Z599,Z599⟩,⟨Z1562,Z6726,Z1562,Z1562⟩,⟨(R (R u48 Z2475 48) u64 64),Z7490,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3735⟩,⟨⟨(R u48 Z774 48),(R Z5137 u84 84),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u106 Z1753 106),(R (R Z6846 u28 28) u116 116),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u117 Z2761 117),(R Z7852 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4419,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R Z5540 u102 102),Z1079,Z1079⟩,⟨(R u71 Z2013 71),Z7062,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z342 7),Z4643,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u26 Z1296 26),(R (R Z5720 u102 102) u107 107),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2318,Z7302,Z2318,Z2318⟩,Z3533⟩,⟨⟨Z651,(R Z5006 u102 102),Z651,Z651⟩,⟨(R u91 Z1591 91),Z6761,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7559 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3783⟩,⟨⟨(R u1 Z827 1),(R Z5182 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1819,Z6874,Z1819,Z1819⟩,(R u120 (R u117 Z2853 117) 120),Z4115⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4448,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1108,(R Z5587 u102 102),Z1108,Z1108⟩,⟨Z2083,Z7104,Z2083,Z2083⟩,Z3318⟩,⟨⟨(R u1 Z392 1),Z4706,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1392 91),(R Z5805 u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z7405,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3596⟩,⟨⟨Z687,(R Z5059 u84 84),Z687,Z687⟩,⟨Z1638,Z6788,Z1638,Z1638⟩,⟨Z2613,(R Z7641 u116 116),Z2613,Z2613⟩,Z3860⟩,⟨⟨Z877,Z5241,Z877,Z877⟩,⟨Z1835,Z6895,Z1835,Z1835⟩,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4223,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z958 91),(R Z5283 u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1911 117),Z6965,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z295 u102 102),Z4511,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1165 71),Z5630,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u106 Z2187 106) u122 122),Z7199,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,Z3425⟩,⟨⟨(R u12 Z547 12),Z4925,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1499 u125 125),Z6067,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2443,Z7470,Z2443,Z2443⟩,Z3654⟩,⟨⟨(R u71 Z740 71),(R (R Z5118 u84 84) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z6815,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,Z7823,Z2669,Z2669⟩,Z3899⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4386 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1046 u53 53),Z5519,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1977,(R Z7036 u116 116),Z1977,Z1977⟩,Z3107⟩,⟨⟨(R u71 Z328 71),(R Z4599 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1224 120),(R Z5679 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u48 (R u12 Z2249 12) 48),Z7275,(R u48 (R u12 Z2249 12) 48),(R u48 (R u12 Z2249 12) 48)⟩,Z3498⟩,⟨⟨Z625,Z4985,Z625,Z625⟩,⟨(R Z1578 u27 27),Z6741,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R u48 Z2480 48) u64 64),Z7501,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3741⟩,⟨⟨Z787,(R (R Z5146 u84 84) u102 102),Z787,Z787⟩,⟨Z1765,Z6858,Z1765,Z1765⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4079 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4424,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5554 u107 107),Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z7071,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z362 71),Z4674,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5730 u102 102),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2323,Z7320,Z2323,Z2323⟩,Z3551⟩,⟨⟨Z657,(R Z5023 u107 107),Z657,Z657⟩,⟨(R u91 Z1598 91),Z6770,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2573,Z7585,Z2573,Z2573⟩,Z3817⟩,⟨⟨(R u65 Z845 65),Z5223,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,(R Z6879 u116 116),Z1823,Z1823⟩,(R u120 Z2857 120),(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4461,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u118 118),Z5593,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2100 57),Z7147,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3327⟩,⟨⟨(R u65 Z422 65),Z4730,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R Z5816 u107 107),Z1447,Z1447⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z7413 u28 28),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3611⟩,⟨⟨Z701,(R Z5065 u84 84),Z701,Z701⟩,⟨Z1649,Z6793,Z1649,Z1649⟩,⟨Z2625,(R Z7751 u28 28),Z2625,Z2625⟩,Z3864⟩,⟨⟨Z883,(R Z5247 u102 102),Z883,Z883⟩,⟨Z1839,Z6911,Z1839,Z1839⟩,(R u57 Z2941 57),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4236,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,Z5290,Z973,Z973⟩,⟨Z1927,Z6975,Z1927,Z1927⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z305 7),(R Z4523 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),Z5645,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2204,Z7206,Z2204,Z2204⟩,Z3441⟩,⟨⟨(R u12 Z553 12),Z4935,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u126 Z1541 126),Z6175,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2451 u112 112),(R Z7477 u116 116),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3675⟩,⟨⟨(R u71 Z748 71),(R Z5125 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1715,Z6820,Z1715,Z1715⟩,⟨Z2676,(R Z7828 u116 116),Z2676,Z2676⟩,Z3971⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4400,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1054,Z5526,Z1054,Z1054⟩,⟨(R u7 Z1990 7),Z7049,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z332 71),(R Z4614 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5693,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u48 Z2259 48),Z7287,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3508⟩,⟨⟨Z635,(R Z4991 u102 102),Z635,Z635⟩,⟨Z1582,(R Z6746 u116 116),Z1582,Z1582⟩,⟨(R u57 Z2521 57),Z7513,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3759⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z5163 u84 84) u107 107),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1787,Z6863,Z1787,Z1787⟩,(R u62 Z2792 62),Z4091⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4435 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1097 u30 30),Z5561,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u48 Z2032 48),Z7076,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3254⟩,⟨⟨(R u71 Z366 71),Z4686,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1373 91),(R Z5742 u102 102),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2334,Z7372,Z2334,Z2334⟩,Z3568⟩,⟨⟨(R Z675 u30 30),Z5030,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z6777 u116 116),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2584 u58 58),Z7598,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3825⟩,⟨⟨(R u65 Z853 65),Z5229,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,Z6886,Z1827,Z1827⟩,(R u117 Z2862 117),(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4466,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5600 u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7158,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3341⟩,⟨⟨Z440,(R Z4907 u84 84),Z440,Z440⟩,⟨(R Z1470 u30 30),Z5830,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 (R u106 Z2393 106) 126),(R Z7421 u116 116),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,Z3615⟩,⟨⟨(R u7 Z707 7),(R Z5072 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1658 u128 128),Z6798,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2637,(R Z7763 u28 28),Z2637,Z2637⟩,Z3874⟩,⟨⟨Z909,Z5253,Z909,Z909⟩,⟨Z1849,Z6926,Z1849,Z1849⟩,(R u57 Z2946 57),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4370,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,Z5305,Z980,Z980⟩,⟨Z1936,(R Z6990 u116 116),Z1936,Z1936⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z319 71),(R Z4535 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,(R Z5657 u102 102),Z1193,Z1193⟩,⟨Z2209,(R Z7217 u28 28),Z2209,Z2209⟩,Z3451⟩,⟨⟨(R u12 Z564 12),(R Z4970 u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1553,Z6720,Z1553,Z1553⟩,⟨(R u48 Z2458 48),Z7483,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3696⟩,⟨⟨(R u48 Z762 48),(R Z5130 u84 84),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R Z1734 u42 42),(R Z6841 u28 28),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2686,(R Z7835 u116 116),Z2686,Z2686⟩,Z4066⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4414,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1067 117),(R (R Z5533 u102 102) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1997 7),Z7054,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u7 Z336 7),(R Z4619 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5701,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z7295,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3522⟩,⟨⟨Z646,Z5000,Z646,Z646⟩,⟨(R u91 Z1586 91),Z6755,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2542 121),(R Z7522 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3764⟩,⟨⟨(R u1 Z814 1),(R Z5170 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u107 107),(R Z6867 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2843,Z4100⟩⟩,⟨⟨⟨Z164,Z4440,Z164,Z164⟩,⟨(R Z1102 u30 30),Z5575,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2053 u56 56),(R Z7080 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z370 71),Z4692,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1388 91),(R Z5791 u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2344 u125 125),Z7392,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3591⟩,⟨⟨Z679,Z5045,Z679,Z679⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6783 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7627,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3837⟩,⟨⟨(R u26 Z866 26),Z5235,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1831,Z6890,Z1831,Z1831⟩,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨Z262,(R Z4480 u107 107),Z262,Z262⟩,⟨(R u7 Z1143 7),(R Z5607 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u106 Z2164 106),Z7188,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3373⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R (R Z4912 u84 84) u107 107),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨Z1476,Z5856,Z1476,Z1476⟩,⟨(R u48 Z2404 48),(R Z7450 u28 28),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3620⟩,⟨⟨(R u7 Z716 7),(R (R Z5106 u84 84) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1680,(R Z6804 u116 116),Z1680,Z1680⟩,⟨Z2659,Z7803,Z2659,Z2659⟩,Z3878⟩,⟨⟨(R Z915 u90 90),(R Z5260 u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1866,Z6939,Z1866,Z1866⟩,(R u121 Z2956 121),Z4199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4211 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z941 u27 27),(R Z5277 u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1871,(R Z6957 u116 116),Z1871,Z1871⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z285,Z4506,Z285,Z285⟩,⟨(R u71 Z1158 71),(R Z5624 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u106 Z2183 106) u122 122),Z7195,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z3386⟩,⟨⟨(R u12 Z497 12),(R Z4920 u84 84),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1496 u125 125),Z6043,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2413,Z7465,Z2413,Z2413⟩,Z3645⟩,⟨⟨(R u71 Z733 71),(R Z5114 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z6811,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2664 u116 116),(R Z7813 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4378 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z996 u28 28),(R Z5512 u107 107),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1948,(R Z7025 u116 116),Z1948,Z1948⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z325 71),(R Z4551 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1217 120),(R Z5674 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2242,Z7266,Z2242,Z2242⟩,Z3458⟩,⟨⟨Z609,Z4979,Z609,Z609⟩,⟨Z1563,Z6733,Z1563,Z1563⟩,⟨(R (R u48 Z2477 48) u64 64),Z7496,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3737⟩,⟨⟨(R u48 (R u12 Z776 12) 48),(R (R Z5140 u84 84) u102 102),(R u48 (R u12 Z776 12) 48),(R u48 (R u12 Z776 12) 48)⟩,⟨Z1754,(R Z6854 u116 116),Z1754,Z1754⟩,(R u117 Z2764 117),Z4072⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4420,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R Z5541 u102 102),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z7068,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z343 7),Z4644,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5723 u102 102) u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2319,Z7304,Z2319,Z2319⟩,Z3534⟩,⟨⟨Z652,(R Z5010 u102 102),Z652,Z652⟩,⟨(R u91 Z1592 91),(R Z6762 u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7561,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3784⟩,⟨⟨Z833,(R Z5185 u84 84),Z833,Z833⟩,⟨Z1820,Z6875,Z1820,Z1820⟩,(R u120 (R u117 Z2854 117) 120),Z4118⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4450,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1113,(R Z5589 u107 107),Z1113,Z1113⟩,⟨(R u57 Z2095 57),Z7123,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3319⟩,⟨⟨(R u1 Z398 1),Z4707,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1393 91),(R Z5806 u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u62 Z2356 62),Z7408,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3608⟩,⟨⟨Z695,(R Z5060 u84 84),Z695,Z695⟩,⟨Z1640,Z6789,Z1640,Z1640⟩,⟨Z2619,(R Z7716 u116 116),Z2619,Z2619⟩,Z3861⟩,⟨⟨(R u26 Z878 26),Z5242,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1836,Z6896,Z1836,Z1836⟩,(R u57 Z2938 57),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4231,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z961 91),(R Z5284 u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1914 117),(R Z6969 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z296 u102 102),Z4512,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1167 71),Z5638,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z7200 u116 116),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,Z3433⟩,⟨⟨(R u12 Z548 12),(R Z4926 u102 102),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1530 126),Z6075,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2448 u107 107) u112 112),Z7471,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3656⟩,⟨⟨(R u71 Z742 71),(R Z5119 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z6816 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2670,Z7824,Z2670,Z2670⟩,Z3919⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4387 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1049 u53 53),(R Z5521 u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1984 7),Z7042,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z329 71),(R Z4602 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1228 120),Z5681,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2250,(R Z7276 u116 116),Z2250,Z2250⟩,Z3500⟩,⟨⟨Z628,Z4986,Z628,Z628⟩,⟨(R Z1579 u27 27),Z6743,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2507,Z7505,Z2507,Z2507⟩,Z3753⟩,⟨⟨Z798,(R (R Z5147 u84 84) u102 102),Z798,Z798⟩,⟨Z1767,Z6859,Z1767,Z1767⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4426 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1089,(R Z5557 u107 107),Z1089,Z1089⟩,⟨(R u71 Z2022 71),(R Z7072 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z363 71),Z4675,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1368 91),(R Z5731 u102 102),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2326,Z7336,Z2326,Z2326⟩,Z3563⟩,⟨⟨Z661,(R Z5024 u107 107),Z661,Z661⟩,⟨Z1603,Z6771,Z1603,Z1603⟩,⟨Z2576,(R Z7586 u116 116),Z2576,Z2576⟩,Z3820⟩,⟨⟨(R u65 Z847 65),(R Z5224 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,(R Z6881 u116 116),Z1824,Z1824⟩,(R u120 Z2858 120),(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4462,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1125 u118 118),Z5596,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2102 57),Z7153,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3328⟩,⟨⟨(R u65 Z424 65),Z4731,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,Z5823,Z1459,Z1459⟩,⟨(R u62 Z2368 62),Z7416,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3612⟩,⟨⟨Z702,(R Z5067 u84 84),Z702,Z702⟩,⟨(R Z1654 u128 128),Z6794,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2629,(R (R Z7752 u28 28) u116 116),Z2629,Z2629⟩,Z3866⟩,⟨⟨(R u26 Z884 26),(R Z5249 u107 107),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1840,Z6912,Z1840,Z1840⟩,(R u57 Z2942 57),(R Z4181 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4247,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,Z5291,Z974,Z974⟩,⟨Z1928,Z6976,Z1928,Z1928⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z309 7),(R Z4524 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),Z5652,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2206,Z7207,Z2206,Z2206⟩,Z3443⟩,⟨⟨(R u12 Z555 12),Z4966,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u126 Z1542 126),Z6717,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2452 u107 107) u112 112),Z7479,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3677⟩,⟨⟨(R u71 Z749 71),(R Z5126 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1718,Z6830,Z1718,Z1718⟩,⟨Z2680,(R Z7830 u116 116),Z2680,Z2680⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4402,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1056 117),Z5527,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1993 7),Z7050,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z333 71),(R Z4615 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5696,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u48 (R u12 Z2260 12) 48),(R Z7288 u116 116),(R u48 (R u12 Z2260 12) 48),(R u48 (R u12 Z2260 12) 48)⟩,Z3509⟩,⟨⟨Z638,(R Z4993 u107 107),Z638,Z638⟩,⟨Z1583,Z6749,Z1583,Z1583⟩,⟨(R u121 Z2535 121),Z7515,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3760⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z5164 u84 84) u107 107),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1788,Z6864,Z1788,Z1788⟩,(R (R Z2795 u53 53) u56 56),Z4097⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4436 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1098 u30 30),Z5564,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u48 Z2041 48),Z7077,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3256⟩,⟨⟨(R u71 Z367 71),Z4687,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1374 91),(R Z5745 u102 102),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2336,(R Z7375 u116 116),Z2336,Z2336⟩,Z3569⟩,⟨⟨(R Z676 u30 30),Z5034,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6779,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u58 58),(R Z7603 u116 116),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3830⟩,⟨⟨(R u65 Z854 65),Z5230,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,Z6887,Z1828,Z1828⟩,(R u117 Z2863 117),(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4467,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5602 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z7163,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z4908 u84 84),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R Z1471 u30 30),Z5831,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2401,Z7427,Z2401,Z2401⟩,Z3616⟩,⟨⟨(R u7 Z710 7),(R Z5102 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),Z6799,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,(R Z7780 u116 116),Z2652,Z2652⟩,Z3875⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5256,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1855,(R Z6930 u116 116),Z1855,Z1855⟩,(R u57 Z2947 57),(R Z4186 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4371,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,Z5306,Z982,Z982⟩,⟨Z1937,(R (R Z6999 u28 28) u116 116),Z1937,Z1937⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u71 Z320 71),(R Z4546 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1196,(R Z5658 u102 102),Z1196,Z1196⟩,⟨Z2210,Z7224,Z2210,Z2210⟩,Z3452⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4971,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1555,Z6722,Z1555,Z1555⟩,⟨(R u48 Z2459 48),(R Z7484 u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3716⟩,⟨⟨(R u12 Z770 12),(R Z5132 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u106 Z1740 106),(R Z6843 u28 28),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2691 u56 56),(R Z7840 u116 116),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z4067⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4415,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,(R Z5534 u102 102),Z1070,Z1070⟩,⟨(R u71 Z2007 71),Z7055,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u7 Z337 7),Z4627,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5707,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2295,Z7298,Z2295,Z2295⟩,Z3528⟩,⟨⟨Z647,Z5001,Z647,Z647⟩,⟨Z1588,Z6757,Z1588,Z1588⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7536,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3776⟩,⟨⟨(R u1 Z817 1),(R Z5171 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u107 107),Z6868,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R Z2848 u53 53) u56 56),Z4102⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4445,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1103,Z5576,Z1103,Z1103⟩,⟨(R u120 Z2062 120),Z7086,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z386,Z4702,Z386,Z386⟩,⟨(R u91 Z1389 91),(R Z5794 u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2345 u125 125),Z7398,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3593⟩,⟨⟨Z683,Z5046,Z683,Z683⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6784,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7630 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3854⟩,⟨⟨Z871,(R Z5236 u102 102),Z871,Z871⟩,⟨Z1832,Z6892,Z1832,Z1832⟩,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨Z267,Z4484,Z267,Z267⟩,⟨(R u7 Z1145 7),(R Z5617 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u106 Z2166 106),Z7189,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3380⟩,⟨⟨(R u106 Z473 106),(R Z4913 u84 84),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1479,Z5862,Z1479,Z1479⟩,⟨(R u48 Z2406 48),(R (R Z7451 u28 28) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3621⟩,⟨⟨(R u7 Z719 7),(R Z5107 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z6806,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2660 u116 116),(R Z7806 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3879⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5262 u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1867 u116 116),Z6940,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u121 Z2957 121),Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4219 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u27 27),(R Z5279 u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1873,Z6959,Z1873,Z1873⟩,Z3018⟩,⟨⟨Z287,Z4509,Z287,Z287⟩,⟨(R u71 Z1161 71),Z5626,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u106 Z2185 106) u122 122),Z7197,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,Z3388⟩,⟨⟨(R Z519 u27 27),Z4923,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1497 u125 125),Z6055,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2427,(R Z7466 u116 116),Z2427,Z2427⟩,Z3649⟩,⟨⟨(R u71 Z736 71),(R Z5115 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z6812,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R Z7815 u116 116),Z2665,Z2665⟩,Z3885⟩⟩,⟨⟨⟨Z35,(R Z4379 u102 102),Z35,Z35⟩,⟨Z1023,Z5513,Z1023,Z1023⟩,⟨Z1949,(R Z7032 u116 116),Z1949,Z1949⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z326 71),(R Z4590 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,(R Z5675 u107 107),Z1222,Z1222⟩,⟨(R u48 Z2247 48),Z7267,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3477⟩,⟨⟨Z620,(R Z4980 u102 102),Z620,Z620⟩,⟨Z1569,(R Z6738 u28 28),Z1569,Z1569⟩,⟨(R (R u48 Z2478 48) u64 64),Z7498,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3738⟩,⟨⟨(R u48 (R u12 Z777 12) 48),(R (R Z5142 u84 84) u102 102),(R u48 (R u12 Z777 12) 48),(R u48 (R u12 Z777 12) 48)⟩,⟨(R u106 Z1758 106),Z6856,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4075⟩⟩,⟨⟨⟨Z88,Z4422,Z88,Z88⟩,⟨Z1083,(R Z5551 u107 107),Z1083,Z1083⟩,⟨(R u71 Z2018 71),Z7069,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3211⟩,⟨⟨(R u7 Z344 7),Z4646,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5724 u102 102) u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2320,(R Z7305 u116 116),Z2320,Z2320⟩,Z3545⟩,⟨⟨Z653,(R Z5011 u102 102),Z653,Z653⟩,⟨Z1595,Z6765,Z1595,Z1595⟩,⟨Z2560,(R Z7564 u116 116),Z2560,Z2560⟩,Z3789⟩,⟨⟨(R u65 Z840 65),(R Z5186 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,(R Z6876 u116 116),Z1821,Z1821⟩,(R u120 (R u117 Z2855 117) 120),Z4119⟩⟩,⟨⟨⟨Z194,Z4451,Z194,Z194⟩,⟨Z1114,Z5590,Z1114,Z1114⟩,⟨(R u57 Z2097 57),(R Z7133 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3321⟩,⟨⟨(R u65 Z415 65),Z4708,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1427 91),(R Z5809 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u62 Z2358 62),(R Z7409 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3609⟩,⟨⟨Z699,(R Z5061 u84 84),Z699,Z699⟩,⟨Z1643,Z6790,Z1643,Z1643⟩,⟨Z2620,Z7727,Z2620,Z2620⟩,Z3862⟩,⟨⟨(R u26 Z879 26),Z5245,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1837,Z6902,Z1837,Z1837⟩,(R u57 Z2939 57),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4232,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),Z5286,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1919 u102 102),Z6970,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z298 u102 102),(R (R Z4518 u102 102) u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1169 71),Z5641,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,Z7201,Z2198,Z2198⟩,Z3434⟩,⟨⟨(R u12 Z550 12),Z4929,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u126 Z1535 126),Z6091,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7472 u116 116),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3670⟩,⟨⟨(R u71 Z745 71),(R Z5121 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,Z6817,Z1706,Z1706⟩,⟨Z2674,(R Z7825 u116 116),Z2674,Z2674⟩,Z3923⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4391,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,(R Z5523 u107 107),Z1051,Z1051⟩,⟨(R u7 Z1986 7),(R Z7043 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z330 71),(R Z4603 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),Z5685,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u12 Z2251 12),Z7278,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3501⟩,⟨⟨Z631,Z4989,Z631,Z631⟩,⟨(R u91 Z1580 91),Z6744,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2509 57),(R Z7510 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3756⟩,⟨⟨(R Z805 u76 76),(R (R Z5159 u84 84) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1773,Z6860,Z1773,Z1773⟩,(R u62 Z2789 62),(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4427 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1092,(R Z5558 u107 107),Z1092,Z1092⟩,⟨(R u71 Z2023 71),Z7073,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z364 71),Z4676,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1369 91),(R Z5738 u102 102),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2330,Z7337,Z2330,Z2330⟩,Z3564⟩,⟨⟨Z663,(R Z5027 u107 107),Z663,Z663⟩,⟨Z1606,Z6772,Z1606,Z1606⟩,⟨(R Z2581 u58 58),(R Z7590 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3822⟩,⟨⟨(R u65 Z849 65),(R Z5226 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R Z6883 u116 116),Z1825,Z1825⟩,(R u120 Z2859 120),(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4463,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u118 118),Z5597,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7155,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3333⟩,⟨⟨(R u65 Z430 65),Z4732,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z5826,Z1461,Z1461⟩,⟨(R u126 (R u106 Z2380 106) 126),Z7418,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3613⟩,⟨⟨Z703,(R Z5068 u84 84),Z703,Z703⟩,⟨(R Z1655 u128 128),Z6795,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2632,(R Z7760 u28 28),Z2632,Z2632⟩,Z3868⟩,⟨⟨Z887,Z5250,Z887,Z887⟩,⟨Z1843,Z6920,Z1843,Z1843⟩,(R u57 Z2944 57),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4250,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,Z5301,Z976,Z976⟩,⟨Z1931,(R Z6980 u116 116),Z1931,Z1931⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z317 7),(R Z4531 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R (R Z5654 u102 102) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,Z7212,Z2207,Z2207⟩,Z3446⟩,⟨⟨(R u12 Z557 12),Z4967,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 Z1546 126),Z6718,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2453 u107 107),Z7480,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3679⟩,⟨⟨(R u71 Z751 71),(R (R Z5127 u84 84) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,Z6836,Z1724,Z1724⟩,⟨Z2681,Z7831,Z2681,Z2681⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4403,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1058 117),Z5530,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1995 7),(R Z7051 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z334,(R Z4616 u107 107),Z334,Z334⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5697,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u48 (R u12 Z2261 12) 48),(R Z7290 u116 116),(R u48 (R u12 Z2261 12) 48),(R u48 (R u12 Z2261 12) 48)⟩,Z3512⟩,⟨⟨Z641,Z4996,Z641,Z641⟩,⟨(R u91 Z1584 91),Z6751,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7516,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3762⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5166 u84 84),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1813 u107 107),Z6865,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2825,Z4098⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4438,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1100 u30 30),Z5565,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u48 Z2045 48),Z7078,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3257⟩,⟨⟨(R u71 Z368 71),Z4688,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1375 91),(R Z5752 u102 102),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2339,(R Z7381 u116 116),Z2339,Z2339⟩,Z3570⟩,⟨⟨(R Z677 u30 30),Z5035,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6780,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2586 u58 58),Z7615,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3833⟩,⟨⟨(R u65 Z856 65),Z5233,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,Z6888,Z1829,Z1829⟩,(R u117 Z2865 117),(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4469 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5603 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),(R Z7165 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352⟩,⟨⟨(R u26 Z446 26),(R Z4909 u84 84),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R Z1472 u30 30),Z5837,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u48 Z2402 48),(R Z7442 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3618⟩,⟨⟨(R u7 Z713 7),(R Z5103 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z6801,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,Z7798,Z2655,Z2655⟩,Z3876⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5257,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1859,Z6934,Z1859,Z1859⟩,(R (R u57 Z2948 57) u58 58),(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4372,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,Z5312,Z983,Z983⟩,⟨Z1940,Z7016,Z1940,Z1940⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u71 Z321 71),(R Z4547 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u56 56),(R Z5661 u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2212,Z7245,Z2212,Z2212⟩,Z3454⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4973,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1556,Z6723,Z1556,Z1556⟩,⟨(R u48 Z2461 48),(R Z7486 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3719⟩,⟨⟨(R u48 (R u12 Z771 12) 48),(R Z5133 u84 84),(R u48 (R u12 Z771 12) 48),(R u48 (R u12 Z771 12) 48)⟩,⟨(R u106 Z1746 106),(R Z6844 u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2757 117),(R Z7844 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4416,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z5536 u102 102),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z7056,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z340 7),Z4631,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R (R Z5717 u102 102) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,Z7300,Z2310,Z2310⟩,Z3530⟩,⟨⟨Z649,(R (R Z5003 u102 102) u107 107),Z649,Z649⟩,⟨Z1589,Z6759,Z1589,Z1589⟩,⟨(R u121 Z2547 121),Z7549,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3778⟩,⟨⟨(R u1 Z823 1),(R Z5178 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),Z6869,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z2849 u53 53) u56 56),Z4103⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4446,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1104,Z5579,Z1104,Z1104⟩,⟨(R u120 Z2075 120),Z7092,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z387,Z4703,Z387,Z387⟩,⟨(R u91 Z1390 91),(R Z5795 u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2346 u125 125),Z7402,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3594⟩,⟨⟨Z684,Z5049,Z684,Z684⟩,⟨Z1633,Z6785,Z1633,Z1633⟩,⟨(R (R Z2611 u118 118) u122 122),Z7631,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3858⟩,⟨⟨(R u26 Z873 26),(R Z5238 u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1833,Z6893,Z1833,Z1833⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z4159 u84 84)⟩⟩,⟨⟨⟨Z268,Z4490,Z268,Z268⟩,⟨(R u7 Z1146 7),(R Z5619 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u106 Z2173 106),Z7191,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3382⟩,⟨⟨(R u106 Z484 106),(R Z4915 u84 84),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1481,Z5868,Z1481,Z1481⟩,⟨(R u48 Z2407 48),Z7458,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3627⟩,⟨⟨(R u7 Z720 7),(R Z5109 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z6807,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2661 u116 116),Z7808,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3880⟩,⟨⟨Z921,(R Z5263 u102 102),Z921,Z921⟩,⟨(R Z1868 u116 116),Z6948,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u121 Z2961 121),Z4206⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25675 ok25675)
