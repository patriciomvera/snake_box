import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s23209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918839885556187200) (lf 57349) (lf 57349)) (node (lf 12819095703) (lf 6493920523659648335884) (lf 12819095703) (lf 12819095703)) (lf 55531042086981) (lf 3350935)) (node (node (lf 684626317392527492) (lf 1103503963892465676) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1515657) (lf 7674638249566820237332) (lf 1515657) (lf 1515657)) (lf 7449862223) (lf 3342663)) (node (node (lf 9731940489) (lf 134705074077790) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 7305793443383040573466) (lf 106114751766673) (lf 106114751766673)) (lf 16577519767) (lf 954875280248963148)) (node (node (lf 12282175639) (lf 855758700152094728) (lf 12282175639) (lf 12282175639)) (node (lf 32438948806682) (lf 882806693846089776) (lf 32438948806682) (lf 32438948806682)) (lf 15973761194) (lf 102265050841116))) (node (node (node (lf 1597573) (lf 116561923440716) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 738667307118886924) (lf 2885984291) (lf 2885984291)) (lf 12027736546106405347334) (lf 3293455)) (node (node (lf 95117487743109) (lf 1103489670912180246) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 7674539171474529533974) (lf 26941055131661) (lf 26941055131661)) (lf 53331750395921) (lf 3285391)) (node (node (lf 10403094675) (lf 1103503968053215306) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 936839987327189024) (lf 12550856883) (lf 12550856883)) (lf 122060489179290) (lf 1032203)) (node (node (lf 828746454143238280) (lf 7010510420318724866056) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823350956063) (lf 936856486981271620) (lf 69823350956063) (lf 69823350956063)) (lf 2105553) (lf 10470015004))) (node (node (node (lf 4630585349) (lf 15033221216) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 7674737324360576057356) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 13893214411) (lf 3178785)) (node (node (lf 253963) (lf 134703730999328) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 855785094336987158) (lf 3288719399) (lf 3288719399)) (lf 5704933395) (lf 954846692946640920)) (node (node (lf 46732801187861) (lf 5682263782215928414216) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 909835981346619424) (lf 1499191) (lf 1499191)) (lf 1843297) (lf 100065759117336)) (node (node (lf 8043618172539944263818) (lf 7453277314084833198088) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 860289795624386718) (lf 2023651) (lf 100067638165556))) (node (node (node (lf 1105927) (lf 1103490769484300296) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 792714901499150356) (lf 819750800901554310) (lf 819750800901554310)) (lf 112713566560397) (lf 3178801)) (node (node (lf 1695879) (lf 1103490771497566246) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 8191291199919214952470) (lf 12819226791) (lf 12819226791)) (lf 14295916741) (lf 12080021511)) (node (node (lf 117108525670533) (lf 7674521149379438624776) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 909828290939273254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1859779) (lf 116558433779736)) (node (node (lf 86321998758028) (lf 8191237149027105013768) (lf 86321998758028) (lf 86321998758028)) (lf 5033746499) (lf 2097396) (lf 116560447045686)))) (node (node (node (node (lf 548869) (lf 123158187999296) (lf 548869) (lf 548869)) (node (lf 53330676293663) (lf 7305577262904345001996) (lf 53330676293663) (lf 53330676293663)) (lf 117111747289283) (lf 3260681)) (node (node (lf 352267) (lf 1103473178103300116) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 7674701299961603538964) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 16040730831) (lf 3342667)) (node (node (lf 14026940553) (lf 1103492972131467326) (lf 14026940553) (lf 14026940553)) (node (lf 1450129) (lf 747687700647411744) (lf 1450129) (lf 1450129)) (lf 1843353) (lf 14228185172)) (node (node (lf 1253401) (lf 936823494652723208) (lf 1253401) (lf 1253401)) (node (lf 104466155454634) (lf 999900284157935664) (lf 104466155454634) (lf 104466155454634)) (lf 69826438291535) (lf 105563585773596))) (node (node (node (lf 1597575) (lf 13691027532) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 882782497342226444) (lf 15235063971) (lf 15235063971)) (lf 40136939708425) (lf 3227925)) (node (node (lf 112711552868493) (lf 1103503964563554326) (lf 112711552868493) (lf 112711552868493)) (node (lf 26391299309580) (lf 6494001593950499291158) (lf 26391299309580) (lf 26391299309580)) (lf 12396644407632502292496) (lf 3252619)) (node (node (lf 12013723795) (lf 5682227753418909384712) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 936845484885409824) (lf 12550824083) (lf 12550824083)) (lf 53332690034767) (lf 702645111464624152)) (node (node (lf 85232590831888008332066826) (lf 7674593206973476683784) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251522628260181950494) (lf 999907981276201030) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 140753461969072) (lf 819749698637578284))) (node (node (node (lf 2483200005) (lf 1032294) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 6493929535256949604372) (lf 11611185285) (lf 11611185285)) (lf 14698537163) (lf 3326241)) (node (node (lf 647215) (lf 1103473179177041956) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 999900282413105174) (lf 4228243499) (lf 4228243499)) (lf 14295916691) (lf 10201653272)) (node (node (lf 83418980840616371656237060) (lf 828743704423596040) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 531458844581576726) (lf 7305658340891777351716) (lf 531458844581576726) (lf 531458844581576726)) (lf 53332622835744) (lf 837753102030815256)) (node (node (lf 18143888236565) (lf 882806691161735176) (lf 18143888236565) (lf 18143888236565)) (lf 4362584096) (lf 1859763) (lf 112162266251316))) (node (node (node (lf 581639) (lf 1103512759717183496) (lf 581639) (lf 581639)) (node (lf 1450151) (lf 936830091722489876) (lf 1450151) (lf 1450151)) (lf 112713499443340) (lf 3309873)) (node (node (lf 7600842271574581133446) (lf 134702523875376) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 101165404782618) (lf 1450033) (lf 1450033)) (lf 1827027) (lf 12214255627)) (node (node (lf 7822122132367603810436) (lf 6125012661583527231496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639157) (lf 7305766428382346068006) (lf 12416639157) (lf 12416639157)) (lf 55531914428452) (lf 123155503644696)) (node (node (lf 2214846487) (lf 8191246156226359771144) (lf 2214846487) (lf 2214846487)) (lf 15235326147) (lf 69826907979838) (lf 12214648886)))) (node (node (node (node (lf 286739) (lf 13690830920) (lf 286739) (lf 286739)) (node (lf 53330676293657) (lf 8781316788803793485836) (lf 53330676293657) (lf 53330676293657)) (lf 112163408068740) (lf 3195149)) (node (node (lf 1400971) (lf 1103489670777962516) (lf 1400971) (lf 1400971)) (node (lf 11745468587) (lf 7674737328758622568468) (lf 11745468587) (lf 11745468587)) (lf 14966972615) (lf 3260753)) (node (node (lf 1543675923) (lf 1103496271069052996) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 855774093314916384) (lf 3959857203) (lf 3959857203)) (lf 52232909840411) (lf 123154362843232)) (node (node (lf 18143619751945) (lf 7010501413119470108680) (lf 18143619751945) (lf 18143619751945)) (node (lf 855786745484361882) (lf 7674728336952530599984) (lf 855786745484361882) (lf 855786745484361882)) (lf 1958095) (lf 8043735265026314502172))) (node (node (node (lf 1335443) (lf 123159530176596) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 828753600296828940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 43985364615176) (lf 3277079)) (node (node (lf 112711552966797) (lf 1103490770692259866) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 8781397859094644441110) (lf 97318390243469) (lf 97318390243469)) (lf 15101206733) (lf 105562176487435)) (node (node (lf 7748434236364146507923) (lf 828739306377019400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140413874196) (lf 111063023042592) (lf 29140413874196) (lf 29140413874196)) (lf 12913153249393756454942) (lf 774702703623634968)) (node (node (lf 120407194837147) (lf 7231889363602151653384) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691372703) (lf 7674728344649111994430) (lf 106115691372703) (lf 106115691372703)) (lf 811091) (lf 11543314476))) (node (node (node (lf 11074084997) (lf 134699301470216) (lf 11074084997) (lf 11074084997)) (node (lf 30239724199971) (lf 7674521155976508391444) (lf 30239724199971) (lf 30239724199971)) (lf 44535388921925) (lf 3227943)) (node (node (lf 1302673) (lf 1103490771363348516) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 7674728322658879438870) (lf 7449600047) (lf 7449600047)) (lf 14698569923) (lf 954848891969896476)) (node (node (lf 117108525670547) (lf 8191020976244990836744) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957911) (lf 6494019617145101828134) (lf 101717107957911) (lf 101717107957911)) (lf 141302345490641) (lf 864774699795087384)) (node (node (lf 17594132414484) (lf 1071957875511640072) (lf 17594132414484) (lf 17594132414484)) (lf 141300197744825) (lf 2007221) (lf 123157382692916))) (node (node (node (lf 1630343) (lf 134699569905676) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 6494001592850987663380) (lf 11879620745) (lf 11879620745)) (lf 5436465223) (lf 3178821)) (node (node (lf 3288473613) (lf 1103496269726875696) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842879504) (lf 6494001596149522546714) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 2023647) (lf 918839886160166976)) (node (node (lf 7822230220957885309060) (lf 7453178234893030866952) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526453) (lf 7674737338654227218470) (lf 12953526453) (lf 12953526453)) (lf 65427854647335) (lf 10201579544)) (node (node (lf 4228112411) (lf 8781587002582412951560) (lf 4228112411) (lf 4228112411)) (lf 8338874188302428700867) (lf 17248821441) (lf 116560715481146)))) (node (node (node (node (lf 1106053) (lf 819272) (lf 1106053) (lf 1106053)) (node (lf 87046201075363972919820304) (lf 6125012663782550487052) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 56629748359235) (lf 3162383)) (node (node (lf 80999653353768227677749252) (lf 1103512760522489876) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550758563) (lf 8191291198819703324692) (lf 12550758563) (lf 12550758563)) (lf 1712209) (lf 3277151)) (node (node (lf 1812127763) (lf 1103496271203270726) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 792724797103849504) (lf 12282405043) (lf 12282405043)) (lf 50033282596890) (lf 819211)) (node (node (lf 12416393367) (lf 7674584199774221926408) (lf 12416393367) (lf 12416393367)) (node (lf 69823350956091) (lf 891817192172601406) (lf 69823350956091) (lf 69823350956091)) (lf 1958065) (lf 1008892085283848220))) (node (node (node (lf 1089541) (lf 123159932829786) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 882806691430170636) (lf 55528894275619) (lf 55528894275619)) (lf 12175256455500821782538) (lf 3195163)) (node (node (lf 7527046286980775231620) (lf 134701985955872) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119165653132) (lf 7305703369191469744150) (lf 95119165653132) (lf 95119165653132)) (lf 1008921229322190992) (lf 702645113813434392)) (node (node (lf 29139004497941) (lf 7674476113383164837896) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098979476296319140) (lf 891817184522125344) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15101321435) (lf 6863008534118911098904)) (node (node (lf 120409073901723) (lf 828759097586614280) (lf 120409073901723) (lf 120409073901723)) (node (lf 864796144299327662) (lf 8191291225207982391364) (lf 864796144299327662) (lf 864796144299327662)) (lf 2023669) (lf 123156845821996))) (node (node (node (lf 13221601413) (lf 1103478674856214536) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 7231817312605183361044) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 43985633099844) (lf 3162411)) (node (node (lf 1433739) (lf 1103478676869480486) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 8191246163922941165590) (lf 16040468655) (lf 16040468655)) (lf 5704925252) (lf 11543085063)) (node (node (lf 99516071190661) (lf 6124994647185017716744) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642841239) (lf 8781442903887011250214) (lf 105015642841239) (lf 105015642841239)) (lf 6913040483) (lf 10201137176)) (node (node (lf 86322065875085) (lf 7674701293364533772296) (lf 86322065875085) (lf 86322065875085)) (lf 140750441873584) (lf 7986798647) (lf 102266795671606))) (node (node (node (lf 79791760533807327459983364) (lf 1103489670241091596) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351817) (lf 8781397857995132813332) (lf 1351817) (lf 1351817)) (lf 6375989323) (lf 3211591)) (node (node (lf 5435957257) (lf 134703329247300) (lf 5435957257) (lf 5435957257)) (node (lf 12953460911) (lf 7305703371390492999706) (lf 12953460911) (lf 12953460911)) (lf 2023575) (lf 9060515912)) (node (node (lf 10256524826167014998022) (lf 738665108095631368) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1531963) (lf 936849888971980842) (lf 1531963) (lf 1531963)) (lf 16040878251) (lf 6863008536317934354460)) (node (node (lf 6375858207) (lf 666609712812425228) (lf 6375858207) (lf 6375858207)) (lf 55530505150531) (lf 3227907) (lf 12483084346))))) (node (node (node (node (node (lf 90117) (lf 116561118134336) (lf 90117) (lf 90117)) (node (lf 14966579351) (lf 828743704692031500) (lf 14966579351) (lf 14966579351)) (lf 97926090784102505085681668) (lf 3178761)) (node (node (lf 1138699) (lf 1103512759985618956) (lf 1138699) (lf 1138699)) (node (lf 828759099600830600) (lf 855785094202769428) (lf 828759099600830600) (lf 828759099600830600)) (lf 14027448523) (lf 3162443)) (node (node (lf 11879456909) (lf 134706147819630) (lf 11879456909) (lf 11879456909)) (node (lf 12953460909) (lf 7453376403172240179226) (lf 12953460909) (lf 12953460909)) (lf 1108007568218308758) (lf 112159246549068)) (node (node (lf 12282159251) (lf 882780298318970888) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276699) (lf 891813893100847152) (lf 105015911276699) (lf 105015911276699)) (lf 15973564586) (lf 837755301054070812))) (node (node (node (lf 1138823) (lf 119860458373196) (lf 1138823) (lf 1138823)) (node (lf 2886000675) (lf 747674506507845644) (lf 2886000675) (lf 2886000675)) (lf 12027736546106338197510) (lf 3326223)) (node (node (lf 112709673787525) (lf 1103490770423824406) (lf 112709673787525) (lf 112709673787525)) (node (lf 24741897609229) (lf 101165136347158) (lf 24741897609229) (lf 24741897609229)) (lf 53331750363153) (lf 3309935)) (node (node (lf 12013707411) (lf 1103512764146368586) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 891806189405683744) (lf 12282388643) (lf 12282388643)) (lf 120410617757850) (lf 1138814)) (node (node (lf 1269787) (lf 7231871349203642138632) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 1071964475802632260) (lf 69823216705591) (lf 69823216705591)) (lf 2105521) (lf 98967589650476))) (node (node (node (lf 1409392645) (lf 15033417824) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 675621310113693716) (lf 11611185315) (lf 11611185315)) (lf 13758980291) (lf 3211553)) (node (node (lf 385035) (lf 134704133701664) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 882806692101259286) (lf 4228259887) (lf 4228259887)) (lf 1745107) (lf 981868290710913048)) (node (node (lf 46732801122309) (lf 666607513789169672) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307581975) (lf 936857579513495584) (lf 34638307581975) (lf 34638307581975)) (lf 53332689952801) (lf 819738703521300504)) (node (node (lf 8043618171440365453450) (lf 7674638242969750470664) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1581121) (lf 2023635) (lf 102266661453876))) (node (node (node (lf 73735) (lf 1103492968507588616) (lf 73735) (lf 73735)) (node (lf 12416508069) (lf 101165002129428) (lf 12416508069) (lf 12416508069)) (lf 114912724033677) (lf 3211569)) (node (node (lf 1433759) (lf 1103492970520854566) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 8781587010278994346006) (lf 16040452263) (lf 16040452263)) (lf 14295916693) (lf 12080021515)) (node (node (lf 117110136348821) (lf 8191029983444245594120) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 936849888703545382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1859747) (lf 119856968712216)) (node (node (lf 10537304204) (lf 8781532959386884407304) (lf 10537304204) (lf 10537304204)) (lf 13356277955) (lf 69826438225983) (lf 119858981978166)))) (node (node (node (node (lf 155659) (lf 12885721152) (lf 155659) (lf 155659)) (node (lf 35736342732825) (lf 7453151215494289850380) (lf 35736342732825) (lf 35736342732825)) (lf 117111747289221) (lf 3293449)) (node (node (lf 614411) (lf 1103478675661520916) (lf 614411) (lf 614411)) (node (lf 10994466657705893576714) (lf 7305793440084505690132) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 13893198023) (lf 3178833)) (node (node (lf 14027202705) (lf 1103496270666399806) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 765702099425329184) (lf 12953460881) (lf 12953460881)) (lf 15101239449) (lf 14227767307)) (node (node (lf 18143619768341) (lf 999873890375434248) (lf 18143619768341) (lf 18143619768341)) (node (lf 104466155454618) (lf 1071957878195994672) (lf 104466155454618) (lf 104466155454618)) (lf 69826438291503) (lf 864776898818342940))) (node (node (node (lf 1204363) (lf 13691240524) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 891789696731185164) (lf 11476983971) (lf 11476983971)) (lf 44535120453641) (lf 3162391)) (node (node (lf 95118293049477) (lf 1103512760656707606) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741830492172) (lf 828753600967917590) (lf 24741830492172) (lf 24741830492172)) (lf 12396644407632502259728) (lf 3187075)) (node (node (lf 14161207443) (lf 630578716770140168) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 104465953177632) (lf 1482805) (lf 1482805)) (lf 69825498701915) (lf 702645111598841880)) (node (node (lf 85232590957988797898440714) (lf 8191102041038283653128) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115691405495) (lf 1071965575314260038) (lf 106115691405495) (lf 106115691405495)) (lf 974947) (lf 102266124582956))) (node (node (node (lf 4630683653) (lf 1103458883646619656) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 828744804740546580) (lf 12148056197) (lf 12148056197)) (lf 14698504387) (lf 3195173)) (node (node (lf 81605370723245044590002182) (lf 1103478676735262756) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 1071957876451164182) (lf 7449468971) (lf 7449468971)) (lf 1794259) (lf 10200743947)) (node (node (lf 99516071190675) (lf 7231790284410349322248) (lf 99516071190675) (lf 99516071190675)) (node (lf 531458844581478422) (lf 855785095276511268) (lf 531458844581478422) (lf 531458844581478422)) (lf 6510215200) (lf 8265006119719660945432)) (node (node (lf 18143888236557) (lf 891813890416492552) (lf 18143888236557) (lf 18143888236557)) (lf 35738289045536) (lf 1728691) (lf 8043735278220454035508))) (node (node (node (lf 1122439) (lf 1103463281961631756) (lf 1122439) (lf 1122439)) (node (lf 12416508041) (lf 6125057704176870785044) (lf 12416508041) (lf 12416508041)) (lf 114362968211596) (lf 3162431)) (node (node (lf 1187857) (lf 1103489672657010736) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 882790193923620890) (lf 35737416622125) (lf 35737416622125)) (lf 1728711) (lf 12214951990)) (node (node (lf 7822230220957885309074) (lf 828747002958528520) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526455) (lf 7305793449980110340134) (lf 12953526455) (lf 12953526455)) (lf 6778552356) (lf 1008889887871205400)) (node (node (lf 4228128799) (lf 8781541966586139164680) (lf 4228128799) (lf 4228128799)) (lf 13624729795) (lf 69826371108926) (lf 12214845494)))) (node (node (node (node (lf 548883) (lf 14227767368) (lf 548883) (lf 548883)) (node (lf 53330676293649) (lf 828744804203675660) (lf 53330676293649) (lf 53330676293649)) (lf 116561454579844) (lf 3244301)) (node (node (lf 1663115) (lf 1103490770289606676) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 8191246162823429537812) (lf 102815948431523) (lf 102815948431523)) (lf 16040714439) (lf 3342673)) (node (node (lf 1812111379) (lf 1103503967650562116) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 882795691481792544) (lf 3557187619) (lf 3557187619)) (lf 51683154083914) (lf 15033491552)) (node (node (lf 101715094462613) (lf 7231862342004387381256) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 7453376415266868084784) (lf 1564735) (lf 1564735)) (lf 1958063) (lf 116558702215196))) (node (node (node (lf 1597587) (lf 14227898452) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 7305658327697637818380) (lf 1351717) (lf 1351717)) (lf 1663051) (lf 3293463)) (node (node (lf 6346382602072256233604) (lf 1103492969715548186) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 6494019608349008805910) (lf 792728653582860428) (lf 792728653582860428)) (lf 123709085556881) (lf 112159246352395)) (node (node (lf 1220629) (lf 7231754255613330292744) (lf 1220629) (lf 1220629)) (node (lf 3557064724) (lf 114361557975072) (lf 3557064724) (lf 3557064724)) (lf 105785658228184424664121374) (lf 94568200896536)) (node (node (lf 102814874558611) (lf 7305676339897124077576) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309487) (lf 7453376422963449479230) (lf 105015911309487) (lf 105015911309487)) (lf 811059) (lf 112161729380396))) (node (node (node (lf 13221568645) (lf 1103472077786349576) (lf 13221568645) (lf 13221568645)) (node (lf 56628540137507) (lf 8191029990041315360788) (lf 56628540137507) (lf 56628540137507)) (lf 44535388921869) (lf 3260711)) (node (node (lf 1433745) (lf 1103492970386636836) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 8191237156723686408214) (lf 11879702699) (lf 11879702699)) (lf 14698569875) (lf 85770967482396)) (node (node (lf 117110136283283) (lf 8781316786604770230280) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091751) (lf 828755801064947750) (lf 105015777091751) (lf 105015777091751)) (lf 17248821457) (lf 918817891968155672)) (node (node (lf 17594132414476) (lf 7231979435594699227144) (lf 17594132414476) (lf 17594132414476)) (lf 106115624272048) (lf 2023543) (lf 12080414772))) (node (node (node (lf 1122313) (lf 1103473177566429196) (lf 1122313) (lf 1122313)) (node (lf 1450149) (lf 828753600833699860) (lf 1450149) (lf 1450149)) (lf 6376005711) (lf 3195205)) (node (node (lf 5435957261) (lf 1103503966308384816) (lf 5435957261) (lf 5435957261)) (node (lf 1369129474381430800) (lf 828753601236353050) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 1826967) (lf 12886007872)) (node (node (lf 1237015) (lf 7674539163777948139528) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 828759099868315690) (lf 12416622745) (lf 12416622745)) (lf 495452590436827174) (lf 94568469331996)) (node (node (lf 6375596059) (lf 8781650052977196253192) (lf 6375596059) (lf 6375596059)) (lf 1613893) (lf 3162371) (lf 119859250413626)))) (node (node (node (node (lf 1138821) (lf 835656) (lf 1138821) (lf 1138821)) (node (lf 87046201075363972919787536) (lf 828747003226963980) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 56630151028807) (lf 3211535)) (node (node (lf 81000833945388945089052676) (lf 134700240994326) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 8781587009179482718228) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 53331750412365) (lf 3318163)) (node (node (lf 3422740499) (lf 1103503967784779846) (lf 3422740499) (lf 3422740499)) (node (lf 12550840499) (lf 101166210138144) (lf 12550840499) (lf 12550840499)) (lf 122610245001371) (lf 1138788)) (node (node (lf 10268876937) (lf 8191093033839028895752) (lf 10268876937) (lf 10268876937)) (node (lf 35738356211759) (lf 936853188446388286) (lf 35738356211759) (lf 35738356211759)) (lf 17248936145) (lf 123155772080156))) (node (node (node (lf 872488965) (lf 14630551642) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 891813890684928012) (lf 55528894341157) (lf 55528894341157)) (lf 12175256454401242972170) (lf 3244315)) (node (node (lf 253969) (lf 16443179040) (lf 253969) (lf 253969)) (node (lf 96768634421388) (lf 7453277321781414592534) (lf 96768634421388) (lf 96768634421388)) (lf 1728595) (lf 774702707851493400)) (node (node (lf 46731190542357) (lf 8190984947447971807240) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296319124) (lf 891820483057057824) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 14967070927) (lf 7084369463003828371480)) (node (node (lf 120409073868947) (lf 7010555456314998652936) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299327646) (lf 8781560015069509140550) (lf 864796144299327646) (lf 864796144299327646)) (lf 2007267) (lf 11543543852))) (node (node (node (lf 11074183301) (lf 134702523547656) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 7305604288900155785236) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 43985633050636) (lf 3195179)) (node (node (lf 1695883) (lf 134702523793446) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 8781541974282720559126) (lf 11745452199) (lf 11745452199)) (lf 5704925204) (lf 11543085067)) (node (node (lf 117108257235077) (lf 828744803935240200) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322647) (lf 855785095410728998) (lf 135802505322647) (lf 135802505322647)) (lf 6778806339) (lf 83571340017688)) (node (node (lf 86321998758028) (lf 8191210127429340741640) (lf 86321998758028) (lf 86321998758028)) (lf 1597507) (lf 1684415537855905846) (lf 105565330604086))) (node (node (node (lf 9740205138888510980100) (lf 1103490769752735756) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589961) (lf 828759098391920660) (lf 12416589961) (lf 12416589961)) (lf 7449731147) (lf 3227975)) (node (node (lf 3288604689) (lf 134703463465030) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 8781442897289941483546) (lf 12953460909) (lf 12953460909)) (lf 14967005383) (lf 589831)) (node (node (lf 10256632915856673923078) (lf 747672307484590088) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638576050203) (lf 7453376411968333201450) (lf 34638576050203) (lf 34638576050203)) (lf 16040681643) (lf 7084369465202851627036)) (node (node (lf 10671579287) (lf 6051198665889813790732) (lf 10671579287) (lf 10671579287)) (lf 46734412161093) (lf 3252619) (lf 12483280954))))) (node (node (node (node (node (lf 155653) (lf 119859653066816) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 7010429357724455305228) (lf 14966841503) (lf 14966841503)) (lf 97926681079912863791333380) (lf 3211529)) (node (node (lf 106507) (lf 134700106776596) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 891813891221798932) (lf 1400875) (lf 1400875)) (lf 14027448519) (lf 3195211)) (node (node (lf 14026940557) (lf 1103489673596534846) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 7674737332057157451802) (lf 11879686289) (lf 11879686289)) (lf 1843413) (lf 13691314252)) (node (node (lf 12282224791) (lf 891787497707929608) (lf 12282224791) (lf 12282224791)) (node (lf 105015911211163) (lf 909828291610361904) (lf 105015911211163) (lf 105015911211163)) (lf 15168258218) (lf 864776897073512476))) (node (node (node (lf 1204359) (lf 1008918473428697164) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 792710503452639244) (lf 11476967587) (lf 11476967587)) (lf 113263053914246) (lf 3178773)) (node (node (lf 95118293082253) (lf 1103492969447112726) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 891795194289324054) (lf 26941055082509) (lf 26941055082509)) (lf 101553310987325458780586000) (lf 3342703)) (node (node (lf 14161191059) (lf 1103512765488545886) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 101166881308704) (lf 12282388627) (lf 12282388627)) (lf 999919527894007962) (lf 6715317487938654404632)) (node (node (lf 50031738724379) (lf 7305658325498614562824) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216672815) (lf 909835988728627270) (lf 69823216672815) (lf 69823216672815)) (lf 1712305) (lf 6863008545114027376684))) (node (node (node (lf 2483134469) (lf 835684) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 6051207677487115059220) (lf 12148056227) (lf 12148056227)) (lf 14698520779) (lf 3244321)) (node (node (lf 385055) (lf 134705073340448) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 891813891356016662) (lf 7449485359) (lf 7449485359)) (lf 14698586323) (lf 1008889888475185176)) (node (node (lf 83417800140907063963435012) (lf 6124985639985762959368) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 279253416822489110) (lf 936859778536783904) (lf 279253416822489110) (lf 279253416822489110)) (lf 6510329936) (lf 7084387477402337886232)) (node (node (lf 8043618172539877081226) (lf 8191147077034557440008) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 35738356162593) (lf 2023603) (lf 105565196386356))) (node (node (node (lf 188423) (lf 1103496267042521096) (lf 188423) (lf 188423)) (node (lf 1368229) (lf 882786895388737556) (lf 1368229) (lf 1368229)) (lf 114362968260804) (lf 3244337)) (node (node (lf 1695903) (lf 1103496269055787046) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 738675003700281370) (lf 16040583343) (lf 16040583343)) (lf 14295802005) (lf 12080734260)) (node (node (lf 117110136283269) (lf 8781325793804024987656) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 999900283486847014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6778798148) (lf 1008889886126374936)) (node (node (lf 1302559) (lf 7453376393276635529224) (lf 1302559) (lf 1302559)) (lf 13624713411) (lf 69826908110942) (lf 123157516910646)))) (node (node (node (node (lf 286731) (lf 12885737536) (lf 286731) (lf 286731)) (node (lf 53328528777241) (lf 7674512144379207122956) (lf 53328528777241) (lf 53328528777241)) (lf 116561924366530) (lf 3326217)) (node (node (lf 1155211) (lf 134702523645972) (lf 1155211) (lf 1155211)) (node (lf 10994520702000933650442) (lf 7674728321559367811092) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 14966972619) (lf 3211601)) (node (node (lf 936845489248239752) (lf 1103490773510832196) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1466419) (lf 792723697592205344) (lf 1466419) (lf 1466419)) (lf 15034122392) (lf 14630469643)) (node (node (lf 13745439023113) (lf 1071931485487104008) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466155389082) (lf 7305766433879904206896) (lf 104466155389082) (lf 104466155389082)) (lf 1648378493358686254) (lf 10469572636))) (node (node (node (lf 1335435) (lf 119860995244116) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 909804095509102604) (lf 12013887651) (lf 12013887651)) (lf 44535120437257) (lf 3211543)) (node (node (lf 112710479093893) (lf 1103475377529241626) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 7305658333195195957270) (lf 97318390292621) (lf 97318390292621)) (lf 123709085573325) (lf 3219847)) (node (node (lf 12013756563) (lf 6124949611188743929864) (lf 12013756563) (lf 12013756563)) (node (lf 3557179428) (lf 107764488110112) (lf 3557179428) (lf 3557179428)) (lf 69825498701903) (lf 85772107743256)) (node (node (lf 85232590957989897410068490) (lf 8781397851398063046664) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405487) (lf 1071971072872398928) (lf 106115691405487) (lf 106115691405487)) (lf 974931) (lf 837764097147093036))) (node (node (node (lf 9463472261) (lf 1103463281693196296) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 7231799298206673846292) (lf 99517413499013) (lf 99517413499013)) (lf 8043708269824413548682) (lf 3162407)) (node (node (lf 1187979) (lf 134702523777060) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 7674701301061115166742) (lf 4228243495) (lf 4228243495)) (lf 1728707) (lf 83571944439832)) (node (node (lf 117108257235091) (lf 7305577260705321746440) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091763) (lf 7674737337554715590692) (lf 105015777091763) (lf 105015777091763)) (lf 15101321425) (lf 864774698050256920)) (node (node (lf 15944730714125) (lf 936849886690279432) (lf 15944730714125) (lf 15944730714125)) (lf 4362469408) (lf 1108019663920054450) (lf 116560312827956))) (node (node (node (lf 1237127) (lf 1103464381473275916) (lf 1237127) (lf 1237127)) (node (lf 1515687) (lf 6493992585651732906004) (lf 1515687) (lf 1515687)) (lf 1695823) (lf 3309887)) (node (node (lf 1140957193) (lf 1103490772168654896) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 891797393312579610) (lf 35737416605713) (lf 35737416605713)) (lf 1728663) (lf 12482723851)) (node (node (lf 7822230218758660702340) (lf 7231817306008113594376) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288719513) (lf 7674728331454972461094) (lf 106115288719513) (lf 106115288719513)) (lf 56631493189671) (lf 10201366552)) (node (node (lf 6375612447) (lf 8781559980984648679432) (lf 6375612447) (lf 6375612447)) (lf 14161600707) (lf 2105569) (lf 105565599039546)))) (node (node (node (node (lf 548899) (lf 14630469704) (lf 548899) (lf 548899)) (node (lf 87045020344130017658339344) (lf 7305586270103599759372) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 116561924366468) (lf 3260685)) (node (node (lf 1155085) (lf 1103492969312894996) (lf 1155085) (lf 1155085)) (node (lf 12550774955) (lf 8781541973183208931348) (lf 12550774955) (lf 12550774955)) (lf 16040845519) (lf 3162463)) (node (node (lf 3422724115) (lf 1103512763743715396) (lf 3422724115) (lf 3422724115)) (node (lf 3557187603) (lf 891802890870751264) (lf 3557187603) (lf 3557187603)) (lf 51683154083866) (lf 15033171979)) (node (node (lf 10268893333) (lf 7305649318299359805448) (lf 10268893333) (lf 10268893333)) (node (lf 35738356244535) (lf 7674737344151785357360) (lf 35738356244535) (lf 35738356244535)) (lf 2105583) (lf 119857237147676))) (node (node (node (lf 1597603) (lf 14227914836) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 7305703363693911605260) (lf 29140078338083) (lf 29140078338083)) (lf 99739700883462732043010058) (lf 3326231)) (node (node (lf 7526974222789667537028) (lf 134701180551200) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96768634470564) (lf 7674611229068567592982) (lf 96768634470564) (lf 96768634470564)) (lf 14027432081) (lf 116557292929035)) (node (node (lf 29139004465171) (lf 7305541231908302716936) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 122058139484192) (lf 99517816152213) (lf 99517816152213)) (lf 12913288357932668928030) (lf 8043591147639215128600)) (node (node (lf 120407060603027) (lf 7453250292487068925960) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309471) (lf 7674737351848366751806) (lf 105015911309471) (lf 105015911309471)) (lf 679987) (lf 116559775957036))) (node (node (node (lf 10000375941) (lf 1103473177297993736) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 6125012668180596998164) (lf 56628540203047) (lf 56628540203047)) (lf 42336231399437) (lf 3309863)) (node (node (lf 1695889) (lf 1103496268921569316) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 7453376400973216923670) (lf 11879702695) (lf 11879702695)) (lf 1744981) (lf 10469212171)) (node (node (lf 86321931657349) (lf 5682272789415183171592) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015777091735) (lf 828759099599880230) (lf 105015777091735) (lf 105015777091735)) (lf 140752589668560) (lf 981868287690866712)) (node (node (lf 15944663597068) (lf 7305766411889671651336) (lf 15944663597068) (lf 15944663597068)) (lf 1153027620231119024) (lf 8523800679) (lf 12080431156))) (node (node (node (lf 40133852209157) (lf 1103478675124649996) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416491657) (lf 7305658332095684329492) (lf 12416491657) (lf 12416491657)) (lf 7449747535) (lf 3342661)) (node (node (lf 2214731785) (lf 1103512762401538096) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 7305658335394219212826) (lf 106114751783085) (lf 106114751783085)) (lf 2023623) (lf 12885426187)) (node (node (lf 30238650343447) (lf 8191047997842755108872) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526425) (lf 7305703380186586021930) (lf 12953526425) (lf 12953526425)) (lf 531485236082032678) (lf 8043591149838238384156)) (node (node (lf 4228112407) (lf 5534689831825006821388) (lf 4228112407) (lf 4228112407)) (lf 46734143692867) (lf 3187075) (lf 123157785346106)))) (node (node (node (node (lf 1204357) (lf 1032264) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 7231817308207136849932) (lf 1335331) (lf 1335331)) (lf 12027628456416746422278) (lf 3244303)) (node (node (lf 81000834017446539126980612) (lf 1103478675795738646) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 6493947550754970746902) (lf 1417261) (lf 1417261)) (lf 53331750412361) (lf 3342687)) (node (node (lf 5570224147) (lf 1103512763877933126) (lf 5570224147) (lf 5570224147)) (node (lf 12148170915) (lf 882796790993436704) (lf 12148170915) (lf 12148170915)) (lf 122060489244874) (lf 1106022)) (node (node (lf 12416393365) (lf 6494001586253917896712) (lf 12416393365) (lf 12416393365)) (node (lf 69823350956087) (lf 891820490707484740) (lf 69823350956087) (lf 69823350956087)) (lf 17248936113) (lf 10469802012))) (node (node (node (lf 1409359877) (lf 14630764634) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 909828289194442764) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 12175256455500754599946) (lf 3277083)) (node (node (lf 385041) (lf 134703328296992) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 7674638250666331865110) (lf 1433647) (lf 1433647)) (lf 6107603027) (lf 810731504870522904)) (node (node (lf 46732801155093) (lf 8781280757807751200776) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098977826827436180) (lf 936856480001851424) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 14967070879) (lf 7527091320773662916632)) (node (node (lf 6862900449933387776138) (lf 7231916385199915925512) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 864796144299262110) (lf 2007251) (lf 11543560236))) (node (node (node (lf 13221666949) (lf 1103486371437723656) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 738671705165398036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 114912724082885) (lf 3244331)) (node (node (lf 1302663) (lf 1103486373450989606) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 7674755344256643710998) (lf 12819226795) (lf 12819226795)) (lf 46734747664404) (lf 11543863340)) (node (node (lf 117110136316053) (lf 7231799291609604079624) (lf 117110136316053) (lf 117110136316053)) (node (lf 7010591510958326464662) (lf 882806693175001126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6778806307) (lf 112160387203096)) (node (node (lf 10537353364) (lf 7453367386077380771848) (lf 10537353364) (lf 10537353364)) (lf 4765294659) (lf 2023607) (lf 12214403126))) (node (node (node (lf 9740205143286557491204) (lf 1103492968776024076) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1515697) (lf 7305703368091958116372) (lf 1515697) (lf 1515697)) (lf 6375989319) (lf 3260743)) (node (node (lf 5436088337) (lf 134703731900490) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 891813891624452122) (lf 11879686289) (lf 11879686289)) (lf 14966907031) (lf 1105992)) (node (node (lf 10256632915856606773254) (lf 792708304429383688) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34088820293674) (lf 7674737340853250474026) (lf 34088820293674) (lf 34088820293674)) (lf 15235375275) (lf 819740902544556060)) (node (node (lf 12819095707) (lf 6124985642184786214924) (lf 12819095707) (lf 12819095707)) (lf 55530505183301) (lf 3260675) (lf 12885491776))))) (node (node (node (node (node (lf 286725) (lf 1008911876358930496) (lf 286725) (lf 286725)) (node (lf 35736342749213) (lf 7231790286609372577804) (lf 35736342749213) (lf 35736342749213)) (lf 97926681115941660810297348) (lf 3227913)) (node (node (lf 221195) (lf 1103472078591655956) (lf 221195) (lf 221195)) (node (lf 25841543503907) (lf 936849887495585812) (lf 25841543503907) (lf 25841543503907)) (lf 14966989007) (lf 3244363)) (node (node (lf 11879456905) (lf 1103490773108179006) (lf 11879456905) (lf 11879456905)) (node (lf 1581233) (lf 8781587012478017601562) (lf 1581233) (lf 1581233)) (lf 1745049) (lf 116557293060180)) (node (node (lf 6715326495144419672198) (lf 909801896485847048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 102816351084699) (lf 936849889374634032) (lf 102816351084699) (lf 102816351084699)) (lf 1957999) (lf 864776897207730204))) (node (node (node (lf 1335431) (lf 123158993305676) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 101164465258508) (lf 12013838499) (lf 12013838499)) (lf 44535120453701) (lf 3195157)) (node (node (lf 112710479126669) (lf 1103496267982045206) (lf 112710479126669) (lf 112710479126669)) (node (lf 26391299309604) (lf 936831191234117654) (lf 26391299309604) (lf 26391299309604)) (lf 12396576851988690042896) (lf 3162487)) (node (node (lf 10403111059) (lf 5460866824533992112136) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 891809487940616224) (lf 12550824099) (lf 12550824099)) (lf 1826911) (lf 702645109585575960)) (node (node (lf 85231410240267290920763402) (lf 7453232278088559411208) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 936857586492899398) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 17248690353) (lf 100067101294636))) (node (node (node (lf 4630618117) (lf 1032292) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 6124994653782087483412) (lf 12148121765) (lf 12148121765)) (lf 13893198019) (lf 3277089)) (node (node (lf 647199) (lf 134706147213344) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 936849887629803542) (lf 3154468903) (lf 3154468903)) (lf 14295916739) (lf 10200743943)) (node (node (lf 83418980732527781374738436) (lf 6493920521460625080328) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 531458844581576742) (lf 828753601907441700) (lf 531458844581576742) (lf 531458844581576742)) (lf 6510329888) (lf 102264782405656)) (node (node (lf 1286173) (lf 855785093397463048) (lf 1286173) (lf 1286173)) (lf 4362584112) (lf 1859795) (lf 12080185396))) (node (node (node (lf 319495) (lf 1103503963624030216) (lf 319495) (lf 319495)) (node (lf 12416589991) (lf 891794094777696276) (lf 12416589991) (lf 12416589991)) (lf 114362968260748) (lf 3260721)) (node (node (lf 1695919) (lf 1103512761730449446) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 747682203089240090) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1098995421161226388) (lf 100064618659894)) (node (node (lf 6641530511650192507012) (lf 693629111553441800) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653868811560468630) (lf 1071957877524906022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6778798116) (lf 1008889886260592664)) (node (node (lf 2214846491) (lf 7674737322161552801800) (lf 2214846491) (lf 2214846491)) (lf 14161584323) (lf 69826908110910) (lf 12214632502)))) (node (node (node (node (lf 548875) (lf 12885934144) (lf 548875) (lf 548875)) (node (lf 53330676293661) (lf 8191020978444014092300) (lf 53330676293661) (lf 53330676293661)) (lf 954875284410613892) (lf 3178765)) (node (node (lf 1269899) (lf 1103486372243030036) (lf 1269899) (lf 1269899)) (node (lf 102816082665643) (lf 7453376399873705295892) (lf 102816082665643) (lf 102816082665643)) (lf 16040714443) (lf 3244369)) (node (node (lf 1204243) (lf 1103492972534120516) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 101166075904032) (lf 3691421747) (lf 3691421747)) (lf 1794139) (lf 14630871130)) (node (node (lf 18143619768329) (lf 6493992579054663139336) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816283967642) (lf 7305793455477668479024) (lf 102816283967642) (lf 102816283967642)) (lf 1648386740299874350) (lf 112160655638556))) (node (node (node (lf 1597579) (lf 1008922871475208276) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 936825693675978764) (lf 15235113123) (lf 15235113123)) (lf 43985364631560) (lf 3227927)) (node (node (lf 112711552835717) (lf 1103489671180615706) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 7674593214670058078230) (lf 95119232770189) (lf 95119232770189)) (lf 14027448525) (lf 83571943604235)) (node (node (lf 14161240211) (lf 6493884492663606050824) (lf 14161240211) (lf 14161240211)) (node (lf 3557179412) (lf 108863999754272) (lf 3557179412) (lf 3557179412)) (lf 69825498701855) (lf 6715389545532692463640)) (node (node (lf 102815008792731) (lf 828755799051681800) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405471) (lf 7305793463174249873470) (lf 106115691405471) (lf 106115691405471)) (lf 974899) (lf 105564659515436))) (node (node (node (lf 10000343173) (lf 1103464381204840456) (lf 10000343173) (lf 10000343173)) (node (lf 810742502000967812) (lf 7305586274501646270484) (lf 810742502000967812) (lf 810742502000967812)) (lf 1679437) (lf 3211559)) (node (node (lf 1187975) (lf 1103489671851704356) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 7305793441184017317910) (lf 7449468967) (lf 7449468967)) (lf 1728659) (lf 810733703893778460)) (node (node (lf 99516339626131) (lf 7453151213295266594824) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957927) (lf 8191246171619522560036) (lf 101717107957927) (lf 101717107957927)) (lf 17248821471) (lf 105563317338136)) (node (node (lf 18143888187405) (lf 999900281473581064) (lf 18143888187405) (lf 18143888187405)) (lf 106115691389105) (lf 2007253) (lf 119858847760436))) (node (node (node (lf 1368199) (lf 1103466580496564236) (lf 1368199) (lf 1368199)) (node (lf 1368201) (lf 7674584206371291693076) (lf 1368201) (lf 1368201)) (lf 5436465227) (lf 3350935)) (node (node (lf 2214731789) (lf 1103492971191943216) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 7231862351899992031258) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1827015) (lf 12483387450)) (node (node (lf 7822230220957683957892) (lf 7305604282303086018568) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639129) (lf 7453376409769309945894) (lf 12416639129) (lf 12416639129)) (lf 61029808136231) (lf 10201382936)) (node (node (lf 2080595991) (lf 8191291192222633558024) (lf 2080595991) (lf 2080595991)) (lf 15235342531) (lf 2105537) (lf 12482838586)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033172040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 7674521151578461880332) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1630279) (lf 3326221)) (node (node (lf 42334217805837) (lf 1103496267847827476) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550791339) (lf 7674755343157132083220) (lf 12550791339) (lf 12550791339)) (lf 8781650092566125297862) (lf 3244383)) (node (node (lf 5570207763) (lf 1103492972668338246) (lf 5570207763) (lf 5570207763)) (node (lf 3959873587) (lf 936838887815544864) (lf 3959873587) (lf 3959873587)) (lf 51683154018330) (lf 15033524320)) (node (node (lf 10268893321) (lf 7453223270889304653832) (lf 10268893321) (lf 10268893321)) (node (lf 35738356244527) (lf 882809992917844030) (lf 35738356244527) (lf 35738356244527)) (lf 1958097) (lf 1008892085149630492))) (node (node (node (lf 7158066364012550996100) (lf 14228111444) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528357404707) (lf 855785093665898508) (lf 55528357404707) (lf 55528357404707)) (lf 12175202411205714526218) (lf 3162395)) (node (node (lf 7527046280383705464964) (lf 134701314785312) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96768634470540) (lf 828759098526138390) (lf 96768634470540) (lf 96768634470540)) (lf 15101206673) (lf 123154362793995)) (node (node (lf 46732801122323) (lf 7453115184498247565320) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973625493) (lf 130854232637472) (lf 101716973625493) (lf 101716973625493)) (lf 12913288357382577569822) (lf 98966247473176)) (node (node (lf 120409073885339) (lf 7674611221371986198536) (lf 120409073885339) (lf 120409073885339)) (node (lf 7084410014100092207262) (lf 8191246189211708604484) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 64877763379250) (lf 119858310889516))) (node (node (node (lf 11074117765) (lf 1103475376321282056) (lf 11074117765) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 828747003763834900) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 44535388872717) (lf 3326247)) (node (node (lf 1302667) (lf 1103512761596231716) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 7674737329858134196246) (lf 12819243183) (lf 12819243183)) (lf 46734814781461) (lf 10470121500)) (node (node (lf 99516339658901) (lf 675614713043927048) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107859607) (lf 7305703377987562766374) (lf 101717107859607) (lf 101717107859607)) (lf 1859683) (lf 1008889885857742872)) (node (node (lf 17594132365324) (lf 7453340364479616499720) (lf 17594132365324) (lf 17594132365324)) (lf 140750441922736) (lf 8523800631) (lf 12080627764))) (node (node (node (lf 9739988966106397196292) (lf 134702523580428) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515685) (lf 7674593213570546450452) (lf 1515685) (lf 1515685)) (lf 5302214727) (lf 3162439)) (node (node (lf 3288473609) (lf 134702926594110) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 6494019610548032061466) (lf 11879702701) (lf 11879702701)) (lf 1630359) (lf 112159246352456)) (node (node (lf 84022336846697872777953286) (lf 8781343808202534502408) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864792845495992472) (lf 891813892698193962) (lf 864792845495992472) (lf 864792845495992472)) (lf 16040878283) (lf 98966515908636)) (node (node (lf 6375596055) (lf 5682263784414951669772) (lf 6375596055) (lf 6375596055)) (lf 46734412128323) (lf 3195139) (lf 12483067962)))) (node (node (node (node (lf 1335429) (lf 8265096220299510841420) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 7305604284502109274124) (lf 2617548835) (lf 2617548835)) (lf 98531217785703672605851654) (lf 3260687)) (node (node (lf 81000834017453136398098442) (lf 134702523662358) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 7305604289999667413014) (lf 26941055131685) (lf 26941055131685)) (lf 53331750395977) (lf 3162467)) (node (node (lf 10134659219) (lf 1103496271471706186) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 891803990382395424) (lf 12148170899) (lf 12148170899)) (lf 122060489244826) (lf 1138790)) (node (node (lf 12416393353) (lf 828753600028393480) (lf 12416393353) (lf 12416393353)) (node (lf 69823350956079) (lf 909834889216999492) (lf 69823350956079) (lf 69823350956079)) (lf 16040730801) (lf 10469818396))) (node (node (node (lf 2483101701) (lf 15033204832) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 999900281742016524) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 120410416455883) (lf 3326235)) (node (node (lf 647185) (lf 134703462531104) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 8781442895090918227990) (lf 3288719403) (lf 3288719403)) (lf 5704933443) (lf 918817895927611416)) (node (node (lf 29139004465157) (lf 5534689829625983565832) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098979476296204436) (lf 999906875724562464) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1008928926708908190) (lf 8264961083723387158552)) (node (node (lf 8043492070650799079562) (lf 7305703361494888349704) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 864796144030826654) (lf 2007219) (lf 11543756844))) (node (node (node (lf 13221798021) (lf 1103489669972656136) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 747678904554356756) (lf 12282290339) (lf 12282290339)) (lf 114912724082829) (lf 3309867)) (node (node (lf 1433735) (lf 1103489671985922086) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 8781559988681230073878) (lf 16040452267) (lf 16040452267)) (lf 5704810516) (lf 954862086109429812)) (node (node (lf 99516339626117) (lf 7305586267904576503816) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 891813892429758502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 13060754226330580041762) (lf 8043735262827291246616)) (node (node (lf 10537353356) (lf 7674728314962298044424) (lf 10537353356) (lf 10537353356)) (lf 5033730115) (lf 2105589) (lf 112162400469046))) (node (node (node (lf 9740205143287027277830) (lf 1103496267310956556) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450121) (lf 7453277320681902964756) (lf 1450121) (lf 1450121)) (lf 7449731143) (lf 3293511)) (node (node (lf 5436219409) (lf 134704134553680) (lf 5436219409) (lf 5436219409)) (node (lf 1450157) (lf 936849887898239002) (lf 1450157) (lf 1450157)) (lf 16577716375) (lf 1138760)) (node (node (lf 10671562903) (lf 101164196823048) (lf 10671562903) (lf 10671562903)) (node (lf 34088820293658) (lf 855785096081817648) (lf 34088820293658) (lf 34088820293658)) (lf 15973761226) (lf 7084387479601361141788)) (node (node (lf 14966579355) (lf 6272559594774731063308) (lf 14966579355) (lf 14966579355)) (lf 55531042054213) (lf 3318163) (lf 112163071557696))))))
set_option maxRecDepth 524288 in
private def p23209 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14de24085368d5b0b3464346ab88f230ba354c08518c51a9e0f48ca08d4b07a463d46a383d231ba350c47119011a7e0428c8280f7018c03d407780c601da03ec06300f901e60318078834f021c0d3425780ce095a04ec08501390a2e044828a8353021c0d441ad810e06b220fc069083d02660428098886f022c21b441d80d21072211c06908451086034842084bb019c12e417d80ca05f20bcc06502f105ee032817a82ef01940bb4435811610d221cc08b087110ee045843a8137021404d409f810a027a146c089051910f6045843c8357021c0d545f98d5217e2314c6a90c51176e35585da8abf1aac2af469d8d5631da2f9c6ab0be51a0e35586828cdf19bc352469b8cde1a72349c66f0d2519d633786748d331a6c35146738d421a62323c6a10c8d17de35685f68c971ab433945fd8d5a192a2edc6a70bb5157e34f855e802f17f400b45f98bf2005a2fbc5f7002d17ce2f9801698cb03d40318c64874f0dec0f882c9074d2ffe0338bfe982f04640328c1698cf079c64f4be581222f92226c093089902e604680b8816f023405b433d8ba20cf2130c06f04c10a6e048829a978702445e1442580e210920c3c06d030d02d604680b48167023405944e78b9e139a19dc5d106750cfe2e8833e8673174419c41bf811e06fa0dec08f0379070e04781c28327064c6334bd98ba22f625dec06f177931361728c4c995717642db4c6598ca01da5c9c4f71725327e04381130392069a61ec561006d309e07b8c3c8cb7309c32d4619993e11cc2a186190d5632a634584a8994f14fc652c4cb0a4519b634d866c8d1319bc34446378d5618da651c08501e20a940228098994304440c58176988b023c0ff8c9c97f731141464bc780a62f1a065cbfb019509660338258810301ac0404c9f81fe11cc065461f8c3e032a64ec10b183b121c074477f983a02723bcc779073a1dfa64dc0890bf5326633b86028cf318e433c4c9798b6086a64ac3e10879096e12d80ca97ff0b1c5ff4c938216323a648c6790d0b1ab43424c8f81220b4c074467b80c6032c30c86ab0c0601ec0038c00860b0c14074461d8196186430e86ab0d52180c33d807900121072646c06f05aa03a2645c42d0949321e0f88087190d32261a18654990f0464642c3430bf5320e01d809c8cbb181c32e4c8180c610ac20f4c7f8d16129a311c623019514de2f1853698fb032c30c86ab0c0601ea63dc063031e05e25e8c54317a131e6303868e98ef18640654bfb97f60bca600cc0104b131c60318c7098eb181c3324c7381ea01fe031807e98e300fc03b4c6f831e03d41608654985b018c60c4c21878a0bca604c543095519560318c210d36195412b8011000e3022610c0630c1618cc616425b9842096a636c063031e05ea635cc230c75304600b80cb182217da32fc69b0cbd31a611282b698cf047c62446818cde1a0260ecc1d0195186e30d80ca97a3032c2558bd10c313196621821498c7018c076809900f23186303861298bf0b5c1de428981120a2262ec399078d316e611864498771a4c33786168563023408182b1187517fe2ff86928c4318840654c5986220cba1c0c3110701315e25885a898ab07f41e04c538a56151a628c36104da0d9a627c31707460dfa626c48901d1312e24a853e8c0304043004bf781a2035c5fb4c4980da08041aa8186988f0c441964c458196304432d46598d561962328c6a90ca1310e32286078d52181a61ec067187931060c782148bf701942fd462f86d60f022fdc0cb0c3a17ec317817c987f09dc15a4c3d807a01da308c6ad0c212ff65fe82f09877015c0594c398d5a196a610cc210ca130c60338c30986f079c0e580cb0136307630c86ab0c1d193607882a505e11806046804d016517fe06586010c4517d632686550bea17fc301867f183930d630e80ca983b307403d4c338d5219ea618c22304b130be1f08422985b01dc0028176985702641778c298c22309e3568662984b024c24180e8983f307c0654c238d5218ba610c6a90c39307e30f8bdb02ed19a62ff8668983b002420f462b8d5618aa606c0651819306e032803f01ea063c60cc07717f3032c5fc86028c7b1a8431e4c05980a193260bc1ef02ed3056355864c8c731ab431c46778d5619da609c1a9019618e4608c6ad0c35303e32082168383023c0e04c0d8232302e065861d0bf618bc0bc46318c621a843294c0982ee01dc603c62b180b1aac30146278d5a189a601c5ff0ca9300632a80cb0bfe18820e2c08f03892ffe1118256838b049c0e24bfd81962fee3308bf98d5618625fbc05501652fd624c84648777023c0e243b98776038c1dc4bf38b6a14525f8c1a503a12fbe17483c697db089c01b4beb897a14525f4c5d70bd12f9e10883c88617083c1e4415d8b9e0c6c0ae833a85f30c2c17c80e897cb0b7414d4be3888a11921a3c5d7073a0d1a27dc4fd09f604c25e7c3eb179d2f8632686ab0cc12f7e06880d50a7d19ae355866a97bb19f45edc6a10c612f6618d83388453036c0708036844f089c11485cc97af12540744bd588de12a234ac6ab0d292f4e33b8bd18d561a2a5e7c093091611322a8c5510bc12f362f885e0978b024c1f28bc4979712145e4c07107c610925e3c06b021202025e2c45d090611325e1c22b05352f0626384c9006d2efe18b839506f92ef611582db04c1) (q (ReplayFast.packedGroup 6 0x6744c1894b03d204440bc862d0d0a382428786c112da146c4ee8e0b87c210d2704c0e101ba14fa703c1ef1819381625e84d89c0700a400c84129c0300a400c8d1f082537fe1a18c1e925324a44a1892703962502494c929125607344b34929839e0724494456b847615aa66cc09b19b2051a6fecc0b0a0e1aba6fdc2cf058227442cc89b89bf337d44e54d11802a001c6884df786060f624a5c071129610ac2168a8a929701c4035894d084e252a6f5c06d00d637aa6fac42b085a2e726f9c6030cee10726f8c13d09bd37be638860304aa1a726f5cde91bd62524036806b1bdb062c4ad4deb80da37a4035897e9bd337a40c78191149537a6531818d154531ee63d825c9bcf063c59a49db80da01ac4b1834313b537961ce8be89bc706dc0ee4de18222302a367c18f0322294235cc6cf0d71377e038806d00d6377656289cb031e2cba6edc06f00da0c641b14dd98a8a1b126ebc6090cfa10ac20e800900f105ee603817a9bab0b0468b4dd3858230022fac5f504b13746190838a9b9f087c6e6c2cf04b132ee2528cbb0d1d372e0268101010108a611484249b93124c2124dc788c237161f2844c9b870b140788c349b8314440d64cc38112021c4db838512e531de0f78c768e5f0b1c12e46df83b205c2368c43f0a751b060f781190392062c661466f8cde163235ec0b108cd1ae635c86c102821af2367c6df0d9e04f436846df827604e436f47258e5e025c3924dbf898636f62ee85cc89af16c426b85689b7715642b24db9863e054c19e4db78a56144a6dac0b1056d36ce1ce83c89b632e8c4e88429175536be4cf8b5d08522d7a6d6c247067d36ae11d82a69b530fec26c4da78ab216da6d2c093011e14826d1c5870bcd295e5318a570396280a6d0c5cf1a59367e046809106060ada6cec30f065d1b5e6ce8d950dde1bac36b831706fe06943878093011e132c29287230a4e2fa26cec6ef0dd60e8c3914d9b8a5614526ccc093011e32926cbc5d10bc136560468d93811e077a6c8c08d011e0782117c22d045e17326c7c089057e18826c6c47707c2108c648843c9b17019c10f85f29b1311ec1f0856f0845361e04584790d39361607880fb1255360e0ac833e9b03040c15680b69a0f07f41c281bc8e07014404046f980be337237bc6f90dee0ffc38146f988020fec37c434b9a0e10721a2c3450b5e0d2a53cc2c1058a29e26bfc03b08a6026a6bec511086935ee31e86150135069e0f78119034d263e13b898e9563099c5584d799942184a6bbcc61013135d613b89989ae7024416e80e89ae303dc03b4d6f87060ee26b6c111023227da6b5c5f70c09302e0328c0a8cbb19741444d698542359e11182889acb017c01b4d63860202a415b465b857e0bbc32d828885170afc110829f0515358661482f0882b122c20a4a5394a613bc5274d5f83fa0e1416e83b69abb0e145f24d5b87560c841c44d598162078a6abc5590acd35560ab833a9aa7091c19c4171824206f20b5c171003a05aa6a8c2dd077d10561f58424881b103401084149a9f01646a6c46107ca103a6a5c30f065935262228cfc9a8f0c6c1c74d45898a139a6a1c31b067935062ee85029a7f17741b04d3d8bda178269dc30f073a0d2269cc295071d34de1c9838a9a6b111428e4d33836e147a28bc52b0a2d34c62f7830707b134be16e83bc9a5b17bc2f04d2b8422152a694c5ab0ac9349e0b084e69a4b06dc182c4cb0a3d0bde17b83049a47058c19e41d582820752690c2950b01347e2e785e09a3b0a541c44d1b810e021468cc20f03a512de24384b701d1146625e851898ab0b741c28c549a2f019c33f8c33180630d400682589a2b022c23d869c9a27016405a4d11883e343e64c807a9a1b01943558bdd02f9342e315860e9a13073c04c4d07993201e2682c04d016914ee29d84cb0a39340e0fd8127037934061e281eb18c933fe0fa834302ed33f626585390a3930f6079804708ae02721f7c56318790fb61f783ed0b992fee04482c906f62fea67dcc39051933e62428424980b087c6388c0504ad33de18c833899eb11cc34e4cf3807610b422b807919e3318404d4c0f8c56303a660c2c7044602240338c350c42194432f8cc08b4f169c2f04cef81da00ec03b4ced81ce12e2675c3bd19d30efc673c321071d0ebe1d780e899cb0b5c1028c9c99c708145eb4ce187ba107266fc59101d13136100806d1899190e10b809b0c22190a66ec3e70825336e1ad83590b992f5e1728bd699b318a43094c439886085a66bc457013533560bc8bdb002d334e24284b899a316842f04ccf86220df2666c3e3081d332e01a841099930c5c1bf4c5b98b605e2663c69d181d31fe34e8c7e998b00c41274cc382f231ac0d44cc184ae0a341a08cbf86f20eda65ec227049d32ee303807a99730f7420f4cb7840232d608f8186996707bc08c817899632f6c0bc4caf87260f22656c37907860eda650c60700ed327e1f18412992b01dc645c6030c561a92643cc2302f10f9e1f483e70b99320e0f9869c99030b941df4c2b81e201141528c2a98f7194c5ed817c982f063c60b43658ca2095a1aec35d0b8a0d9263bc11902f9186607f861898570214615477f810a1dfa600c0671801096e033825a986f03bc61b45f580d217d260dc1e9183531be07c8c8a981311cc6044c6385863082617c08b1929) (ReplayFast.packedGroup 6 0x1afc2318a0900d601c44a6808500da293c0378a7500c214340c4899b0b4a29f24f7c0290032104c4f7833700e201b42728a85149611f40fb8a6300de29cc0368a4b00d62524030818f03421abc4cd85a514f527be038806b1c0613944a48a8508562a1a4e2c5cb0b8a140a4d5c0df01ba17c41df499b81ee0b044c5c69d1816180c002807692c72464216890c9297088c60046cf84760cca337c2c71861194e1528d790d3d15c601480190821106e160821f054a1dfc04e841b0c26194412c456d805200642e78412866f29a419b856d0a9a01ac4338cd08adb0cdc53486cf00de01b403580610ae2252c4f789cf1356258c2138471033a278427282770ada266c2f8821f0cde262c0f480fd04fa271416082570ca619445ed8c35001605f24a5c6cf14d20cdc035854f128e067442d85e08e0f009400c85d10e0d251e6cb80250032347c0b647078b9e05b2380c1b71ba11bde37b870107fa1c1a2b8c33700d601c453489e90a9e21842f0433794d21b3c2b889470a0a10a421683f300e20cdc2a685531236178219bc07100da009400c89f315ae06740b6816916860cdc0e380f5031e07a44a58b4c928f29a4367857100e200a400c89470a9a2a640ce850b082637d45d04a998d9e29a42b889470a9e14142b64a93966610ac5974a79967610ac59e4947805200644a389e5167d251e4a3807100da009400c80f514f22edc5d48ad909ca06740f4816d02d20cdc0e3894b169d29e62158a790a0a380c4898cd094f32ee44b4c4e51c05252e6218c70928f00a400c89e500e201b44a3842b12d1251e4a38ad1031e2cf24a3c54d15a6063c59f46cf928e1b3c038806b129a01b4527857112961b140c78a6692971b3c0388a791522141c701894a928f1b3c0388893128e2a4a53cc0710d9e2a4c2a68a698ae21c4a4a8c4c309cd1b3e4a884290ae229e43678aed19a11b3e215806d14a22a1c36786c5031e29a2367ca6f06ea09f43678a8094f32544214842b15da29e454c8cd98aa6178253ccaed128d25462b8806b12a201ac4268713128f153c2f0494580d601bc4a282c104fa251a4a9c06d00d624fc0f4806f128a01c44a680610b4a165c4a3895314f203ec23f856f1536108c007801318152a6e33e8c3317b630d400581788ae3150454d456d804a00646cb816c82370b04030861b1ba617dc2b8856d023604742db4c37810e30da609c18f0d913036342864e96ef0b346444a9b89461512544c45f141129be13b8a6e8d9f01bc53b82c101ee087c0368a5101ba29a436781e90d4631c464483410c062a2460a8c8104b215bc54d4aed805200642e784131121294e01d8c18943f113c038806f00da0184214804116be2b145978b83059e03d40f480770c0618143058d150c2219a45d282f308be083c04d8a3a93e72e9c4f5c4291741276e6ea800f0845168e03888fb19a1128e038806b005200642d184a3139637d44ed8a8513cb139420949db894601ac03681330342168c03580710946272c0368ac5031a1b224c6cb7705422e0a4bbc03b1af2026a4bac1cf19b1259e4b38aed039a28aa4b3c1cf0392287a251c599085a168c038806d0946259c35f8969959e063c59d4967894616642d1806d12ca06440c78a5292cb01c40368aa5031a299a251c599085a168c251807100da00a400c89410d92141c209894b159e00f40888c951675256601e811119292556222857e9283067436445998b4601ac03889e9128212742518599031206744a6898500d601c4036895f03d2044403789a501c2037c06e8c0b058e0b3416089b313aa26fc1e7853f077a143c1c286c112dd2506035807101c20374045808713ca25bc382c51b0a7d166603885a300d6261403585a300e201b44af81e90a1a01bc4d2849d093e128c24c8705129a04440c58dfd059e0b044f58599137d1c16272870500d601c4036895f00de26944f4886101c2037423285e10bde165429f89eb0a1e146c167897512dd1bc6058846a8dcf087c6e946bf833a1394286466f81be03741a083bf13b5168e251849f093a10ac70085ef0b2a168c33789410de21b9c35f46f18a1e01bc036806b00c226ac4ac89ad133a146c16289a701160f8421a86890c4607a44bd46e789961b9c28d86f08dcf037c06e807100da01ac4f985030ade17741df89db0dcd1bc601480190de2141c209471d8ade1c72378c50f00d61bc44c689870de70f846c48c9108691bc636482110de51afe213842b093a127c24c806b13922784704851b0a0e119435f86f10422260a4a0c4a3093a10ac2138e010bde1654337850f00de01b40358941134625744f1896d059e25d24a0c50f00da01ac0308e0309ca25a44b282cf1282255c49f89550226072404381e7182525064b4806b12ea259c4a081e90222062c6fe497581be03740358061010e04640f786ad181a186c2fd8639068206a41df820d13012596036806b12ca25dc4a986c1131925a6037806d00d625644b489450d8225ea337c0e101ba01bc036806b00c214fc4d5896313e60b3c2b78e0d12ea021c0f7866f0c45383607080dd0a7e01ac03789ab13e615bc038806d1c1a276c70785030bba1b9a707c06f00da170c2e583670dcd383601280dd0776037c038806d070a0efc2ee85030b8e1602700c42708563804035885f0bc13826035842700da10ac4ae850d0312))) (q (ReplayFast.packedGroup 6 0x6405a80dd004a06fc0f4842d032203d403884610a36258c5c78bb70bc21a8c2a1847319120d044588baf13561ada4a9c943019e006405a80dd004a07a40de819101ea01c4232856d0bc2254c458847508de16545dd49538112022c5bd838519122eca4a1c071004a0b0416682c7171a341c5ba48b183d2064407a803d00c2306238ec1c9038e064407a8071019e01bc03680610032259c57a8afd153e2c0405a81e908c22c0c13e808b08de2be461382c117f11b0e0f486c28da7190c24e8075032204cc038806d00d62e9c0d084a30d89190e32181e900da01c44518cd08c87127403a819101ea00f407080cf0c8612e4227871d11621b4c668493598c2309a369c13300e201b42b688a3121a21ec0f18111039e25d41ff86d29163038406784b9032201c4036806108be33444518917011616942cb88ed123a11ec4cd471d80e201bc4708cd08c87127403a819101ea00f43218ca10c89190e2a0849d00ea064407a821700ea190c0e7807110f63362321c1c9038e03740678025003202d422f864319fa06fa321c0711162336224ec07100d601d44c2849d0c86279c035807110c23362321c54100d601c4036895f03d204440c581791846191431a869b10c2037401280fd042e071c0e4896f037e143c2f0854f13d211cc298449d80d601c4036895f00ea26140f48111031605e461186450c86279c07e84a3042e071c0e7849d1269128e2a184a2893b01ac038806d12be07a4088818b02f218cc33480cf003202cc14e849d0e3a26ca24ec0fd00d601c4036895f03d204440c58179184619143168c3900de269406e802501120b1c1118c0b051212741bc8217037a07244b7471d819e0064059829d00de01c403589a5055a26fc16080fb05e10cde0e783368e23033c00c82af0165190e035807110c23342271c089044617da218c043066f03bc04d4253808607340a3417b839e190a03ac07504a6138c19b843100d605ec4a18953031225442864431866e094c035885b19a10cde129807500e201ac19b89cb1392109c4e6433780ea094c271833700e201ac4a6843113ce150c389443180ea094c218833709c6253c4a6806f00d61c7421385431346278c2b787108e3b01bc03589a90e3a27c24a7c5950bc12536038806b128f260c4c484271309251621389a8927324e42138932928326f421389c289c7094c03a807100d6138c42d89cb1392109c66c89cc927f341c4b547098bda1552366c06d00d625742d1c42712c1138e1298d3d086301ac01280190ba2173c426819d02d9094e038806f04a610c421684e316be29d40bd8b7089c7094c03884e30b46154c36688fb0bc11b362a980710d9a224c2f046cd833a251a2d1c4e304a61b342d1807102f6299a2d1c2530b451b3607084e3019e12e4218804104a60cdc038806101ea07b43668ddf0b2e169403b8bab143e180c24082cf0d6e1a72366c1ed01ea038406784b900e201b4030817b149e063c5258597152a120403b86031b0e1a745478085151105ee0ce817a89c710c4216825300ea0cdc29380df01ba01c40368ba715222b5c4b1819d03ee09f45ca86cd0a1a138c28185dd1a5a0efc5a18bb50e0f0d0c35146cd858203dc036807115ae037c06e8b430aaa063c35185f119120d041df8bb48d87063c35fcc4300ed1866152809c8863094c03a8071167601c45ce8a8b033a01b46098ace84a710c40c4842b085201d403682530c32063c0bd8ad08c3305ec59e4431885610a419b847d00ea01c4037806b00c210c40fb861913e62d742cb85a51b622e042b780f713b6266a30cc075085210ac30c819d04a5186619b8075085210ac21881f708fa1abc037806104a605ec5b6899b04fa2e42218c06d15862504526425395da3344546417b8e0e334203ac019005210444b486bf07e610c44f783370c321afc12981f708fa01bc13e817b0d86118c2308a7715022a5c04583e100e91b0e0378061141a27f4500845d141627e4045818f133505ee23e844f04a607dc13e806f00c2021407686c308ba09dc3848a7114c229b4366818f18e237bc0bd470981da00ec042806f00c21c240c7899b00ee29ac30282a50c220272384c06f00c2297c20d8a5c8d9b01845308a7f14da063c3558c9918e11b0e3618a8084a7113c0368a5108c627d452181ed04a609f4524425380da01ac49f80ed007601bc5238061083609dc5224075858203dc030899b186a01d4619811b0846004412985fa8d8703b401d806f14ee018420d8a6e8bff17fc25446bf8c3210ac4f78337089e11f435f806b128a01b449f81f701c201844a180fd09521a2c34a8d870d3a14c44a780850a1e371c49346bf8c3201ac21583370a86250a30cc9ef066e01c435f86c3152218642a18a668c3301c4035894d149601b452781f708e603e403080290032186436686230d26104422784a88c3301c4014801914ce10440388527089e186450484610a3a1314701461980e201b45278a4b03ee018404286190e1129f63118a7b8d3614c2534c21f04ad292e037807114ea0b04384c27d14f91b360708071010a022c5048dc7151d1b0e27283f309be1c2235fc6bf0ada336235fc07113de0cdc29380e1019e01b425c845d0d7e293c54781f708f2292c270851d0a0e01c40368a4f00d62534533818f0d861b1429586cc949701c407080cf0972) (q (ReplayFast.packedGroup 6 0x1bc03581a713420b0c35741a781f607a4088806b00c20b0461a8c1f0bf20d0c10f82771321037e037806b00c2261c4d389c113ae07a407d82c10686307c23f859713d9009e103841909c21ac4329818900ea044406f806f00d6018401386b3130e269c4ee89c103d20f7402580fb127e18e430885f709c6087c4da89970e22357414d897106f207240d34711853a0abc68489368d5f07a435746b3840e106427086b10ca6062403a81110d651b4e0fb86d28d6701ac35a81e90e221acc07d885919a11c46037806b19a2215416088588d6b01ac4288cd08d6711dc60546b18d62022c03586b308be218c66846b381c2033c03584b90d66142c66c86b507f6217a358c08500d6212c66844e1840e1064270806b0ca62504158894d01f607a40c480750222018449889df07ba012c4a186b118b624fc10a84e30bee071c0e789b7043e24e438889988d6301ac04480870d6226dc4b985ef06da31541eb494381be037403583c3078a27644a18cc30779250e03589df00960f740f484e10222018449f85f7043e35d249fc62d02f124c6103841909c201ac32989410582253407d81e9031201d408880cf00c2009400c842708e2128c49f83c513a624c410b81c7039225b468389b10112073c2ff8939089e02d249fc0fb03d2316c10d493183d2044462d471d8682357a329c27d05611386037806b128a268a20cc20708521c7427084190d7e22f4668441989c21c74103842900ea00f4158818900de106458e8a2304ee250c0768b09089e09f43298b1888330ac413e84e10e3a0ac410380751262106407680f7144910664a1845d089e062449f8418928703840678029003212e4285840e883300f40888a25083209dc586493f807a044461382c10c06182c33482f1127e28b413b808b07c2362c510493f8222309c301862b19fe1814308803d004a106404d82a1038e073413b8b111616341c572493189c2081c2148075007a0ac40c481111452106413b8b1289c301d40c484e08d7f15b435f48b1858a1a7238ec20700ea0ac40c484e1085210ac01e811100e201bc53c8b210e3a28bc13b8419162d1c7638e8277162d1c760378b21007a018410f857108c209f45a28b2901160f846b58c268833087c04280ed18e2180c3158c151b1605e420c80c504b1138608884e08da70b04357c0fb18150ac603a81331bd60ac403586d3139a081c238807500da256c0888133034225fc35781e901fa128c643806b00da256c0f4806f133e01840128645186a085c16682c7038e07244e3893f135d1b4e035806d056201d409986d30e3a2f6c0d0897f0d5e01ac036895b03d2081c037899f00e201842cb8dfb0b4a36c44dc847f01f6187a38ec06b056201d4036895b022225fc0f4817884a3010c042811103d20cdc07786130c1e308c2fc869d04a205da369c571089e01d403582b110b61afc498804300da256c088897f03d20cdc361cc870c251afe07080cf08c6153e69e84b885630ac407a80f7164a169403882b101ea2a4a158c075007a01dc2a782b100ea01b4301862b040e10ac5998ac70d7307a435bc11102f10ac60358075026601b40d0856d0c0a1844103842b007a03840678cd90972113c23186b70562149c6ec46b795460cdc50942b180ea180c315811105622cd4321c1f702f10ac615880748a9f180c3158207085201d40368ac302221a9459643f583ee05da103c071040e2cbc1fa827d164d12760fa8b7687eb01d4038806d040e2a94088806f163e2cbc099849d12ca03740128c270582180c32c862b19fe2ce41fa81c70a9e28ac4b38d07037a2c8c1bc8d688a9f01d424e820700e22cbc1fa81c700da2a94088813312ca01bc58f8c270c0618ac67f860b0cd20b0407b80cf003202cc14e83c905dd0fd6038806d154a0444099896500de2c7c61386030c0a189c30880f7007a051c26a854f1686190c59d83fb07ea026c5158277162a362c04586b308be2d02321c07100520064207844f08c6026c515454f80e200a400c8499085a104c53c420780ea1274038806d0322190c10386b70a9e07a456b842d09462b3c70187130a161b222a7c49d00ea0644038806f00da1ae45b88ad7172a04442a746b9893a01d40c880f5007a128c35f46b7840e127407a8075007a01c403686b7094609f43618ac48947150425146b78c86127403a806d00e22b5c32ec1110322138607a803d19290ac60888c8a840f190c24e8075032203d406e80cf00e201bc03680250032071c0e781c9040e2dc456b8a41160a07a405981bd053a0de427082b1055a2d345be8c71043e0b1c32e44e1804a03740de837900da01c456b806f16e22e544a18c271912180c5da86591a0e359c5be420780ea073c0e3849d032203d403880cf00de01b40308019085a1c742708ac5155a285456780b50166118414e827d15aa2ae44a1808b08de309c301860b0d3a19a410382ee89c300940e380dd00ea1274216871d037a073c03880cf00de00642708b5f14662dac05a80b304fa11845ab8b6f011611bc35b8711070a2d245b482c318351ade13e8c3e89c301d408881c7093a10b438e81cf032201c42708a3b04fa28d42a7cc8b184d138606e8025037e190c24e807100d601d409980cf00da006405a86b7056209f419f88fb03421b4c6fa85e10d72153c23084e10a391ade4a98943019e) (ReplayFast.packedGroup 6 0x2a2e19685b30acd2a2611d832c950f0ffc7024a8581ca12e2540c43317e929fe26685cc8a8f08442a34a77893e34aa53ac38f1aa20e2a176c2ed05d6187a538c1a303b529be09e87588047023c0118a6094db29441c44a6b84ee0682530c38b071a02445284a5d811e02441c64a51864e0ca401b4a4f87263742526c2a50665292e29585e8949308340e84a478fc620141ce883c815b02b4205846a948b17241c44a43864224da520c3e5147f01742084a35827228b2519c0971a3128be19083b3071128b6283876c94571314512c05f00b6139a510c1a31a6d287e1ce83c6942b0efc1c44a1387fe13624f9c05f082527c617f8db493df100426c49ed812e28fa4dbc1bf136e0e324f4c30f1955279e1c98bee87ab0c1c1ea49e3847625824f0c4b10aa9277e11d8d4a93bb06dc2f085bd0a3d137602b80b48663137419849db85fe0ad21e5c20f071e0e240d183931a320f2c04a82e9056d13762da84dc938305044e049d7820a02d24e5c4d30376147a4e0c40109bd26ee24f84589373127c2a549b7837e33a24dac5d5108926ce1c481fd037d26c605782b6935f021c04281d48ecb083c1058764935b08342a549ab841a151a3a6c74d0f09269e07283be9343102c693499d826631624cbc033004205b24c8c4cd006d263e17f82ba9313175c1ce85e6930f07ec09381be930b12f426d4983841e075a4c0cb87164a150c5c4497d806e0ca44bdc4cf0b9925e625e8db692eb133c0c18d4092e703fc63f4971897a366a4b7c301057525b61cc87f692d70bec15d49698282367226dc14109b5259618184e292c70504197496182820cca3a6c20d0e99256e0a084de8dfb009c37e4957824205ba17ec2fd0575254e26d85b5065d2536107854a928b03e465d494383e22fea4a0c0f91bad24fe0428dc2927b0ff46dd493b83ee34322ccc08d0b31094e08982528c33011430c493983e6370249bc5cf1b7d24d60798cd69267010c684493181e633ca497c0fd181124b607d8c62925711dc617453783f214da355c0690d551aa601d86a889c311bc270441983fe106206fc1ff01bd046e081811a866f010c19b472f8bde37da389c2e304c11c461028c808d4f0194353469f81da1a7a382c31b07111bde16d8bc28beb15bc2fa46d3836e1482366c1b70a3e172c1c746c9810e02241c046c5892a0b7c07442ab84760aaa30ec61d0006003c1a546c3801e107235fc18f16ed1aee60380788d6b064401e8d008beb34442fa46b3892a1ac6102853e8ca7088c3974431807610c22ccc06b02022f5a2b8c1971b9515b60808d048aa7131428f417183fe05c2271c5ef0b5113861ef84510869128e1c783c0886303b46bb807688370d5462a4419891a1c121b2c12718910ac62b084430afd094601e8d70840f0a5415a41a798d606b208dc2ad01c3016405940dd87ba11c461e8613019f30cc20e407580a60202030c30f0b6d00a62b78dcc804f01b40358027040e00a44ab842908323344215806d154d00a6128806d004e0ac4103807500de069c01e84290856064420c8029089e01846688aaf142e09f419b893515790186014842908323344227819101ea10ac03680e101ba01bc030811b155e118413e8add157a022c23b83e10582309c30186830d3a10d40f6850f0a7e2b82014c0e1019e00a400c84b90822046a0d3c06b004e01b41288365034e25821b2c06b00da213c6684251804e081c12883650852336420cc06d0ada22821b2c25100da01ac013884f19b10946013820706ca046a0bac3e1086d046e03686cd085210ac568402780ea009c0c68174804f046c013807500d605d40c582510832154c42885e0883301d408d817503162532128c50d026625420bac0270d91046e01380750236062c364411b8562046c013820700ea1b242b680e1019e01bc0358061031a25ec4c486bf04fa24ac4be80431b0a336425c844f02e9046e03a811b0316009c25183650d89046e103842b056201ac1288365125609f44be8571089e11844c3808b07c2138c103842b00d601bc4bd80ff056211c403a81110092087c6c5811b0d1607dc2cc84a884a301d410382b1004e010c2b8844f01e610ac13e827700d625f4037897b012a01844bc82bb04a105d60ba84e286cb14147014251854a1aec0bac21f0582186420d861302ea0d92013c0270a0e380a0d3c4a30e25037e28d81be804f10640c480750222081c07080cf00d6194c27086b1004e1ad40f480df0972113c22f81a71266073c3618430834f038406784b908be113c0f4811100d60f7402581a708fe24fc30883370b2e24f20d3c0e1019e12e422f81e900de01ac0d3892d125e0b0407d8de0834f038406784b9089e07a4037806b00c203bc1288de1133a0b142cb89ac82f716f42dc850281bf062435886b5022215042a6850b01be0f7402586f703d201ac227845f034e02fc23e817b1275069e037806b00c2069c4ce8251125d069e0f4811100de01ac07d817b125a1b4c49d40df83d201bc03589a3137a278416080fb08fa302a013c2070832138435886530562062403a811100de01ac030802701be11dc1f081a71346260c4de89d3058207a407d8dfe834f0444037806b00c2012c0d3897b130233fc31685f7043e138e13b8978834f012c088806f00d601840d389bb133a33fc31685f7043e263a0d3c04b0222)))) (q (q (ReplayFast.packedGroup 6 0x38564fe8e1384da280a5bdc2e51bf5295e4fc81e713ee286e0cc8b8892db00a450447ad8502280a3d4c56f07ba11fc211432f85fe0cba3d2ca1b14ad1d464b6880a89d713d427585cc8e931e943d483950f591d0e39c87490ea11ce639c87428fb31f645bd4c4181ea3102708c5010b99383e240869c82df01540b74d4d80b2173c6a64e0d8d1a382634284369c0701740b74dd79bae0ae2658c1ef196135a602c8d689c030f942094dff981625046fec01308391cee1c781fd07111ce639c873a9bf717242bc84a29bef0bfc11982069bdf14fc5ca80e89bdb04b40de4deb821230c26f4c21116e9379e01a84129b23058c6c84ddf977617246b54ddb811a024415c4dd7803600b46eb4dd9811a024415b4dd785fe093a5cac0db01ae024c0478b9499cf2cac0c78ac094b706345414a3b8122023c6734a23839a288a4c6c98d1475259e4b38a5a9a8f066c0b44a918396085a355c091011e351a33cc6ab0cf224e225dc4bb0b622a42593c247164d325e2918c970a39375615682d7071e07f40744dd394c20a4c5364a61806e06ec5304c61852a081c15c810301690cbe12382b4862b0c5409a832e8d3f318434f4dc39b861f326e6c42b11a1371e220857e9b8710043e44dc181f203dc4784dbf8b2e24526dec23b1aad36c614a8d5a9b370b3c16088f49b170b0412c4d8584ee216a64ccc9900f935de33b86709aeb118c689434b81f20d2a29cc5bb0a7135c62dd8d6b8122024c2c24d698b9e327a6b3c73704761db26aec793027a1dda065c0ff0195354605282ba82e3148c0b8851c99970a4c1c7401f803e332a6a0c0f718e125ee4bd80368da711143694bb383fe2eca10cc543043134ee03180f7057e187a615c3c5058630aa63acc7518e1297e1d1831706f9286e52f8d3b143508fe15280150012193c30885fd0c3208fc2ad83f90ac92bae1b48cf6952f12c42324a5f839e286a50cc1cf039228622fac47f0be928a62958a970bc9287650e81cd039228a250eca1d039e2baa52dca5b1411295652a89fc94b7299c0e58a5a94ab29540e58a5e9437289c0e48a1a9a7707345744d37807e01e2698c03b013134ae117829a9a4f123428d8dc49a3312346e24d158a1e06fa688c3e9082131d663a82ee9a1b0b3434e4d09807601e23ccc01d0f31325e0ff81bc81970b14065465b84420a7c32d4799806610420bbc1e90f0e325c0bb47878316280a33ac6750c2d1cae3cc872b04221e1a682c04f02d933f60078c01802a300267cc48108ea1512679cdcb050533ae222852299d3017c1274cd7863e00dc0a5833a9987123422643b187620f4a65dc3030bde0f5a655c05f170d129e07f84a698fb018c63e4ca183ee1ada60ec10900d6081460e4c9581220b6c0744c8b88ee0f8420e4c898226079c0d44c87824e037a635c1090a9a2cf2564c0f50d4e00f435d49cf9592379c4e74c63886615fa62dc31106fd31562ee83691bb51c1614a87049887348414a8a448d73062c35c4c3f816211a22ccc2050b3118660788618926703bc4994a9b80ce37ba4a0c06515350d2e216804100f100160c7894108562f6c3528013000a0d2a61dc0871c0d01460288bec949b29341e642f586020bd40744c31809e02024b7c0a512dd309e02c805d03b5307e046809308d1304e20a8cf908c90d9e0c1836286c30d84131836692f72cfc4bd45c38b8617140984023811e024406b80d919d6008a604c26706cd2fee2e485c106c12fe631c86048e730e6439c4bf58a3a148c29d81ff01d12cee59d803697df01740b64b7b96f6203a5ebc03703662982266c4cd07e129fe2ee8a7e8a73164c2c043058a720c124a4cde912fe37b44a44bc3853e0f1a5ddc08f01220e3a5dcc3bb03bd2e1e0498b86976f14fc20c8bb3840a0e2a5d4c1b3029e07823d2c39d07321e925d0c52706090ebe0da83ae973b132c6de4b95994e14825c8c2d305352a160688a84926b011c49a4b8d86360cea5c4c1fb024e061a5c3c3e5006d2c8e2f48be916452e062eb8d3a96f71fec1ca87ea96eb0e641e449c393862e442148b9495272a4c4bf41b18362147a59dc151036607723ecc7d916752dbe1b1812b0b992da606980d107792d3e27484f1044d25ee2ee897a969b16142c9829a9693053c01b431f863a0c7c01b4b3f86462cfa5a2c3510b992d0627c84ed0b992cfe1928036967b121c25c499b80ce266a59dc7ed07461f6a59cc49f08b52ca62ee84cf064a1732593c157067d2c8e2ea87e88e930e543a4461d80d218723ecc39d07321f62590c1851a812c7e1cc837c963b2014295880895a3048c09285cc9287088c4a143af89a6147a1d6c3ad075d2b3e0528301056d2576568895d08562b3a58cc1b70a452c5e06980d1077d2c563de823b0fa92516228894486e30dc46984b1395b20ce2259c40109652c4629c8d24961b30ec25444b387fe2042256c4b3095a03a2585c5ef05f20f62584c40909cd2c0e0d18bf296031a4c32443d586d617bc1ea4add836e2b746924af589862bb611d8ae586660cb409985b315232a442734ae197ce1dc256ec53d14e92b66122824b006d2b5625e85b695a72a243eb4ac586ea34c2561c5d714952abe61d84a4955b10dc553c6830c1d2a9629385e8953f068c0ee4a99842236ca54bc5ad0a292a5609e895295230fcc2b44a8f8bd216bc1974a8d8476) (q (ReplayFast.packedGroup 6 0x3ac4fb80bd021e0d6c1e083bf06f20f0c17c8a0105e6198c31c893909fe283a21cc5770af617341ad84a2876f30cc645435586aa1eb449380f704b90d560f88a05076e280c1aa8a56876f11b413389fd00ce049c4fb8087017a00743108c350c46300c6198689076e284421c848b09062824506856f1c3a03543508927032e020221cc12713ee021c05e846d04ce27f403386230d120edc21c443d89e6283a21cca0b142211b404380bd00ce188c34486210d3210e42888a0f092228242b7858c887311b4019801d087a10e41ef844f0822281a1dbc46d092612542478a09141e282c2888c2e858f33ec32741f1858e07c4180812713ee099c4fe8129025613ec033886b09fe17342bc853683e30b1c180812713ee021c05e81f104ce27f40338129025613ec3118689076e18f4087886b141e199c505851112720dec4ff85790b9a10f41f085011411199e4fb80670af614de4a189fe89f721ac27d8a0f08fa11e45048a0b0aee384227dc86b09fa282427d8477141513ee2bb84ff0b990ede1638301024e27dc0f8826713fa019c04380bd0066187c1db8a0f09f611c427e8a0889f700cc163812713ee07c404380bd04ce27f403383010c3e00ac012800b076e283c3338a0d193a27e46108a00876f11f46e48a0886030094015800b01d603e4074848914190b1e09389f704ce27f4012802b0016284416380eb01f203a45068485090e120c5048a0f141614446c486730a6d0b1e508812713ee07c413389fd00ce021c05e82c7186a30cc27b8a090ade0b3e6008422858f04a4093848108fe283c27d8a0884cf3894133426984d2385a133c03104c102f615e8031017a098405e826714020b0c7134177885619f205ec9fd058e27fc1668a05017a0e14019802b004a007452882cf142200c4435857902ee283c267897d09fe04c20bbc9fd058e27fc1678a110af6282c1668a05017a0e144fb8379004a27e435d8a0d0192031408785430a2224e453d863e817b27f41608a01001600ac15e80bd059a281401280e9058e27fc1678a11006221ac5f2857906022ca41db40bd804a27f435d8a0d058e27fc1608a01059a28141678a11017a0af4087800b10d61254507894107820ef41a0832513f20f0c1e785790a862dbc1ad817713e925061678a11091e282c2498a0907c2125450782c713fe0b3450280c9021e0de41c289f70a2224e431f868908791aee1678a1100161224649467b83da2f42329c4a5089e2f3c139c50f0a6101f632b8c150d02180c20f800900f909564a0841c8407300c329400b8cfa002c1398a0d04062824072842d1792281a005c273141a002c2398a0f0406030e2778a088017002c4938e1b0016249c1398a0d01f209540618e1313fa0794068870313f61b9c71440c384e6283407c8e1313fa021c06189f703f607f44fa800d1409002e4fc8273141a03e470989fd0cf6021c001800b13ee07ec0fe89f5140a063c35d8cfe8cf727e41398a0d01f2095470989fd03ca390433d8a0f059a0b042a18a051c8a01fc3048647078e086a07cc0f90cf9095633e8203141207940728255084a10541f18a0b140e022c60242559c2627f41668255140a39146038c16980b010463e420384e6283460289f513f203f40fd89f7010e079470989fd00ce080450282cd0406283c723892708562f42723ce1313fa019c1398a0d180a27d44fc80fd08e207ec4fb808703ca080450282cd186a30cc06881970102014c5038e3f884e3382707c2810f0d30161398a0d13f211c407e80050cf909ce33e8c05140a08040fe89f913ea35b41398bdb0d4909ce6028a05040a283c72281fd13f203d41398a091c7e27dc0438e1313fa019c0f2860918e227ec30f8e1313fa0b047234273980a28140fe89f7010e27e407a8205141e08044fa8d6d1c8a384c4fe81e508fa190c4cd8bdb140218246388272980b097460289f513f203d40fd89f7010e080c5078e1313fa0b3403381e50b2e24b45088e0f0cc1392e23e8e3f141130166028e49831e27e2602ce1313fa0d0c16689f901ea1c1c6028e4884e709cc4fd4e4993f6391e1398a00980f301c03f4e458402390e4fc818f13e9390670989fd03ca080c10289f5140a1afe35f89f89c7f11e471ec415141538ee07b867c982f08040fe89f9182e27d2713c353140919f63d689268ce719cc33e4c7b89ee282260bcc1713ed099e1338a0298ef03e463e4be188de0f7c21b425d940209f4501400d83ea01941a1800d186a17ec328801104b90036005800d18f509d607f82bd05c20b744fe89ff04ea27ec3378be11c4d18c615e82d505ae27f45028223068609743188c769c7311fc2408a091c6f13bc5074e339c66086a71ac3cf0e2138ce0c4818f030e27d2656c2bf053e31d465682889c6300c4170835304c12f462398bd084c7280c13189fa9c5f01ac08380e89c5b07ac161869c9c5702241648c3499270b041638a01192627fa6b2c3e71ac9373e14f89fe983b11f460e8a0e8cff1ea42b7867f1806373a03dc0f900f538a6500827b1405389e14f82f09c4b0d5c5014e2388fe1082710c197178d0d4e1a98a02929702244a54e1f93fe357c4fb42758bea09d270ec0150051386e0cf8a028beb03fc167842b0be9307623b8471141628340498c1c84eb249c13a8a029c33098c5014e1794020b1407f842b0bea) (ReplayFast.packedGroup 6 0x940c780bf018e0034005806f00e227f450486a30e0e11dc0138341140a282c03f87110c120f0c05e83c10c8e35b44fb83791c66150407c40df93f2249c50080250016037c4fe812b140a069c25b834113f20f1449380c708da002c435853f02ee27dc63686330cda0e9c4ff8579173a0d3c50141a7940a0f14493818f017e032470c89fb18ea2ef46e7412b93f2249c06f89fd0a9a04ac0bbc419141611dc061412b801600946b689f701f20de41a983c081bf1a8c3838a030682281438883d101bd03e606386b30a1e069c35240df90d6178205ec1e301bd009617182e513fa1c1c502400d801600ac0128033025627d41598a0902ee27dc006846d08fe11f423b84711422283c5058a0d0a36113420c89f9095a0b8c16c82e513fa280450287ad0e0e249a006c17713ee04ac4fa80bd021e0094015800b04b6283c00680f91422098c24a80e903e22834622810913f22804493818f0d5d07c6006825b141e03e4508826304f60acc504812b13ea02f408789f903d200146058e0f124d03e61598a0904d227f42b7825b141e003413d812b13ea02f40f880bb83d227e2006c26913fa0acc504812b13ea02f413580bb05aa28442b7800d140a0b5c16e8a0113fe09d43378a0d0cae1a046c487a914162f1450340bb81ce09a44fe825b141e0acc504812b13ea043c05d80f91c76283450082c705b20b4c0be8a1113fe18cc2b7820285ab09a44fe812b13ea02f408782e505be28144ff81f50686326a135c26913fa096c507817713ee04ac4fa80bd021e146c505808b04d60b5450882e5140a07d464242d582ee27dc12d8a0f0a36282c287826913fa0acc504856f1b1909ae073825b141e04ac4fa810f017603e471d8a0d14020b1c0be862d0d0a0c02134c26905b627fc04480bd05aa280471d812b13ea01941708a0503ea30d4611810f13f2302c352878704d6249a180c17713ee0acc504850f0a3624ac505426984b6283c09589f5017a043c018827b04d228441318261068217ec0fa8e31140909a6180826f124e0acc1348a088603096c507827b025627d4012802b0016283424389f901d207a40848927031e096c507817713ee0acc504812b13ea02f40878c0b0c3a022c2148a0b140e146c5e2427b804a00ac00580eb01f203a42438a0c84b738544fc825b14020acc5048301142215bc09589f5017a280c1aa80f504f50d560fb81f08603098c4fc825b14020b64180812b13ea07dc05e810f1816063c3c3827b84f6249a12dc25b0cf90b3e2b781f084b738ec09589f503ee0acc50480bd03e215bc508825b04c7022404589ff0af6282a12dc12b13ea02f40fb810f1c92302a0f8cd1719fa108a0bbc25b03e2284409589f5010e0acc50480bd004a00ac00582d9060205dc0748e2f0216249c4fc8a0d031e11c4703417783e2284409589f503de021c1598a0900ca02f4236848f0912188c5058a0d0d020f840bb841c84b704ac4fa886b0016068c2e181f11422280412d82630682384c4fe8343140a00ac0128033003a00c45bd835484c7280412d8e1313fa0acc504812b13ea098c50282cf183a249c35189f8859f280471d835a84c7096c71d8e1313fa04ac4fa86ad0566282409589f5004a00ac005846d08e203a45068109124e1c1c4fc425b9c7607c45088e1313fa04ac4fa81ef0566282405e810f00160b9416f8a0513fe0d0c1bd826306b606b423e84710a1e283c506854d189507c670989fd025627d40f782b3141202f42b7847f03e20e445008e3b04b60d0c1678a04872307c41598a091c2627f42b7812b13ea0b4c31889fe83e30acc5048e1313fa15bc09589f5021e0094015800b087207c407580f91c760e440748a0d14020d0c2438483140a280c5078a0b079e32fc33c41f18566282423f8e1313fa15bc09589f503de021c03280bd0c42188c601868103e1096e1598a0908fe04ac4fa81ef017a021c70989fd0ade096a21cc2b3141211fc70989fd0ade04ac4fa81ef010e02f41a0825b07230acc504812b13ea043c012802b001603ac07c80e9141a121c2418a0f1276282a1adc12b13ea021c0f7810f017a17ea1aac97d07810b3e16b82dd140227fc71d894a858f04ac4fa80250056002c672810b140a32341a189fc856700cc212812b13ea02f4087801d01aa11b4248848b090a283c5058a0d03ee022c07c8c0b03120204724892684cf12442458a0f0a22282a131c63b0ca2088c1a18256825704ac1318a1105c627f413382df13fe0b6450082e5140a2ffc5018341024e27dc1bd8e3b02520e4413b89fb05660a7c3a4865a84cf04ac1318a1105c627f409389f705ca281416f89ff06f6088c05e82c684c7099c327812b04c6280416a89fd05a627fc11182cf12d9099e09389f70256098c50082d7140a0b4c4ff837b05aa27f411180bd19f5098e13389fd024e27dc09582e1140a0b6c4ff837b04c60f144fc42639c76196c13142679c7613cc507848104ce019c09389f7010e02f461a8c330c42300c1678a090ade07c60f88028859f04ac07380330849099e09389f703e610f2095cc7b02562844015802500160d5407480eb04ce27f409389f7010e02f42b7847f13f2079c68b82ce83e30054211412b801607c45028127025604a4435835b0b9a060c6fd435b86aa21ac0058127025204ac0f88a050872282c015802501d2))) (q (ReplayFast.packedGroup 6 0x195e14885828cab060c098463f80be327a31cc6310ef1090e1218249006d18c6318878b07461dea0f8c1f10ebe050439a463388a611bc3bf413b8c66357409d81390f9918ce3b0872d02821cda318c399072a1df2317c20f16e918865418b2b03162b0230ec79909cd17ee3e481390f1d17de16682c916a517d60e48b7482b70e6462d414d829a056c01b44ad83ce12b22e1c0891a75129e23a84a68b6311dc705459d88a22f822c7c4711c7d16360cd8c308a6f0dcc593450181da342227fc303056913f60e48c8880df01bc64a4023805e008a0e2c1fb038901ae0828d7480a301ac02840dd884e037227dc48d176d008e00d8022896f016c5f644ad81de2a42251cdcb0a0e353a249c2a11a6103c60fe8d72813303c46b08098892337e45d3448b87fe121626c85b10ac910f61c389b114a110e60998a9e8817173c69e43d18bda2782170c2e1177a0e221e7c05f1bce093a1d3c40d08260164233439199ce271a18acb371596063c4e8423f810a018c0768a52847b087c03382a5008a0214327823f0c2217f42fb8ca3062a08f21bdc4dd088a07020d8cbf5089203a429e81b085b7139416d436d80ba27921adcb1b1556063c4cf42e185c209821aac1fd077d0d4e2658d34868734a42f4433d808e100c33a809a85f3155c2d58da30b01032e06585c719d50b8e2628ae480db0fbc2c24019892a0b9410281df011e00640f181210dfa0b8c03685d10b9e0be4585833d096e04340ce8d04867b1254172820503be006437e808f1616312c0db862e86030db41ec406d9a5a0066172820503be1c441de81b70366078c3598301003214140368c5502d901b61728205077a0c0438885dd00da0c84037836f06c50c06172820503be0ef40db86b3092a078c1c281b3011e17b425b85e11a3e17442dd850917de16144cb846b08990016238800485e707a410b42e39b26338a16ec59d0bc10b6e02e899708250b66241844c85af10a416742d588f235f2169c1df00aa07720f0c05b00ae0782167cd0f19150b1e03182c1183104960928990856704840df427b80aa275a13ac055016909ae01a829b05be0ac2134c5630195099e02380ef039635ec0d44263833637aa12ec2950571080e0af820284b709244c7424d8b26337a114c31f0679088e20584e6840709346a141f5806600840b341f183e21e4409c87ca83e304ec09e877483df07fc1dd41ad9a2215fa07cc2950b09032e2228584818f00dc5e08b088187119423480c1820a02ca05ec47303f21a7205dc0fb01f1009e39c8743073a0e8c3a2400988e603cc2298511035218fc31e86890c2a10d4004809a804b03f467a400d80b22e1a005ce151406002c160827d1401002e00587ad01760094086800d1416009c061400d818e27d43d6847b08f2003205dc00b004a042c5068027141211cc71b4027818e27d43d6847108fe11f4506800d9422009c507400b9c2a032c06389f5004a03ac06987ad124e003400581f113f6087c0fa86030c12196460a864704ae0d0405d81ad140232b44ff80c1078627e40f48c411836071c04380bc81831eb4493800b03e227ec10f802501d6034c06581f50c06305412b8341017619640d68a01195a27fc12c80c713ea03046af8a9b03de27da0fac1f113f61eb4493803f018e27d401280eb1c9201da0f8c2771405030606389f5004a03ac3d689270112021c06089ff13ee1c7432a41ad8196031c4fa802501d61eb449389f903d219545018341079e06b404480871c3d06b606389f5004a27e40f480eb0f5a249c031898a8197385406389f5140a07d401280eb0f5a1afc49340bb8f5a249c0638e4280e3150c29a4025804a02ec0388a08818f02ec63d4025818e283401280bb1412097470989fd05821eb44938e3b0196281c020842d18fa022c71e40cb804a02ec504825d1c2627f416087ad124e38ec03183e3019630d405d8a090116282c0d3c48b1791032e05d8a09084a19443d6892700c6097471d80251c2627f416080bb1412122c505808b0c3618e42488a0f1b0e198417983c301ce032c4ff800b034e28141df8d2f06820de41c2825713ee004413381ac834f097470989fd058238ec3d6892700c602ec504848b141612445078d870cc224b44fc40cb818e283401280bb1412097470989fd05821eb44938e3b00c6002c04482231b1e30d432f86990c0e01ec50383e31b92109450880e701960a342c783c307323304502407b808210b403d40c781762824038825d1c2627f41608e3b018e282c04587ad124e018c01280bb14122f2c503804109ee390c60c40c78176030e20a8a0880e313dc27789f503ee283a012c0c713ea02ec504807104ba1eb4493800b1c7228440618a0f08e611e45068a0b184a00944fc40c38176030a063c0bb141213f47258a0e8177069c05d89f509e6031c50740bb8176069e12e8e1313fa0b0471d81a7142211fc16741a7834e165c50641a79c2627f43d6892704ba17d4508886b129d05de2278436825710ac03d40f9858a30d206fc471084e32e2063c1ed13f102fe0cc818709da13e45a240bd9a0e27da03fc3e31b9100b60f68d86804f27e4493818f017e031c064802d00de009c4fe8a01140601fc5028e350682195203fc0bf018e01bc5bb89fc805b00b400580df05b23272016c00d005a006c0178093141611dc1148a08804f) (q (ReplayFast.packedGroup 6 0x2c3188752900f143419c833f17b20c740a989d90b9217142e585d10e86111c22185d10672172c2e485c517b21d0c5e7833f02460df44f680d1100d27b60c3853f14c1201e19c831d0ba2172c2e485c517b21d0c3988807097212424ecc44b14b527562258c968e2335ac38849d3891a160a224c4490a7520be2b085cc8d5b1ab45604825905e0fec412481f87fa0ffc40f49a584d6259e2218584878308141e04929832a140a004c11300111d4e4948753085210b45da49299762274c2158bae8017259c4948429143a002c4d281cb14b1273650b8ab505422af24e4c42d08562e3a4d2ca650852299a4afc03308251d4e4ea842713b11cc6548809307ca0c7a393c7310ea627b4393495d934a267a2d1c95d139a168c4af431f863e27224d4c09308861f2a4d2cb5f08562d8a4d1c5810b06024c1f7499980ba104a4cac2af071d1a9e3538b328f231e444d14993932a26642138992934726a44d1842713491e463c8842d08562daa3c8c79116e126fe01e803b001526f64de8427137d27ae07a821a939b10b42148ad6900f1c0c0408165067d1246248880713d6273211ec21f047a362a4e4c15306751e863b88843041a1e82403cdf5084e2722353c42d165905a602e836d006605a22fac3c50d4e2aa2250c15b0bea31621fcc3f909411e0e048808d1bae0ada37ecddb05ee3544074467593c200dc0d986fd0ce91d3617f874c8ecb174469e44c989921e0a3a6c2b505762ef467947298e521d943a6880682970c6c0a5496d8d5625b2149cda505251b1607f86c4892703b4249407188e601c210cc0fd0431001607a8004838307f40e044c7898e2c22163c0f7058d046608c8cb08cf30b1433c49fb811a27f24ddc3fb137506c626581b085af010416b49f9807e34020f9c0fb1c5900960f6802480e307b4038400983e600224faca5d13f108660f682188f2f29744fd478594ba27d2394c7850e5208443cb42fd81520bf250ac73b14291c7606c871c9523092c02e833e8f970dcc18f89e500621f2a0a5c37302962e3252ac1fd1901288e28886ba8a4b06e42924a1983721ea429085cb17651ea60dc85228e7b295450c8a2315cd057e0af824b048a1cf20afc339067e057c18f473d8f520c7c19d47258e4a1cf226ec4dd0569294e261851d0a46294c29e8dec951f02a4233476780ae016c0f1472b8e56082c107876689bb137415b4a7f896a12bc0744a7b85fe081a292c7070a4929b617f82951b690eae1d583d494c3130c2814a5b898a05c252bc4cb0a7a2c82529c5cf098a17324d8c05505751de61d983b501d1054e0b281528de304e41058a6286cf26c41b3816682a7054c01b40bd858602f235ec4b10ef21af4378805f1c01294622180c2948b082c6d9496d8636080c69c81b312d928f618d8adc87470e8c5614a118a4e2a3a264cd9109910df61be87dd103a1fbc51e881507462fa42938a11199128f63f783a30bae141451cca4b102d28460d18552941f17c41eb437d86fa20743ee87ef0746175c506cc4f03462e842f4437d903a204c3ee87ef102a175c18b83a3097a16dc2ab85e706fa161c1428580941713145764a09988e1fba098c131044600da17ac1af05e9281e503845308a228e2503cb9f08ae28f2502c16317191bf60fe81dc8d031bf434047078dfa1c1a388c6fd0e21196e37e865a896f1bf425b44c98dfa1322121c6fd0485053637e814c8ceb1bf433a41b18dfa06c2078c6fd01e110f637e843c80db1bf403642298dfa08a2092c6fd0249093637e824c94071bf4612400d8dfa0032500c6fd1ac927fe37e8caa818f1bf406349fd8dfa37524fdc6fd1ba527e637e8a6093ef1bf46f749f58dfa29b217ac6fd05e9279637e8cd693c31bf45eb49d78dfa2cea4e8c6fd170d0eb637e83ac863f1bf418f49b18dfa2cfa4cbc6fd15b1264637e8a5093171bf464742f78dfa0bda4bec6fd19c503a637e80e8806f1bf401b497b8dfa2f024b9c31b06e6354a4b6c3ef1a4110e621c8c5a929704a462447398dfa33ac0dc8d35088a2a5c5f184b50e72093414b858292871bf467581bb1a6a11141c2806d0b06338c25a89418146119a49dc295148a03e224ac495194d24e640984b3103124ae1f785cc924f0ca418d816687df1bf41f7486b8c0e1a1a0a5c14b0f971bf458947ad814a1a82149c6fd0d9a34cc149870683830e140e047a98dfa057c5a4479188522db23c5c3dd08050f662f883d889431284608478788522d0a3c1c16309cd1dfe238841c8efb143c226477b872a2f0c5df477981620aea3bac1ed042d1d7e14c838e8e930a5469c838d0b920c841028c811a411d162e683871a551d0e2bf858505be34aa39cc4af096a37ba39ac4650ad9095641d852b107d003e6ff800f04a91c7606b86ab07791c4653f897a8e0f134c26880368d8b11d425546bf81f2123c69046bb89fa2fe403b46ad94b6271a350c295056d1a6626981308d0302443624639810e320a1c1c1fd070637b2318c6390c621e0a33ec23b188d19e623a89728ceb0ee45288a7480ef00f407a819100ed19ce04482bf186919be2d88c91191513262e584c709922b6469140e188ce038423242318ac608c2336c5d5149504be0e181c1130e04bc01980e5084a140a333c1ff038106060c0836f1a7d197e30c8c290c99196e59f80370ac624da319c0f30c65) (ReplayFast.packedGroup 6 0x19566bb878a899f133c32a43f181560fc2017c01b005e104c60f42f5815a0bd4221c40908861192353c5630b01029e233857f0b0a029c340469f888600da24ac67b0b8e125233dc445163119d629f8c4b1b8d125622289550da606dc50c84948ba72b3c1d64439887231621b2c01f0f32003217ac5d313c1081e0c9836503b9030e14a820704ba135c04680af13221e1406182f48a4b0c34119852486e70a5426b8c431a3a0e3416e83728caf11145ca84cb0da2329469a81ff0cea119c05489f7049a195a33ac59b0cae29fa30ec2951429174e14c87848aa72e542b343d1888a17842de85bb0a3a148c4aa81ff0b26093453f8a8e8783367c2588d3d12ca16fc2dd85930aa632ec1e083d08acf111407c893b0b8e250a2a9c2951a3a1afc6b183ac80b7016c66281668a6f007c67445259a3a279c10344f58726292a26bc56112cd04c62638130899b002c65e443d81fa19ea0f8c1c703e10dce047843c84cf079c13342f5820627ea114c20704ba25bc04680ab05ea0eb435f85c907de06cc69c4119852a31841b98119003a00846a282290b9226cc69c422981f21afc226414f8066053c11442f5852a24ec1c68c43091e0bd2264c81f104912ce2c38c6287f70c840c043f182c2078a1f6c29913ad0fa634f8cee816b035405a437398c2016412e43698332140a1afc821012e1ed219fc4151b92160a19dc83f0f3a083c405432f821612e218bc8310802209a141c05909cd092e4e189c91379091e19c8938848b1d4442342138b8e158420884e682e3130c30e411998c2015412e40c7807e04aa005c1190016031c0b8824b048a0c641b885d10bba1c441b1835f0ac2060c38e899682e3099408c4165849a16020a9c3ef134a00da036c037089601b208ccaeb0015031e1b4800b8eca0dc406387d902a60cbc1428371018e002c3fa87e5177e2022005c00b018e054c197828506e20dcc0b281190ff62efc3f54119848e2f9c08c874082cb1f6c4078a5f0fd9054e1b880c70fb2002c1b880c706e6054c3fa87e5101220fc42081710f71054e0b28153048e2b8408cc3170bae0f242f383c70422084c1048cf9058a1b2c363861f06920464664424797ce1d1a0b2c7db101e1fb42eb8a4b141a20120a9c7db0e822f9c3f241258d4e0fb4108879a818f04941b8800b06e60c6c35585d1147a34f40a98d2302c613240ee8245049619d41f483e707ca06cc06385d30afe161c19f8771101e20744218a771055057e119814a82a7002c1b985d11a7a1432092c12506e2002c1b982770502174469e8d4306361aac2e8850d1b72059426189a307de173414c857f0ba6054c1f589d10886112c4fe8a8505060cec3d083ed0e56091c49e815f104e292c41143ed8e9e1a9c3c4433b84c20c763fe881d1b661f72141c729103209864a38a79085a1e1a123c7590fba29143c641fd850a2c7a0b8c77b1aad05a6272816882bf1f7c3ff839d105505761f8872c82b32e2427985528017174469e800a816f25fc0fe8b2c801702dc18d800b140a355428640e3836e134422585228187039c4d340b780160574092800b02b2008401980350562030c4d1844b0536034c07180b7177105766ca815e82b3091c29b874c8297137c26b84d8824b17444a740c38ac22962005c00b02b225cc19d82830d56052c09283e302e2030a092c00b0a120cec0ac86ab0016052c1b88171063a170426683f3171a00d40928033063613c40ae851d13f905761b881590d56002c0a5803506762e34099815d02e2149426f8260867f179c2f28a47163a14ac4c487e484c320c4130882d0a5620da19dc283001605c44d4431d8d562e3401a812506361744417428382b21aac005814b063605745c68bd90ba209e414184f507d90a0e206813319a20a0c24888190966137a141c40d0922204a130c803106e37943f0415982b2002c197824705fe354c18e8dad052209840cd828286730ce419f883282b3002c284815882e3092c6c1415982b2092c122800b07f626a452c85c70b92158419d89e502e21bac38b86ef0e460e8c38743fb86e21f6436b81590496091411983b900160fec206837d048a174452c841519a209e43a943fb8aae15842b3871b13c90cfe1fd83ff10510ce61fe83ff1041056619c85c90b8a172c005833f02b21c9c00586d706e20cfc19c85cb0b8a172418e837d0fb2066c1dc840d02b229646b584150f9624a450e844b17bd1c9e2e889a90e851b5e283800a8d4f0834105880887e31da4107874e862b35ac12689a280171d9400541fd88522cba005c00b0d561b5a005c00b048e1d3205cc1070575002e286880704f2201c1258245063e25ec005824b03fa158405c844b0613347c170c5950afd07f62048a5081732e341b8831b0ba2158412282e109d602e20e1c6a712fd02e601989fd150a2fdc5d989d90ac213941f88491103a02e439387570a561d5205ccbb3139e0d6c05c81fd071e15ec18a881b0ade377205cc389072215ec2f183148017201c122824b063e1584019897b06e227541be81c314b21cc4223844307d602e4184833b0016171454289ec861309141be8033049625ec2e88335142e034c184829b021a165c4d14a59969a15fa50ec56107e21d4c22384b8942f158427584e507e2124422384430971275601989d493fb06fc53a49d9971232dc1c5400b8772))))) (q (q (q (ReplayFast.packedGroup 6 0x2d9a03dcb1b03da040c5aa8069038a2d8c239828b01d601ec25286c5089e2d9c2bd8b530ce6070461980c483830f741b28b5c818b0a2c0e28b6308e6107203dcb1b00d207145b1847305161a3c3458c3303821b0c012400396ca000c03d8b61018a28c40e0c103038103165b2800300f62d84062899f020e07065aa82c5057e1e245b340c580f62d8406281c516c611cc14580eb0382180c30686950d26194a0e0c0730516070203dc1c516c611cc14584ab0d1e1a3430386850c2201ec5aa8103020e28c44cf81c18842140203dc1c516c60b0c16282bf16b62d4c03d8a31038216745ae41c189c224d42878511038e0704579459d81aa2f2203dc101133e2d9c0e28b6300fe01ec5ae44ab851607145b180eb094a114c2288a3116ba040c5aa82c50b39000e0e28b6316ca11cc1778a31020212ac4cf8b1b038a2d8c14580eb0842018c347868b0c0e0094001807889570a2c0e28b6301d612aa177c1c516c62d94239828b01d6021427b8aab00ca07dc177459d80fe2d9a177c69d14fa1a2c28784a5089e114c5e78b6085170a2c0e28b6301aa0bbc03f8b5d0e3a1054083810116c2281c5aa8a310f5a183c341859c85df0a2c06a8b6705de1b3239dc1cf181e1ae2177c2ef16ca07145b1847501d610b44cf810702022d545188b1b08ae1eb42a18b0c85df13bc145c1c516c603ac4ae8b5f020e04040348471084e2d545188b1b16ba021439d860f0c2205d45b382c50c3600941774175820e2d540e28b6308e22c6c0808a310e76183c34180530f960a2c0ba8b608517041c5aa857b16a61e8432c828a8f9707145b1844f08a62d843dec3e508211cee02987ad08a62d841f2873a8f5b18643d0c279168d1e7e15f87898af62d4a21bc683086d07160e2859716cd1c7e03f8b5e8927322c113c57b16c10716084899f020a28c401d80eb044e124c5b2871f1b5e071403c878789e60d6a0e2c71f16be11fc2498b6502162d541628109133e018c0828a31010a2c6c0758603038a1a740f38af28edf13bc5b24493844e042c5aa82c50b0e04244cf8063020a28c401d8085163603ac24081ed127e30cc30383351b5e30b4084842189ee0d6a19ac99f0a020d6c27b842116bd071630286110c06089c5ae810b16aa0b14084899f00c60414518803b010a2c6c075833503e61a745ad81e91556049c3b7845516c2146c64381c5038e124c1c28b528edf027404d82a1038e341c5a9433588fe11ec5af841516c1089e58d822703da0bbe0f48b6509e62aaa113c71f16be11fc0858b55058a04244cf8063020a28c401d8085163603ac06880cd11b624fc30d869d0c0e18443308c2d00ee06241ad84fb05de29cc27684f903062d1c272822714020cd45f7473b88220db4227833714e51c7e0858b55058a04244cf8105146200ec0428b1b01d613bc27b8b6506b612040f68c2c8e3b267c5b1895d085a1b365e48b5c89f72c6c4cf835b032232d4539441f981a16c2101c1b7052a080a176c18d07d1053e0a782ed106a211400587d50e3a137c1ff881a8637068c6e842ed90921dbc176880d029e1e7c3c387f90a0a2104107830b1b660e4c3c442ed829e1e7c3de82ed106a002c3ea89e310890bb6422800b0faa053c3cf8b15083e0cca0ebca4d03ad080e3a486cc82bf1acc27d8582829f0bb40a787bd108a057c57a8834829f1e1c3fc871f029e1f543c387f90e3e29ec0b282331a961fa20afc84510361e1c3fc83ff0016080c0af8a7a84072c540a5414f852a174418d8203029e25b439d83ef062a0b743d6414f84060c6c0d98ba9132a053a142cc4704660f1c66782e9050a0ad23cdc99d1ab11e1e42482ed0ede20341cc84390f0d1e2636b87e88f0f1e7c3b784a110191dbe2f78d1f106a002c3ea8ac50ede206c42283ff1be11dee14782b680db06ec036476b87e61592259c139041a075a226c52b12f212cc2f2441f8272141c3b742ed80161f52143c5d90baa1faa0e6c51b198506a60e680430226021c034847f058a187c30d863d0c2206a404d850f089e113210ac61508f2022c07789330c3e085411a828705da0a9a16ac3df08aa0b54553809a80fb066c00ac4e517dd001e23f856f00fa00a400a80071932107a00cc59900311d9e4be808d003110866708421174615bc5ae4765860e0dac1ec42cf97060b3c5c247558e22204a369c139041a2fc233dc81d0ffa0e643f74651852a26da1fac11107e917062e085c918122fea2e3c069011611dc61a42ef81f60a94651820b05dd15463288a68892b33dc5f742f98ece0896112800b049d029e053849483fb16cc0fe82f8814f111433d86d3143216f42e38551014d1d4611d800b0f811d2e237845118dd190e315867708fa37f4321473f8ed61cfc1ce874a8e9b00744af474381a633b2378c7fd0f1a1d6437887c686cf07d41b347419ace1cca395cb5f08fa2d92394cd2f18be0ada267c325099d1c9e53f84668a2712f470285450a260fcc54047238886196a38ec83502821e7a38dc7b502821dca38bc0a9021909762768cda82cb0c8417f86a11a3a34e414a80a5076a0594055c56103660fbc12180ab04b91c4653787c68ddf07d4263425f8f721ccc10687728463058461384e6845f0c8c12f8227045e08c2375c9a113ad0f4632b83d08daf0c8468e46c780ae0302200c82b080220da355c5a708cd) (q (ReplayFast.packedGroup 6 0x413c8deb1b9609fc5a38a7314622d5404280ef039e30ac6518b5b0c1e13dc2798c4d16be2d943958b6700d207b445840198006267c0c480010032009400e8080804b13cc5b28a73000201d45ae804b15e6072446d87031b962d1c51880ef05aa2d8413f8b551856328c5ad860f0402061c27b825d16be1cac2bb80690c720b145b340198312000c4cf804f00020202001c07306b613dc0014015801605aa001c0730f0e1cac5af819114e60d6c08f80f50312002c00a8b5d1b5e01046878ce08003033406880030b8a2c6c0008a310202267c01281c7003206240c884fb14e60c6402a8366803300045188101133e00645b28b1b038a2d8c1458c730c1a1a4c4974025800228c40818b550202267c00c8b65163607b40e28b6308e60a2c07580250c8a191c30385c316a6014469b8079168e00e42104051800600045188101133e040c5aa81c516c600645b28473163607b401286470b862d4c1168123025203440698189032213ec53983210632015414d80a502cd00960008a310246040c5aa810100322d9458d81ed038a2d8c2a1800301d6034410c8217078a06245ad835909f5000600c8b65163607145b1854308e60a2c0758085018e1294346868b0d22184432380510432026c0008045007600945a3899f04e22d54175809e80a3033c5398b1b00f603440e381cb00a1031e0e28b6308ae031c5ae40cf838a2d8c00c8b651636150c239828b01d6010c0e781cd16ba031c557809a818f01ec0e28b6301aa113c2298dc516c101ee00c80030b96143c28f807b038e07145b1801916ca11cc00180d1025a0e0c0de8b5b070e0c840fc8b53018e28c40808103133e2d5458d85c30a860f1432389eb031213ea063c00300f6071c1c18b5b025a03440de83870bee2d4c00c8b6503f207145b1847301d6033c5aa81071636267c2a1806305de38ac0638b5e819f000c03d81c7025a03440de838716a602241c18b5b0bee00645b281f9038a2d8c07580cf133e2c6c2a181c1078a073c10d8a730312013c49340cf838a2d8c00c8b6508e60a2c01d8c7680f72c6c0d48a31038a2d8c00c8b6508e6000c14580eb01a2150c0f680cf16b604c455581cd16ba14c434b869b1846192435c821714e601ec1ad41cd88ae2abc49a40cf80322d940f681c516c6150c0d48a3101d6070410b8219078a2d54083899f06b613dc0678b5e838300645b281ed038a2d8c2a1808508e60a2c07586410c921a543498533094a178c2298b6716c215ec2fb82ef0d3a01a45af41a9838a2d8c00c8b6508e6000c07580d102062d5458d854303da048c0988b5b078a086432086950a6104c609481ed06b2061c29881890d36192410b4123838a2d8c00c8b651636150c08080eb15560d6c17986450c0e048a00cc273003201f62778b5e803301f45ae8101003228c203ec1c516c601f423a84710e3e2d9a091c99f051631ca03ec1c516c613bc2798aab00fa267c0388b1a80fb01f45af828b01d6041c5aa8b1b03d2003c162813080fb000c3c38b1b031629cc03dc00b024601f2038c4ef00f62d7a028c2b315e5000e001807116be0704518833500a200645ae410f9866163a00cc1c516c6115c0838b55051600645b384a70d1a18443d6401980d207145b1847108ae043c5ad828b01d60064359854102eb12945e9858e821f2c6c0838b55010a07cc30787ac803307145b1845707ba11c4034828b0a1e0064579851b0cde2d8200cc047038a2d8c22b8b1b020e2d5414580eb039630dc133833d0586043c08984d516b629cc00c804f1a8d014619a8b1b020e2d540e08a31010a07145b1807116be11c4034800301d603540298051089e114c5b083e51a320734207850f15e613940f38a7309fa06a431e8b670f3e187a028c335020e2d540e08a31038a2d8c0388b5f051601445a386190c2e1a4c253813182ea2d9a028c33500060a2c06a80d1019a236c02984f109e613a45a783e706c6014466e841106da1414098853f03760df219ac00304e701c45af8b1b133e071403d8b62844f2bcc6938b60838307145b1800300e22d7c080899f163601ee2798005155501c62778003800607145b18b650a862c6a001cb6500062d7c03d8a311636021403481c516c611cc14580eb03da01c40128c350d16031c252899f089e114c22b8b6116ba014c3de407180e207145b184730516033c4cf810716aa0afc5a981c10d1e30cc24941c1851607145b180eb094a114c11340cf83da07145b18473051603ac06a80c70d1e1a5c252844f08a6115c5b08b5d04e63712063c073051607145b180d1019a236c61986070a0206241ad819109f629cc08f85dd09da163c3bf8b5d07b6139425b849480e307145b18473051603ac0388b6107c2114c70684a480e32d9c0638b55020e2c6c034828b038a2d8c067892f0d1e1a2c0e086950b1601c20e0c28b1866388a067c99f163607b404281c516c611cc14580eb004a30d4301868b186614042528191089e29cc5208334818f021403481c516c60a2c162843d163501ee0018b5f16ca01ec5b08101133e07145b18b650516033c0638b5c819f11cc0208944818f2d841f08b1b03da040c5aa8069038a2d8c239828b01d6031c5a980cf0ce5031e02c8b61020207145b181c1018e10861578224818f267c0638b4683830f840e28b6308e60a2c6f940c58af6) (ReplayFast.packedGroup 6 0x267a063c07b001e07b40028b6101360edc2e340c5954e10d204fc07b000a2d84007847903da022c034809b0c3501f62b88106809b01340028b6104e22d1c1108b5302ee360203dc5a50b2e027a00cc01514e601ec55586b917b6182400c8077133d006600c807b9c42267c03d8af303f6023c07a801514e600f40028b61001e11e40f6808b0006000461682bd01d212245b382c50b4a2d5203dc99f002a29cc0028b611446003a00cc00516c22f1c0698a3108c6141c206400f96ca00145b0808b002a29cc00184ef16be01a423b800f003200ec4ae8a311b9609fc0cb8b551556044403d8b5b0b322d9c16286ae80f700145b08075811601c649681f30cc1003e0078b648077005453981cf00e9003e2778b5f000a2d8400a8a7309e6322c0948aaa800b001401d876e800b003c5188b1b002a29cc0e78075000a2d740258003019e113c063899f1b5e01c201dcb1b03da003c518801514e6073c03a848301de000c00084f700a22aac316873b0c22150403d84b8801f047c22f8b631636003c5b2854308e603f4227803b1951003e03e8b1b023e117c5b1844f002a29cc0028b5d0006003c57980870226079c0e480df025a043c0498001057a03a41028b5b05a203142fb40df884e11c41ee806901fa012c34e8c35182218943388c33028a101406f82391aad003e096810f023e117c5b1800516ba109c2388b1b01fa024c001800103fe03a415e84f3155607a4007412d823e117c5b1800516ba109c2388b1b01fa113c5b2854302e9043e08f845f16c600145ae842708e22c6c07e844f002a29cc001848d087e2d9408781ed0a86085c25281c703921a2c5798643130e2aaa08fc0cf16c62c6c0028b5d002a29cc08f84ef09e62d7c5558471084e3384094cbdd0d71047e58d80cf16c603f40028b5d00062d940f68543021e085c0e3856d133e0d2c01d8602821f190401dc00516ba19dc315858f16be13bc0288b64800b00ec0028a30813703d407d899f04fe2d5203acb6301e600545398043000601d44cf809b16c235e46bf409b800a043a03ac10f16c60054539800100ea2c6c0cb8aab023e03cc021809a821f2d8c5ae80031262267c087812916bd043e49a810f0c25026e22986b91a16026a094c0f3002a29cc021800309de13dc5b28aab00a2044431686110c4e24d404d814716ba113c26a80531999047e0028b6080a30054539800309ee01e201dc46106c9001620a800516c611740674005800200144cf80510a0e01d2002c11f16be001455584f316ca2c6c00a8a73039e150c01d4005800a2c6a028cd4f1462047c1f28b5f08e200040298081081e113c00a8a730006065c58d8aab066e07a4028860e823f0f9424c801514e600044ae8053094601d4283840f14622c6c0cb844f066e2aac309811d98461ae2069caab03d20054539811100ca073c07780430116000c00086b90e7618b46118bdb0a8218443138645066e051c0a2844f08aa13545ae8053081e2cf41ed8b65042a005a063c01514e6117c03d8a310c261854308808501de18a46118647018e2bcc06984f7020d031e077801514e6073c063800304a613546598aab032e1432069c01514e6034c27981078d722aaa069cb5f00d20054539800300022d9439581ed0c361adc15e8aab03f6280a067c4830002236c2a740c7800615042a6821703da2d9203dc01514e6113c22f8337146101e66508aaa804b0d2c63c874a802b009403c85090a0a005203cc0250a82000c00081c700f228c40ec8b1b15e6079c0638b5d00322d8c07e82170c8a181c1a5807a818f009408e807914622c6c0ec8af303ce071c012854100062d8c07e82170c8a181c06380cf133e257463940c78002031c069899e818f01e45188b1b03b22bcc0f380250a82000c0e38b6301fa085c32384e50c7e031a03cc025038e150403c8b5d020e267c58d811f16c600ec4ae83e306d900ee07680030a0200ec3048b650c8e1dd208fc025023b236c66c410780f22d74067c00101a5027e5b382c516a901e60e380030002236c2c6899f1262041a038c50101da33c2028c6770c5610740098178807703f4001803b0a02181430486110c8e026c6bf84ad089e089a012c0cf16ba014400188db0a1a066c0ca8b1b133e2aac07a8041013e01e4301860d0c561a4c3528cb300e204745798b63023e04a40e381d90b4e28c45aa80250d5104a640981238f8e136c3c6411f82ae0dc43fe8817129a1e3204fc0cf16ba236c04f810799a22d8a038c071125e2d92067c0510002034c067840c81a7066c03a40cf819e2d7c4cf80d316c6267c0018463146211745b0847707c2113c67780d5886e180a069c0cf16be000c2158b1b00e200145b28aab0a8606543ab40cf80ba014464f40c78c1203d40018c71168d011e2c7804708ae1952028c01916c6031c2838050818f141c00c8b6309ca2d7404f84d5000600043ab8c31133e01041a586030c0a18ac325878b08062d7c00984ef0eb613dc5b2852f02f22aaa04fc001085a01ee2c6899e80a313945ae800308ae28c46e5899f085a1d62027c2a507d1000e0018b1a804b0a7415082a516a60be45a3401991b63342001c1890002000c4cf80191556062c6188a728033000c4cf818900322d8c000807516ba13dc13c827f16be372c5a38b5514620a9406e40198032023c001899f0312))) (q (ReplayFast.packedGroup 6 0x1b66e580b90101017e13280a8800b177426189370ac6158400285051b42032c0368bbb052a1b5c19f805f006e060c070897480bf017c273406d8196001428289370ac2158c00585dd0986173c27385e100be084c32b8d5900da133c3c180368197001428289370ac2177426185cf1bb6032c49584cf12a210442f08a7b0cae356403640cb800a130c2738059131d001649b85610ac6002c2ee800505fe130c2e78dd9029a24ac0b080de816b20543ac87c70fde205c369878c800b14142ee800b126e158c2b080050b9e34b407e80cb126e15844ba80b5067d03f60c185dd18a102d62ee800b126e158c2b08005016a0a442e78975084a039469681830bba0ef42e08361057502d60a880cf003a24dc2b080fd12ea109460980b481fb054428285dd001624dc2b18561000a15f452d8bdf02a2033c49b857d0b9e09d46688464819708142b08563077a34bc3948b6918be036407380550dbe1ac401b80cb02a21372002c4c30b9e2eec69c8295029a048400284b70571038626185cf01c22eec69c829502be06dc0dd85531a8a24ac02f811881c308141de8d2f0e522da462f80d901ce0b9415a86b10b06090c34c81b506f5037e6ec81f5096e26c40b340d3824a0572067c03306d9031e44685e081670eb41c5406780ce3432057c38f12960e32054c27706b9029e0d984d707de1e1452a8580814707b424080ba813f002c1bb409b8a5617aa03ec2330df9011e213804680f706345644029977600a203cc49b07f101d61b4850c80df02441f6403f807e30b2036c667025d013609c8a4880970e640fe403d9a7a0a542df85390c3900ee3bc86d680731ccc3d1813d0f69006600c87a6804b002c3e34007804a001c2f68b9509961ce2012c0070bda2e54012829900720164383894313ea16541584039800e17b45ca8445004a28642338015852e29fa003c0a7000e365c00a8445004a08940018a2b007227cc232403993e61b1c2344007800e0092014c3ad071100962228d99019609a42c1806d0372164c1268a7f128100663a887e6800f11142f080910a1e113c2de87a90a3a001c2338469095e12d453f806f13161a0415e8bcb0032232c47a88ef11b223b410f841f0051006600c88e310e6238446485b1154e186200cc019004a197c43d4025843e009432786630052193444140258d0a18442d8861910f9006646b88d311a211fc37940078b7a148c1c281bb0a3a2c643d485cf0ba20054300816f003212bc25a80c100d601bc4c58681004200e42128007118e22f445a88bf0cfe22da003c425004a00ec47588f510b2236447684290322001a01dc03b120e218448e891711c207ac0c8808b08f60b1a01dc0fb007a00ec42982d711a500f642f8915121e241446f819108fe022c0f582c6807703ec01d892305ae21a201dc0690cfe11fc471807511b9009644c8891110e224c33f8888803316f458c85cf0ba2148c0dd816f002a18041c280910a1e113c070846501d6040c05185a900fe0a6401b83db0032009401d806300ee222c44a888f112e224c21582c3011611bc0f58c7e8077219442c885d10c62184045846f00d201c2012c6030c161a0c334843b11de24b44844019910a214446088c3117e00f4095886b0875005600c8445143200546cb878305fe009415d82b501520a3c3408a7f0b51009622280150bc2365c3c18d1f14320064012828f055e1c9a012c2ff0b7e1e0c29382b7071202a41c9897d0b5212bc3bc804c802b00ec2ef84450bda2e5400a80a91432006436889f7145e0bdc15a80af004a06ec025824280a3141c377404d9646211c41b848b1039012e2f785df0b2a3344132846505ce10246b784f10df100ee22285ed172a177c00a8a1901520a3c29d80e8804b148c2e58ccb0e0d00666d28566802b286423386ab0ef629fa007c1a3149d001602a812103b2059a001c0350042093a000cb1b002a29cc0018001001e07b400c8b63007603f42a18a31004a2d74002844f1a26071c10b86451846012c02880788097006401d8a31004a2d74002844f00b20f8c2084005803200ec518800500ca018c5558571133d0016007801916c6150c07e800516c211e40f6808b002a29cc001804b186a186c6638c39038e0724579804d00a201ea026c019004a2d745b180fd000a2d84007847903da022c00a8a7300060f8c026807b9bc22aaa026c001003200ec518802516ba0164059829d011a049c4c38d03006e1e5c1bc8385043a0a245a9404b803200ec518802516ba003c5b1854301fa00145b0847903da000c0258aab009a014403f8b67058a0b2c5aa8b530236071c2548b01042d014600c803b14622d7c028857112b901460028b6107c230cc00c877f16c5013600c800f16c6150c07e800516c21a3c5ea404b802a29cc007801916c6150c07e800516c211e4254811d0d1d009600c803b1462003c5b1854301fa00145b0847903da000c2288025133e012c2138b5f00a218d43498bd480970fcc07e84a50d22191c10b81c70e69006600c8b5d001e00145b0801514e6012c5188455066e184c3088c23013e01445af404b80f6006400781ed000a2d8400a8a7300962d7c04d85c7018e308c03e8dae809701ec0028b6100322d741ef801514e6012c007847903da022c00184f700a22aac3168bdb00ca0444342861f002e1abc07a8b55009a) (q (ReplayFast.packedGroup 6 0x17c3a3800b0e6e1e6c040405f80161cdc3b6805f052a1d04545405f8016017c4f8876d0e82021e6ab814e80bf021c3b085cf00161cdc1e1805f0e662bd43b6405f86e634f41c9805e810f1cb400587370eda278c399808392c614944b0406d8ee201b43a380070eba002c39b83c30eda020c39982030e5a27043b08085898a37dc57240838eda01b43a3800b0e6e08ec19981331bc6002c39b823b05c604ea040c741188d01b6005873700da1284396406d8732002c21c873680d70a541e5405f8e9e034c1e440558f921ddc04b87a2808f00ac26c84c1097e3042015c0470dea00ac36a8087010a074c68d820b0e2a1b2c285870b03aa017a015c05500561b6a02ac06b008e080c3868055010e022c28c809080ab1c5403680550dd20204376870107261c8401586db008e1bd400586e30e2a378c5f381330d96055450882928103002c36486e28057002c01586e280ab017c38a80550db61b243768047040601b202ac9df0e31011e02a8091008e1b5402a85f1010e02140ea8d970dc5011e02a8083010e0224040808d00161b8c5e685bb008e027635f82950ba50246282870a811b1b6c02a871900161d9437189df0dd1020602a8a0f05f61b6c02a8a0f05d2021404482a880ab1c5402a806d8e1a021c04585170e41015602a86d500d606dc04180870116021404485ef1a5a27742df88ad116621bc24680b30af6040c08284e280d7002c37186c90dd9015602a805f80161b8a02ac9af1b421c2a023c3810dd900ae042808905561c62013cb89015d007e18383d90bde06242f0801d8b9e1432004c00500be002400d85050a0e034a004c00900aa001400e831d14821414513801b000a0a7400f84830972042420a80b6803f007c599401d80aa289c004801b000a0a74598801d1666114c408801f803e2cbc06e8b2d0a0e05a200fcb3301e6021400f8b2d038630f4307858d09ee13bc13f8b1715462cd45928b2b00ca02f200fc3e3147d00762e78cd08013015400d800509860a742828507013e034c5318a2700860024597801f166211dc1f0801d004e143c0ac8c971a8a28640158b330e862f1c1df89491656152c39f402b81e6114c062809c804f001400d85050a0e027c0698a6300aa289c0048b2f003e2cc400e83e108ee010c14e85cf09aa00ac5968027166603cc2298aad0139009e04f8a850e862f1c2d38187077e252415b8b2b052a009a015ca2708aa011c5998a85037e1e943c7401d81a6027c018802b003a00cc3cc831f165a11542fd875c803f001400d85050a0e034c04f805500122cbc51384d500d6007c019879905b22cb40238b32803f001400d850500d6141c069809f00aa002426184e7003e27446e28bc500a6039c072865115260df2035c5050a0e034c04f81591a8a05c400f89d10e62014c4a486f10ed226e43ae40098a0a001414e84f709de10545518b3503ee298c0888a27010a2cc423c800919a603ac0858b1702122c9459589490586302a004cb3115462cd40fb8a6302220194513804300122ccc079863308a60af404e861318461adc0be806b06aa1882035c3a507362002004c7a514c62ccc59a8a2715d200245984055803615b4002805504f601ac28384e50a0a034c0e1808080d7001402f4055800a015402fc507013d0156282801b000a141c2b6805501a6017c1be8b8d0de1017e0e180b7020a334a02ac56d011a1e6400f806b00b2344c01b80d107c6061c4a4875901a62a4a00dc06d02c6054426180550462141c002805f1b421e0c00d856101f20a5469c874907d60e3465b89c480bf001402f8da10771017e6d084e50a0e0154261823100be00142e7809f0bc20df43ec8b97138e10b42d08b9a81031d643fe881d102e2a643ee405f810204040ef405585fe01b40a88da103b20584283800500be0adc15d8d1f0bda027c04889ff011e00dc1f5829500aa112c1be83bb01a22a146188490812301b40b08151011e347c1f782e080db130c27385cf0bc23564036802107ca16540d6406d8986139c1f8841080bf31a415d401b806e2644665400d819e059a002c06d003600141918325016a002c0068093006e0fac28381670986112c05c85c90b9e077c15780a50b02017c2ee8cdb0ece140a02fc0050b9201b426180b500360c8c1928093006e0fac22580b900160034283816703be0abc052805f030a0c5202fc05f00db130c00d8005064a002c0068323016a2744049803707d6141c0b3844b0172111c28285c901220c842e7806d0196160414880a906a20d3c1a680df0576029425c836b068203843ac87fd0fde205c6f4881c81c309843c887530b46092c49686a3059a19942a8899281530c8406f82bb014a03a425c83b1092202a206fc2ad03bd032e2bd82dd056902d600285c9061102a63f787c70ffa19ec142409180aa161404880370a0e07d42048c3e80ab024c34f401b801a015412d400d800a0c9419183210b92177405483f10036294c6a2800d04b5006e00d80050b92130c0548223179e15fc0108dc8803702a412480a909860a0c4b580a90986139c029800b0a0a141c111800506420fc400d80b50b920084069830919860b644e283511525006e002832101520fc400d8325064617242ee8a5314ae35142248a2b001a0bdc15d40b9864a0c840f78b21077502a60028323064a25442e489d10611) (ReplayFast.packedGroup 6 0xe7c09f81350b6616bc18983cd0ad2179403c8090807b005c40a8817004a002c3e38083064200f43d8881d0a56206411d832d0b6a16bc28a80b99442292a01ec02501061bfc0b24025804a02e43ee881d0bae005c40a830f007a2b5440940b9903202962ac814e807b36843ee881d0ffa0e742eb8017102a28e4052803d010502963ee88190f62002c4ef87c681070df400587c701061ec43f780a518b217bc18183011a3e1d52052c67b0ffa1fbc00587c701060a143d84083801602f43e34017804a020c3d8850f0dfe0cac05281c7103208ec05f8379000e06dc07180b70172005c262823113ad005e40c86fb1026091c206856906622bbc2ae855b0226050c0d5863d002d02fe04187b1017b206411d8a08814b1e3404187b11032278c50588128107009405280830f1a1fbc1888963103a204c2508da10ff9029604187ef0dfe311c119808585fe0ad415d82910149020e14a80830ffa13fc13b872e810720641e182030f1a020c0428812817735241e840b983c2093a05bc3270ebd029605281b0816b0444045408d93123794240839d061e0f1c1e48d4b068e03ec0f6808c80e31f8c6a587ce805700ac03840b38056335203cc02b00f100fe015803e815f00ac0f940a9805602ea051c02b185902460158678811b00ac373408b80561aba044c02b1335021e01585fe802f00ac00b40818056188a03dc02b186901b601585f880cf00ac5fe40438056306a016c9490342017a009c963105900460c880ef039e010c0f6843100ee181430486110c4e191c19b8217002600b423c89bb01460a8c008402d8056022c04381ed039e03bc03b86090c8e085c2a1843100863194301823f05d60f1c046865d00ce00b404085a5171500b613e8088802301dc302861103da073c07786090c8e085c19b843100863194009808b010e150c2a0844f0c4e180c60a862b0cd6018c23680c908fa14b423c85290d7226ec35d814702920e040088117015e0f1c1d4834100f600b412c89e900da155c054832f01222bea054ca1b160d01ee03181cf086207b40218c6500ee180c30286270c220cdc07786090c8e085c2a1801308f226ec0a480af08da022c0438541089e02041978b8a805b02241978b0714362b8a009c02b010e07b40e780ef00ee182432382170c0a184419b85fd0c4e180c60a843100863194303802d028a052400980110222045c08a89ef048201ec1e382eb185a11f429680a906920d142ec82588153305412b80a880f707b46328c150cb2018c68082a71c5611f4296807b072a2ffc054c0a90aea16ac2b940a98abe176c2db407b85920a32016c1ed039e03bc03b86090c8e085c2a1807b0116021c3028611066e189c32586030cd610c40218c650c0e018c05783c7011a197401680a905460b247158c471a9614b41d440a99b560a9c11a80a8805b150c22c802d059a022455881990eb1022657d8abf01122d62054c0a9002604dc20340a9805602a40a340af805603bc0e78043054a0bac051832d005a04dc189845901530fdc2f9408b805607b40e780ef00ee182432382170a86181430883370c4e180c3158431008631940318073012a022c17482a505421ad41758c2d005a11b423e85290d721aec05189bb00f6165c08680a909ee2b344e680f1154102a65da8ad716fa106c58240a3828e052408a832c811707b40e780ef00ee182432382170a86022c2cb80808117010c0e781ed18ca0f1c13e808d03da073c07780770c0618ac0218c650c0e022c054847d08f21ae405780a3153902be05780910aee2e4a057cabb082a2ae2054c02b0c56018c11f80671c560e6c5a88af707ea0224559408d805607b40e780ef00ee182432382170c0618dc0218c6518ce13f41cb85291859022e015857900ee07b4077860300c6022c1668067093a00b423e808d0122028e27b8af88123049c0fd80bf09ee23b2046c57b1575022e0f681cf00ee180c3158431053a010c632809108fa1ae4045808d06822ef427b8aa8812307b40e780ef00ee182432382170a8618143088337089e180c3158431053a010c6328133047e0e6c1fa80a30af2024404485971579028e04a81db153a2bc41ab81990e49023604684f7153902362bc808d012317d446c81fb024e02fa046c57904561bdc389838706ae2274275408b96ae2ae457c808986ae286a043c02b03da073c03b804318ca181c03184810146022411f407b810207b40e784310086319404382eb00f6022616883c680f70bac07780430b4a2e2c1e3839b059201ec5b98ab70af613dc1674087805602040f681cf01de01dc3048647042e180c021843100c604cc616802d090211f429486bb00e6022427b8087174902260d08758810f0a7404a84f909ee13b447d8bab15fa167c2bb898d05be1d12040c1ed039e03bc03b86090c8e085c03b86030c6e18ac0e7843103da010c632829d0a4e021c175898101020f1a043c02b00ee180c31580ef008607b4616847d174e1ae427b8ac6810323fc166839b072e0b24168800107ea319c5bc8bad04562b1c57f8b910af20e1c5a0406d88f211f456f841515b5017e02f874f0bde347c286806d010e1db2036c06d00be1d3c00587410eca0f02036c76d0eba01b40a7405f829e017c3ae876d00db24f43ac405f8ee2017c3a3806d0ec6002c39b839901021cb40d28c5a8103)))) (q (q (ReplayFast.packedGroup 6 0x165c45e850d122a13cc0c482c508fe228404588f9022206744484021802e004405e844f004200ac2168429123223b42cb891d09e60b14451802f11a2197c43d845f122e11ec02188be805f10a413b88fa8057005c2e78011017a037c475890d0a9a03dc2cb850d122a13cc0c482c508fe228461d88af114202f44758597122a0b1401588cf008622f2015c0bd11d6165c48a82c5031203dc00885cf0ba200ac43c8057005e0a7405882f112ae1994448860704a100be02b80c103b229aa015c095083211a2010c44f002202f42e785d1004223b4015854d08c6143443d818907d20a7415283cf11a100ae05e88ed0b9e00bc0088919005614342798189114600fc48b846f0082238404481e9117d010613688fa807f173c05e85df0b52005c00883e51a9a26644f9887b1126038445f810d007d00ae05e85df0b52173c0178017002222fc015891707ca35344cc89f3021a21ec44980e1007f25f40e780ce8057150448c80bd11da03dc2e7844f086611bc5ea83a70d1a0f6c70440218b9e00bc0318017002202f42ef842b004212c462b88c3007e0e9c48f83db08ee00ac46a8041031e13cc453402b806a230c05e88f1002217446748717005625f44854041817a23c422780d51a8100fe46180bd11e200442e783e51a9a26644f9887f021a225c46a897d0322073c4fc890a8043173c00b842b089e004405e850d09e6062401088f1114e00fc48f83e51a9a27cc43f804f11a900fe00b842b08ee02f4478818901c6239404481e91185008600884870b7e00840038bb30a7d00862cb84630196117400884870b9e14340c484f30e9a02f42ef85d1004214fc35881ef03ca077c1eb8e03034226fc01f80411b3609b41b7873d0c622372020c477014500fe05e88ef1246229445982c508fe30ea010c463019611742e7850d03120044279874d005e113c2de850f0a7a325c39381c7057a00844bb887c8043032c0c4806308ee16c434386890c0e0204677886d03d221c2008c5cf002202fc2de85b9004210342588bcb00e9004601080bf00f20194008803f002e173c2588338807f019401080bf00f216e42e785bd00ea143427b8189033a00fc03180bd1172226c44280f70b2e07dc35b88c718460b14240807a807f02fc2e7850d033a0624032802100f2004402080bd01ea07b401f888b0b2e22641628481014500fe03c81ed0b9e14340c480bf0b7a16e403a84f700ca008403180bd00ee180c303862b0d6e22742cb80831155004605e85b90b9e16f447588bd01ee004425880750a1a13dc0c4819d114225644484011917a16e42e785bd007e01d42868cd3033a0414448801110f100fe2a080a9007e11e420a890e807f22f42a080a91b7e13dc450818f03da02f447580f7058a00fc13b88ce815322f40f680bd11d603dc031890d0b2e11f448a80a9058a308c040869b0166228406e818f033a1adc44840b3917a07b42e785d1033214d42f189050326081c09d889080f3005c05f8065004216e42e785bd016622a427b807500f2246a059c8c5031e07a405e88f30b2e249416280f7002e02cc48980410852028c48d847b082a2482059c0bd11e60b142e7840d08ba118c49080b3110102fe45d8901017e019401085cf002e0314258840d11f210a427b88fa818b005c0f680bd11d203dc03185df0b9e00740ca84f702fe35c406388fb085223e4206845d089e031453f88fd066e0af46c3860e817f008403280eb0082240405e889f11d207dc2cb8903058a120405f80bd11d203dc05140eb82f6019405e85df0b9e227c47488f91ad20f8c20689f310ee266422788cd018e0a941764079885212c4206891280cb01e443380210b9e0194258840d048e217a032c84f0b9e143442d818903ee019405e8859033a214442686b71846165c4348083890202a203cc8670042173c42d807909ee1434430847d00d202f442c85cf09621034428885f03da0f742cb8869015230cc211826d010501e60cc885a804301e4010885a81d3109c00b402180f20084427819901d101e603c80e98bbe173c2aa850c80f302f42ef85a9004203a427b819900f103a6453817b002e01fc21688a081bf2434488842b10bd00862e780bd02e605ec20a85df0b5201fc2328247004100ce16080df10a9008605e85df0b5205cc0bd8dc9004200cc03f891110be23ac489847303ee03a404488df04da23e2074c5cf0ba206240c6816d1121039e05e8dc101fe2162071c26d11fd03866e688d480f301e400b40df84da216a06ec5cf0a1a15340bd40cf817a23b448388bf185621ea065c0bd01ee03b443a40c98852005a062c8f908c621da05fc89f10b6063c45d40bd84fe09f42e7885b0b4a23fc00b842d085623e447d840d034e35a423340b388f608fa041c85510c215bc434407991fe10ac47d406b83d202ca030c5d50ab201844c48d9d073a2e041e48a1f022e162c2c4818b011500561c5838905ea06bc00a403d9b3a009609c850700bd005e0418025075600f440c800b0f8e005c3d8823b0a0a204c19985090e21005e01e8819002e20542058813097a01ac17f86bd13de2042035c017102a00f42058813097a002c091403d804a1ff40418321102e00f43c6806b00f102462ea814e80f31ec43fe8817007a1e3400b881500161f1c37d881d0a562064107823b06161524199832d0742) (q (ReplayFast.packedGroup 6 0x21c2c3804b000e310a025c7d700b21f143e1803f0fa2024400980970732003c37285e9011a012c0048dc30ad208cc042830b0eed02461cc80911495021e043803f0fa1021e043801300b21f143eb809b07260e741cc8a290f820c6c3e14087812e01643e280870fad025e3eb86e50b5a175c3e080bb000a005c3e48da90f99021e04385e6811b149c2958070811714ac289408986221efc0ad837f0f5e0e4c1ea408787260e644c487c30dae1f02041caed001d0206003870480ff00946dd407b8f9236f43d9403b8f9208ec3d94007800e01640048059029e00ec1198d57001d001e14a800713b501e624f8016800f002c003803f0726053c0078559046601e4200856880f3003c3c1814f0baa156411985690bd2179c18b85270b0e19b469080130ac2272c121400794da003c00b8007002600fc02c8079029d00ee17e803b018501e61c985590aca0ffc418800f150e200c185879280eb0cb43eb402b951a003a000c02b000101961d7801280230044032832102a50156190805480e30d4c00940538a42004a01dca3b052a00ec02984d7067e11042c884af092d01ae26b824280d310cc033c51d0025003e00780591015003e03380690026003c41984bd00e2136c3ce400f801e1eec038879d078601ac41f833b146a01d2035c00f0f7601c43ce806b0a161db2035c20b0272075a007c07900d201c43ce83c3108e01ac12a833b1bca1f9c00288330282003a035c069002601c4035879c80e301e4423803f00e101e61e182450fee10e442384a10f3901d6526898280d3211c03c879d00f601fc034820b00e901a6033807b108e01fc03c879d00d236743f3800f801e0f22034c07900d101fe03f839d0fce0c841c9800b0fa602044198a9503021db2040c83f00fe0e743f3800b0fa601e43ce80050f76001c4148097096628b203fc079107e0c2c3ce407b878609143fb884700f620fc18281a318b6019a03dc0790c5e1e7203cc05900161f4c42380790fee091421c407980b2202c588807080ef0dac00f4071907e01c403b89b50bd101de1e18245107e01c403b85070a8e1db203bc393078609141ce87e706420e2c0d18701002620fc0388beb106501d6284876c80e702ac07c40718a82149c692825480d714144c2883280d31e7409c81410eda142c419406780161f4a008c011045d0196008892a80c7004416e406180222b4202cc0111a59015e0088cd080ab00442e6405394761b5c14a803b12fa274a027cc5d053e2c7a022c011144a1332021c011179900be1cc8284802b0e4c1fd40138026005c119802f05fe0aec04a8015104620ec1fe803f167220e201fc0111a79004e01f800b0f9e311c3f9802f00261c3c0b2403d865a16cc2b4803387fa005a00ac83b002a1fcc00980330f6e1e6c01e4033802a00cc3f94015802620ec53687b700161f3c11d8015105a0cb42da8a13002d0056009870f107629b43db800b0f9e08ec0388321002a0ed41d98a7f0083110c05689d700621c8a01fc7e31a9600f600587ce804300442f040138042142400940218042017a012c3ff002d003e00781d08043008400587cf03121e5400581f112a620b2010c50500250076030808c8027004c4028839107600fc3f9801d00421edc00587cf0f2a001401e87e2804300fc3f9801d00161f3c3ca823b004a0cca00ec00b0f9e1e54416801d13c61eda00ec79500161f3c107801d004100fe00587cf0f2a128441e401d995e1b5a009c02f003a002c3e78795007e1fcc1888005002500fe0178db1003900ce005867d0f9d00be3db800b0f9e2a3441d401d803a1f8c3ca800b007a1f3a00ec00b003a1f3a010c9690fc500763ca87e312d220b2008c01d0022008413c8281032e09bc481800109ee00bc2b788fa804300cc00e8011017a177c2d482790a9a098c635802104de010422f81e3007e2332020c01d0b7615fa019c0330022005c24c807302f6105c217403f817a0aec020803f10ed010605e88e8807f007405e803f058a366c473403f854a011400b85cf0ba2197c04c844f06be015419c895a8067007405e85df0b5100be00880bd1b9623344748001047a21da015c2c10cbd008600885cf033e143200ec01d0502004200ec0210b9e005c2cb88ff003a23ec03f88f9082a13bc23289010992150c45d401d91fe00740c48017002201a40cb889f0056109c47c402b8022177c2e78053081a104c1ed83e508ce04042c6827904de031c46680011176012410f811100d500862cb85df004223ec2778554804302f4008801711d223fc07f85410b9e01a4238842711f210340298413089e1c2445d83e50952119c3458599015e23da008c02110b6008400885cf0056218400b802f10be109c432854d09e6213c2cb886908fe02f442c82c50a1a06240ce8851016a2132017c021002200bc279884e805f173c20680210056218403480bd10b2177c017846300b235342d488650826039c6c2803310c611bc05e88590b7600fc2c28011089e16ec2df826b000e2ecc33a88510a8207a4043403f802202f414e82fd056a019c0f28680805f00842e7840d089e02f442c884b005e21a4162865f1b0a214a017c84b0b9e103422780bd10b2165c23383e513e6214c32f82bf0af6215a015c4ef0021008600884ef002e173c0108339002e173c2068011017a037c475890d0a9a) (ReplayFast.packedGroup 6 0x4c00687f08027200c0048011890a003a004c009004a200a004c00b0012008401287f10f9a003401487b4801b00bc41b4009804a002400588370f261f3425080030fe1002600580070096009441b87f109421e4a003c00714ba009c14a8c431a3a0ca4006800901a201ac17f84dc8013310c2c88a5d049a0bdc00486a0801b0a5403182b480130a541c48329071a24ec06880a11a2a026c4c840038042000a002ca89001d000e0018001000a00ac38d40058002000c00e800d0007002c00087cd029e01fc0074001800600141b8804b000208cc545800e800b141c282800300360004002809f01a609e402b897f002a005c0578b2f165a13dc03840038a0e000c13b80008007000400584c304f20114001802100b613e401640038002130c0058279029e0024022805f003e000c00287d90772271c00884e509f21ab2008cc13172e03245cc4009800a0a1c000800b00be007c00785370012008403d87d9077200cc5cb40098002002c0078233000a004401e805c8003141c02c800b0026001404f8001004214140698b0f0032030c0044019801e00140a785590986006401c803b00a200c43b584e680630b6c60980308003001404f800b0026003c3ec83b9169600dc00d80190a0a027c02f8039006a372c13f826f146e00045bf4035938e00d4057801701ca2e5c5e48b98807301e43e889df0f7100de002809f0fb20ee428280d31655004e02b8012806b2cac4e38391032232d454140138a0e368400280130042141400a4013800a027c0094031813e034c5968b2f01d2032400a826312fd005604f80d31665004e1dc87d9173500463eb87c500722a94009400d8d9e003a002c00b0a0a003c0088133001a001400a850700be00c401a87d080631b3c3dc87af0f5637a43df40158a0e01dc02f400d8a0a0084261800d0a0e010402f400d8042130c02a8557001e00440188507001a159400287b90a0e017c0108773001e00cc3d984b3135a025424c846a8023130c282850709ce003c02f83f3002200dc00a80550aae010411d856880831f443bb87d7041a26ac2a585270a5601e403380a30f91005602080830eee1f5c4d5808d002900de0088505004200dc020c00f0fa219f43fa4037801e0044261850700be01645768021006b1f5c3e18de90f89005604187d70f9201e42a285270a5601a422c40118986139c1f98505000a1ee43d18035002a1eac00887b300f2116c04a8a710111004600280350986268400a87ab0f461b742ee80890346133c0084035800a14143d187b90dba1dcc01a80790f66131c26182230a0e017c32d84cf0346013201ac0050a0a1ee4283825f0a9500c62618082805319f400740238686003a010c015004e003c01f8021004600a40058031006a00dc57a87d0806f058457a84bb0fae1f242958db70a8a11440528568806b003c11d803b0fae1f4429580790a8900c60058029007e00540078061006e00c401a85690476010a01ac5b300ca2b4a018c0610016008400780731b85008e0a7802100b2003c0058023005200c40208061097a00d42ea8da7006e25c418680b8806f00fc007801501621f4201ac03f001e01f43eb4031806200d42b18036808300fc007801500b2008c4eb856100a601043e8405392f62bb2020c05900521f5c3368a430071008601f805300b200846ef84c3134201042cd807508861c8c01886ea8083268415886eb00de1a9a01cc7c1073a1f1201bc0370532268c2c2848f0ef90056013801500161e8c2848505007200764a987b4802b016401386dd001e005424c801d00161e8c03e8041004e00543dc80790f6501f6030805300e501d6056844313ae01bc05380b6802b009c3dc87bf005214ac3d7801d0a92084402f814f002a19b200ec027001e1efc3d787a7003a002c3d14073804e00a425e80b113de1eca032c5570b561132030c0270f6a002c3e68837005200fc418800f0a5601945818a8880a7009c021800f00a6009c0078061008600a403280b301161efa032c02700521ed441b8a89061a16bc27a838a80c3010c01380290346003c02980610f6a20dc544852b17e50186013800f005202c44b887be80a71ee4058883080530264014404380161f443e687d70086068c4b880988087003c00587cd005212f402187c9001627bc3e6404380161f443eb852b0a261f32014c0290126033406b80d901b6008c029804313ed00a601480b703ba0b4c4c88037071e019404880a90afa13c40304029812e026c0544027807e009c04c8028804f009c014c295000e0e32013c08f035e06cc03982fb052a08a40428acf04861afc2c2809d07d602ac01483d3138a0dd4013407380fa01cc0078087016901ce0d1808f00ea145c219807280fb002c0254075852a02040038d1d18860e3418685910b2606bc03e807480a7026402940b59086202400e87e4804b009400740b3801e02c6012856a80e3027c272802c80bb1f2454687b280ab177402a4013807e1ddc3e8820f002601743eb8c5300e101763bb87d100961e8c51987c88027068c058805d002502c63e88777041e314c3eb40178856005a057c42d002d02ae287853e8027147c00940a98a46004a051c4450025026e2258012813306dc009409789a2004a048c4d3002501762658012801b017400640279ab6009a043ca3b02c9021604780aa8097))) (q (ReplayFast.packedGroup 2 0xde43ec8007002600fc62d8ccf18b20f241e3829f0f7e1ee43d383a30d822e02006c311188e003441b804f0f690036623800f0472316409b80490622381426c8a89097e1efc36c808900da2dd431d84fc800b001c004800d00421fc43d584d90b6a0012006c007000600243f8895b0f01001e0048011000e) (q (ReplayFast.packedGroup 1 0xe643e686e116ea317407d820905d6003c01184df029614b40248237008d000e3e8804b0fae1ddc001862f0f8500160098005000e00240068c47000a) (ReplayFast.packedGroup 0 0x100b2002c0048013007e0014001802100961e8c3eb87c30fa2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23209 : (runProg 6 (evenMask 217) (s23209,get4 s23209 0) p23209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h80 h84 h94 h100 h107 h108 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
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
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s23209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5607 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z748 71),Z6890,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1729,Z3328⟩,⟨⟨(R Z189 u100 100),Z6090,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z7123,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u7 Z1997 7),Z3651⟩,⟨⟨(R u71 Z361 71),(R Z6558 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,Z7370,Z1222,Z1222⟩,(R u107 Z2235 107),Z4514⟩,⟨⟨(R u107 Z529 107),(R Z6784 u80 80),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7689 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4977 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z5715 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R Z6932 u80 80),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1790 u43 43),Z3388⟩,⟨⟨Z285,Z6202,Z285,Z285⟩,⟨Z1079,Z7183,Z1079,Z1079⟩,Z2045,Z3823⟩,⟨⟨(R u65 Z418 65),Z6662,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),(R Z7418 u80 80),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2345 u110 110) u125 125),(R (R (R Z4731 u60 60) u124 124) u127 127)⟩,⟨⟨(R Z593 u80 80),Z6809,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1563,(R Z7743 u28 28),Z1563,Z1563⟩,(R u120 (R u116 Z2921 116) 120),(R (R (R Z5056 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5845 u60 60) u115 115) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z888 u20 20),Z7017,(R Z888 u20 20),(R Z888 u20 20)⟩,(R u117 Z1900 117),Z3469⟩,⟨⟨(R u7 Z308 7),(R Z6326 u80 80),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R Z7248 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2093 57),Z4010⟩,⟨⟨Z459,Z6732,Z459,Z459⟩,⟨Z1341,(R Z7468 u80 80),Z1341,Z1341⟩,Z2454,(R (R Z4811 u60 60) u124 124)⟩,⟨⟨Z649,Z6833,Z649,Z649⟩,(R Z1605 u127 127),(R u121 Z2955 121),(R (R Z5325 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,Z6002,Z88,Z88⟩,⟨(R Z969 u115 115),(R Z7071 u80 80),(R Z969 u115 115),(R Z969 u115 115)⟩,Z1957,Z3545⟩,⟨⟨(R u71 Z329 71),Z6422,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),Z7284,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u108 Z2164 108),(R (R Z4305 u60 60) u124 124)⟩,⟨⟨Z484,Z6759,Z484,Z484⟩,⟨Z1390,(R Z7591 u28 28),Z1390,Z1390⟩,(R u121 (R u117 Z2550 117) 121),(R (R Z4866 u60 60) u124 124)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6860,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u1 Z1672 1),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126),(R (R Z5471 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5636 u60 60) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z768,Z6894,Z768,Z768⟩,Z1743,Z3355⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z6118,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z7140,Z1044,Z1044⟩,(R u71 Z2013 71),Z3670⟩,⟨⟨(R u71 Z367 71),Z6578,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z7398 u80 80),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,(R u108 (R u107 Z2275 107) 108),(R (R Z4582 u60 60) u124 124)⟩,⟨⟨Z546,(R Z6788 u80 80),Z546,Z546⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7694 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2842,(R (R Z4989 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5741 u60 60) u114 114) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R Z6938 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1822,Z3415⟩,⟨⟨Z289,Z6222,Z289,Z289⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z7216,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R Z2054 u56 56),Z3854⟩,⟨⟨(R u65 Z427 65),Z6715,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z7439 u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2403,(R Z4745 u114 114)⟩,⟨⟨Z621,Z6813,Z621,Z621⟩,⟨Z1579,(R Z7751 u28 28),Z1579,Z1579⟩,(R u120 (R Z2928 u118 118) 120),(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5868 u60 60) u115 115) u124 124) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),Z7042,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u117 Z1911 117),Z3475⟩,⟨⟨(R u7 Z316 7),Z6350,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z7254 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2119 121),(R (R Z4042 u60 60) u124 124)⟩,⟨⟨Z466,(R Z6738 u28 28),Z466,Z466⟩,⟨(R (R Z1364 u28 28) u155 155),Z7494,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z4825 u127 127)⟩,⟨⟨Z653,(R Z6840 u28 28),Z653,Z653⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2962 121),(R (R Z5371 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6026,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z7077 u80 80),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R (R Z1975 u110 110) u118 118),Z3550⟩,⟨⟨(R u71 Z333 71),(R Z6494 u28 28),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,(R (R Z7297 u28 28) u80 80),Z1182,Z1182⟩,(R u108 (R u107 Z2216 107) 108),(R (R Z4363 u60 60) u124 124)⟩,⟨⟨Z488,Z6766,Z488,Z488⟩,⟨(R u84 Z1422 84),Z7598,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4887 u60 60) u124 124)⟩,⟨⟨(R u7 Z710 7),Z6866,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u65 Z1695 65),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z5501 u60 60) u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5661 u60 60) u100 100) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z777,Z6900,Z777,Z777⟩,(R (R Z1761 u100 100) u114 114),Z3373⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z6138,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1053 117),Z7153,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u71 Z2021 71),Z3692⟩,⟨⟨(R u1 Z389 1),Z6610,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z7402 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2310,(R Z4654 u115 115)⟩,⟨⟨Z557,Z6797,Z557,Z557⟩,⟨(R Z1499 u125 125),Z7707,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u120 (R u117 Z2854 117) 120),Z5013⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5772 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R Z6961 u28 28),Z859,Z859⟩,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3427⟩,⟨⟨Z293,Z6266,Z293,Z293⟩,⟨Z1114,Z7226,Z1114,Z1114⟩,(R u120 Z2070 120),Z3923⟩,⟨⟨Z436,(R Z6721 u28 28),Z436,Z436⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z7447 u28 28) u80 80),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R Z2423 u43 43),(R Z4772 u100 100)⟩,⟨⟨Z629,Z6821,Z629,Z629⟩,⟨Z1585,Z7771,Z1585,Z1585⟩,(R u57 Z2945 57),(R (R (R Z5256 u60 60) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5970 u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z928,Z7048,Z928,Z928⟩,Z1925,Z3501⟩,⟨⟨(R u71 Z320 71),Z6374,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z7267,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2126 121),Z4082⟩,⟨⟨Z473,Z6745,Z473,Z473⟩,⟨Z1370,Z7567,Z1370,Z1370⟩,Z2488,(R Z4837 u127 127)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z6847 u28 28),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,Z1639,(R u126 (R u121 Z2998 121) 126),(R (R Z5401 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6042 u80 80),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),Z7096,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u7 Z1984 7),Z3632⟩,⟨⟨(R u7 Z337 7),Z6514,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z7321,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R u108 (R u107 Z2221 107) 108),Z4426⟩,⟨⟨Z492,Z6773,Z492,Z492⟩,⟨(R u84 Z1431 84),Z7613,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2633,(R (R (R Z4903 u60 60) u124 124) u127 127)⟩,⟨⟨(R u7 Z719 7),Z6877,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1706,(R u126 Z3306 126),(R (R Z5549 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5696 u60 60) u100 100) u114 114) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z782,Z6919,Z782,Z782⟩,Z1768,Z3382⟩,⟨⟨Z268,Z6166,Z268,Z268⟩,⟨(R u117 Z1067 117),Z7164,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2030,Z3754⟩,⟨⟨(R u1 Z398 1),Z6634,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R Z7412 u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z4687 u60 60) u114 114) u124 124)⟩,⟨⟨(R u108 Z582 108),Z6801,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1557,(R Z7734 u28 28),Z1557,Z1557⟩,(R u120 (R u116 Z2911 116) 120),(R Z5037 u115 115)⟩⟩,⟨⟨⟨Z35,(R (R Z5821 u60 60) u124 124),Z35,Z35⟩,⟨Z873,(R Z6993 u28 28),Z873,Z873⟩,(R Z1895 u53 53),Z3443⟩,⟨⟨Z298,(R Z6306 u80 80),Z298,Z298⟩,⟨(R (R Z1127 u94 94) u118 118),Z7241,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R Z2078 u100 100),Z3974⟩,⟨⟨Z452,Z6726,Z452,Z452⟩,⟨(R Z1336 u94 94),(R Z7454 u80 80),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u107 Z2428 107),Z4799⟩,⟨⟨Z641,(R Z6829 u28 28),Z641,Z641⟩,⟨(R Z1601 u127 127),Z7809,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u121 Z2949 121),(R (R Z5296 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5986,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),Z7060,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3517⟩,⟨⟨(R u71 Z325 71),Z6406,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),Z7275,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R Z4245 u60 60) u124 124)⟩,⟨⟨Z480,Z6751,Z480,Z480⟩,⟨Z1379,Z7587,Z1379,Z1379⟩,(R u57 Z2509 57),(R (R (R Z4847 u60 60) u100 100) u124 124)⟩,⟨⟨Z683,Z6851,Z683,Z683⟩,(R (R Z1658 u80 80) u94 94),(R u57 Z3033 57),(R (R Z5429 u60 60) u124 124)⟩⟩,⟨⟨⟨Z163,Z6070,Z163,Z163⟩,⟨(R u116 (R u84 Z1012 84) 116),Z7106,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u7 Z1992 7),Z3644⟩,⟨⟨(R u7 Z341 7),(R Z6538 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1217 120),Z7346,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u108 (R u107 Z2225 107) 108),(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R Z515 u43 43),(R Z6779 u80 80),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1447,(R Z7647 u28 28),Z1447,Z1447⟩,(R u117 Z2758 117),Z4952⟩,⟨⟨(R u7 Z725 7),(R Z6886 u80 80),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1718,Z3321,(R (R (R Z5579 u60 60) u115 115) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5615 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R Z6891 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1734,Z3351⟩,⟨⟨Z194,Z6098,Z194,Z194⟩,⟨(R u84 Z1017 84),(R Z7128 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u71 Z2007 71),Z3661⟩,⟨⟨(R u71 Z363 71),(R Z6566 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1223 120),Z7377,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u107 Z2241 107),(R Z4530 u114 114)⟩,⟨⟨(R u107 Z535 107),(R Z6785 u80 80),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1485,(R Z7690 u28 28),Z1485,Z1485⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4978 u127 127)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z5730 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z823 1),(R Z6933 u80 80),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1791 u43 43),Z3390⟩,⟨⟨Z286,Z6206,Z286,Z286⟩,⟨Z1082,(R (R Z7192 u28 28) u80 80),Z1082,Z1082⟩,Z2048,Z3824⟩,⟨⟨(R u65 Z421 65),Z6670,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z7427 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2346 u110 110) u125 125),(R (R (R Z4732 u60 60) u124 124) u127 127)⟩,⟨⟨Z599,Z6810,Z599,Z599⟩,⟨Z1566,(R Z7747 u28 28),Z1566,Z1566⟩,(R u120 (R u116 Z2922 116) 120),(R (R Z5206 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5852 u60 60) u124 124) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),(R Z7038 u80 80),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u117 Z1903 117),Z3470⟩,⟨⟨(R u7 Z309 7),(R Z6330 u80 80),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R Z7249 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 (R u107 Z2112 107) 121),Z4018⟩,⟨⟨Z460,(R Z6733 u80 80),Z460,Z460⟩,⟨Z1358,(R Z7469 u80 80),Z1358,Z1358⟩,Z2463,(R Z4812 u127 127)⟩,⟨⟨Z650,Z6834,Z650,Z650⟩,Z1606,(R u121 Z2956 121),(R (R Z5338 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6006,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z7072 u28 28) u80 80),(R u84 Z998 84),(R u84 Z998 84)⟩,Z1963,Z3546⟩,⟨⟨(R u71 Z330 71),Z6426,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),Z7286,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u108 Z2166 108),(R (R Z4307 u60 60) u124 124)⟩,⟨⟨Z485,Z6761,Z485,Z485⟩,⟨Z1391,(R Z7592 u28 28),Z1391,Z1391⟩,(R u121 (R u117 Z2551 117) 121),(R (R Z4881 u60 60) u124 124)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z6862,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,(R u65 Z1689 65),Z3231,(R (R Z5486 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5641 u60 60) u114 114) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z770,Z6895,Z770,Z770⟩,Z1756,Z3357⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z6126,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1046 u53 53),Z7145,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u71 Z2016 71),Z3689⟩,⟨⟨(R u71 Z370 71),Z6582,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1228 120),(R Z7399 u80 80),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u108 Z2281 108),(R (R Z4583 u60 60) u124 124)⟩,⟨⟨Z547,(R Z6790 u80 80),Z547,Z547⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7696 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2843,(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5752 u60 60) u124 124) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R Z6939 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1825,Z3422⟩,⟨⟨Z290,Z6230,Z290,Z290⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z7217 u28 28),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R Z2055 u56 56),Z3866⟩,⟨⟨(R u65 Z428 65),(R Z6716 u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R (R Z7444 u28 28) u80 80),Z1288,Z1288⟩,Z2404,(R Z4746 u115 115)⟩,⟨⟨Z624,Z6815,Z624,Z624⟩,⟨Z1580,(R Z7753 u28 28),Z1580,Z1580⟩,(R u57 Z2939 57),(R (R Z5233 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5954,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z904 84),(R Z7043 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u117 Z1914 117),Z3489⟩,⟨⟨(R u7 Z317 7),Z6358,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z7256 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 (R u107 Z2121 107) 121),(R (R Z4043 u60 60) u124 124)⟩,⟨⟨Z469,Z6740,Z469,Z469⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z7522 u28 28),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z4831⟩,⟨⟨Z654,(R Z6841 u28 28),Z654,Z654⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u121 Z2963 121),Z5374⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6030,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1004 84),Z7082,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R (R Z1976 u110 110) u118 118),Z3606⟩,⟨⟨Z334,Z6502,Z334,Z334⟩,⟨Z1184,(R Z7299 u80 80),Z1184,Z1184⟩,(R u108 (R u107 Z2217 107) 108),(R (R Z4364 u60 60) u124 124)⟩,⟨⟨Z489,(R Z6769 u28 28),Z489,Z489⟩,⟨(R u84 Z1425 84),Z7605,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z4888 u127 127)⟩,⟨⟨(R u7 Z713 7),Z6868,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u65 Z1698 65),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z5508 u60 60) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5670 u60 60) u100 100) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z778,(R Z6907 u28 28),Z778,Z778⟩,(R (R Z1762 u100 100) u114 114),Z3375⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6142,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,Z7155,Z1054,Z1054⟩,(R u71 Z2022 71),Z3696⟩,⟨⟨(R u1 Z392 1),Z6618,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R Z7403 u80 80),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z4666 u60 60) u124 124)⟩,⟨⟨Z575,Z6798,Z575,Z575⟩,⟨Z1553,Z7712,Z1553,Z1553⟩,(R u120 (R u117 Z2855 117) 120),(R (R Z5019 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5777 u60 60) u114 114) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z6964,Z864,Z864⟩,Z1871,Z3428⟩,⟨⟨Z294,Z6270,Z294,Z294⟩,⟨(R Z1123 u94 94),Z7227,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2071,Z3931⟩,⟨⟨Z440,Z6723,Z440,Z440⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z7448 u28 28) u80 80),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2425,(R (R Z4782 u60 60) u124 124)⟩,⟨⟨Z631,Z6822,Z631,Z631⟩,⟨Z1590,Z7776,Z1590,Z1590⟩,(R u57 Z2946 57),(R (R Z5266 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5974,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,Z7050,Z932,Z932⟩,Z1928,Z3503⟩,⟨⟨(R u71 Z321 71),Z6378,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),Z7269,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2128 121),(R Z4098 u114 114)⟩,⟨⟨Z476,Z6747,Z476,Z476⟩,⟨Z1372,(R Z7568 u28 28),Z1372,Z1372⟩,(R u108 Z2497 108),(R Z4838 u100 100)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6848,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,(R (R Z1653 u80 80) u94 94),Z3018,(R (R (R Z5406 u60 60) u114 114) u124 124)⟩⟩,⟨⟨⟨Z141,Z6050,Z141,Z141⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z7097 u28 28),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u7 Z1986 7),Z3633⟩,⟨⟨(R u7 Z338 7),Z6522,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z7322 u28 28),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R u108 (R u107 Z2222 107) 108),(R (R Z4462 u60 60) u124 124)⟩,⟨⟨Z493,Z6774,Z493,Z493⟩,⟨(R u84 Z1434 84),(R Z7633 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R Z2636 u52 52) u179 179),(R (R Z4935 u60 60) u124 124)⟩,⟨⟨(R u7 Z720 7),Z6882,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1712,Z3317,(R (R Z5564 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5700 u60 60) u100 100) u115 115) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z783,(R Z6922 u28 28),Z783,Z783⟩,Z1771,Z3384⟩,⟨⟨Z269,(R Z6174 u80 80),Z269,Z269⟩,⟨Z1070,Z7166,Z1070,Z1070⟩,Z2032,Z3756⟩,⟨⟨(R u1 Z401 1),Z6642,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1268 121),(R (R Z7413 u28 28) u80 80),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2336,(R (R (R Z4688 u60 60) u114 114) u124 124)⟩,⟨⟨(R u108 Z587 108),Z6803,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1558,(R Z7736 u28 28),Z1558,Z1558⟩,(R u120 Z2912 120),(R (R Z5040 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5826 u60 60) u114 114) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,(R Z6994 u28 28),Z882,Z882⟩,(R Z1896 u53 53),Z3445⟩,⟨⟨(R u7 Z304 7),(R (R Z6310 u28 28) u80 80),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z7242,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2083,Z3982⟩,⟨⟨Z453,Z6728,Z453,Z453⟩,⟨(R Z1337 u94 94),(R Z7461 u80 80),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u107 Z2438 107),Z4800⟩,⟨⟨Z644,Z6830,Z644,Z644⟩,⟨(R Z1602 u127 127),Z7822,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u121 Z2951 121),(R (R (R Z5301 u60 60) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5990 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),Z7061,(R Z942 u20 20),(R Z942 u20 20)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3519⟩,⟨⟨(R u71 Z326 71),(R Z6410 u28 28),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),Z7277,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R Z4247 u60 60) u124 124)⟩,⟨⟨Z481,(R Z6754 u28 28),Z481,Z481⟩,⟨Z1386,(R Z7588 u28 28),Z1386,Z1386⟩,(R u57 Z2515 57),(R (R Z4848 u100 100) u127 127)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6853,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z1659,(R (R Z3043 u43 43) u60 60),(R (R Z5441 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6074,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1013 84),(R Z7118 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u7 Z1993 7),Z3645⟩,⟨⟨(R u7 Z342 7),(R Z6542 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1219 84),Z7352,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u107 Z2226 107),(R (R (R Z4505 u60 60) u100 100) u124 124)⟩,⟨⟨(R Z518 u43 43),(R Z6780 u80 80),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1461,Z7667,Z1461,Z1461⟩,(R u117 Z2761 117),Z4953⟩,⟨⟨(R u71 Z742 71),Z6887,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1723,Z3322,(R (R (R Z5586 u60 60) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5630 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z6892,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1735,Z3352⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6110 u80 80),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z7130 u28 28),Z1023,Z1023⟩,(R u71 Z2010 71),Z3663⟩,⟨⟨(R u71 Z364 71),Z6570,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1224 120),Z7378,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u108 (R u107 Z2269 107) 108),(R (R Z4546 u60 60) u124 124)⟩,⟨⟨(R u107 Z538 107),(R Z6786 u80 80),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1487,(R Z7691 u28 28),Z1487,Z1487⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5732 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R Z6935 u80 80),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1814 u100 100) u115 115),Z3412⟩,⟨⟨Z287,Z6210,Z287,Z287⟩,⟨Z1088,(R Z7195 u80 80),Z1088,Z1088⟩,Z2052,Z3825⟩,⟨⟨(R u65 Z422 65),Z6706,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R (R Z7434 u28 28) u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2347 u125 125),Z4736⟩,⟨⟨Z609,Z6811,Z609,Z609⟩,⟨Z1571,(R Z7748 u28 28),Z1571,Z1571⟩,(R u120 (R u116 Z2923 116) 120),Z5208⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5855 u60 60) u114 114) u115 115) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z7039,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u117 Z1905 117),Z3471⟩,⟨⟨(R u7 Z314 7),(R Z6338 u80 80),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R Z7250 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2115 121),Z4022⟩,⟨⟨Z461,Z6735,Z461,Z461⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z7474 u80 80),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z4813⟩,⟨⟨Z651,Z6836,Z651,Z651⟩,Z1614,(R u121 Z2957 121),(R (R Z5350 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6010,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z7074 u80 80),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R (R Z1971 u110 110) u118 118),Z3547⟩,⟨⟨(R u71 Z331 71),Z6430,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R Z7293 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u108 Z2177 108),(R (R Z4308 u60 60) u124 124)⟩,⟨⟨Z486,Z6763,Z486,Z486⟩,⟨Z1392,(R Z7594 u28 28),Z1392,Z1392⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4883 u114 114)⟩,⟨⟨Z705,Z6863,Z705,Z705⟩,(R u65 Z1692 65),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z5492 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5645 u60 60) u115 115) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z771,Z6896,Z771,Z771⟩,(R (R Z1759 u100 100) u114 114),Z3359⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6130 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u53 53),Z7147,(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u71 Z2018 71),Z3690⟩,⟨⟨(R Z386 u80 80),Z6602,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1235,(R Z7400 u80 80),Z1235,Z1235⟩,(R (R u108 (R Z2294 u100 100) 108) u124 124),(R (R Z4643 u60 60) u124 124)⟩,⟨⟨Z548,(R Z6792 u80 80),Z548,Z548⟩,⟨(R (R Z1497 u94 94) u125 125),Z7698,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2848 u53 53) u56 56),(R (R (R Z5000 u60 60) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5766 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z6940 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1831,Z3424⟩,⟨⟨Z291,Z6246,Z291,Z291⟩,⟨Z1105,Z7220,Z1105,Z1105⟩,Z2058,Z3868⟩,⟨⟨(R u65 Z430 65),Z6718,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z7445 u28 28) u80 80),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2409,(R (R Z4749 u60 60) u124 124)⟩,⟨⟨Z625,Z6817,Z625,Z625⟩,⟨Z1581,(R Z7762 u28 28),Z1581,Z1581⟩,(R u57 Z2940 57),(R Z5234 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5958,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,Z7045,Z907,Z907⟩,Z1919,Z3498⟩,⟨⟨(R u71 Z318 71),(R Z6362 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),Z7260,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 (R u107 Z2123 107) 121),(R Z4046 u127 127)⟩,⟨⟨Z470,Z6741,Z470,Z470⟩,⟨Z1368,Z7547,Z1368,Z1368⟩,(R u108 Z2485 108),(R Z4832 u114 114)⟩,⟨⟨Z657,(R Z6843 u28 28),Z657,Z657⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R u121 Z2964 121) u125 125),(R (R Z5380 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6034,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z7084,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,Z1977,Z3611⟩,⟨⟨(R u7 Z335 7),Z6506,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1196,(R Z7300 u80 80),Z1196,Z1196⟩,(R u108 (R u107 Z2219 107) 108),(R (R Z4415 u60 60) u124 124)⟩,⟨⟨Z490,Z6771,Z490,Z490⟩,⟨Z1426,Z7607,Z1426,Z1426⟩,Z2629,(R (R (R Z4892 u60 60) u114 114) u124 124)⟩,⟨⟨(R u7 Z714 7),Z6873,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u65 Z1700 65),(R u126 (R u120 Z3304 120) 126),(R (R Z5519 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5685 u60 60) u100 100) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z779,Z6910,Z779,Z779⟩,(R (R Z1764 u100 100) u114 114),Z3376⟩,⟨⟨Z247,Z6146,Z247,Z247⟩,⟨(R u117 Z1058 117),Z7157,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u71 Z2023 71),Z3750⟩,⟨⟨(R u1 Z395 1),Z6626,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1245 57),(R Z7404 u80 80),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z4667 u60 60) u124 124)⟩,⟨⟨(R u108 Z576 108),Z6799,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1554,Z7713,Z1554,Z1554⟩,(R u120 (R u116 Z2909 116) 120),(R (R Z5034 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5781 u60 60) u115 115) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z869,Z6985,Z869,Z869⟩,Z1893,Z3430⟩,⟨⟨Z295,(R Z6294 u80 80),Z295,Z295⟩,⟨(R (R Z1124 u94 94) u118 118),Z7233,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u120 Z2072 120),Z3935⟩,⟨⟨Z446,Z6724,Z446,Z446⟩,⟨Z1322,(R (R Z7450 u28 28) u80 80),Z1322,Z1322⟩,(R Z2426 u43 43),Z4791⟩,⟨⟨Z632,Z6823,Z632,Z632⟩,⟨Z1591,Z7777,Z1591,Z1591⟩,(R u57 Z2947 57),(R (R Z5275 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5978,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,Z7055,Z935,Z935⟩,Z1931,Z3505⟩,⟨⟨(R u71 Z322 71),Z6382,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z7272,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2136,(R (R Z4115 u60 60) u124 124)⟩,⟨⟨Z477,Z6748,Z477,Z477⟩,⟨Z1373,(R Z7578 u28 28),Z1373,Z1373⟩,(R (R Z2504 u80 80) u110 110),(R Z4841 u100 100)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6849,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,(R Z1654 u94 94),(R u57 Z3029 57),(R (R (R Z5410 u60 60) u115 115) u124 124)⟩⟩,⟨⟨⟨Z156,Z6058,Z156,Z156⟩,⟨(R u84 Z1010 84),Z7100,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u7 Z1987 7),Z3641⟩,⟨⟨(R u7 Z339 7),Z6530,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,Z7325,Z1210,Z1210⟩,(R u108 (R u107 Z2223 107) 108),(R (R Z4463 u60 60) u124 124)⟩,⟨⟨Z499,Z6776,Z499,Z499⟩,⟨(R u84 Z1437 84),Z7636,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R (R Z2638 u52 52) u179 179),Z4944⟩,⟨⟨(R u7 Z722 7),Z6884,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1714,Z3318,(R (R Z5570 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5707 u60 60) u100 100) u124 124) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z6924,Z811,Z811⟩,(R Z1787 u43 43),Z3385⟩,⟨⟨Z270,Z6190,Z270,Z270⟩,⟨Z1076,Z7177,Z1076,Z1076⟩,Z2035,Z3757⟩,⟨⟨(R u1 Z402 1),Z6650,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),(R Z7415 u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2342 u110 110) u125 125),(R (R (R Z4702 u60 60) u115 115) u124 124)⟩,⟨⟨(R u108 Z588 108),Z6807,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1560,(R Z7741 u28 28),Z1560,Z1560⟩,(R u120 Z2913 120),(R (R (R Z5045 u60 60) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5837 u60 60) u124 124) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),(R Z6995 u28 28),(R Z885 u20 20),(R Z885 u20 20)⟩,(R Z1897 u53 53),Z3446⟩,⟨⟨(R u7 Z305 7),(R Z6318 u80 80),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,Z7243,Z1129,Z1129⟩,(R u57 Z2089 57),Z3986⟩,⟨⟨Z456,Z6730,Z456,Z456⟩,⟨(R Z1339 u94 94),(R Z7463 u80 80),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u107 Z2440 107),Z4802⟩,⟨⟨Z646,Z6831,Z646,Z646⟩,(R Z1603 u127 127),(R u121 Z2952 121),(R (R (R Z5305 u60 60) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5994,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,(R Z7068 u80 80),Z943,Z943⟩,Z1951,Z3521⟩,⟨⟨(R u71 Z327 71),Z6414,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),Z7278,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z4248 u60 60) u124 124)⟩,⟨⟨Z482,Z6756,Z482,Z482⟩,⟨Z1388,(R Z7589 u28 28),Z1388,Z1388⟩,(R u57 Z2516 57),(R (R Z4857 u60 60) u124 124)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z6857,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,(R u1 Z1663 1),(R u121 (R u107 Z3060 107) 121),(R (R (R Z5452 u60 60) u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6078,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z7121,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u7 Z1995 7),Z3647⟩,⟨⟨(R u7 Z343 7),(R Z6546 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1220 84),(R Z7355 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u107 Z2233 107),(R (R (R Z4506 u60 60) u100 100) u124 124)⟩,⟨⟨(R Z519 u43 43),(R Z6782 u80 80),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7668,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u117 Z2764 117),(R Z4965 u127 127)⟩,⟨⟨(R u71 Z745 71),Z6888,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1724,Z3323,(R (R (R Z5596 u60 60) u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5632 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z761,Z6893,Z761,Z761⟩,Z1736,Z3353⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z6114,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1024,(R Z7132 u28 28),Z1024,Z1024⟩,(R u71 Z2012 71),Z3665⟩,⟨⟨(R u71 Z366 71),Z6574,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z7391,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,(R u108 (R u107 Z2272 107) 108),(R Z4566 u114 114)⟩,⟨⟨Z540,(R Z6787 u80 80),Z540,Z540⟩,⟨Z1490,(R Z7692 u28 28),Z1490,Z1490⟩,Z2825,(R Z4986 u115 115)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5736 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R (R Z6936 u28 28) u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1819,Z3413⟩,⟨⟨Z288,Z6214,Z288,Z288⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z7197 u80 80),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R Z2053 u56 56),Z3850⟩,⟨⟨(R u65 Z424 65),Z6713,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z7437 u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2401,(R Z4739 u100 100)⟩,⟨⟨Z620,Z6812,Z620,Z620⟩,⟨Z1574,(R Z7749 u28 28),Z1574,Z1574⟩,(R u120 Z2924 120),(R (R Z5220 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5862 u60 60) u114 114) u124 124) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),Z7040,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u117 Z1909 117),Z3472⟩,⟨⟨(R u7 Z315 7),(R Z6346 u80 80),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z7252 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2117 121),(R (R Z4041 u60 60) u124 124)⟩,⟨⟨Z462,Z6737,Z462,Z462⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z7491 u28 28),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R Z4824 u60 60) u124 124)⟩,⟨⟨Z652,(R Z6839 u28 28),Z652,Z652⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2961 121),(R (R (R Z5361 u60 60) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6018,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),(R Z7075 u80 80),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R (R Z1974 u110 110) u118 118),Z3548⟩,⟨⟨(R u71 Z332 71),Z6446,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1177,(R Z7294 u80 80),Z1177,Z1177⟩,(R Z2187 u110 110),(R Z4350 u115 115)⟩,⟨⟨Z487,(R Z6764 u80 80),Z487,Z487⟩,⟨Z1393,(R Z7596 u28 28),Z1393,Z1393⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4884 u115 115)⟩,⟨⟨(R u7 Z707 7),Z6864,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u65 Z1694 65),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z5497 u60 60) u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5652 u60 60) u124 124) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z774,Z6898,Z774,Z774⟩,(R Z1760 u100 100),Z3372⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z6134,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,Z7152,Z1051,Z1051⟩,(R u71 Z2019 71),Z3691⟩,⟨⟨Z387,Z6606,Z387,Z387⟩,⟨(R u57 Z1239 57),(R (R Z7401 u28 28) u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2295,(R (R Z4644 u60 60) u124 124)⟩,⟨⟨Z551,Z6795,Z551,Z551⟩,⟨(R (R Z1498 u94 94) u125 125),Z7705,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2849 u53 53) u56 56),(R (R Z5010 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5768 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z6941 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3425⟩,⟨⟨Z292,Z6262,Z292,Z292⟩,⟨Z1108,Z7222,Z1108,Z1108⟩,(R u120 Z2059 120),Z3895⟩,⟨⟨(R u65 Z431 65),Z6720,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z7446 u28 28) u80 80),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2411,Z4769⟩,⟨⟨Z628,(R Z6819 u28 28),Z628,Z628⟩,⟨Z1582,Z7769,Z1582,Z1582⟩,(R u57 Z2941 57),(R (R Z5245 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5962,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z915 u114 114),Z7046,(R Z915 u114 114),(R Z915 u114 114)⟩,Z1924,Z3500⟩,⟨⟨(R u71 Z319 71),Z6370,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),Z7265,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 (R u107 Z2125 107) 121),Z4058⟩,⟨⟨Z472,Z6742,Z472,Z472⟩,⟨Z1369,Z7549,Z1369,Z1369⟩,(R u108 Z2486 108),(R (R Z4836 u60 60) u124 124)⟩,⟨⟨Z663,(R Z6845 u28 28),Z663,Z663⟩,Z1637,(R u126 (R u121 Z2997 121) 126),(R (R Z5395 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6038,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z7090,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u7 Z1981 7),Z3613⟩,⟨⟨(R u7 Z336 7),Z6510,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),Z7312,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u108 (R u107 Z2220 107) 108),(R (R Z4416 u60 60) u124 124)⟩,⟨⟨Z491,Z6772,Z491,Z491⟩,⟨(R u84 Z1428 84),Z7612,(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2632,(R (R (R Z4896 u60 60) u115 115) u124 124)⟩,⟨⟨(R u7 Z716 7),Z6875,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u65 Z1701 65),(R u126 (R u120 Z3305 120) 126),(R (R (R Z5530 u60 60) u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5691 u60 60) u100 100) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z780,Z6912,Z780,Z780⟩,Z1765,Z3380⟩,⟨⟨Z267,Z6150,Z267,Z267⟩,⟨(R u117 Z1064 117),Z7158,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2024,Z3753⟩,⟨⟨(R u1 Z396 1),Z6630,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),(R Z7406 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z4668 u60 60) u124 124)⟩,⟨⟨(R u108 Z581 108),Z6800,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1555,(R Z7733 u28 28),Z1555,Z1555⟩,(R u120 (R u116 Z2910 116) 120),(R Z5036 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5788 u60 60) u124 124) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z871,(R Z6992 u28 28),Z871,Z871⟩,(R Z1894 u53 53),Z3441⟩,⟨⟨Z296,(R Z6298 u80 80),Z296,Z296⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z7238 u28 28),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u120 Z2076 120),Z3947⟩,⟨⟨Z450,Z6725,Z450,Z450⟩,⟨Z1328,(R (R Z7452 u28 28) u80 80),Z1328,Z1328⟩,(R Z2427 u43 43),(R (R Z4797 u60 60) u124 124)⟩,⟨⟨Z635,Z6824,Z635,Z635⟩,⟨Z1600,Z7800,Z1600,Z1600⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5290 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5982,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z938 u20 20),(R Z7058 u28 28),(R Z938 u20 20),(R Z938 u20 20)⟩,Z1937,Z3506⟩,⟨⟨(R u71 Z324 71),Z6398,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),Z7273,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2145,(R (R Z4116 u60 60) u124 124)⟩,⟨⟨Z478,(R Z6749 u80 80),Z478,Z478⟩,⟨Z1375,Z7581,Z1375,Z1375⟩,Z2507,(R Z4842 u100 100)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z6850,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R (R Z1656 u80 80) u94 94),(R u57 Z3031 57),(R (R (R Z5417 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6062 u28 28),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z7102,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u7 Z1990 7),Z3642⟩,⟨⟨(R u7 Z340 7),(R Z6534 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1212 120),Z7332,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u108 (R u107 Z2224 107) 108),(R Z4470 u100 100)⟩,⟨⟨Z514,Z6778,Z514,Z514⟩,⟨(R Z1443 u124 124),(R Z7645 u28 28),(R Z1443 u124 124),(R Z1443 u124 124)⟩,(R u117 Z2757 117),(R (R Z4950 u60 60) u124 124)⟩,⟨⟨(R u7 Z723 7),Z6885,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1717,Z3319,(R (R (R Z5575 u60 60) u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z6925,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1788,Z3386⟩,⟨⟨Z271,(R Z6194 u28 28),Z271,Z271⟩,⟨Z1077,Z7181,Z1077,Z1077⟩,Z2041,Z3765⟩,⟨⟨(R u65 Z415 65),Z6654,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z7416 u80 80),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2344 u110 110) u125 125),(R (R (R Z4704 u60 60) u115 115) u124 124)⟩,⟨⟨(R u108 Z592 108),(R Z6808 u28 28),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1562,(R Z7742 u28 28),Z1562,Z1562⟩,(R u120 Z2914 120),(R (R (R Z5049 u60 60) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5841 u60 60) u114 114) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R Z6998 u28 28),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1899,Z3449⟩,⟨⟨(R u7 Z306 7),(R Z6322 u80 80),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z7247,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 Z2091 57),Z4006⟩,⟨⟨Z457,Z6731,Z457,Z457⟩,⟨(R Z1340 u94 94),(R Z7465 u80 80),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R Z2451 u127 127),Z4806⟩,⟨⟨Z647,Z6832,Z647,Z647⟩,(R Z1604 u127 127),(R u121 Z2953 121),(R (R (R Z5312 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5998,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),(R Z7069 u80 80),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1954,Z3524⟩,⟨⟨(R u71 Z328 71),Z6418,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),Z7282,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z4274⟩,⟨⟨Z483,Z6757,Z483,Z483⟩,⟨Z1389,(R Z7590 u28 28),Z1389,Z1389⟩,(R Z2530 u53 53),Z4860⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z6858,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,(R u1 Z1666 1),(R u126 Z3200 126),(R (R Z5462 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z6082,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z7122,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u7 Z1996 7),Z3649⟩,⟨⟨(R u7 Z344 7),(R Z6550 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z7357 u28 28),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,(R u107 Z2234 107),(R (R (R Z4508 u60 60) u100 100) u124 124)⟩,⟨⟨(R u107 Z526 107),(R (R Z6783 u28 28) u80 80),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7688 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4966⟩,⟨⟨(R u71 Z746 71),Z6889,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1726,Z3326,(R (R Z5606 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23209 ok23209)
