import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s35091 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375473) (lf 747678907909849108) (lf 90117)) (node (lf 7084274890716363292816) (lf 1008900884732313644) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 13490495683) (lf 8855337974269622157364) (lf 13490495683) (lf 13490495683)) (node (lf 15906676909) (lf 1130517865746268182) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155211) (lf 10201415687) (lf 855777398023864346) (lf 1155211)) (node (lf 15637815463) (lf 136349643374682) (lf 15637815463) (lf 15637815463)) (node (lf 114362766885004) (lf 1080963973644107830) (lf 114362766885004) (lf 114362766885004)) (node (lf 8121147495) (lf 1130514568956166192) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570207763) (lf 98965375500340) (lf 936839987864404006) (lf 5570207763)) (node (lf 12819226795) (lf 9150449837458353291292) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568553951382) (lf 8486529200181396406336) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244301) (lf 855766401699463176) (lf 3244301) (lf 3244301))) (node (node (lf 85772310036618) (lf 117654858416139) (lf 122052099637318) (lf 85772310036618)) (node (lf 12953510069) (lf 9150449846254446313516) (lf 12953510069) (lf 12953510069)) (node (lf 15369789603) (lf 8486529217773582450784) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 1044957168468213768) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3539321) (lf 999880487445512212) (lf 1597575)) (node (lf 15235080355) (lf 1080962876816883764) (lf 15235080355) (lf 15235080355)) (node (lf 47834058006599) (lf 1008905279691817012) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927727) (lf 138004279803930) (lf 7449927727) (lf 7449927727))) (node (node (lf 139271) (lf 85767946993675) (lf 747685504979615776) (lf 139271)) (node (lf 32438747488291) (lf 7084324429206577840156) (lf 32438747488291) (lf 32438747488291)) (node (lf 14966989007) (lf 1080973869248479290) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 138001863344196) (lf 2039929) (lf 2039929))) (node (node (lf 10268876947) (lf 109955995090955) (lf 127556100948016) (lf 10268876947)) (node (lf 91882494649641645491191824) (lf 85769021243420) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232909840411) (lf 9150548940839411433544) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 7674566185375712411656) (lf 3293463) (lf 3293463))) (node (node (lf 103914386186389) (lf 1026943869403299936) (lf 103914386186389) (lf 103914386186389)) (node (lf 172627285393450) (lf 1026915279752085548) (lf 172627285393450) (lf 172627285393450)) (node (lf 1892455) (lf 1117024657037197418) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 693631313126834188) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483200005) (lf 126452897726475) (lf 792716002487304214) (lf 2483200005)) (node (lf 125906229436579) (lf 125354526933050) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852101) (lf 1008906378532044854) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192074417) (lf 1130500274499485732) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1695883) (lf 963864887317676076) (lf 747687702794911780) (lf 1695883)) (node (lf 24741897609229) (lf 8412526031313100505116) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948553) (lf 1117015860944044090) (lf 16174948553) (lf 16174948553)) (node (lf 25636552814) (lf 1130534362313244752) (lf 25636552814) (lf 25636552814))) (node (node (lf 10256777044239291965446) (lf 963875882433953856) (lf 107764890927172) (lf 10256777044239291965446)) (node (lf 3557187603) (lf 9150666010240467468316) (lf 3557187603) (lf 3557187603)) (node (lf 123160269340878) (lf 9150666034429723279432) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260711) (lf 7231916385199915925512) (lf 3260711) (lf 3260711))) (node (node (lf 6375596059) (lf 1117018059967332363) (lf 6375596059) (lf 6375596059)) (node (lf 105015575691422) (lf 9150620983040286703660) (lf 105015575691422) (lf 105015575691422)) (node (lf 132506789404901) (lf 1130525561388253192) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178841) (lf 792710506137124876) (lf 3178841) (lf 3178841)))) (node (node (node (lf 581639) (lf 105563317919808) (lf 8191291199919214952470) (lf 581639)) (node (lf 10847144907794593103878) (lf 1035937875659374664) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 8412679167994082541622) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 1130525563401519142) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 1116987274916986924) (lf 1071946878650351652) (lf 3288604689)) (node (lf 8707709976289488486564) (lf 900805692213379100) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134419) (lf 8855337980866691924032) (lf 14430134419) (lf 14430134419)) (node (lf 3293443) (lf 5534689829625983565832) (lf 3293443) (lf 3293443))) (node (node (lf 10805780629) (lf 963880277192015883) (lf 130854635290712) (lf 10805780629)) (node (lf 12148170901) (lf 819749697295401004) (lf 12148170901) (lf 12148170901)) (node (lf 141302345490641) (lf 1035945569153761366) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326257) (lf 882780299661443080) (lf 3326257) (lf 3326257))) (node (node (lf 53330676293663) (lf 85772107989020) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197630113) (lf 1026919677798334516) (lf 141300197630113) (lf 141300197630113)) (node (lf 136905372803273) (lf 1130534357749841932) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391845) (lf 675621312663830548) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548871) (lf 3482023) (lf 7231916391796985692180) (lf 548871)) (node (lf 8265006124671624741008) (lf 1080958478770372652) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15369543875) (lf 8412679166894570913844) (lf 15369543875) (lf 15369543875)) (node (lf 7584211051) (lf 1130491477735243802) (lf 7584211051) (lf 7584211051))) (node (node (lf 1155085) (lf 131951596986480) (lf 1044931880908357658) (lf 1155085)) (node (lf 11879620745) (lf 1080987066072694880) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 963875879145439290) (lf 1695823) (lf 1695823)) (node (lf 974935) (lf 138004279984176) (lf 974935) (lf 974935))) (node (node (lf 10403094675) (lf 864791188308672523) (lf 855780697632538666) (lf 10403094675)) (node (lf 16040583343) (lf 8412616103305648078876) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348809) (lf 1035933474525855808) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244303) (lf 7674521149379438624776) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 123154362794074) (lf 130857453862982) (lf 18143888236557)) (node (lf 12953510041) (lf 8412616112101741101100) (lf 12953510041) (lf 12953510041)) (node (lf 1876069) (lf 9150621011627589025888) (lf 1876069) (lf 1876069)) (node (lf 3473729) (lf 6272559594774731063308) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335443) (lf 3359103) (lf 936830092259754004) (lf 1335443)) (node (lf 1351717) (lf 963870386016665654) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1026919678201331764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957436235982) (lf 1130496975696117792) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 385035) (lf 1035913683047514123) (lf 1044931881311010848) (lf 385035)) (node (lf 90068884478223274941366282) (lf 8264916049926136627228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 1026938369496236090) (lf 16040845519) (lf 16040845519)) (node (lf 25233924184) (lf 138002668585030) (lf 25233924184) (lf 25233924184))) (node (node (lf 10537345173) (lf 9328869434) (lf 909823886718713904) (lf 10537345173)) (node (lf 132503030849709) (lf 8486511165991677591580) (lf 132503030849709) (lf 132503030849709)) (node (lf 794653) (lf 1080973869248626760) (lf 794653) (lf 794653)) (node (lf 3244315) (lf 7231862342004387381256) (lf 3244315) (lf 3244315))) (node (node (lf 103914654638221) (lf 123154362876000) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559221) (lf 1116987273641672748) (lf 12953559221) (lf 12953559221)) (node (lf 65428391780391) (lf 1130488177992351752) (lf 65428391780391) (lf 65428391780391)) (node (lf 3244363) (lf 720652910891106316) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000343173) (lf 85772108652572) (lf 999903580947988502) (lf 10000343173)) (node (lf 12148056197) (lf 136349643374650) (lf 12148056197) (lf 12148056197)) (node (lf 12101460473106039095364) (lf 7379562420672666271798) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 132507057660081) (lf 1130514568150859812) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433759) (lf 1008900880973791239) (lf 855780697229885476) (lf 1433759)) (node (lf 1351104630041640972) (lf 819740897981153308) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132506252353737) (lf 1117018059967332410) (lf 132506252353737) (lf 132506252353737)) (node (lf 17248952545) (lf 1130534363252768862) (lf 17248952545) (lf 17248952545))) (node (node (lf 118209782210711) (lf 1008911876090232843) (lf 122058542137414) (lf 118209782210711)) (node (lf 12148170915) (lf 7896017206044386557996) (lf 12148170915) (lf 12148170915)) (node (lf 1008928926440472734) (lf 117654858448982) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244331) (lf 8191147077034557440008) (lf 3244331) (lf 3244331))) (node (node (lf 12819112095) (lf 1117019159478976523) (lf 12819112095) (lf 12819112095)) (node (lf 21475368992) (lf 7896026217641687826484) (lf 21475368992) (lf 21475368992)) (node (lf 136905372803303) (lf 1130488178260787212) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490139) (lf 127556100653068) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 109961363914763) (lf 1071984264730230806) (lf 1122313)) (node (lf 12282290339) (lf 117657945456726) (lf 12282290339) (lf 12282290339)) (node (lf 113263322349706) (lf 1008906378532306998) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023651) (lf 138001461362730) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 900818890580885556) (lf 104464745431078) (lf 10805715085)) (node (lf 8707709976289488437388) (lf 1026906483658801180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14094467220) (lf 8486466149786613104704) (lf 14094467220) (lf 14094467220)) (node (lf 3416479) (lf 6493920521460625080328) (lf 3416479) (lf 3416479))) (node (node (lf 1269787) (lf 1035937872303685643) (lf 999906875724578884) (lf 1269787)) (node (lf 1499191) (lf 1008900880973905964) (lf 1499191) (lf 1499191)) (node (lf 140752589668560) (lf 123152416637018) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473717) (lf 936823494653034504) (lf 3473717) (lf 3473717))) (node (node (lf 10625612834976808796176) (lf 1008892088639291420) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033730115) (lf 7896071253637961613364) (lf 5033730115) (lf 5033730115)) (node (lf 9150666052579048063176) (lf 1130525562193559572) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359079) (lf 855768601528057876) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539315) (lf 104463537324052) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 864790094702706740) (lf 2885984291) (lf 2885984291)) (node (lf 15369576645) (lf 9150548929844295155764) (lf 15369576645) (lf 15369576645)) (node (lf 7584211023) (lf 1130500273828397082) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293082253) (lf 810733703893778460) (lf 882790194058133530) (lf 95118293082253)) (node (lf 1450121) (lf 1117018062114979940) (lf 1450121) (lf 1450121)) (node (lf 7449747535) (lf 105560230330426) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 138002266832970) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 100061598367755) (lf 999903582290165802) (lf 12013723795)) (node (lf 62126769446959) (lf 963856088204754972) (lf 62126769446959) (lf 62126769446959)) (node (lf 1549304248956297302) (lf 1116998268758081600) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3178773) (lf 5903651732698609958920) (lf 3178773) (lf 3178773))) (node (node (lf 1946378253) (lf 126453166162010) (lf 127557308186704) (lf 1946378253)) (node (lf 16711606425) (lf 9150485875051465343020) (lf 16711606425) (lf 16711606425)) (node (lf 195719848296484) (lf 8855473108646722584676) (lf 195719848296484) (lf 195719848296484)) (node (lf 3227973) (lf 666609715362562060) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 3473791) (lf 693636810684973078) (lf 1089541)) (node (lf 55528894275589) (lf 1035927980054724662) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 8855473082258443518004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080995317645164718) (lf 137999447277600) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81605370723245044590002182) (lf 1116978477548142599) (lf 127556100816928) (lf 81605370723245044590002182)) (node (lf 783720904639398026) (lf 9150359765465805717532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192783) (lf 126450683035706) (lf 62128917192783) (lf 62128917192783)) (node (lf 2105595) (lf 1130517869235929162) (lf 2105595) (lf 2105595))) (node (node (lf 12147990677) (lf 126450682773515) (lf 127555160555568) (lf 12147990677)) (node (lf 106114751766673) (lf 1026906484061798428) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510338139) (lf 9150593976835685220424) (lf 6510338139) (lf 6510338139)) (node (lf 3244321) (lf 6272640657369000624136) (lf 3244321) (lf 3244321))) (node (node (lf 846764701413228684) (lf 1117015861950873696) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685058205) (lf 8855446056262632734764) (lf 12685058205) (lf 12685058205)) (node (lf 13208400242012121219110) (lf 1130496974085505032) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178833) (lf 738667310608580620) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 98966247473159) (lf 909809593067552790) (lf 13221601413)) (node (lf 125906229502117) (lf 1008911879848591424) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035269) (lf 9150449851752004452406) (lf 128107132035269) (lf 128107132035269)) (node (lf 9445818464107210014928) (lf 1130496976098770982) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1187857) (lf 1035922479140667403) (lf 127556100849700) (lf 1187857)) (node (lf 130304007577771) (lf 819740900128636956) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107619411) (lf 131948912394298) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 5903588682303826657288) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551489900678) (lf 105562176831552) (lf 999910180702109770) (lf 7896026205551489900678)) (node (lf 819754100241744018) (lf 810742498040643628) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6510338129) (lf 8486511197877514797142) (lf 6510338129) (lf 6510338129)) (node (lf 3440941) (lf 936853185225162760) (lf 3440941) (lf 3440941))) (node (node (lf 14966579355) (lf 136347495776267) (lf 14966579355) (lf 14966579355)) (node (lf 12953575585) (lf 819754095341912116) (lf 12953575585) (lf 12953575585)) (node (lf 16712016103) (lf 1130496974353940492) (lf 16712016103) (lf 16712016103)) (node (lf 3211615) (lf 76971720097804) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1188989885118226438) (lf 10201686106) (lf 720660607472500762) (lf 1188989885118226438)) (node (lf 15503646887) (lf 117657945587798) (lf 15503646887) (lf 15503646887)) (node (lf 15906463941) (lf 1116992771199811638) (lf 15906463941) (lf 15906463941)) (node (lf 2056403) (lf 1130517867088445482) (lf 2056403) (lf 2056403))) (node (node (lf 11879456905) (lf 1008905279020367879) (lf 882796792335859750) (lf 11879456905)) (node (lf 7449485359) (lf 1116978477548388380) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 1008911876090445888) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 7674512142180183867400) (lf 3383707) (lf 3383707))) (node (node (lf 50029725442067) (lf 1117002668079775816) (lf 1044949475913236548) (lf 50029725442067)) (node (lf 1396180759362289686) (lf 1080958476085575724) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 140752589553824) (lf 1080989262411497562) (lf 140752589553824) (lf 140752589553824)) (node (lf 3424567) (lf 909801897425715208) (lf 3424567) (lf 3424567))) (node (node (lf 106113677910173) (lf 1116978479696379932) (lf 106113677910173) (lf 106113677910173)) (node (lf 6644359235) (lf 864790091615698996) (lf 6644359235) (lf 6644359235)) (node (lf 1630363545429098538) (lf 1130493676490096662) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359083) (lf 855771900062990356) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 8781532965983954173972) (lf 1335429)) (node (lf 12013838499) (lf 1008905282778824756) (lf 12013838499) (lf 12013838499)) (node (lf 1613957) (lf 1080962874132348980) (lf 1613957) (lf 1613957)) (node (lf 61030076833839) (lf 1130514567479771162) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11610988677) (lf 85765799510027) (lf 127553684307994) (lf 11610988677)) (node (lf 1400875) (lf 136349643374698) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 1008916274136809530) (lf 6375989319) (lf 6375989319)) (node (lf 16577781975) (lf 16846225598) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 1116992772206690358) (lf 127554757902378) (lf 1220629)) (node (lf 62126769446929) (lf 963856089278496796) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107586635) (lf 8412679177889687191624) (lf 6107586635) (lf 6107586635)) (node (lf 3162391) (lf 1044919785072312328) (lf 3162391) (lf 3162391))) (node (node (lf 1946329101) (lf 136348502523994) (lf 130857453863000) (lf 1946329101)) (node (lf 1581209) (lf 8486466138791496826924) (lf 1581209) (lf 1581209)) (node (lf 1062977070778040516) (lf 9150666049822886068324) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3211591) (lf 6051225687487578062860) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 94567060045835) (lf 738672806958759958) (lf 4630585349)) (node (lf 11611185315) (lf 109961363914810) (lf 11611185315) (lf 11611185315)) (node (lf 40136939708425) (lf 9150666023434607001652) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317723713616) (lf 138004279853088) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1433745) (lf 819749699241558060) (lf 127554086813728) (lf 1433745)) (node (lf 95668988559498) (lf 7379508363183486566428) (lf 95668988559498) (lf 95668988559498)) (node (lf 101553901350691461298454544) (lf 1026943867054456890) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2105533) (lf 1130534361910591562) (lf 2105533) (lf 2105533))) (node (node (lf 47832447049751) (lf 131948912001035) (lf 127555160703024) (lf 47832447049751)) (node (lf 8855301943827497320592) (lf 8855473069064303984668) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376087631) (lf 1035937872572366920) (lf 6376087631) (lf 6376087631)) (node (lf 3309861) (lf 1044926382142177288) (lf 3309861) (lf 3309861))) (node (node (lf 2214846491) (lf 1080989263955099748) (lf 2214846491) (lf 2214846491)) (node (lf 105565935550638) (lf 8855464070661142249516) (lf 105565935550638) (lf 105565935550638)) (node (lf 1071984270166999206) (lf 137997836664840) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3162451) (lf 765688907164893196) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1105927) (lf 100065759117323) (lf 127553415725078) (lf 1105927)) (node (lf 1368103) (lf 963880281621315656) (lf 1368103) (lf 1368103)) (node (lf 114362699776136) (lf 8412616117599299239990) (lf 114362699776136) (lf 114362699776136)) (node (lf 9445818464106941382832) (lf 137999849930790) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5435957261) (lf 1080958477629521964) (lf 127554355249188) (lf 5435957261)) (node (lf 103915728511117) (lf 819740901202378780) (lf 103915728511117) (lf 103915728511117)) (node (lf 1761491) (lf 900825484630753344) (lf 1761491) (lf 1761491)) (node (lf 3227907) (lf 630578719320277000) (lf 3227907) (lf 3227907))) (node (node (lf 10268893333) (lf 1116998269764829248) (lf 127557309022288) (lf 10268893333)) (node (lf 169328347856916) (lf 7379517379178834346028) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332689952801) (lf 8486529212276024311894) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 1071961174046523400) (lf 3211569) (lf 3211569))) (node (node (lf 8191210140627843104918) (lf 1117024658312331376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 900818886352912436) (lf 106115557105825) (lf 106115557105825)) (node (lf 16175145189) (lf 1130514566540247052) (lf 16175145189) (lf 16175145189)) (node (lf 3490145) (lf 936825694213242892) (lf 3490145) (lf 3490145)))) (node (node (node (lf 106507) (lf 125354527219812) (lf 738675005982015514) (lf 106507)) (node (lf 1368229) (lf 125354526933082) (lf 1368229) (lf 1368229)) (node (lf 14027366541) (lf 1026920777712959542) (lf 14027366541) (lf 14027366541)) (node (lf 1728691) (lf 1130534359763107882) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 1035926877187244043) (lf 999890383050162214) (lf 14027202705)) (node (lf 11879702699) (lf 8265006121918684200988) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 8412724209487914467392) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 5682272789415183171592) (lf 3260681) (lf 3260681))) (node (node (lf 85231410240267290920763402) (lf 1026938371845161046) (lf 127556905418822) (lf 85231410240267290920763402)) (node (lf 16577388711) (lf 8265006130714777223212) (lf 16577388711) (lf 16577388711)) (node (lf 6778806339) (lf 1117019159478976602) (lf 6778806339) (lf 6778806339)) (node (lf 3440955) (lf 1044949471886704648) (lf 3440955) (lf 3440955))) (node (node (lf 106113677893777) (lf 864785696656195628) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161584323) (lf 8265042163909842763828) (lf 14161584323) (lf 14161584323)) (node (lf 16175177957) (lf 138001461198870) (lf 16175177957) (lf 16175177957)) (node (lf 3539307) (lf 6494001592850987663380) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 8781397857995132813332) (lf 155653)) (node (lf 8264866511433774596240) (lf 1026915283241828396) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125907571876035) (lf 9150485879449511854132) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941677) (lf 1130525562327777302) (lf 1941677) (lf 1941677))) (node (node (lf 1269899) (lf 10201653354) (lf 765696603746287642) (lf 1269899)) (node (lf 1368201) (lf 1026943870544150624) (lf 1368201) (lf 1368201)) (node (lf 129756332376204) (lf 1116992771199942710) (lf 129756332376204) (lf 129756332376204)) (node (lf 8121147479) (lf 1130517867491098672) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 1080962875676033076) (lf 999890383050309670) (lf 1812127763)) (node (lf 16040452267) (lf 7896107269240841109532) (lf 16040452267) (lf 16040452267)) (node (lf 135254360342678) (lf 1026926275271098432) (lf 135254360342678) (lf 135254360342678)) (node (lf 3293453) (lf 7231799291609604079624) (lf 3293453) (lf 3293453))) (node (node (lf 86871821664394) (lf 1080981567373705302) (lf 15569977414) (lf 86871821664394)) (node (lf 1499317) (lf 7896107278036934131756) (lf 1499317) (lf 1499317)) (node (lf 15504007363) (lf 1026943867457142880) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 5534689831825006821388) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204363) (lf 3187075) (lf 127553281507348) (lf 1204363)) (node (lf 12013887651) (lf 1116991673835913268) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 8855446060660679245876) (lf 56630151028807) (lf 56630151028807)) (node (lf 110620845065368920025317422) (lf 1130534358689366042) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253969) (lf 85771235835932) (lf 855777398426517536) (lf 253969)) (node (lf 58827831894059) (lf 7379472334386467536924) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 1117002666804314170) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161176) (lf 1130525565414785092) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10537312403) (lf 117656804573242) (lf 1071961176730878000) (lf 10537312403)) (node (lf 11216124835161333678096) (lf 1080949679992815644) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12765570287405265141786) (lf 1008916274136957000) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326231) (lf 720650713075810312) (lf 3326231) (lf 3326231))) (node (node (lf 103914386186381) (lf 1026943867054456843) (lf 103914386186381) (lf 103914386186381)) (node (lf 172627285393434) (lf 1035922479141044268) (lf 172627285393434) (lf 172627285393434)) (node (lf 61029808365639) (lf 1130480481410842632) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457353) (lf 693631314334793740) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630683653) (lf 131950455947275) (lf 792716003695263766) (lf 4630683653)) (node (lf 12148121765) (lf 126454038577210) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 1026920777309962294) (lf 44535120437257) (lf 44535120437257)) (node (lf 141303419363537) (lf 138001461313572) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1302663) (lf 963864884028997643) (lf 747687704002871332) (lf 1302663)) (node (lf 26941055082509) (lf 810733701947621404) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079633) (lf 1035953265466703930) (lf 16175079633) (lf 16175079633)) (node (lf 25636552798) (lf 138003608223832) (lf 25636552798) (lf 25636552798))) (node (node (lf 84023517546408279781031942) (lf 963875882702389312) (lf 127556503715908) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 6715425585324827770924) (lf 3959873587) (lf 3959873587)) (node (lf 1008928926440472734) (lf 1008923970718351446) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309863) (lf 792708305905909768) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 126450951569419) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 1080958476085968940) (lf 1581121) (lf 1581121)) (node (lf 136904835916005) (lf 138004279656456) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391835) (lf 1044931879968833548) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 105563317338123) (lf 999881586957287446) (lf 1122439)) (node (lf 10847144912192639614982) (lf 109961364193352) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175256455500754599946) (lf 8486466144289054965814) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 138004279902246) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 819754091852234763) (lf 765703200816054310) (lf 5436088337)) (node (lf 8707655931444491223180) (lf 963856087936090140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14161584277) (lf 9150485886046581620800) (lf 14161584277) (lf 14161584277)) (node (lf 3318163) (lf 5903624711100845686792) (lf 3318163) (lf 3318163))) (node (node (lf 10268876937) (lf 1008916276754251848) (lf 130857454518382) (lf 10268876937)) (node (lf 12685058197) (lf 864785690750566444) (lf 12685058197) (lf 12685058197)) (node (lf 123710025113761) (lf 9150621006130030886998) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375413) (lf 8191237149027105013768) (lf 3375413) (lf 3375413))) (node (node (lf 35736342732817) (lf 900805697582202908) (lf 35736342732817) (lf 35736342732817)) (node (lf 9445602264933595480224) (lf 98963160514612) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16712081641) (lf 1130488178797658132) (lf 16712081641) (lf 16712081641)) (node (lf 3424613) (lf 675621313871790100) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 792714902975676436) (lf 286739)) (node (lf 8265006124671490523280) (lf 1116987275789402156) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1646789) (lf 8486466143189543338036) (lf 1646789) (lf 1646789)) (node (lf 62129856929871) (lf 1130493676758532122) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 80999653353768227677749252) (lf 131951596797963) (lf 909831588668850202) (lf 80999653353768227677749252)) (node (lf 1351817) (lf 1117015863091724384) (lf 1351817) (lf 1351817)) (node (lf 5436465227) (lf 105559156588602) (lf 5436465227) (lf 5436465227)) (node (lf 974903) (lf 1130534360165761072) (lf 974903) (lf 974903))) (node (node (lf 12013707411) (lf 900819990092513334) (lf 104465013719082) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 900805694495195164) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769431) (lf 8855473088855513284672) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260687) (lf 675614716802023432) (lf 3260687) (lf 3260687))) (node (node (lf 2214830107) (lf 123151745499147) (lf 999910174259609674) (lf 2214830107)) (node (lf 16711688375) (lf 8486403088396713525292) (lf 16711688375) (lf 16711688375)) (node (lf 195719848542276) (lf 1117015860944126048) (lf 195719848542276) (lf 195719848542276)) (node (lf 3522881) (lf 6493920523659648335884) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3383707) (lf 999880487445659668) (lf 1597587)) (node (lf 55528894275619) (lf 100065759412278) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 8855464075059188760628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957436235950) (lf 1130500274231050272) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 253959) (lf 85769020735499) (lf 104464342630432) (lf 253959)) (node (lf 90068884532267570048622602) (lf 8486276978811053899804) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712209) (lf 1035945568885194810) (lf 1712209) (lf 1712209)) (node (lf 16712130793) (lf 138003608223814) (lf 16712130793) (lf 16712130793))) (node (node (lf 10268876933) (lf 123154362794042) (lf 936845484885590064) (lf 10268876933)) (node (lf 12953460909) (lf 1008892085552283676) (lf 12953460909) (lf 12953460909)) (node (lf 191321466421276) (lf 1117002666804461640) (lf 191321466421276) (lf 191321466421276)) (node (lf 3277083) (lf 738665110377365512) (lf 3277083) (lf 3277083))) (node (node (lf 103914386137229) (lf 123152416636939) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 8412724198492798189612) (lf 12953559213) (lf 12953559213)) (node (lf 61029808136231) (lf 1130491476527284232) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260747) (lf 720652912099065868) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221568645) (lf 94568201642028) (lf 127556100734998) (lf 13221568645)) (node (lf 15369412773) (lf 900825488791502912) (lf 15369412773) (lf 15369412773)) (node (lf 12101424440460528091144) (lf 8265006136212335362102) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 141303419314385) (lf 1130517866685792292) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1695903) (lf 1008900883591462956) (lf 792723699068698660) (lf 1695903)) (node (lf 1351106279510409228) (lf 7084369465202851627036) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 132506252353681) (lf 126450951569466) (lf 132506252353681) (lf 132506252353681)) (node (lf 17248952513) (lf 5460866824533992112136) (lf 17248952513) (lf 17248952513))) (node (node (lf 6715326495144419672198) (lf 1026926277217255488) (lf 15570812998) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 810742496966901804) (lf 12148170899) (lf 12148170899)) (node (lf 122609909481630) (lf 1080981565830021206) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260715) (lf 1044931879700398088) (lf 3260715) (lf 3260715))) (node (node (lf 14966595743) (lf 1117019160754192486) (lf 14966595743) (lf 14966595743)) (node (lf 175926222913568) (lf 819754094268170292) (lf 175926222913568) (lf 175926222913568)) (node (lf 132506789404873) (lf 1130491476795719692) (lf 132506789404873) (lf 132506789404873)) (node (lf 3539291) (lf 882782497476739084) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1188959098322862084) (lf 109961364463688) (lf 6125039693076896153626) (lf 1188959098322862084)) (node (lf 15503515811) (lf 1008923974476496982) (lf 15503515811) (lf 15503515811)) (node (lf 14027415749) (lf 1026920777310224438) (lf 14027415749) (lf 14027415749)) (node (lf 2023635) (lf 1130511270018580522) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 963869285364187188) (lf 127556100866086) (lf 11879456909)) (node (lf 1433647) (lf 1035913683047759900) (lf 1433647) (lf 1433647)) (node (lf 14094467220) (lf 963875880487796800) (lf 14094467220) (lf 14094467220)) (node (lf 3449251) (lf 855765302187819016) (lf 3449251) (lf 3449251))) (node (node (lf 32437673631771) (lf 109960223342664) (lf 127556502732868) (lf 32437673631771)) (node (lf 30239992635415) (lf 1026915279751823404) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709957996704) (lf 1080987063388209242) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522869) (lf 74772696842248) (lf 3522869) (lf 3522869))) (node (node (lf 10625756950164884652048) (lf 1026906487148806172) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5570601027) (lf 864790090541957172) (lf 5570601027) (lf 5570601027)) (node (lf 61030076801067) (lf 1130534358286712852) (lf 61030076801067) (lf 61030076801067)) (node (lf 3408231) (lf 693635711173345300) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 909831588266197012) (lf 1106053)) (node (lf 2886000675) (lf 900818891721736244) (lf 2886000675) (lf 2886000675)) (node (lf 13490495621) (lf 1008905279020679220) (lf 13490495621) (lf 13490495621)) (node (lf 7584210991) (lf 138001461231642) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537279629) (lf 810733698323546123) (lf 909811792090808346) (lf 10537279629)) (node (lf 1908913) (lf 126454038610022) (lf 1908913) (lf 1908913)) (node (lf 5302214727) (lf 1116998268757737530) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 138002669486160) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 1008906381149601846) (lf 127556100898858) (lf 14161207443)) (node (lf 35737416605713) (lf 8265105201110486532124) (lf 35737416605713) (lf 35737416605713)) (node (lf 6376087635) (lf 9150666030031676768320) (lf 6376087635) (lf 6376087635)) (node (lf 3195157) (lf 693629114103578632) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 7114276871) (lf 1071971067906162768) (lf 18143888187405)) (node (lf 1581237) (lf 963864884297777196) (lf 1581237) (lf 1581237)) (node (lf 128108474425541) (lf 9150621013826612281444) (lf 128108474425541) (lf 128108474425541)) (node (lf 3293509) (lf 666609716570521612) (lf 3293509) (lf 3293509)))) (node (node (node (lf 872488965) (lf 3506559) (lf 693636811892932630) (lf 872488965)) (node (lf 10773132750418740527108) (lf 100065759543350) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646665) (lf 9150620987438333214772) (lf 1646665) (lf 1646665)) (node (lf 131407076245678) (lf 1130514567882424352) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187979) (lf 1116978478555529244) (lf 882793492593016864) (lf 1187979)) (node (lf 783720904639398026) (lf 6715425576528734748700) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192777) (lf 7114276922) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056429) (lf 138002265997386) (lf 2056429) (lf 2056429))) (node (node (lf 12147925125) (lf 7114014727) (lf 909823887658270768) (lf 12147925125)) (node (lf 132504104607917) (lf 8855464061865049227292) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510338135) (lf 1026930673317609544) (lf 6510338135) (lf 6510338135)) (node (lf 3277089) (lf 7231871349203642138632) (lf 3277089) (lf 3277089))) (node (node (lf 846763051944411276) (lf 1117015860944044043) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 9150593961442522431532) (lf 12684992669) (lf 12684992669)) (node (lf 131407277777063) (lf 1130500272620437512) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211601) (lf 6272640659568023879692) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 98966248153140) (lf 936831191234428950) (lf 11074183301)) (node (lf 125905692565637) (lf 1026926278358106176) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455598217) (lf 7896107283534492270646) (lf 114912455598217) (lf 114912455598217)) (node (lf 9445818464107210014896) (lf 1130500274633703462) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1140957193) (lf 94567060553772) (lf 1071961175925571620) (lf 1140957193)) (node (lf 95119232770189) (lf 8264961085922410414108) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151171) (lf 136347495776314) (lf 5839151171) (lf 5839151171)) (node (lf 3187075) (lf 6051162634893771505672) (lf 3187075) (lf 3187075))) (node (node (lf 7896026205551422750854) (lf 105560230330379) (lf 127556906369098) (lf 7896026205551422750854)) (node (lf 1482805) (lf 8855247897879028072492) (lf 1482805) (lf 1482805)) (node (lf 6510338081) (lf 1008923971389489238) (lf 6510338081) (lf 6510338081)) (node (lf 3457325) (lf 104462732165128) (lf 3457325) (lf 3457325))) (node (node (lf 12819095703) (lf 136348770959466) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 8855256909476329340980) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638257865) (lf 1130500272888872972) (lf 15638257865) (lf 15638257865)) (node (lf 3277151) (lf 999876089399001100) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13490004101) (lf 123155503964256) (lf 720660608680460314) (lf 13490004101)) (node (lf 127005875298467) (lf 1080981568514555990) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624713357) (lf 8412724203990356328502) (lf 13624713357) (lf 13624713357)) (node (lf 2056371) (lf 138000118513706) (lf 2056371) (lf 2056371))) (node (node (lf 14026940553) (lf 1008905281637974068) (lf 909818389160575014) (lf 14026940553)) (node (lf 3154468903) (lf 7379562406379015110684) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 1026926274868363328) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 666607517547266056) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 117656804606038) (lf 999906875724726340) (lf 50031738724379)) (node (lf 11437512780695877238806) (lf 1116987273641410604) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1859683) (lf 1117018059967332442) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 1044946173351772168) (lf 3522871) (lf 3522871))) (node (node (lf 123705863954589) (lf 810742501127651372) (lf 123705863954589) (lf 123705863954589)) (node (lf 5570650179) (lf 9150449850652492824628) (lf 5570650179) (lf 5570650179)) (node (lf 1630363545428901930) (lf 1130494776001740822) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3391851) (lf 720657308937617428) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 909808493555925012) (lf 1597573)) (node (lf 15235063971) (lf 1026919681288339508) (lf 15235063971) (lf 15235063971)) (node (lf 15369543813) (lf 1116991671688183860) (lf 15369543813) (lf 15369543813)) (node (lf 7449960527) (lf 1130517866014703642) (lf 7449960527) (lf 7449960527))) (node (node (lf 11611119757) (lf 864776894657298443) (lf 738678304516898848) (lf 11611119757)) (node (lf 32438747504683) (lf 1117024659184746608) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731143) (lf 1026930672914726970) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 138004682752110) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004465171) (lf 1116992771199516683) (lf 1071950177185087530) (lf 29139004465171)) (node (lf 11215908654132681342992) (lf 9150548916650155622428) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586587) (lf 8486466154184659615816) (lf 6107586587) (lf 6107586587)) (node (lf 3211543) (lf 6051252706886319079432) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397525) (lf 136347495645195) (lf 88521223397525) (lf 88521223397525)) (node (lf 2040001) (lf 963864885371519020) (lf 2040001) (lf 2040001)) (node (lf 1062977070778040484) (lf 1080990361923174502) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227975) (lf 6272586616372495335436) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 109960223064075) (lf 738672808166719510) (lf 1409392645)) (node (lf 12148056227) (lf 117657945423930) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852103) (lf 900819985864540214) (lf 48933703852103) (lf 48933703852103)) (node (lf 202317723713584) (lf 1130534359092019232) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695889) (lf 819749693805658123) (lf 936836689329520672) (lf 1695889)) (node (lf 1417261) (lf 7896017197248293535772) (lf 1417261) (lf 1417261)) (node (lf 15101206735) (lf 1035951066443415610) (lf 15101206735) (lf 15101206735)) (node (lf 1941693) (lf 138002668650576) (lf 1941693) (lf 1941693))) (node (node (lf 10256632915856606773254) (lf 136347495383051) (lf 1071953475720118320) (lf 10256632915856606773254)) (node (lf 1466419) (lf 9150620974244193681436) (lf 1466419) (lf 1466419)) (node (lf 105784551419033653416149022) (lf 8855473093253559795784) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162407) (lf 855777396815904776) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 1080989262411497483) (lf 2214846487) (lf 2214846487)) (node (lf 105565935550622) (lf 9150611975841031946284) (lf 105565935550622) (lf 105565935550622)) (node (lf 1108013067185963174) (lf 1130514566271811592) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3277139) (lf 7453250294686092181516) (lf 3277139) (lf 3277139)))) (node (node (node (lf 73735) (lf 10201653306) (lf 1071939182068809750) (lf 73735)) (node (lf 30239724199971) (lf 109961364062280) (lf 30239724199971) (lf 30239724199971)) (node (lf 1044949476249731208) (lf 8486403093894271664182) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9445818463007429755056) (lf 1130514568285077542) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2214731785) (lf 1080958476085461003) (lf 936838888352776228) (lf 2214731785)) (node (lf 103915460010125) (lf 8855256896282189807644) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728707) (lf 8265042170506912530496) (lf 1728707) (lf 1728707)) (node (lf 3252619) (lf 7453115184498247565320) (lf 3252619) (lf 3252619))) (node (node (lf 88520954929289) (lf 1116998268757737483) (lf 1071971073275052112) (lf 88520954929289)) (node (lf 1387137825643986964) (lf 7896026213243641315372) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510223393) (lf 1026938369899003990) (lf 6510223393) (lf 6510223393)) (node (lf 3244337) (lf 882780298453483528) (lf 3244337) (lf 3244337))) (node (node (lf 1318945) (lf 774704908015599644) (lf 1318945) (lf 1318945)) (node (lf 12953460897) (lf 963869282075623476) (lf 12953460897) (lf 12953460897)) (node (lf 136904835899593) (lf 1130517865075179532) (lf 136904835899593) (lf 136904835899593)) (node (lf 3514795) (lf 999876089399148556) (lf 3514795) (lf 3514795)))) (node (node (node (lf 221195) (lf 125354526933003) (lf 747682205236772890) (lf 221195)) (node (lf 11208532105) (lf 126454038577242) (lf 11208532105) (lf 11208532105)) (node (lf 15906513037) (lf 8855464076158700388406) (lf 15906513037) (lf 15906513037)) (node (lf 1126035161941164210) (lf 138001461411888) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1204243) (lf 98963160465415) (lf 127554489466918) (lf 1204243)) (node (lf 12819243183) (lf 8412580074508629049372) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151174) (lf 8486511185782886891584) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293449) (lf 5903633718300100444168) (lf 3293449) (lf 3293449))) (node (node (lf 85232590831888008332066826) (lf 1035945568885194759) (lf 114355115524166) (lf 85232590831888008332066826)) (node (lf 16577388695) (lf 8412580083304722071596) (lf 16577388695) (lf 16577388695)) (node (lf 7181492323) (lf 131948912394330) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 999873890375893000) (lf 3473723) (lf 3473723))) (node (node (lf 123705863938193) (lf 900814493675225132) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235326147) (lf 8412616116499787612212) (lf 15235326147) (lf 15235326147)) (node (lf 1974509) (lf 1130511268676403222) (lf 1974509) (lf 1974509)) (node (lf 3244399) (lf 7231871355800711905300) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 7231889370199221420052) (lf 286725)) (node (lf 8265006124671624773784) (lf 1035922482496585772) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1614019) (lf 963869282344288308) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 138004279771158) (lf 1957999) (lf 1957999))) (node (node (lf 1400971) (lf 10201415691) (lf 792718201510559770) (lf 1400971)) (node (lf 1908903) (lf 1035951069798908000) (lf 1908903) (lf 1908903)) (node (lf 129755929673868) (lf 9150666024534118629430) (lf 129755929673868) (lf 129755929673868)) (node (lf 8121147447) (lf 138000521166896) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570224147) (lf 1116991672695062580) (lf 127554489614374) (lf 5570224147)) (node (lf 12819226791) (lf 900805693421453340) (lf 12819226791) (lf 12819226791)) (node (lf 135254830145686) (lf 8855464081656258527296) (lf 135254830145686) (lf 135254830145686)) (node (lf 3162383) (lf 675614715594063880) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 1117010364392734806) (lf 130849266401350) (lf 1286173)) (node (lf 12282405017) (lf 900814489514475564) (lf 12282405017) (lf 12282405017)) (node (lf 15504007331) (lf 8855464099248444571744) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 5903624713299868942348) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3219847) (lf 1071938082557181972) (lf 1335435)) (node (lf 15235113123) (lf 100065759150134) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 9150593965840568942644) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192058063) (lf 1130493677161185312) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647185) (lf 1008892084880637963) (lf 792721500045443104) (lf 647185)) (node (lf 58827831861283) (lf 7895981168451274506268) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966972619) (lf 117653784674362) (lf 14966972619) (lf 14966972619)) (node (lf 25233924214) (lf 1130534361507938372) (lf 25233924214) (lf 25233924214))) (node (node (lf 12147925139) (lf 117653516009483) (lf 882802288686039088) (lf 12147925139)) (node (lf 11216124835161333661712) (lf 1116978477548650524) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 794715) (lf 1026930672914874440) (lf 794715) (lf 794715)) (node (lf 3162395) (lf 1044923083607244808) (lf 3162395) (lf 3162395))) (node (node (lf 88521223348365) (lf 1035951068658057312) (lf 88521223348365) (lf 88521223348365)) (node (lf 172627285327898) (lf 94565114265644) (lf 172627285327898) (lf 172627285327898)) (node (lf 61029808365607) (lf 1130484879457419272) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490121) (lf 6272613637970259607564) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630814725) (lf 136348502523915) (lf 104463671541782) (lf 4630814725)) (node (lf 11611185285) (lf 10201415738) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 100062672142390) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507191877809) (lf 1130511269615927332) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433735) (lf 94564040146951) (lf 855777398694952996) (lf 1433735)) (node (lf 1351106279510458404) (lf 8855247889082935050268) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15101206673) (lf 125351439925306) (lf 15101206673) (lf 15101206673)) (node (lf 17249018097) (lf 138004682096728) (lf 17249018097) (lf 17249018097))) (node (node (lf 118209782161559) (lf 105562176700480) (lf 114361960628294) (lf 118209782161559)) (node (lf 3959840787) (lf 810742494819418156) (lf 3959840787) (lf 3959840787)) (node (lf 123160269340830) (lf 1026938369496268886) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162411) (lf 7674638242969750470664) (lf 3162411) (lf 3162411))) (node (node (lf 10805829787) (lf 1080990361923141643) (lf 10805829787) (lf 10805829787)) (node (lf 175926222913568) (lf 1116987273641803820) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608659657) (lf 1130534357481406472) (lf 128108608659657) (lf 128108608659657)) (node (lf 3440987) (lf 104463000453132) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1237127) (lf 109961363914759) (lf 127553415872534) (lf 1237127)) (node (lf 10847144912193109417990) (lf 1080973871933161544) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175328513094792527882) (lf 963870382929657910) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1666396739890462770) (lf 1130534359494672422) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436219409) (lf 98959939239947) (lf 792724798580326438) (lf 5436219409)) (node (lf 8707709976289488486540) (lf 85767947239452) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1720516) (lf 8265105220901695832128) (lf 1720516) (lf 1720516)) (node (lf 3326211) (lf 6051198663690790535176) (lf 3326211) (lf 3326211))) (node (node (lf 10805780617) (lf 1026930675263766600) (lf 936856480001867844) (lf 10805780617)) (node (lf 12148056213) (lf 900814488306401324) (lf 12148056213) (lf 12148056213)) (node (lf 141302345490593) (lf 1026943867054456922) (lf 141302345490593) (lf 141302345490593)) (node (lf 3391797) (lf 1044942874816839688) (lf 3391797) (lf 3391797))) (node (node (lf 53330676293661) (lf 963856092365504540) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 1080962874132086836) (lf 1597507) (lf 1597507)) (node (lf 16175145161) (lf 1130496974890811412) (lf 16175145161) (lf 16175145161)) (node (lf 3457381) (lf 6272586620770541846548) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548883) (lf 3391859) (lf 792714904183635988) (lf 548883)) (node (lf 1335331) (lf 819754098428919860) (lf 1335331) (lf 1335331)) (node (lf 15369576645) (lf 963869283418030132) (lf 15369576645) (lf 15369576645)) (node (lf 7584211047) (lf 1130494776270176282) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887580933094851559428) (lf 136349643497592) (lf 104463940124698) (lf 9887580933094851559428)) (node (lf 1908901) (lf 125354526982244) (lf 1908901) (lf 1908901)) (node (lf 5436465223) (lf 1008911876090232890) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 138001864179780) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 963870384875814966) (lf 909831589742592042) (lf 14161191059)) (node (lf 1450033) (lf 8855337961075482624028) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 9150620994035402981440) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 8191029983444245594120) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 126452897726554) (lf 127556905533514) (lf 15944730714125)) (node (lf 1499289) (lf 900814490588217388) (lf 1499289) (lf 1499289)) (node (lf 195719848542244) (lf 9150666047623862812768) (lf 195719848542244) (lf 195719848542244)) (node (lf 3547567) (lf 855765302456254476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3408255) (lf 127553281654804) (lf 1597603)) (node (lf 29140078338053) (lf 1008906382290452534) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821732469624815622) (lf 9150611980239078457396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080995317645164718) (lf 138001461280800) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 385055) (lf 85771235967004) (lf 909831589071503392) (lf 385055)) (node (lf 90068884532267569981440010) (lf 774704904928591900) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750412361) (lf 123151745499194) (lf 53331750412361) (lf 53331750412361)) (node (lf 17249018089) (lf 16846225478) (lf 17249018089) (lf 17249018089))) (node (node (lf 12147957909) (lf 125351036928011) (lf 96762929397808) (lf 12147957909)) (node (lf 11879686289) (lf 8855446047466539712540) (lf 11879686289) (lf 11879686289)) (node (lf 1826911) (lf 8412724213885960978504) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 7453223270889304653832) (lf 3178785) (lf 3178785))) (node (node (lf 720662262378037388) (lf 1080987064931844192) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559197) (lf 8486511174787770613804) (lf 12953559197) (lf 12953559197)) (node (lf 65427854647335) (lf 1130493675550572552) (lf 65427854647335) (lf 65427854647335)) (node (lf 3293515) (lf 855774098549407756) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000375941) (lf 94568200896523) (lf 882787995034877974) (lf 10000375941)) (node (lf 15369281669) (lf 963875883574804544) (lf 15369281669) (lf 15369281669)) (node (lf 12101460469257547055112) (lf 8412580088802280210486) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 132506789224625) (lf 138004279885860) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1695919) (lf 1008900880973791243) (lf 792723700276658212) (lf 1695919)) (node (lf 97318390292645) (lf 7379517370382741323804) (lf 97318390292645) (lf 97318390292645)) (node (lf 8855446076609906933904) (lf 1080990361923141690) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17248821441) (lf 5534653800828964536328) (lf 17248821441) (lf 17248821441))) (node (node (lf 7895918115861830975622) (lf 1026926277485690944) (lf 130854635290694) (lf 7895918115861830975622)) (node (lf 12282388643) (lf 8264952087519248678956) (lf 12282388643) (lf 12282388643)) (node (lf 1843297) (lf 1117010363385856086) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 882809989696618504) (lf 3375405) (lf 3375405))) (node (node (lf 10671579287) (lf 131950455947370) (lf 10671579287) (lf 10671579287)) (node (lf 12953575613) (lf 8264961099116549947444) (lf 12953575613) (lf 12953575613)) (node (lf 16175145191) (lf 1130493675819008012) (lf 16175145191) (lf 16175145191)) (node (lf 3178845) (lf 882782498684698636) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9740205138888510980100) (lf 117657945825366) (lf 6272613645666841002010) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 1026938372986011734) (lf 12282355879) (lf 12282355879)) (node (lf 15906513099) (lf 100062672404534) (lf 15906513099) (lf 15906513099)) (node (lf 2023603) (lf 138000118366250) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 98965106933812) (lf 1071961176059789350) (lf 14026940557)) (node (lf 3288719403) (lf 85769020981276) (lf 3288719403) (lf 3288719403)) (node (lf 1605780) (lf 8855401031261475225664) (lf 1605780) (lf 1605780)) (node (lf 3482023) (lf 7231790284410349322248) (lf 3482023) (lf 3482023))) (node (node (lf 50029859676187) (lf 1080973870792310856) (lf 909834882774548548) (lf 50029859676187)) (node (lf 65424633159703) (lf 1035922479140782124) (lf 65424633159703) (lf 65424633159703)) (node (lf 140752589668512) (lf 1117015860944044122) (lf 140752589668512) (lf 140752589668512)) (node (lf 3359031) (lf 999873890375745544) (lf 3359031) (lf 3359031))) (node (node (lf 87046201075363972919820304) (lf 1035913686403563548) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 8265006135112823734324) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 1130488178931875862) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424615) (lf 6272613642368306118676) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 882786895523250196) (lf 1138821)) (node (lf 6644097059) (lf 963869286505037876) (lf 6644097059) (lf 6644097059)) (node (lf 125907571875973) (lf 1026919677798596660) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960551) (lf 1130511268944838682) (lf 7449960551) (lf 7449960551))) (node (node (lf 11611021453) (lf 810733704162213916) (lf 936833390257684506) (lf 11611021453)) (node (lf 1908873) (lf 1117019161626607718) (lf 1908873) (lf 1908873)) (node (lf 6375989323) (lf 963880277192015930) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 16845881432) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 1008906378532012043) (lf 1071961176328224810) (lf 12013756563)) (node (lf 62126769446957) (lf 8412679153700431380508) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376087627) (lf 963880277460566088) (lf 6376087627) (lf 6376087627)) (node (lf 3227925) (lf 7674539163777948139528) (lf 3227925) (lf 3227925))) (node (node (lf 2214830101) (lf 7114276875) (lf 1044957173300052048) (lf 2214830101)) (node (lf 1482905) (lf 8265105209906579554348) (lf 1482905) (lf 1482905)) (node (lf 125909316706469) (lf 1080989262411546724) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342661) (lf 675616914617319436) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 720658408449245206) (lf 1409359877)) (node (lf 10773348927599370608674) (lf 1116992773347541046) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535120453701) (lf 1080962874132480052) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974385) (lf 1130517866417356832) (lf 1974385) (lf 1974385))) (node (node (lf 1187975) (lf 1116978477548142603) (lf 882793493800976416) (lf 1187975)) (node (lf 95669055742090) (lf 810733698726395932) (lf 95669055742090) (lf 95669055742090)) (node (lf 12396644407632502259728) (lf 131948912263226) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056381) (lf 1130525565817438282) (lf 2056381) (lf 2056381))) (node (node (lf 6641530511650192507012) (lf 7114014731) (lf 936845485422542896) (lf 6641530511650192507012)) (node (lf 16174817457) (lf 9150611967044938924060) (lf 16174817457) (lf 16174817457)) (node (lf 6510338127) (lf 8855464086054305038408) (lf 6510338127) (lf 6510338127)) (node (lf 3195173) (lf 747672309632122888) (lf 3195173) (lf 3195173))) (node (node (lf 846764701413179532) (lf 1035953265466703883) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 864795044384964764) (lf 8486529189186280128556) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1108016365787996386) (lf 138001461084168) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3244369) (lf 747674508655378444) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 98966247473163) (lf 82469278236694) (lf 13221666949)) (node (lf 125906229436549) (lf 105563317682240) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595131529) (lf 900819987072614454) (lf 128106595131529) (lf 128106595131529)) (node (lf 8892402629997261095088) (lf 138001461329958) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214731789) (lf 94565113888779) (lf 936838887815823396) (lf 2214731789)) (node (lf 103915460059277) (lf 8412535038512355262492) (lf 103915460059277) (lf 103915460059277)) (node (lf 5839151123) (lf 1117024657037197370) (lf 5839151123) (lf 5839151123)) (node (lf 3195139) (lf 6272523563778688778248) (lf 3195139) (lf 3195139))) (node (node (lf 88520954929301) (lf 1080969472745799744) (lf 114361960693840) (lf 88520954929301)) (node (lf 29140480991253) (lf 9150395803058917769260) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332690018385) (lf 8855446079352376918102) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 999903580008464392) (lf 3522861) (lf 3522861))) (node (node (lf 14966579351) (lf 1117024658043895920) (lf 14966579351) (lf 14966579351)) (node (lf 12953559217) (lf 9150404814656219037748) (lf 12953559217) (lf 12953559217)) (node (lf 136905372803301) (lf 138001461116940) (lf 136905372803301) (lf 136905372803301)) (node (lf 3318163) (lf 127552744636428) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490135177) (lf 123155503644683) (lf 6272631660065350516762) (lf 13490135177)) (node (lf 8486322024707295297670) (lf 1117010365533585494) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906463885) (lf 1008906379203444790) (lf 15906463885) (lf 15906463885)) (node (lf 1859795) (lf 1130525563669954602) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 1008905279020367883) (lf 936839987327451174) (lf 11879587985)) (node (lf 7449468971) (lf 7896071240443822080028) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 105560230543424) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 8191020976244990836744) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 1008923973335646294) (lf 127556502880324) (lf 50031738740763)) (node (lf 12819292327) (lf 7896071249239915102252) (lf 12819292327) (lf 12819292327)) (node (lf 6913040483) (lf 126450951569498) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 936823495189987336) (lf 3359035) (lf 3359035))) (node (node (lf 106113677893785) (lf 819749700382408748) (lf 106113677893785) (lf 106113677893785)) (node (lf 6644392003) (lf 7896107282434980642868) (lf 6644392003) (lf 6644392003)) (node (lf 1630361895557480490) (lf 1130496975025029142) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441003) (lf 738671707447132180) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 936830091722801172) (lf 1204359)) (node (lf 11476983971) (lf 1035926880543096884) (lf 11476983971) (lf 11476983971)) (node (lf 15369543813) (lf 8412724202890844700724) (lf 15369543813) (lf 15369543813)) (node (lf 7449960495) (lf 137999044771866) (lf 7449960495) (lf 7449960495))) (node (node (lf 6346382602072256233604) (lf 963856091224653852) (lf 738678305724858400) (lf 6346382602072256233604)) (node (lf 58827026571307) (lf 6715389547731715719196) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449862223) (lf 1035937872303685690) (lf 7449862223) (lf 7449862223)) (node (lf 16577650871) (lf 1130514570298343492) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836931262867980292) (lf 105562176487482) (lf 104465416372272) (lf 10182836931262867980292)) (node (lf 11216124835161333678124) (lf 1008892084881145884) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6107521051) (lf 963880278534307912) (lf 6107521051) (lf 6107521051)) (node (lf 3227927) (lf 7231844327605877866504) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397517) (lf 136348770959450) (lf 88521223397517) (lf 88521223397517)) (node (lf 2039961) (lf 9150548925446248644652) (lf 2039961) (lf 2039961)) (node (lf 1062975421309026468) (lf 1117019159479009382) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3293511) (lf 6493947545257412608012) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 117656804573195) (lf 747680006213517334) (lf 2483134469)) (node (lf 15369281699) (lf 10201284666) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453641) (lf 963870381587251254) (lf 44535120453641) (lf 44535120453641)) (node (lf 202317723467824) (lf 1130494776941264932) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1302667) (lf 94561892663307) (lf 999887084515426336) (lf 1302667)) (node (lf 26941055131685) (lf 810733700873879580) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948559) (lf 123152416636986) (lf 16174948559) (lf 16174948559)) (node (lf 140754267504828) (lf 1130525566220091472) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10256777031044682629126) (lf 136348770959418) (lf 1044957171152568368) (lf 10256777031044682629126)) (node (lf 3691421747) (lf 1080949679992946716) (lf 3691421747) (lf 3691421747)) (node (lf 123710025162959) (lf 1080973869248757832) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211559) (lf 7674611221371986198536) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 1080989264223535204) (lf 6375612447) (lf 6375612447)) (node (lf 105565935485086) (lf 1035922479409578028) (lf 105565935485086) (lf 105565935485086)) (node (lf 1108016365787996326) (lf 1130517864806744072) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3359063) (lf 855780695619272716) (lf 3359063) (lf 3359063)))) (node (node (node (lf 188423) (lf 10201022475) (lf 909809594007109654) (lf 188423)) (node (lf 56628540203047) (lf 1008916277895102536) (lf 56628540203047) (lf 56628540203047)) (node (lf 127556839309448) (lf 9150485880549023481910) (lf 127556839309448) (lf 127556839309448)) (node (lf 974947) (lf 1130517866820010022) (lf 974947) (lf 974947))) (node (node (lf 3288473609) (lf 1116987274648551468) (lf 999889283538681892) (lf 3288473609)) (node (lf 130303739076749) (lf 9150404801462079504412) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728659) (lf 8412616123096857378880) (lf 1728659) (lf 1728659)) (node (lf 3260675) (lf 7674476113383164837896) (lf 3260675) (lf 3260675))) (node (node (lf 10805780631) (lf 963880277192015879) (lf 122058542137432) (lf 10805780631)) (node (lf 169328347742228) (lf 8264961094718503436332) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287299617) (lf 8855464093750886432854) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260721) (lf 7453367386077380771848) (lf 3260721) (lf 3260721))) (node (node (lf 35736342749213) (lf 810733705034629148) (lf 35736342749213) (lf 35736342749213)) (node (lf 17248559281) (lf 98962086772788) (lf 17248559281) (lf 17248559281)) (node (lf 16712016101) (lf 1130525561656688652) (lf 16712016101) (lf 16712016101)) (node (lf 3539297) (lf 127552744783884) (lf 3539297) (lf 3539297)))) (node (node (node (lf 352267) (lf 125354527252580) (lf 747682206444732442) (lf 352267)) (node (lf 15637733541) (lf 10201415770) (lf 15637733541) (lf 15637733541)) (node (lf 15906414733) (lf 1035927976967716918) (lf 15906414733) (lf 15906414733)) (node (lf 2023543) (lf 1130511270421233712) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 98965107064884) (lf 1071947978161831974) (lf 1543675923)) (node (lf 16040468655) (lf 8486367050803601473564) (lf 16040468655) (lf 16040468655)) (node (lf 135254830145746) (lf 1008911876761583680) (lf 135254830145746) (lf 135254830145746)) (node (lf 3178765) (lf 6051207670890045292552) (lf 3178765) (lf 3178765))) (node (node (lf 711654513434574986) (lf 1035945571099918422) (lf 999913472794427462) (lf 711654513434574986)) (node (lf 105015642742935) (lf 864785693569187884) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504023779) (lf 136347495776346) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 127552476348424) (lf 3506491) (lf 3506491))) (node (node (lf 123708011454621) (lf 963864888458526764) (lf 123708011454621) (lf 123708011454621)) (node (lf 1613893) (lf 8486403092794760036404) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 137998776188950) (lf 16175177901) (lf 16175177901)) (node (lf 3285391) (lf 747678906701889556) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 765693306419363860) (lf 548869)) (node (lf 8265006124671624773776) (lf 94568201404460) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369543875) (lf 8265105214304626065460) (lf 15369543875) (lf 15369543875)) (node (lf 62129856929895) (lf 1130534358420930582) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1663115) (lf 10201686122) (lf 792718202718519322) (lf 1663115)) (node (lf 1450149) (lf 123155503726688) (lf 1450149) (lf 1450149)) (node (lf 129756332327052) (lf 900825483422728250) (lf 129756332327052) (lf 129756332327052)) (node (lf 974951) (lf 1130525564072607792) (lf 974951) (lf 974951))) (node (node (lf 10134659219) (lf 1116991671687872523) (lf 1071947978161979430) (lf 10134659219)) (node (lf 16040452263) (lf 8265042150715703230492) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 9150611986836148224064) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211535) (lf 7453160220494521352200) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 1117010363385823243) (lf 127558247759942) (lf 18143888236565)) (node (lf 1581239) (lf 8265042159511796252716) (lf 1581239) (lf 1581239)) (node (lf 1035953273856082082) (lf 9150612004428334268512) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440961) (lf 6124985642184786214924) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3416479) (lf 909808494495481876) (lf 1597579)) (node (lf 8338730055520019054755) (lf 900819991233364022) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 8486529193584326639668) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507192058031) (lf 1130494776672829472) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253963) (lf 1026906483658555403) (lf 792721501253402656) (lf 253963)) (node (lf 90067113590792198824411146) (lf 774704903854850076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 1008923970718318650) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161176) (lf 138002265882694) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 99516339658901) (lf 6040272907) (lf 882802289893998640) (lf 99516339658901)) (node (lf 11879702701) (lf 8412724189696705167388) (lf 11879702701) (lf 11879702701)) (node (lf 745501) (lf 109958277054536) (lf 745501) (lf 745501)) (node (lf 3195163) (lf 6272631650169745866760) (lf 3195163) (lf 3195163))) (node (node (lf 103914654638229) (lf 1035951066443415563) (lf 103914654638229) (lf 103914654638229)) (node (lf 1414162721943142426) (lf 1080958476085837868) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 65428391780423) (lf 1130485978969063432) (lf 65428391780423) (lf 65428391780423)) (node (lf 3195211) (lf 855771899526119436) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9463472261) (lf 85772108619804) (lf 104463671689238) (lf 9463472261)) (node (lf 15369347237) (lf 131951596798010) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852041) (lf 1080963973643714614) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507057856721) (lf 137999715713060) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1695879) (lf 94567328858156) (lf 765702101304426532) (lf 1695879)) (node (lf 1351106279510458380) (lf 9150395794262824747036) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16174948497) (lf 1080989262411497530) (lf 16174948497) (lf 16174948497)) (node (lf 17249018081) (lf 138004280361054) (lf 17249018081) (lf 17249018081))) (node (node (lf 118209782145171) (lf 105559156588555) (lf 12751405126) (lf 118209782145171)) (node (lf 12282405043) (lf 7084360466799689891884) (lf 12282405043) (lf 12282405043)) (node (lf 123160269275294) (lf 1035945568885227606) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195179) (lf 792708307113869320) (lf 3195179) (lf 3195179))) (node (node (lf 10805829783) (lf 1117019160485757030) (lf 10805829783) (lf 10805829783)) (node (lf 21475369008) (lf 7379517383576880857140) (lf 21475369008) (lf 21475369008)) (node (lf 15638257893) (lf 1130485979237498892) (lf 15638257893) (lf 15638257893)) (node (lf 3473755) (lf 909831587729326092) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1368199) (lf 109961364430920) (lf 1071939182068957206) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 1117002668952191048) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 9150548930943806783542) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056439) (lf 1130500274902138922) (lf 2056439) (lf 2056439))) (node (node (lf 9731940489) (lf 864790093561856052) (lf 792724799788285990) (lf 9731940489)) (node (lf 8707709974640019669132) (lf 1008892084880883740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1720468) (lf 8412679173491640680512) (lf 1720468) (lf 1720468)) (node (lf 3350935) (lf 6124985639985762959368) (lf 3350935) (lf 3350935))) (node (node (lf 720660063086346376) (lf 1035937874518523976) (lf 107758045675588) (lf 720660063086346376)) (node (lf 846776247694688404) (lf 94564040261676) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 141302345375905) (lf 1035951066443415642) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424565) (lf 909801896486158344) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293649) (lf 85772108251164) (lf 53330676293649) (lf 53330676293649)) (node (lf 4765294659) (lf 1116991671687921716) (lf 4765294659) (lf 4765294659)) (node (lf 16712016073) (lf 138001461182484) (lf 16712016073) (lf 16712016073)) (node (lf 3539301) (lf 6493947549655459119124) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548899) (lf 3424627) (lf 8781442893991406600212) (lf 548899)) (node (lf 2617548835) (lf 98966247522356) (lf 2617548835) (lf 2617548835)) (node (lf 13490495621) (lf 8855401024664405458996) (lf 13490495621) (lf 13490495621)) (node (lf 62129856897103) (lf 1130496975293464602) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9887652990688889487364) (lf 774704900767711243) (lf 999903581216423962) (lf 9887652990688889487364)) (node (lf 15637717129) (lf 1080989265095950436) (lf 15637717129) (lf 15637717129)) (node (lf 6376005711) (lf 1026926274868150330) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 16845881414) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 100064618561590) (lf 936853187506864170) (lf 10403111059)) (node (lf 35737416622125) (lf 9150485866255372320796) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769417) (lf 1080969471202246720) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326223) (lf 1044917586049024008) (lf 3326223) (lf 3326223))) (node (node (lf 1946378261) (lf 126450683035659) (lf 999913472794493008) (lf 1946378261)) (node (lf 2039991) (lf 8855337969871575646252) (lf 2039991) (lf 2039991)) (node (lf 1603336999258325028) (lf 1035953265735155812) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178821) (lf 7231790286609372577804) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 1071938082557329428) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 1026920780799967286) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 1035926877456089140) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131957436039342) (lf 1130511269347491872) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 647215) (lf 1080949679992307723) (lf 999903581619077152) (lf 647215)) (node (lf 96218878664867) (lf 8855211860285916020764) (lf 96218878664867) (lf 96218878664867)) (node (lf 62127843434569) (lf 125351037190202) (lf 62127843434569) (lf 62127843434569)) (node (lf 140754200477928) (lf 138004682096710) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10537312389) (lf 125353654517818) (lf 999895880608301104) (lf 10537312389)) (node (lf 16174686381) (lf 9150593952646429409308) (lf 16174686381) (lf 16174686381)) (node (lf 53332690034775) (lf 1008916274808094792) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211553) (lf 738665111585325064) (lf 3211553) (lf 3211553))) (node (node (lf 846764701413228692) (lf 1080987063388209163) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12685058221) (lf 1008900881645305900) (lf 12685058221) (lf 12685058221)) (node (lf 13208400242012121219142) (lf 1130494775062216712) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342667) (lf 738667309400621068) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 94568201674796) (lf 882787996242837526) (lf 11074117765)) (node (lf 99517413499013) (lf 105563317551168) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101460473106039078920) (lf 864791191127326774) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 141303419117745) (lf 1130534359360454692) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7600842271574581133446) (lf 1026915282369413164) (lf 104464611065892) (lf 7600842271574581133446)) (node (lf 97318390292621) (lf 7896026204447548293148) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1117019159478976570) (lf 1728595) (lf 1728595)) (node (lf 1157561459784024256) (lf 5682227753418909384712) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 7896026202252887867526) (lf 1035933476472012864) (lf 111063425810506) (lf 7896026202252887867526)) (node (lf 12282388627) (lf 8412526040109193527340) (lf 12282388627) (lf 12282388627)) (node (lf 6510338137) (lf 8412724221582542372950) (lf 6510338137) (lf 6510338137)) (node (lf 3391789) (lf 104462732017672) (lf 3391789) (lf 3391789))) (node (node (lf 12819095707) (lf 131948912394251) (lf 12819095707) (lf 12819095707)) (node (lf 12953575601) (lf 8412535051706494795828) (lf 12953575601) (lf 12953575601)) (node (lf 136904835915977) (lf 1130494775330652172) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293533) (lf 936825693676290060) (lf 3293533) (lf 3293533)))) (node (node (node (lf 9740205138888510980100) (lf 10201653338) (lf 855771900465643546) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 1035945572240769110) (lf 15503581351) (lf 15503581351)) (node (lf 14027415693) (lf 1080963973643976758) (lf 14027415693) (lf 14027415693)) (node (lf 2056419) (lf 1130514568553513002) (lf 2056419) (lf 2056419))) (node (node (lf 10805715081) (lf 98965375369268) (lf 882796791127900198) (lf 10805715081)) (node (lf 3288719399) (lf 1080949679992553500) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 9150548936441364922432) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 666607516339306504) (lf 3547567) (lf 3547567))) (node (node (lf 32437539397651) (lf 1117002667811340360) (lf 936856480538820676) (lf 32437539397651)) (node (lf 1396180759362289702) (lf 94565114003500) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1153045214564843680) (lf 125351439925338) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408183) (lf 127552476200968) (lf 3408183) (lf 3408183))) (node (node (lf 10625756967207516225552) (lf 85772108382236) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5570617411) (lf 8412580087702768582708) (lf 5570617411) (lf 5570617411)) (node (lf 1630363545429098570) (lf 1130491477466808342) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457383) (lf 6493974571253223391252) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 7453367392674450538516) (lf 1204357)) (node (lf 11476967587) (lf 98966247784500) (lf 11476967587) (lf 11476967587)) (node (lf 1876165) (lf 98963160776756) (lf 1876165) (lf 1876165)) (node (lf 61030076833871) (lf 137999044624410) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10537246853) (lf 819740903416971292) (lf 127553684160538) (lf 10537246853)) (node (lf 1044931881714614408) (lf 131951596798058) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7449731147) (lf 109957203165242) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 138003609010270) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 1026920777309929483) (lf 882798991359115306) (lf 14161240211)) (node (lf 62125695672337) (lf 8486466129995403804700) (lf 62125695672337) (lf 62125695672337)) (node (lf 6376087579) (lf 8265105225299742343240) (lf 6376087579) (lf 6376087579)) (node (lf 3277077) (lf 693629115311538184) (lf 3277077) (lf 3277077))) (node (node (lf 2214830093) (lf 9329000538) (lf 127558247759960) (lf 2214830093)) (node (lf 2039989) (lf 8412679162496524402732) (lf 2039989) (lf 2039989)) (node (lf 130307766132933) (lf 1117018059967381604) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162439) (lf 675616915825278988) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 10201653259) (lf 720658409657204758) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 105563317338170) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166964805) (lf 1116991671688314932) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856716849) (lf 1130525562998865952) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302673) (lf 810742499986800684) (lf 87966836375584) (lf 1302673)) (node (lf 94569476931722) (lf 7084360458003596869660) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396716465226540187664) (lf 136347495645242) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2105581) (lf 138004280197194) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 131950455947322) (lf 999895880608448560) (lf 1237015)) (node (lf 16174686353) (lf 1035913683316555804) (lf 16174686353) (lf 16174686353)) (node (lf 6376087639) (lf 9150611991234194735176) (lf 6376087639) (lf 6376087639)) (node (lf 3227941) (lf 747672310840082440) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 1080989262411497479) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 1026915280154820652) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9076870068535266394278) (lf 1130511267736879112) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342673) (lf 855777397084340236) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221798021) (lf 98966248185908) (lf 999881586957139990) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 1116998270905679936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127557309112516) (lf 8265042165009354391606) (lf 127557309112516) (lf 127557309112516)) (node (lf 9445818464107209818288) (lf 1130511269750145062) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3288473613) (lf 94567328989228) (lf 90165859631140) (lf 3288473613)) (node (lf 97318390243469) (lf 8486322014807327686684) (lf 97318390243469) (lf 97318390243469)) (node (lf 12470404365078690807826) (lf 7896107289032050409536) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3219847) (lf 7231754255613330292744) (lf 3219847) (lf 3219847))) (node (node (lf 84122774184073) (lf 1080969471201902603) (lf 999913479236993104) (lf 84122774184073)) (node (lf 169328347856932) (lf 819749694074175532) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332690018337) (lf 9150593984532266614870) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178801) (lf 127556100620296) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 1117024657037197323) (lf 14966841503) (lf 14966841503)) (node (lf 12953559201) (lf 864790088797077556) (lf 12953559201) (lf 12953559201)) (node (lf 132506789388489) (lf 137998105100300) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342687) (lf 909804096448970764) (lf 3342687) (lf 3342687)))) (node (node (node (lf 7379382255801213173892) (lf 123155503997024) (lf 6493992588950267789338) (lf 7379382255801213173892)) (node (lf 11879637157) (lf 123155503644762) (lf 11879637157) (lf 11879637157)) (node (lf 15906513093) (lf 8486529194683838267446) (lf 15906513093) (lf 15906513093)) (node (lf 1859763) (lf 138004279935018) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 1008905281906409524) (lf 91265371258918) (lf 14027071633)) (node (lf 7449468967) (lf 864776896402423836) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470487) (lf 1116998268757950528) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227913) (lf 1044916486537379848) (lf 3227913) (lf 3227913))) (node (node (lf 50031738707987) (lf 1008923970718318603) (lf 111056580591686) (lf 50031738707987)) (node (lf 12819292311) (lf 864785692495446060) (lf 12819292311) (lf 12819292311)) (node (lf 7181475939) (lf 1080990361923141722) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 8191291192222633558024) (lf 3391803) (lf 3391803))) (node (node (lf 123705863938201) (lf 94568201011244) (lf 123705863938201) (lf 123705863938201)) (node (lf 13624713411) (lf 900818887560986676) (lf 13624713411) (lf 13624713411)) (node (lf 13355938164155175485482) (lf 1130500273559961622) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3457387) (lf 6272640663966070390804) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 81369766608916) (lf 1335431)) (node (lf 12013854883) (lf 98966247915572) (lf 12013854883) (lf 12013854883)) (node (lf 47833655337027) (lf 8486511179185817124916) (lf 47833655337027) (lf 47833655337027)) (node (lf 7449927759) (lf 1130525562596212762) (lf 7449927759) (lf 7449927759))) (node (node (lf 139275) (lf 963856087935844363) (lf 747685503771656224) (lf 139275)) (node (lf 58827831877675) (lf 774704901707366428) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 109958276907066) (lf 14027448523) (lf 14027448523)) (node (lf 1117028512710705334) (lf 1130517868833275972) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1243008891726479364) (lf 105557411708939) (lf 909831590145245232) (lf 1243008891726479364)) (node (lf 11216124826914795126800) (lf 1026906483659063324) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232909905947) (lf 8855401035659521736776) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277079) (lf 720650711867850760) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 1026943867054456839) (lf 86322065875085) (lf 86322065875085)) (node (lf 1116998272919437464) (lf 1008900880974168108) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1062977070777794724) (lf 9150666050922397696102) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3342663) (lf 855768600991186956) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 123154362793995) (lf 747680007421476886) (lf 4630618117)) (node (lf 125905692565667) (lf 123155503644730) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964745) (lf 100061598400566) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192074449) (lf 1130496975964553252) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1433739) (lf 900814492534374444) (lf 127554086961184) (lf 1433739)) (node (lf 26941055131661) (lf 8264952078723155656732) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206729) (lf 1080987063388209210) (lf 15101206729) (lf 15101206729)) (node (lf 210014640652382) (lf 138004280246352) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10256777044238822162438) (lf 900825487650652224) (lf 107764890779716) (lf 10256777044238822162438)) (node (lf 3959857203) (lf 1116978477548781596) (lf 3959857203) (lf 3959857203)) (node (lf 123710025162911) (lf 1117002666804592712) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227943) (lf 8781415865796572561416) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 1117018060974129252) (lf 2080595991) (lf 2080595991)) (node (lf 864796144030826654) (lf 8855473077860397006892) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1108016365720846502) (lf 137997836812296) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424599) (lf 792710504929165324) (lf 3424599) (lf 3424599)))) (node (node (node (lf 319495) (lf 10201686074) (lf 936831191771381782) (lf 319495)) (node (lf 10846928735012479320070) (lf 1026930676404617288) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127557309112456) (lf 8265105215404137693238) (lf 127557309112456) (lf 127557309112456)) (node (lf 974899) (lf 137999850078246) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 1116987273641295883) (lf 127554355396644) (lf 5435957257)) (node (lf 6936768500368374268044) (lf 864776894657544220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134467) (lf 900825485704495168) (lf 14430134467) (lf 14430134467)) (node (lf 3285391) (lf 630578720528236552) (lf 3285391) (lf 3285391))) (node (node (lf 88520954912905) (lf 963880280480464968) (lf 15570813016) (lf 88520954912905)) (node (lf 12685058227) (lf 8412535047308448284716) (lf 12685058227) (lf 12685058227)) (node (lf 12986944728738332016672) (lf 9150611998930776129622) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3309873) (lf 7674728314962298044424) (lf 3309873) (lf 3309873))) (node (node (lf 53328528793629) (lf 819740904289386524) (lf 53328528793629) (lf 53328528793629)) (node (lf 17248559265) (lf 1008905279020417076) (lf 17248559265) (lf 17248559265)) (node (lf 15638241481) (lf 138004279689228) (lf 15638241481) (lf 15638241481)) (node (lf 3375461) (lf 6124994653782087483412) (lf 3375461) (lf 3375461)))) (node (node (node (lf 614411) (lf 126454038847590) (lf 6494019610548032061466) (lf 614411)) (node (lf 1450151) (lf 131951596798042) (lf 1450151) (lf 1450151)) (node (lf 129756332376260) (lf 9150620988537844842550) (lf 129756332376260) (lf 129756332376260)) (node (lf 991351) (lf 138000521019440) (lf 991351) (lf 991351))) (node (node (lf 1812111379) (lf 98963160465419) (lf 909818390100131878) (lf 1812111379)) (node (lf 11745452199) (lf 8855301932278463594524) (lf 11745452199) (lf 11745452199)) (node (lf 122060220809366) (lf 9150593972437638709312) (lf 122060220809366) (lf 122060220809366)) (node (lf 3195149) (lf 6493929528659879837704) (lf 3195149) (lf 3195149))) (node (node (lf 86871888846986) (lf 1035945568885194763) (lf 127557308121158) (lf 86871888846986)) (node (lf 9076653868811560468630) (lf 8855301941074556616748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 1117024657037197402) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 1071931485487562760) (lf 3522875) (lf 3522875))) (node (node (lf 123708011454617) (lf 94568201273388) (lf 123708011454617) (lf 123708011454617)) (node (lf 1459205866317692932) (lf 900818888634728500) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1941733) (lf 1130514567211335702) (lf 1941733) (lf 1941733)) (node (lf 3309935) (lf 7453232284685629177876) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p35091 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf441de40a7a4b639e405382bd1c9e0afc6f0804f01020bb49348e3b24ae0a2c6e2927b030a027405b880702fe0da41bb83751c46381c7328103042649b293dc05b01c2495c176807d24f6075c0e981cf1d92381c711923d24ff040c058927d8e0a1c1c38486d30dae1b6c39687270e3a07ac0bd852f027949ee176807d07820ef41ba83c31cca084c9395279839e481a934c0a724b639e403e80b9017e0bac18282fb1cca3a2c10982bd057e393c6f0804f013a061493483b907860f4471d927324ef0a2c6e25275820e052a939c0e124ae017c0f4872d0e621b4c36d87050e761bdc058826100e2108c7575269817202fc92d8e79014e0bec74582bd1c9e0afc6f0804f013a0c14732821305d60da41bb8e07051637149388e3b033a0694934527180be097c39d86d30de6037492b926d000601aa936c05f0276097c935c71f0ffa1d02934ce23020606fc02f8deb0516371401a80dd248304ec0358b938e32231e41186f283db209438940a7a48207b405383b9071a27fa0f6c6710cce075c0e98ec903da381a053c0a724d507b6757850709f22e4a053c3c324b639e49208b67174a0a8c46388c5014e01f40f65241a4b6490473c41ed8172033417d8e8b03da498e1e88e3aa4bb20ac405525b810a496a920d25d0786498c92080a700fa49a4764926f017202fc06682eb060a0bec7328e8b00be49b2934c07d24ba0f0c9319241014e49a4937c377078149a691e80bf05d60c1417d924f1cca3a2c711805f249a148492280d724d23ae292ed25d24c549a6760846f1bc1498e92080a71c0e498c7649269077a0334180854b1cf213bc933d267247303ec0819238a4d3498c7648e0700ba490405383c324d202e405f80cd05d60bec1808e8b1cf201f4936c1ed248a38ec8e38ec0a4d3490493551db810e476a931ce0700ba4904053923d0a6e498c03f85211c46020c0c1925b01f639e493383c324d249ae1c383c0a4d3020c0bf80a70172033417582fb1d1607b49268e3b01ae06746f0526780ba0ee41de836905d60c140a18e650e42084c12f92658dc61d0a931c5310a6e14b492086b10ce2199c75c80870a0e2e5428b8e2302fe060c0158469019a127c1de81fd0add490635a86b10ce2199c05b80bd03ae074c0e781c91d92388c71d85370a6214849208eb90a0e2a945ca81b108de15ba930c82d0fe7209c3f9525f8e8602c4371870ca4bb0ddc1dc525b86020ad2053d2571c76029c71181bf1c0e49661bb80ab87a20ee2053d2571c7606dc05380a3010605fc0cd8185033a37ac6f0803b01161bfc36b875924ae38ec0db80ad014602ac1de83c307a60c6c7455257836e06e40dd8e231c0e494e041924ea4a3084c12f40ab836e02b405580bf019a0c1417d830124a239947458e791d92084c2a5854709de494c1dc836904be1d0436f871f24ae388c0c180fb021e04fc7035257837e49561bb8e06a4a706dc05680a701460f0c929831b1c461d5c0dc86d31c761d140fe82a702ea05ac553525382fe060c0fe810f1c7606ec7035251838607047038e23249f043c0c1524d8636492e05892498eae491e4118704a48b039418d87570da61c14058848d1d5d07b6070831b0eae1d7436986df0e0a1ccc058923d1d92151c2a681ed030a49040bf8e22a4871664146859ca48306140c381891bd6378491fc04d013948f624c8eae900f02dc05c83c08ddb1bb440346f18cfe1bc4360523b882e166291cd2071c4548de20884e4a46b12ac23f52078106060a8d7c67f235d0eee33f86a487730eec06483b88ee70c2431980cb07791bbe37787728443481c3ba421f843e088433d52338b9e1aba918d2170de31bc4414522f8126121a916c67f0d85480e9018774a4570cfc353922986b2489e40b8765904e1d92375c8190dd61e1c1e346f18de22054353522587621af2911c68d084a13ea907c1d7241e0ef2910c40b09c9487e08c8358a43b046427352018d8a480290dc67f0d4d486610d802ea42b136490a52178d161b0a90ac13109cd484e3788783079148461e483710f061db6415876ca41f03342a4520d89b2482e09484e68ecf1d9c1e486eb0f0d4826414920790561d8a902c33d06b1203e4078664a40720ac40a52018b921aba2f0c5e10d5d47fe0fe8570a3fb1bac3b883708f7b20ac3de51fb90361d9a8fcc66f23790ac618082b0a3ef0bfc15951f58bfe105c23f51f38d8e1aba8f8c6bf0c7247be414882b100147b6345836ea3d705540838134a3d30c7c8f3c73b10461d5a8f2c3ab0d79478e21d8f6e82bf018c077815f00ed47863fe871ea3bf072c2a351dd8182031c017421b8432086c33d51db894a11a28ecc4a9019d475e07781c702b6080a105d1c70a89081610580b70409475625084cca3a710a425a91d18f2e473e41187b08a0b141433584fea39b1ac42b851cb8ace1af28e4c5610d7915166dd85211b8115062a280cb0a81471e0e585630942151a8e2c06301e6114c03b51c384aa090401751c187661af28dfc671237b0eb435e51bb86060ad28dcc6a50b1a46de40b91b5904e1f828d9c6712363180c35e51af8d4a1b048d6c815235720ac41451a98d0a1a9a8d3c4db09ba00ba8d2c3150c79468e1a183a0a343087417f8274a33f467c285850d19b5467e66b850f19c946768ce8c530a1e317a8cec50b0a1a315a8cdc4250891) (ReplayFast.packedGroup 6 0x24729928724b6399c1098dd3014e4b2c17b805f06d2097c39f86db0e12036436fc079036e072405880d51c55036606c8e831ca64a1c92d8e6704260bdc02f836904be1d0436f871f0e7e1b6c3848dd300f24b2c5e180b101a636cc966c2951d114b2e24d8e7e97872f0c9298e11038206e474391c71c550366729928724b6399c10982f700be0da412f87410dbe1c7c39f86db0e12374c03c80d9092202c40db8bc324a638440e08e872593017c03c849105ee1cfc36d870901b202c40db87430dc61e7439e86d70f4e4a142528e811cfe17b4962c3ed08c94a16248805f0a9613bc7428e7f087616ac2174bc3836e0da4729805f1bee4a840dd81c3240e49a47158e8701f64a14277813e80130c1400481b7251905be5df861517850026053816f00120c1493682f500fa0c1413c837505060ee41e083c303ae074c96292c7254e372c6e38dcd24ee368a963ce2b1c8236cc93b8df6a54f01f415f80d7254d4b1624e849b1d5505be004928724b605ba961c0fb020649e470752c180d6000c09d4321864202c295fc08b257b0c6c37f92bb904a1d62004c27900114ae695980b0a55f4abc05852b790261c7295acd0f0c2a342a959c71d2563204c38452af8e1647868f0813a86431c3419092ad8dc61d7a955c1bf0382380a954c00708554a9e178924d00ba01846fe52a580f601f470752a381ca03746de4407880e166294ed29d253e0af4950ce11037e37da94fce0f037e37d294ecdf1037e382a94cc081034a48fa93fc8230e3149f602e927ea4ef017401b80db24af01ac923c0b102f3491c3794009860a0024033866f0cce0dd413a82850b6905be1428e76801300a493c802d00321ad435983050102499c17080a70d6209a413583b9100e0f041e1809d019606dc0eb81d3039206142348283050a194c004816f1bee37c46f68dff1c060af42f68521174905be02e816f0bda05e45e1860d177905e624b8179057a39320bcce2b1c2236cc74380db02f100260048df49c8b39146d684391c8d05be17a807d1d0239247198eb5057a038424e924c801338a47338e0f1cea39bc07082f100f6040c24e85210011029e35a86b3014e49f4040816f06620c1492b82e124cf087415c52579cca0cc2745c5a1086139961e78ea4866305bc7278e65041e017c05382bb0d6a1acc19880a3015a06dc92b8e3b07a63a2c170830107820ef41b483c3252d0cc673283311d160bec9339291014e49f41678e7905e601f402f81d71d9248f405887090db61cfc928927186d24952933c3311d160f4c71d80db0522371292ac3cf07710cc60b78e4f1cca083c93e8081014e0aec35a86b3061a0b8418082b9005249e4711807b066248e4070926d1c750cc6180927d01020ae400f8331091248f406781d71d9148e6177805f0162493438483c30db60ee439f836904bd05be93e80a705760b4c16b8e791d1601f4176816f036e075c0e981c91d92381c71d923d00ba038405887090db61cfc91c8e65249a491692883c306d20ee291cc16f036e49f405382d31cf201f416b8e8b05da075c764923d03a6381c02e81c91c76038405887050da61d5c15d831b1d8b0f0c752c375077105be0b783051bd70dd41e0416f9bd606149348e2324fa029c1698e7902de38ec93683d124b2033470381bf24ce3b1427784f3253105be93e80a705ae3a2c1458dc501ba0b4c73c8e650426017c6f5818524d2388c176807d0576495c92a83b907860c6c92287571d821b4c23c846f0da21d147528eb9054e00e41f4816f0021231e463873a9bd749f49388e3b2536388c93b83690516371402d80a705ae3a2c1698e7905da37ac36987190e764944732837d1c0e48e4931c1bf027537ae931927d014e0b5c745828b1b8a037402d92711c761bcc035803502c237aa931d27706d249f405382d71d160a2c6e280dd00b649c471d82d31cf20bb41989263077a080418281a51cca37ac928803524f61cea931d27124c54a6e0ce9268a4ef49c40558e3aa4e349c493b52998a963b22938d27d014e0b4c73c928d060a399410982d71d160bb403e925507720f0c9395255a4fa029c16b8e8b05a639e410982ed06d249c492a52978636479c12f529590461cea946c3c1070e0ef293ed27d017a4a5293ecde1014e4a1c1e98e3b01aa01e435a86b3251a39e4173929503ae074c0e78ec91c0e388c0c4805d247a495c93e80b105e609dc7325295814e4a1c949c2fb25230f3c1de528f904a1c9a946cde1014e4a1c1e98e3b01aa495c17d807905760b3415c8e4f005200b401e92791c46062404586fd0da61c9494683bd0196075c0e984691d92381c75c81030a4205ea946c0a7079e4a1e35a86b305ca0ba4042830125110cc605386b50d6602cc05b80b9077a0cc494382e525170ba4944c21705714a1e04a80a6a50b07242a58541019a07f41de528390461e5a297c48d00c2070405887050e121b4c36d87b10f3612d429784288f572094383400982f61c9c39586d70dbe1c1c3d580b10012118a1e9c1c905f60f4c1de41798206017403e927d01620a6c14e817919661c9429886d30e5a07aa93ec10300ba49f2940c0b1248e1cb2934c08302fd029e92d8e7924d249b471d80a71d160f3c1dc836906ee0dd47038e6500ba084c17982870522097c7278dc50e7600dc06d927b8da61bcc035526d8392)) (q (ReplayFast.packedGroup 6 0xa94308846f0dc602c40ba8e0b051a3882371c07d25921c1c38486d70db61e9c39f80ab1cb24b1472d42a580fa4b2472e8ea91c3602ac24d86e30e7d082e9638d9a82b7077c06c807d00124b24333866f0b7e074c92980a701460bc435986b102b6383410980ab0e761cf436986d70eae1d1c15485ed1c3211bc32b8e1b01ca18dc966415b8d66036410581df00fa002496486670cde16fc05380a305e21ac4152865702b618dc72e821301561cf436b87470c120aa20adc09b02b50a9606c820b03be01f405080092592199c33785bf03a6494c05380a305e203b423791e91ce6396c10980ab0e7a1b5c3a382a90c12056c0ab82a4a3d31ad4359829905c20bc435886350ca60a3c1528e738bda14746ba42a59cb636ec05580dd23d1082e0ef80d900fa028400486670cde16fc0e992530146029c35986b117462db45de92e9054a17b430d865701da11bc72d8e1902ea05cc91c8aab01c203740ab820b1c65077e06c807d00124b24333866f0b7e074c92980a701460bc435a86b30d624a1c92c81b125c64bac15f80d717462db45de92e915560a9432b81731ce638347048bad03be48e2975c07d1b9e37246e580ab01c206e492f52e38912124424e849b1bae3aa475582bf0a8e39ce26192e882d718240b740d980124b2405380a305e203649708e511cda36c424d80dd02d637448e6843f1ce54b5e0dc818901620234735c70510461bf20b5c0d925c236c473692e3087a10e473884791cd503660e992df0142002496486670cde16fc0e99253014e028c17886b50d661ac49528e511c1e39b424d80d901e6055c0b5815b0ca60a3c1708e3f041e098439d86d30eae4b3c6e880d705860c7a967c081008e02720b5c2f10d6a1acc73b828f05c238fc10782610e7e1b6c38492cb02d6182459b416b82d605cc058831717454b2e3048cca82b735dc66681731671055e03286b5259601dc0ad8157035d4b2e35a8047009206ca06cc0a71cda028400486670cde16fc05186b30d62195c73886371a7610ec73940a180124b24333866f0b7e074c92980a701460bc435a86b30d6210cc06c928724b602846e88e511c1e39b406b849b239a36c496b86571ce218dc6bb8ccd02e62ce492c81b0a39b00cc954806f04c21bcc00786d30f2e10aa050c1d324a6036494384330012199c33785bf014e028c17891cd01424b3c26092cb057e4ba65de8609177d4b2e9648dcf1bae368c055849b2551028607080dd01ae372c6d191c70141473696580e501ae376a06cc4330012199c33785bf03a6494c05180a7239a4b8495292e301b24a8c96540d988de0bc497380d901c203746d58da91b76082c2f68d74a5cf125c24d8ea681b34b2406c8e591c2e3a9c05585ed0e7e332c6ba86e38db605d497240d9a5ce02ac3a192a90dc636ec3ce80d8a5cf383472d85ed07da332c6ba842b02ea1b9e3cf80b10dce1c3a954c73b0e861b4c37186f30f3a4aa2971c00925c24b24333866f0b7e074c92980a701460bc47288e6d1b62126c06e92e308de39bc1f6842b0f2e1e7436986e30de61d0c037800504c14b9638480b0a5c71acc358865725b94b860e992df860249ba96ed2a305e24a947078e6d1ce236c424d86371aee33340ba80b10e0a1c2436986db0de61e6c954d2a900dd473603a92d723994b6e409879aa39b074c03286710cce0ddc92c83c102a24734066854709f94b6622a84e4a5af114c969c67109c94b3e21986712596114c27252cb80fa4b24333866f0b7e0bc435986b10cae4a1496580ab0e761cfc36986db0eae1c2496686371d52386c75e849b038202c2966cd9b199a0a7c18f52cb80fa0bc472e8e0d1cc2124431b81c11b363334058829f0e1a4ab418f52c980be018472c528580fa0bc494284910c6e366c6bb8ccd053e0c7c3ab86d30e0a1cec05880ab02ea3832942ce5d1d5202ac24d87430dc61e74215842f07da13bc7588ebb894a152a5e1c20d0571028607080a1014b496471b40a181c2028417880a50156496471340ab84260982052c0e501c2029405087430dc61e7405592591c6102ae219842b085e0f9c2788ebb08a63a82051cbc301464b340554e8589e23a1206cc3ed085502ae6d980db24b238aa051cbc30146036405380091ca60bdc02f8df7250a4b5c7338213259a36cc06d8e2b253602ac70891e184be040c8f08740a58f0a7c66652859786028c04f80a72596002472982f703924b1a927c3ed09f210c25e1c0a72596002472982f7178606dc0e981cf0392384403d92c69787036404080091ca6029c96992d71cce4a34066924f17864b22927c21305ee017c96792531c224b2c17b805f0e7e1d0c36d86e30e121e74058924f038238ac74391c7250a3a0a96bc30125194b562d5842aa5a701ec03e8e111cce481c18092d180520ae2964d2cb05ee017c05887090db61cfc95080ab258f3a241468295258d4a8602f825f24a208347338301057102ae1b480aa9787020492792a10dbf4a6c71540d9814e4b2c0048e5305ee017c9438dd324b601e473380d907722f0c96886df01620f0405f80cd249e38ac9648df72542070c9348e8703fa151a964c21305ee017c9298e111cfe07042d58e8704c2471c9648e82a49f06e40dd8e11249e37da968c21305ee017c38486db0e7e4b3e13085ab1cfd2f0e06c83b91ba603541e88e2a81b3) (ReplayFast.packedGroup 6 0x199c04385bf1c72033418084691ca239b4015849b0b5649e468489c304ca4a7c39f86db0e121fec05883190c4538e604386710cce0ef406581d708d2141c01682b91c723942712cdff1bea021c18082b9077a00b406584689bcb08e40508de51c4a37fc6fa8087259138966f282390142028c00480a70cde199c71280870b7e491472892c986020ae40168469070e4b1606583c0a48b4b8c1c39245060239b42d58a92a48b021c33886670782032c0eb84690a0e00b415c8e399cda39d42d584f91ac138967378e5b010a0c0415a82b924da0aec014820d1c6649e41c380e1037638641e0807b03ae48e424e8eb49bcb01f405080a30012029c1e8831d1cc6381471c81bb01c239cc24d8eac863b01f405080a701460bc40048de51be6389c18e849b1cb137960518295062e0a3403e80a1014e0bc492282bd1be238940dd8e47093639ca18bc0e101ba36aa11cc0a3258a038406e823907a24b2211cd2c50472379410980a70bda017c24b807f01460bc435986b107720da41c792510e7a1cfc36b86db0e8e1fec15482bd06260c5c6888d0f0c4619fc32985d90b4a46e468152c5814e37942f692c50472125c03f80a305e239cc0db81bb037e491415e82bf1c4a4bb41468e0b25363732976cddf2536388295acd090c1a4ad2712ce39051a3892922c21300be0aa43a287470da61b5c3ab873d248a0c6a971c399071a0ee2739c05f05e202c438287090da61b6c3ab873f015639cc92852df86ae4b0e91386a49bcb4b14053849700fe028c17892df24b6379471492c31b620a5473b52c3837649dc9714de5814e028c050807f092e08e496292df25da379492d92c300be0bc40e4926d07a202e406683b906d20e34100818525de4a6c6e882c325c54bbe03f929f1c1e02c438387090dae1b6c393871d02f6050c29084ef0a9639d2976d25b01a2038407280dd01ae38a47388db11ba207241e8806302ca011c03b84bf0411379692d92ed03764a7c6f28e28a5db48e410792e3a5c638fa6f2d25b039e481c0848de524d2061402f82f107a24a6c1dc8dd106d200ec04586fd0dfe1b4c36b873b0eb20994975c60d063d4b7e35a86b325be0b84971c28d1ced4b7e943808105764b1411c80a7092e01fc0518301057249b4014820d24f24b1c91c80e101ba4b266d582951c714b1e0dd81bf1c114b1611c80a7092e01fc05080a3258a37d40428301056a0ae493682bb005208346f7927901c237b40dc9238a58b01fc17885ed0426381414a828d1b4e37c406e82bd054a0aa4306874725634aec18f525d857a37320afc04902bd492e01a806a8473029c00480a3014208e472885ed0d6a1acc9258e2707a20ee41c68e63051a0b8471e82bd140d48a691486a4a497029c00480a3014237cc24b807f23d30bc474ece63063b06ec14a828d1b5e49dc71e42399be6125c03f82f1010a0c0415a82b9005208e493c8e3d1c1a06fc9368e2724ee36bc14a8e628143074c96f80a082af396c2d58ea6814302840e99253014e00249528e9d02ae16a418e8e5b0c2a0aaa8ebc8250dfd3aa6925831e8557002405187e1014e398c30682aa8fc3039406b8e5d08de373a155c0a70012396424d92c901460bc435986b10fc20c7c3ab86d305562e946bd928708de195a3f0c2bd051a38f218ec0a70012074c92980a102ae16a474e92a506391f4675b82bd051a392218ec0a70b56084c02f80a305e23a9c3e887e105521d143a386d30dae1d5c39e925106d20ee41e1831d063618dc06b89939d5211bc6eb47e18c2a029a3e8c0a70b563ab405182f10d661ac415e82bf1c8e375c147846f0cae3aa495184910c6e1854109805f1af633448f481750da602c43ab870906461b6c1e1873f07720da492845a99c1a077e2d58e1682af3a740e99253254a028c00480a70bda055c7068e2103be0af41468e0a83bf074c9298e210426017c17882a90e8a1d1c36986d70eae1cf4928836907720f0c18d80dd052a36a20abc0a71d3a074c05080a30012077c92992a50bda055c72c85a30bda147435a86b30fc208a415e82e11749055e24b82f10d661ac40e085210c1a35ec32985e51cb2349c4c983ed084a119c3d386d70e0e1f44058853b01a2038406e854d1c4e36bc0ab91d685571c143a282a9055608440ba8e3d01620a3c06e8dae83bf029c74e85ed03a6494c95280a1014616940ef85a9057a14743f051e98e0a1d14058817505591f8635986b10c1a35ec32985e30bb235f46b7858d245a1ba68d587de8b53084c02f85ed05e20aa43a287470da61b5c3ab873d24a20da41dc83c30c1a0c72225c66524ba1f7a0efc0a1014e16ac2d285a91d3a17b424b81d324a64a9405186b50d661ac40e085210c1a35ec32986570bc617642f284ab1afa35bc69391e901ba112c0ef8ba4889719c415e858d0fc21ba43d0844b24b30ff427251e9842648e415e91b89d3b028405380091ca216ac7364e7386d20ee41e1860d06451b8e027809c854b01f402f821301560aa439e88250e8d077e14682e082b74ac439f40d980be02aa050c1d324a6029c05182f100121acc358866f0cce16fc05080d903be056c15e82a50416194c32b846f0dc617b414f8ea71c9232741478dbb08f210e474e46e3a5ce4b246ba86230ff61b6c39f80ab1c1a147472d42a5857a01f496482f10c6e4b2c18b829f1aea))) (q (q (ReplayFast.packedGroup 6 0x49bc15d925b247e09ec3ba882b0ec64a34971926d1d6606dc0e781d71c1237b470792a51c3e0a6c1448da9146629f41c18539143e49dc94f4277a47e09ec3ba882b0f0609dc73d82871c860f1c36d4277a47e384c9298df905763934734829b04f61dd44158763057a0afc6ea92a31bce03f413b929f867e0d5a91fc27b0eea20ac3b182bb06d20d0c94f92cd1c9a39a414d811d1caa264e13c827f1c860af473d411d86d24b3415d8e4d1cd201f49298df9023a0af41608e7b1baa0a446da923f036e07440e28e971c5a49dc24a8499091e264c748523f81d6494c6fc808303064a6c00e802b1c5a06ec93b8489019e11a417e8e91092e3a6a726c0831c99047604182bb1c860d5c14582871b6a39ec08e8dd5057e39a410b82b6823b037496392531bf24a8c6f380fd014648fc08e52cda4de4b260e783c0a53f0d0c1b4827b0eea20ac3b182bb1c26496c1dc8e0f25c60e4c1e78e11057a0d5c50f4e4d856e0ad401480c9240d1b6e33786b30526166c36d8c4f18f208bc94f46db870e0e0c5f8822f1a050d161178e4c84f70e8c1d2834506860cfc14d827784ee09ec94e8da905130a441458e11057a382a13dc2bb1c2636d41448dd524a637e407392cf033a38b40dd92a31bce017409d87190e3e208c3fe87110e82047492880411caa09ec721428985820afc72182891cf509de36d8e13259238b40e2929b1baa034c13b52c981b609da929c1cd24a509de963805b057601ac37986f51046209439d871324a2395408e8dd505820afc72182771cf5047604192a31bce04740c2817f030202dc00b809ca547020c95152c7810600cc01a8dd51bce4a8e084819f03011b6e02d807d24de4a7494f83bd036e074c0eb81c91bda387c70480db02761c6438f88230ffa1bcc38580b10932125424786db1c314a7e1c3839317a14a769379299839e4a32937c30905f600fa92ec3430745492e0749298a48b0c24251863f0c5d20a64158829245948fe38988250de948e619f83a323d31dd441588150d49473670785ed1c3115162a28da89c8b19bc3338e449d8f0bb41778e509d4f496c18686b10d6600fc184926d1d664a3406581b7039e075c319862f254a18d42e6865b095647341418271062e0ee41e183250eb6204c37b8ec71bea369c70182ed00b63a9c7544ec7862e017473b82ed1d523b1c753c499092a36e436d8ea6a39b19bc33385ba9d7f126472c4eb383a649ba74ec0e7259d39ce08492789c9702dc05e923e9c8f19bc333928d01963916319862f0b9a16ea71cc06503a638e2190c62b0c6618d424483209c7f0c3401f4e3986ee052a6f8c33f1be138969638ded037237ba4e2c1b71c5206e40dd8e0f24a637d23d5c2a901621eac3a347e190461d12105c20b24ba374236dc9930da700cc035431d810a0c0415a82b90576083491c42ab932608e6019808c82b7056c928421590261cfa105c2c3057e38fa0b7c7310287204c37b40a380be492a050c05d01624acc0a1403f8012029c05182f1014208e401f8e5b1be61f84043805d1cb2126c10a8e5100fa05bc1dc83690416389c0e4926d019a11a401592791c1a06fc08180b10e121b6c38e814309de13e42a58e60841701f424d91e882df00fc00482391cb6029c05180a1042a394403e8e59093637cc17883d11d3a389a01fc2ab0472029c05180090d661ac43378667007e0a3432985b71d6e0a2c146822900be0bc4369820b02de4ba4943824308de0c744e28d77199a30c430d8ea9067e05d46f8c35704420e8a6f2c82b0ee90c7631b8ebe82df082c10a816f25960a7c73b420b8b563ab20b7c20b1ced00fe15582390146002405386b30d6219bc333803f0ca616dc72686b30d6a3adc10a82e102de181c73b82bd25d105be0b782bd1ced08560438301057200b423480cb251900fe14a805f0472028405380a305e2002435986b10cde199c2df831d007e39247238dad0da6126c2d58de50cae392c31b843d1a764aa42ef85e704c209946c88d9f042a0db48dc4de59b5a391c02f846f08d6373472291cc807f029c051823900be0bc4004820f007e36ec0ab92e71d4e037413092a91b3710fc759403f814e0aac30a80a30da6083c00486670cde16fc02f80a705e200fc13047fb87ee121a369c0dd01ae4a8c2378da2807f1cec36987570dfa028c3fd8d9b08de11ac6d18db700f20b0c01f808e9b37029c05182f10d661ac432b8dbd0c6e0c7c96682bb24b636c23fdc73b0da61bcc3e8c03700d51b5e03c82c3011d0c7602f82f11bfe37c46d38dfd041e037424d85ab04c24aa421e84391c0211ac6fd42ab8472028405380a305e200246f287fb055637cc702828d1bfa37c42d582bd05490aae00480a3014208e46f287fb053201f433383b906d2029c35a86b30cde01743e880870b7e1b5c731831d051a49b41708e3d019a0af42348bbd00560aac93c8e0c8daf0024333866f014e028c11c8de507720da405087fb00ba16fc14c807d05e2084c928873d0dae1d1c15482bd057e366c18e8295051a07246e68e471b5a4a6c24d80dd253a39ca6cdc6b30d62194c95a83151d5a16ac6cd47d180fa0bc472d821324a21cf436b87470fa20aa23fdc0a71c4a1fec7378e5b010a0c0415a82b924da0ef415d820d1c6606dc0eb81cf01c23ad470c849d00f648e23fdc05d07720da405382f10cde) (ReplayFast.packedGroup 6 0xb4c74a855d1d26111418bc4791d190b4e06d805b00e10a76277854d0a8109d61e1818106d20ee472a418181b602a40db805b04ea098c706807b25d21c6438f88230ffa1bcc385818101620a743e88e3c853b036c05b80bd00b601ac01880331b9e0b5c04e8e5305a63b1a13bc0331c9d060675f818084c7036c05481b712ee09dc70882631c160b3414e8e0e84c7036c05481b70196032402d820f00164a2417b87d51c461d0c1314277836e25dc13b80db00b64ba438c88230de60c5c3698dd292ef036c177800a862f016c0db92e90e3e1ff43a0871910461bcc06d80cb01920c5c005806b05ee001401b897704c7098c73cc5a10c65393e0c4808a92ef39e41668e4e862f06dc06d829d85e6002a13ac2750d6a076c05481b104ef016c0db827725d21c6441186f30e3e1ff43a080db036e032c064805b001601ac17782f305ee001401b8e4104c60b3c2d086331cf109de06d80a9036e032400582ef05e638441678e0e84eb1ad40ed80a90362061406d81b700b6383403d810325d21c6438e882310261bcc394817b04ea396c23784731cb2397472b843d007201b213ac521030339840eb8e548153073c0548e5504ee07140e8925325e248f413a8be3030109d633386b10ce201f403c807f1c5237447378e6d08de13e4283856f1ce215644bb4181a5e2073c73481cf258e0c5c13a8277036e02f402d829d030203ec9204317838a01a406d831701a63a2c715429d838a01a414e92f7039e0a7492781b724af016c92b524f85da39ea14ed23d04ee05a408e81c503a2073c92981b70196032402d86670d6219c414e8e8b249e02c417a82a31c5a3a6c31786450ade3a4c2838e8f0ab213e4653524f80b649ea745c169023a071406580c901b6037c71a8dcb08de3a2c719429d830a05a408e81b700b6034c927829d24ad493e069923d04ea09dc0e781b700b6022c38088130e3a4a8c0a0523d83a2073c74b427583a2073c74b80a9039e395413a8be3893a126491e92f91d5909d60e281cf00b609d43cb88230de62f8c01b8e2d01b601aa745c5ed103238ea5f1c1cf17c509d613b805b039e0da492780cb0192030c05e8e9108d23a3c01683e509f23a2c13a524fa5e205a408e81cf249e17b4734524f84ee073c06580c91d3618cc02d85a1249e3a3a97dc43908554be606580c90b6618ca97bc0db062e38aa960c0c9017a494412f8bc3978638a2005c05b25121f543a1825f00160014920528980b61bec39092c0815302a413bc1cf04ed49ee93d87049b8f0b3c6e34e4d893237f2054c1c5039e032405e805b258e38b406d806b0de61bd441188250e0a1c6437f928901520bbc1798e7b1cd2393416782b905763754014808b030a0602944c1cf03a23a5c0db805b2512379c07e813d254713e47475289839e071471680db03a23a5c0db80bd00b64a8c0848dd5030201e40c280b1092a123c24c82ab1d2139067208e67010a4a221bbc37724a90b3610b82cc8f23204c3c852f5842e0b92167c081059e0ad2735ce6b0161473e25a91cf0e094bce17e8650a5e3021417f42cd810a0b3415b52ef82de07a2976c1430e014ba6081813aa5cf073c17d83bca59f01f415352cd85f20ae2958c4791d794a764168777904e1dda933c05b01b606ec0f4813b256e1cc23a5c7fd0e950c160e7830507791c0e3ea870285af020407582d70dc5484e1a2878685ff087417f82b891af02c40bcc17900d92066322862e8f87209c3e147758a6e3a5a3a2d2130ee90d1640d881886171c3405842ad9c2609de9298df882ff0cfc1ac411d823a09dc156834511ae494c73d8df900ba1d1471681bb02fe032406581d11d2e0c2c73482b924ce00b410b8e5508d2390c1778e9100fe125493b8c45988a36d2185c0e100fa0bb41858e9b0c5e18d47548e4789323a3a185c49d256105fe9298df90e8a38b40dd805d1cf60d1435a818302fe00740158109036a391c734830b253a3a6c9588489092e11a474852b185da01f407080b10e0e209474c8747050a0aa41098e54a53b38b46fc86670d6219c494c84a309523a4c74b856f1d1e141c2ac84f91aa54a6635886b3019e18bc31980ed0b9a196a185ce7b1cd20bb403e80e1019a0c2c1838e55054a084c2d082a90c521d1c31a92b086170c2c91fc2851d31391e04d8e4c988b0a5474c4745868a494c6fc805d1cf607140c1817f253600a40158109030a37546f3807901ae00ec04586ff0dfa209441187070eb21d1462282b9019a0bac1818469063e3a6c7488637092e3a4c05891c703863a5a622cdd500f239ec73482ed0552084c1088e5517c709e47214993857239a246bc2ad1c250d1635a86b3010a020417288d6855b09dc08e929d1c220ab401f926f1c8d0ab67539287010249bc35a86b324ce09e41704277851249bc94c827685130a4c74c42778526388208ec11d24de4a6491f411d851209dc7099253061a19cc33786670d6609fc143829306fe166c6228cc5023a32441c9834517c5047615d8e4d24a60f1c6fc8e691caa1e14179836b0eca0472144c277051248fc73d82ad19220e645224933a44e0d5a156c313061e0aec7268935126639a44c982bd1caa390c109828b055a36d43a492c710261bdc035523f84ee0a2470946db8d621acc29cc4c30cad0a6e31a862a85134b8c522427b8d1214cc361427784ee)) (q (ReplayFast.packedGroup 6 0x9dc6ea42ab893a0b5c0db805b00f602c438488130e7e1e6c38388250f4e1c9c38288230dfa06040e381d3019602f418b846907ca0fd41fb84ab08de1b4c38186e31bae0624155470380f6395c6e7803903120232371c05b0dc316ac05546d380b6389c7188e2f0b564bea1fac0bd019606040e981c7093a06dc02d807b01621c1c41287270f4e0c5c23483e50e12204c3cd83f51c4e38d4718843d25a90fd60c081d3093a06dc02d807b01621c1441187b11d263a3c2ac843d09690c5e03d849d036e38b474885210bda0c5a16bc181038e074c0f8c0db1c5906061448031015206dc064805b1bda37cc701807b0302393416b8df507ea381c17b81f1095a03740698dc71bed0fd601880a91bda0a2470180bd0196032416b8df51be60ad4726818100f606dc02d86330c5e16841fa84ad05de0cbc6fb44ada4be098216bc0310512380c7268df3030202a46f6807b036e032c064805b05e60b5c70386330c5e168413087430faa1c3405883f581ba037c6fb86451c010b5e0188df305e60a247018e4d015237b403d81b70192016c16b8dff0a4217b46fc926d1bde036c0588707104a1c9c3d3831788ce00340c5817a85af032c05e805b08d237f41f283f70b5637ec01c843908561e5c411878f07fd0a2601881d503ae37e213ac2931c0907c62d58dfc8303032405e820d04260ae46fa41378c661b4c317407187ea0992018c181006238b40388993026e032418b827505ae016c0f882891d361b8473d80dd09591b8606580c90c5e18cc33786670da719042dd42898152384c03d8993036e127436982891cf51b4e17b805b01ba02c438287091046204c3ab873f0646098431a86070b424ad20f8c0a91c2601ec4c981b7016e032405e805b03e20f6c73d80dd05de12b474d849d249a0aec15a8e69254e0af46ea86e31c8512b617780cb019218cc31785a10c6a09841fad1e706450606064803105ae01c405480cb24da38240c083f505de0bcc17b8e2b1c5238ec92d83330c5d0fd606580c9017a016c1e78e2b01ba0f1471d86330c5e168431a83230eb6204c39f826101562f0a1e2c605007d0b5e01880a901920c5c16b8e1324da382218bc1cb03ae38b216bc0c9006209d41e18071019602f40c082d7132601ec0db80cb0192016c18b8e9301be123c058870910261cfc1e28260862f12b41b6836b1326040c02d83f504c21d0c3ea879d0da63a4424a83168da7032c05e84691d1e0f9427c849908610fd606580c9078b16843198e9b0b563a3a18bc07b036e016c38686e10162037418b83c500221e141f983f50c1f209c4068664895b264c0db805b23c2032c06480bd05af0bbc17982f71cf639a474d82d70569060603880310196032493683b906d2060417782f305ee38ac7148e3b24b60b5e197862e8303016c0db818084eb3a5c131d26d1c6d0766381874283034ba438f87fd0e824b02038c0310192389c9368e54806307640189271030100c60ec81d704ea00c406580c9007e18cc3178e631cc2076c09b86670d6219c492285cb1cba15bc72c85070ab213e421e8d168063075c06d805b04c601c4398873310261ff437b871d0e7e1c2c3ae806b036e016c001813d00623a1c27c8e7e806300cc00280010062036c0db80cb0192016c17784ad064602c413081850c6a183c317927280e3098c0eb80db036e016c0f781e9030a01c438c871f10461ff437987570e161d040358031000200140198039095a3a1c2ac82d6895b06dc06580b7019202f4177831b064602c413082bb0c6a183c04e862f1bc10b5e6e98e7d08f23a0a038c1b701b607a40f7826303ae02a402d86d300f6040c0c482d7027a1d6c3af853310261f547438ddd0dee1c34177806b00e202c401c84ad25623a8a369ce1f0aae387216bc18503ae06dc0818187031204f42998e871bba37a4177831b0576392a131d27104c50b4e02d87d083b309d406d80a9036e016c0ec8e5512ee384c73d810325d2499c38c81850312208c3698dd50de601b416b80371c85076613a8e5503b602a406d81b70192016c35a86b11c2601ec08181d9030a06c416981e907c61cc439982cf10261ff473486f70e3a1c2c179813d0162382c03684211d1d382e01b82871c8507660548e1300f6264c06d81b7016e02f402d86d31c163a4c0ec8031006600dc01c8dd51c863a3404e82d7057611cc73d8e9105de122c926427581b602a40db805b078606041b483b904ea384c03d82d30da6264c7058e9303b200cc01b80391baa390c74682d708e639ec74882ef0916393e923807083b302a4709810303b604dc0ec80db036e016c358806d0de6208c38c813d09de15c42a04e0b8da602a4709810300f6076c09b81d901b606dc06580bd00b60c5c03686f310461b4438c8011027a0f9427784690a823a442a68e0a862f00cc01c83171ba9382e0548e1300f6036c0db805b00da1bcc37b882310261b44398801103d60fa47058e8c9327032405e820d0426264a369ce4f1d261b4c74684451d29393e2238e948da702a4709810300f6036c0db805b0da604f438c88230dfa382c23c82391ba9382e0c484791ba90b4e05483690772384c08180db036e016c0c282d303d61cc4409871d027a1b4e74a84f51d1d0b4e35a81db015206c41b483b91c26040c09b81d9036e016c2a6854109de04f438c88230de6) (q (ReplayFast.packedGroup 6 0x2f8a0bcc707104a1b5438288230dfa01ec02d8e491b9a0fb4019817182e2022a09bc03100b60fb42d58431085613bc73884a10a950346337866705fa04da052c1790a2e1d7c75580d10e4e3a5c39d92ab0372029239dcec90e760bd424d807b00b6084c5f1c5ab09591c9e06980df0e4d0bfe35886b3095618dc32b861519a103460bc85171d923aac24d8e7501a20bfc74b40d18a2e39d43af80dd01a20be47434bc38b7e1d5e2d58cca859f0be4167473b9cc21c36732800885ff01ec018805b010a0bfc180925b1cc20ae41e083bd05760bdc10683690786097c3a1873b0faa208c386875701620c6c0dc8e8707a638da0b8c1710021264e15f82a08a5f14bc1e98e34901b4a4474747d180621e3e9488e548e3f0da41e0452f810e127c07c852f08d10a9e0538e9a81a3021c01880d101ba034c06f871f0572007c067849f1d060b3c6ed42a18066023a131c05b24a105e603d803100b605e428b875f010e129c0f884691d5639d41f283f71d4600e421c82a11d7a11bc6ee80d304c60bac17e83071d0e398415f8213054e01bc3aec1430e91098e04384a708d20084131862e85430a8424680df0c5e18cc31a85a1096e47443ae475f8a2e147475a442b8916016c1f6842a8ebb016c215c43d08551d06928873b25520a2641185a10eae0a2431543f581ba034c6e94181810a0ae400f818084c7021c3a041818d6a1acc04282b50572033c10b83f482f305cc0bb818102f2098c150c3091d2d098e70180311d2e0f041de83690786499c13142898c6a0c8a0bcc17302ea01ec02d817909560a8417582fd06120c0c1448e691c8e39ec0698033057e1b8e735808a854305e425180310c5e0a84369c08708d2131c297c021019d0a860bc84a30c5e18fc2908eb682f301ec35982a1010e129c23483e507ee121c044852f05d60c2414481791d1d14be35982a1010e129c23483f7090e008401880cf01d64a62150c521030205dc0b980310dc63a4418483c1077a0da41e1926724da38ca0c0c1810da63a5a0c0c1810da63a3a0c0c52102ee05cc0ba807b0062016c24c852f030212ac25182a305123a440698033010e11a41f2808d0e021bfc40988250db21c1c00882a101610a8e251866f0cce0c2492283c10c660df42dd41818a4214bc359875d010e129c23483e507ee121c04482a305d60c240c0828885471acc290875d010e129c23483f7090e0f9403280310d6218bc067863301d6024c32d85cb05463acc74942a382e610f40c082a316151d763698e908e83131c067452f8a5e07c473486d386123aca297ce6f25c23a421fac0ed05d107c60428303057200b4253846883bf128c3378667010a0bfc181862f0c6618fc2dd418180f605e606f843d0a5d02a6058803702f100c606480cb0152060406e80d301be00c47088dc91c3611bc40c83f4806300c40f881c91d1d00c60f881cb0392071c0c080df01a600c497881df0e8239a433886670a0e3a5c6fc8e9b1d26375427c846f0da635223a0c1f1039607240c080df01a60a22393cddd08de3af2144ce971d26375429082888e3f39d46e88e710a4211bc73741df83be07c60c080dd01b600c47158e6503e20602381c70f01611b8e70185211bfd1b4e2f68e908b5339a417a8e9a85030a043284181806209fc0c043f580624bc4054811d239a388a13ec5ed08cd06060c08e89050a00c20efc03125f2072474c41818062032c06481810c5e002491f418180624bc435886b30302002432982d70c6a00c4978827d03bd0c5e9788e6884fb016c01b806b0dee204c3ad831f057a39a20efce4304fa00c20e9c705016106060ef81d3057e1ac4359803125f2196c31a80a925e24a940db805b1d5a06046ef849308de3ada144c46f1d21074e01892f903a5077e35886b300624be432d81df0c6a02a497892a5036e016c35a831705ca11bc1448e751cda39bc0eb849305ae3aa2144c6b10d6600c497c865b0d6a4bc418b82e508de077c31a82ed07ea075c14443f5806202a497892a5036e016c7558eb509263aa218bcea7051300c497c8e9883bf00c45f18635015200c497892a5036e016c35886b303be002432982d725e209f414441df815200c497892a5036e016c0ef82d704f20a2216bd24f1cd10a267548e69057a390a0efc03125f202a497892a5036e016c75283c305120bb40ef80b0851300c40e9d2f11ced06069788e7705da02c438288230eae0c8c7628e98806306040e980311ca9077e924832280630b5c06580c903be18cc2d08181038e074c1448031036e016c1568e2d13263a5c03d80db1c8e12b216bc0cb0192077c317818103a602f418b82ef05e639a416b8e7a862f06040e98e5485af0cbc15a41df8302074c0ef82ab9d360bdc72a41df8302074c0ef8e9a84ef0cd41f141df8302074c1448e9705ae06040e981df04ee0aac72a831703a6264a18bc49d036e016c03d80b10e0a208c3ab81d3095a032405e8e691cf60ad415d92ea855706040e980a91c2509de0c081d301520aac70941df893a0b5c05481b7019602f402d8277023a38340ef92a5239a02c423487090b52385c1f283f7102638543cd92fa83bf02a40db80c9017a016c15c82cf041a372403c81df095909de0c081c703a638b424e82d7036e016c03d80b105561c1441186fd0302074c03d80c9017a39a415a82cf0576) (ReplayFast.packedGroup 6 0x3a6211cc799104a1e9c23140a59baa0b3c73440078062029400380db01ba037c14092931b91001e11c8007078a001c151c031252508e600382a702f30c24018928c800f001c747413781624acc09e408985de3962038c03100b60c241de83c10c5e18cc1e183690c6a168473f80711cb1001e05280310112152c277807b00b604dc11c817905460a9c004849b1cf63a5414082f1087e06e400342a3814a00c42a586670d621acc33883070c5e18cc2d9865b0a060a8c74c4179847204dc04480a500f6016c17582a7093605e40b8879b10261c2405881b9007e0a02175c239026e00c404482eb05fe124c216843f0872366c74a808708d20c241fb862f0da63a7a216c089026e08e417582ff09260294018854b09de151c0b486b50d6610b418483031d2639ec7488e6908de471c6ea82e5036238b425f8189057e2a8a216c2eb0062016c33786670c5e18cc31a85a10b7618fc7498e830a5e0ef421683c30dcd0bae337866705d618bc31985bb0c7e39741778e8285ff08e409b80a5006202242a584ef00b619bc33382ff087e3a5418483bd0c5e18cc1e186350b4216ec31f852f1d0610c4373c79f06461e043b0452f87ca0fb43c78eb085ff08e405280310112152c277807b00b60bfc003c0b10e0a1c2441188130de61e6c003842885ff02940dc8e4506120a0674991c71c5908e609b80a5006202242a3854d0a9613bc03d805b091a10f414092f104720a9c0048e691cf60bd431b84b90f6a1edc40987810f361c3c21780b102ea0bfa11cc30704710a0621e848d026e029401880890a8e15342a584ef00f6016c1be82a702e214bc0ba8281016114be333866f0b7e1b9c38f437d887a123402d823905d60c241818e691caa084c1be842907ca0fb43c78e9086fb1e5c3ce88230faa1ec43a184b904c218d42d08628826f09fc09b429d86fa0f0211cc48d0c5e18cc31a816d8b420a7209bc089014a01ec018805b01a20a9c24d81370e4e05e43cd88130e1202c40dc816d047238cc71682fb0a5d08e68e383d31d2505b604480d1054e126c03d8031026e1c9c02d80a502f21e6c4098709016205b40ba81b90f2e208c37e84610eae08e46e34179893600c42a584ef00b605e41f283ed0f1e055c6cd842e8f1f021c234472785d64a441554179893600c42a584ef00b610a4218843f0b56397a09bc08901a20a9c24d80a50062151c2a6807b00b610f40bc8281026e16ac3938e5505ea0f4c05881b91c4d04de02d8089014a00c42a584ef0a8e153406882a7087a0a0424d86670cde16fc03d81370e3d1c9e0ab85ab010e11a4728802d25991c7e24d92cb053b10bc8e884b88503126c8e74179887a022406882a70936029401885470a9a152c277805b07da474a09bc17501620bac17b87d08113029425480891d1e00fc01880cd101a022605284a909420224749803f0062033405284a101124a447494089814a12a425281370112002428e8e908113029425484a10d621acc09b8657054e022417a843d094a122403d816900b619bc33385bf050217b40bc80b102ea0a743068cd0850300c402d8e8102ae4a120bcc70910261e6c38288230f6210f402d83ed085610a42d584ef1ca6150431b8726826f0294252813702f23994748417982f204dc05284a9054e022425086b10d6617b438f8ccb0c1a0a04668471f887a327c33786670ba616d20bcc137014a1294066803102e605dc28e8e9107820ef41e9836906fa0f0c71992671bfd04de0528089094a0334018813702f24a447484179814a12a4333866f0b7e0a9c06680310bda332c2d5878e826f029425482a701120bd42528489019a01ec018805b02ea02c438488130f361cfc3e882130b5610ac133871f1d21022605284a9011204dc97880091cd104de05284a909421ac435980890cae10f415384a50912033406081690cde199c2df8137056a0aec0bc8175053a1b9e2d582ff1ca50a769658ccc82f305c403d805b02f23a0431b8ea882e30bc417b8e52826f016c0348e671ca216ac96e408981124bc47328e688113029425482a7094a128424480cd018201ec018805b0cde199c2df829d0f6602240b882cf1cd239441e982f7026e271437341719baa05c41e981b91b950226359808909051ece73781571d220ad496583bd0666333214ec0a50912033403d803102ea05cc3d9829d02e20b3c9488e6882e3029425482a7094a12246e881711b9d1ece05284a9054e12942448e6f1cb605c617b8170853b00cc1f6808d0e021bfc40988250f361ecc14e47578cde199c06885bf1786471c7198e3b1c4e17b43ab4bc39d623b042f68bc29b9338ac8e38e829b8f371c8e38e29059e372a6e3cddb059e39c25e1c66f0cce2f0c72e4be38d621acc25584911d5e12d618384b50c5d1d7e21f84391d411cee31b84b6800f001c03747278a9a12e225ac6330b66196a14ec05b087a10a414e84b482f301ec02d80b10e12204c3cd803107da05e439d80cd0a9613bc39384288e77021438288230de6016c15c82171c7a00dc0378727887e397a0bcc3ed010a016c058870910261e6c01885ab086213bc2a580cd057208342564171810a01ec02d80b105f20b3416782b505720aec10681710e0a208c37e807b0542375a0b8c07b00b602c438388250daa1c1441186fd02f200dc3938e5b1b9e0fb40b8472780b6))))) (q (q (q (ReplayFast.packedGroup 6 0x16c0388e13055a0a9c0418183258e00ac057807d05ea17b474884691d1e122424f84a501523a4c74b843d0386235a057c00705f239a2055c71910461c4408f40898a66351a038c00500621ad417e80090152384c749808324d2060c00e8109011200141568e13258e016c24484a709523a4474b8e8f07da01c2044c089019d02a6002803101b6034c06f8e351bb64a6c70d40a589f204f2044c0eb01ea06d2038c43d09f201b4214806fa5061bca004c4a30471001e00280311c2639a404192d10305001600280db01ba001c0048e2b007e0c2493640098546001e00280dd1cf609fc0378007000a034c06f80091d263754153846f1d2217b472a82a70cde199c2df8e8f0b5635d2037c00501ba39ec00280d30149002600280dd0012128c11c8e7a8013001406f8e92800b0344002803f02f20016747806f00121224002800702d200c435a849309323a5c74885470502471c237846b097e06c46ea875f03122c12004c0d1001200fc0bc80099d1e02ac0548005011201ec02d800901a201c497882d701621c1c41287a70e0a208c37e80071d260a9c13e8e9108de264c6ea40ab862e01c2054c00500e20c1c74984a30c6616cc74c40719d1e0014044807b00b601c415580b10e12204c39f80a91caa1b8415340a98cce01c433785bf055600140448009000e01ec02d8e551cd20a9c04285ab1aea12b41068609056e0aec7544071800a01c4044c1b90502055a038c07100de0344927807b00b602c472a870910261cfc251805b01561684314863f1d3101c603781df1cd101be0028e9280130344037803f02f201ba002c0d1000a1224057848d09223abc5f18071091a3a3a002c0d1000a00fc0044005800a00c4004830907820dd40688e7f0152022403840a980620c241e0836900f6016c2548e591d560bbc0e0831d0162056c73640099d1e001625580d1000e19bc33386b10d6603e432b800500120cc42df828902e2394c2d586091ae9001625580d10d621acc07c8657000a10f4003803100b639ec0548157054e152c2a38637051213bc2a6816c815303e414d92f10b5203440548e7a853712ac06886b10d6603e432b80070cde199c2df82a71cf60a2631b817081f3001421e84ab01a2001c35886b30c0a03e4184862f0c66196c2e585c9235e34aa07cc0d109560014131803101f2055c2a5854709de15341be42638d621acc25a40f9887a034403d805b01f2493c72740f980de03e41778e5481f3001403d805b016239a40f883031cf203e2037c0d11cf5001625580d1000e1ac4359800525e201bc00486571cf6098c0ab82a71cd2129431b8e910bda35ea131c0d1000a4bc403780091cf616a4054c43d00f6016c058870510461ec439d82a680df00140668031095201bc0ab829d255501be00280cd006237ac25380cd087a034403d805b085e0c5c002c43d09560344003866f0cce1ac435980050cae16fc03782a702e218dc0548e7a82e335ec30a8d768153016c72982890b564aa2037c2ab02e20cc2002c0cd087a0344018805b0952001405681c102ae398474383bd07820f0c1b4806f0e8239d2037c0cd01820ae415a820d05764a5a002c4a9019a034403d803100b602a41e08369000a398474382ef0162056c25b400581a2001414c806f1d8e0bcc729406f800a00c406680a907820da41de83c3094e10f4068807b00b602c438488130f361cfc037829b04c6396a14dc07b00b602c438488130f361c1c41287a70e0a208c3d8843d000e0fb4215846708521684277862b064218d414f82eb097101be066805b1d020fb421484f91d6637da002c0cd006202a41de83c3094e030421e80d100f6016c00282b9056a085c15d84b70a5e0bbc72d8e3d006e01bc37986f71046204c3cb875b08560c942d0829a8a5f0334068805b1d0239041f6803700de1bcc41187971d0a10a225bc0cd018210f401883bd0786001415a82bb00b602c438488130e7e4934144c031019a0f041b480c12542394a002c05b1cce394417780b1000a0a2438240a9819a030421e80d100f6016c25b8e690572085c72a8e7b1c860bbc05444b7894e033421e80d100f6016c217d24f01621c1407c88230b421ec43158635096d10b6281854a85ff0204043848284fb0fb413e42eb8a6632920abc1c11d2d034613f80d081f31c24409879b08563a42068c0312526034474980f9000e00c40ab82391d1e0a9c72a866f0cce16ac2df898d132235d465880cf0c120be46bb8e6906520a7c5d1423985fa20620abc0d11d263954003866f0cce128c74785bf054e16ac6ba86091aee193474c40d185fe39541758007006208e42a5854701a213bc2a682a71d1e19bc333843d02ae16ac2df87971aea208c30487b1097108e6003807b0952129474782a71d2216ac1f6823908550f963cc83c5904a1e9a17fc489091a12440688eae82af016c21e815685d70bac747400580b602c438288230de601bc00284ac85d7001c03d805b0cde199c246843d05d6034415585bf1d2e395415381c10b5602c46ba87050e12182441188130f621e6c25c853302af10a421783e507da1e3c0ab8eb885d710f4246800700f6016c33786671d2e39540e082eb054e0aac2df85ab016235d438287090c12208c40987b10f3612e4299842e85d70334246800700f6129c74883ed047210ac2d0862b0c82) (ReplayFast.packedGroup 6 0x1f41d248258d3a0514280430186020ef2411c3fd0b15206e09784ea903316042bf802e901701ec03e83af101507ee0fd856e9027484c1e441fb83f607cc067481182620d9a163c315058d203e155877a8e271c4c164480d882e1392405c93111f2202619f83a68fff01fc03e87f68ffb0d143fa47fb868a1a9a3fbc5770be91fc611788f88fdf0c0496447ed80fe125c0e947e9810203a406747e58d7611fa3f1c7fb0f1d1ed607b87b48fb71f64896844522491f6621c843f224d1f5e30184848fab02ec05c862e8e5f022c39781ea822b04540be475781ba0bcc10987568fa707241044587813606c21f0c5870cf50f661f083d90d791f4626c84e48f7706943dd47cf841e0b4c463825e8f9b158c10447c982b204d23dfc1d502951eee0aa82008e8f00cc3a346498c9e192435e47b981a61ede019805a8f6b158c10347b38bf61af23d3c1d70f4d1ec626c92208f5f041c0a9472fa3ae1cba3d3c30923b105be0b781ea8e8f1d1c02d47a5867e0e823d1c18d023d1e7e1ab879d8eca1e6e3c283c68f3315740f5429d8f2e03a414e47978c96191c35e4795817202dc1de478d8de60a8a16ec2dd05b61af2388c13d24fe1c423c5c1eb0eab1d543984781823e029605285a88eff0da41db4757857e00cc3ab42e38d661d8a14dc4bf05350b7e17186bb05bd1dc6260865a8ed70c241de4761835202723afc3c3076d1d760a1805a8eaf0aa43ae805a859b00d4166805a8eab1c5408f43fb8e3a0f221fcc3fb07f219ea25ac05b172612d23a9c309077d1d3e3b687628e970bbc3a0c0d7007a0b0c3a047478dea475c046429d853a13323a1c1c124f91d0603c92be815301e405444ad80be12b239fc68524711cee0dd9276816306ec0584739837625da150c07905410a9617982a48a8b00142a2406b888e478a02dc05b00d501b602d806c84bf017c12f408f80f2023a154c07d055105ee03d817a811701e4045446580fe1192214c061085110c6030843084cb017c132413d80ba04f209fc05d027d050602e81408277017409d446380fe118a046c07901191cde40d880e8e6b206c3f6473390361efa395c81b0ee11c9e40d87e28e4b209c3a7452f902614ba38fc8130e6d1c5640987148b67208c2d941d39046074a25bc823096d1c763c6878a8e331e343bf47178f1a1daa389c78d0ea91c3e3ed87d88e171f6c3e447098fb61e92383c8090fed1c1640487ee8dff20243d146f790121f92359c82b0d651b9e41587f08dcb20ac3f446e18f021f5a36fc7810f291b763ea87fe8db31f5439c44d78ffa135a36ac7fd0fa51b4e3fe87328973209425c46d1904a1cd2332c8110cc91ace40586648a571f3429545e18f9e14aa26bc7bb09ad16ce3dc84d680231b9400845a98dba0042297c6d9002112e636a8010896f1b4400842fb81b6016c17d44b5820601749314489a4de4a32234c08523ed0ac604282b088cf1b142f042b9810a0ae2159c08505650ad604282b4856f021415b414b80ca052a0a8c06502a1054e032815280ef018c03b409d810202720a7c065029d0536032814c82fb020c0be400788c2001a217c693240110b603391a0885700146e043f5800a36fa1e7c0051b790df60028dba86ef00146dc4375800a36da198c0051b650c960028da6864300146d2431d800a36a2051c0e101fe061c01a80a2862f17fc35e42fba5de01aa175c1c700ca055493a42d7806a0b3e06e80a381460b3637a88250e26047a156c2c90ed20aae404875285470374051429d88f6472a14dc6c90cb50a261ef86bd0bfe0e4c12b42818d9a479213ec3af0c060b8213ac6c704cf1a543574263a5761d1a130c6cd075646c211cc1cb0a9500c63a5872a800f055c0188157000e4952106c7810f5d001e148800683bf130423f400786d2001c0ab82fb079e0ef40eb80050a8a4b8c53e400783be055c17d83cf077a075c1e983771c4a01fc00382cd059e496c15d8291000a36a46d585451b5a368c081803d03120354045817b0dfa208c392400782ae0bec1e783bd017a0f4c1bb8e25052200146d78db105e617b40038dc483bf055c1bb8274830700146da40b181fa04ea004c67102b61392003c07f00be001417e80091b7a001c24580b10e12204c39f818304ce083410982b91b61060e17e80050b4218ac3208dc282f300146e14171810a46ea0b6c2951c41056e02591c482af001462240fb80be098207cc0850d6a1acc94582b481a31c2c05840af81aa4b5a054ce6b011d01c633386710859001e0028dab01c636f2002c007000a01c401f40a58ffa1c5a038c179000900c61e792e6800f0a8c002c0050062016c0388e131cf60ab40419253030602a4014802b01f602bc74884691d1e033424484a7093e129400382b90b520a9c74b807d0386029405840af800a0ab4709807101524b1c08e807f015e39549788e6905ae17b415380d124ae070c0dd8e971c5a12a48e3826281a3124c74740af80fe00141568e13010600c40c181091bce49a40c2807101524b1c05186f5104a1bfc05781bb1c5a4a6c0468dd4815f01c473d8005055a384c0418031030604246f380a901461bcc41187190e0a0bbc03f80fb00b602c409e8489092a13bc2a58e96814b016c38287091046204c3d8871d015e38040528ebc815f10f439d40a98062036c06e86df07e901c6002811d0062)) (q (ReplayFast.packedGroup 6 0xeb4094839e9d03031c06180630a8e10aa73fc8dd120a08bc4df4e7d8eca0d5a73dc5750b1539e673c8ed1031a3c4273cc193030e3b3a73bc22f0b2139d63b3817e9ce317e42cc4e6f8bc6260a736c0631ef610f48c0479f867a1e7a735c6951cb939a603380630876111c79a4e6792d220ca732c0631efe16ac7b54e63818645ec2d591550ea6464a72bce4f1cad398643988670a1221b272ec0651b5d173e06380b5085e173c2664e578736395c06280c3071e0efc8ae4e579cae39741ce8e5b00ca415c21f886700c6179c72fc40b08b939761cd8e5709ea0e3c06180c5077e452272dc06500c63dec78684f51ed9396631785bc9caf0194282839d10d939563438e509ca7019428280c7016a13348c7906122fa10fc27a895e9ca318348f84e4f818e030c2a34e4d9c921af2725c0c3016a08241d682029c93031c05a85fb0999391e90b8e45878e390e38e88349c83004c00f85ff0c06095a47cc3b311f138f618682969bf3031c05a8df89c770bbc2564e37837e484271ac6750cf2089a073c20f05ee03ea023c04701ce01da013c01b0042009c01687ada34e13a23d4c48b0f23118c1ff87910f511b7605d80b90c65188e29787490551119623286230dba1eb232cc2bb057e0acc79e430b80ba070c185415582aa053232ac6550d6e1962719c18502e649a478a4e3186d20f047a84e2f883a014c2ce4e2d90261aa20d0c1a111ad04261d981b1036a04249034e2b8fc6120a714c4610bdd389e3648e25898615c2710c06500c607fc0b34e1f902e38768da858a9c37136434e867a9c2b15dc2c54e139c261bdc2c6865d0cc21a94913835a9c271da440e835b0cbe1a922e2c57d0b89384634e84fc988b31141ac4d758c1215dc6ba85ee9c170d2c09283669c13181c2bd85ee882b0ecc301809b05c9100e2018415005d201639388049c0f15dc2c6896992d21f9a702c081010a180412882e69c03090c16f4dfd882211722e2c5c50b3137e631f84cc9bef46ac3604ded8496166a28ec51d1bda0e644274df58bf637f244bc6f70ed1225640b86a4910f0eac0408085066637d2424c081010606ca28ec51d1091217e34c850290930e6442f451d9bf214741cc83ad1bae0f6c1e8888710920204042910905863eda424c399075a375c1e88887010a431415d8015004a0eb41448dd68a3b0e4c1cc82bb1bf20054012884907b60f441eb851d112e225470082891bed225e1e880850106420444ac17310e1147604080850106225c44a83430a3a38141d38f9b20fe1de41618defa3f64a7a28ec087010a228c456829f0a3a4432424c3991bde2122702c29f115937be0118399002a0e4c09a8def110f0a7c44342c185820af47de4e03902e1d9494f4e018102020c16082bd1f3937fe7d682bf219137f604380810986120a6fdc5770b1937be0428def1bf606240c68fec9bf737bc04080851f12061c7d24df9817e02f41e081569bef020404280831f3241d415f90769b9f0ebc6e74ded8c060eac04080851bd937d62fe82e49be71c1c3bd4def810202140418f9b20da064c7f24ded86560b926e7c24305cd37366e68dce9bbf02f401181531bbe264a377c6850ddd37366e68ff1031a3e9a6f5d1fd105d373e6e7906e8ddf0dc435386ef104137a683981931f45379e20b82569bc313342414ddf804602f40ac814a9bbb020404181f70361376e25f85709baf020404181b09bab1cdc4174dd388221f426e7cfe903263e7a6e6c18703123e32111c223044a19ea25bc05f041e12da6e5c103026d125603f849503a5372606b80e11da1371e10782329b8b073c0be4dc38d0e1b0207ac0f50396033a414c829102937068cc91050b56460a6dfc5911b7b46dc3524dbb80ca14126dcc5770b1d36de3fe85f09b6b18ec6d9c6ed103936c640991a89b5f13642814dada00e17b48174dab85de0bc48014da985da0bbc7d947b581a600cc3da81850119369e873910701ba125c09b4da58086047a6d1c67909cd366e02d86f523ae0a8209bc05d026d351e2c1869b0cf52f8e1f483e72251098e176831b04c64b3a4e4c5ff0b39270e1768211057a0aa24dac1cd021e054a0a0c1bb257205024d3c65d0d7d263e14f8609222923e604d81b491a346ac35f48338aea1632405c6090d811fc627287cb8cea16623e3c6c50f651f162b985f48f871f0c4e487c50d8e269c292898e8f8b1f143e388d08f8b1f1440591b08f8f270c3e589b500f201f42728be30f8e0aac6a387f10591202e4e192d28f971f0c4e48d9b0f951f164e187c5136a35dc3e189c90f97177435747c5938620cc08c84e517c61f143e5836323f61c6447c835d101608bc4684d9b938635de33584e49387105c4da83fd138615dc3ff8d758b161c9c3fa4d478f860e5c4e4497f8cc2163a4b4c71706ad22a60ed856c9067263c27384d917c625fc38586890a6e20cc36147c391521f0c2738d4709b225a4286897e9a8f22a4666c40b09d91f0e3e1881724353116330858a8f871f0c45484e717c701ec03f84cf09b2263c4bf85238a6e148a283c69d0a0d2f0e26c84e897471b2435e4b938d9213242b849c5867a0dc24c9c4d909cd264620b84ec931b1034276497783ee15aa454c8a9131d24c620b859c91af04240be48a98232149c454813111f224c4413c827118f1de48fd817e905718242f9482780f6) (q (ReplayFast.packedGroup 6 0xefc8a2491980ce43dc73490f4920b435c22390d487e345fc223918287df0fbc0318eef07e21ef680e8447203d0fc603183ef1dde408403287bd0ac6407c0b38445202a3a3423c8feb1fe606b41f88f908f7b05041f79023095610cc06380b51cae26c426685cd134a1ef4286899312e91ef672b89b10d021a8c40e88150dfe1ef422483fd09d6133c26c922312e9113e21f843d20510fbe1f7843f132640ac218c0c70186152a1f8c189108d0fbe4c9844f00c60194770864f1de502862d582f725ca4b6c218800d07e20fbc050836d06d622ce35188418d662052327c4f510d916f6779843b1de1113e0318ef500ca3b840a0844f1dc63bcc21d84f51de2158c4ba444f80c601940f3c1db02cd0506031854d0282113c779844f0a9a050403181e71ed5113e2a68e57018e030c032850f0a1226142a3850483cf395c75781e6878b0ecc6f341e783ce05040318f2f051a3df20f3c1411cae3abc74c81411cae15740f38eaf08663a0406380b500c63dd479184cd1c92192c1e28e4b0d790f160b08f2283cf08a40a08433018e02d40338063078a133422781e70c8a0a5a24dc57d0b35079e21983c51c92031c05a84cd0b7a193c7408e570d7a019c2dc806500c60f541b1832f1166143c6e08f7f1e163cdc420894f09360bdc0dd820f03ce12b2459c22900ca271c73f84250b362614384c6750cd2140a2dec0670452018c14b444f818e02d42198141078a13342ae8e811cae007400987090f2e16f41fe8417089e0d8c09a444f82620ecc2278e7e8e1305042ae8e5702520e642de83fd1166113e28786a9089e1c2440f48b3916607944ac45bd818e030c03184e509b2150c7bd84371ec50f162ae8e57018a030c0318f750a1e14244c28e5d0d3a38c448c42fb884603ea057c07b015d05066d685bd0aba10cc7528439087e05043548817103e20848da87650e1e1c742af85250a520a347408e5700ce019448282fb1bf219346d383c5218640ec1ae87970e720d8c1b48e8311210f1606d806700ca016401b83c521e2441c81f846b05e206ec02d90ff0fda1bca1e2c237209e419c235849b0b56417407383ed08c60f1439e4237841e0bbc01b80db0e72016c1b586f30dea0d6494a86d1046e39ec07d4da780ce019487391272276410c866846b09360bdc89985a380fe1cea17dc0db00ce019482f910121b606ec01b820f00b60bec37983c3252a168c1e3490581b6031c05a806700ca133482f910121b606ec01b820f00b60bec37983c3252a168c2d3c2932269168e033910100ca417c177873905c703ec1b48e6282833a9421f8dad0aba10cc72b80c7016a019c0a084cd22020a3486d8037041e0a4c89a80dd05de223402d8399071a1bcc731929501f5050675284391b5a16f42ae8e570b9a271c2128141130a17644df85751cba19f435f8e1d1059050624d86051cae211421f843908663a0403384250b56168c2d3910121e23924325864d08d61af487390ff06c60bc4482888d00ce439c06e8065207e01640b090a1037605046d3833d020a0b8c1ac4ea58b7a395c7528eaf8a1e22340948ead8a5222ca752c5bd1b5a15742198e811cae031c05a917b099a19348968ead1d4a42dc0b08e4b0f2d3a9603390f700ca415406280c30e7222341b48ea49d5b019c87b917b0c9a44b40329055018a030c354881d103e1bfc38784490abe00e40dd87390a520da417d875f228d3a9e34c8e5c9b5b1d5c06380c30a8e461a3abc43f1c9e465a2dec7570b7a10fc8164dab8eca0d722dec757204516e62de86690b711d5e2ae84331cae031c05a8757203a13346fc90251b56143c2848993130936ae753901d0c9a402c06e8dab0a4a26626d5c03700ce3ff417b80651fc2407402c86a9103e1c3c2af81bb0a520b4c37986f50fda475c80d808d08de3e423abc55d08663a0421c843f2052119606380b5099a37e43ab80671ff640642d582f7093618d4062801f1b56405c1f684650bda0ae48024dab80ce3fec326900901ba406417b8635018a007c23787971f1e01e475682b3200a0afc06c81d905411d5e326863508d611e43cb8dab204e031400f807f09263ab4159900d1f2636b43ab90069d5b030c05a8059003a0aec1d983ab02fa081c7568fef1f16403c7f3803305ee02ba756c06500b203741778ea9063e1d648eb82a11f0a06ec7c14dab818602d4033806500b200747fc8fdf1ffe3e1c06e8dab092600cc75682bb07660eac054817d040e06fc0dd906a9d5b019c8018fff018a007c1598ff7057e17b44694eab83560272753c28d1fe9214e4299071031a3ea2429c193030e3e8227dc6630cbe13ea2aec8530aba111c06380c30a9239b2441ce1f0d51214e2ae844710a6220c063806500c639b48ef81669107110c2238e57111a1aa440b91b511053a2633f86be91071364275841710f2162c2bb888290a715742238e891cae0464753888d0d52205c3b28529108e04c4429817f10b53a9e06280c31cba1a74752c3991d470efc8a3455d9d12395c0318ea30a1e15742848985111a3c7c0b089929d473a240318f6a9d43180c04d84869d3f0f441044e9b8bd20a4c14685a11e823ca471dc20f1c753a660318f7c9d2b15247bd4e93877e3d4a748c3ed08c53a36061801d240d3a2e06280c31d093a2621d8e4f1cd93a1e14986569d0b0f341df4e8386c6) (ReplayFast.packedGroup 6 0x25624d4c0dd00ce43047da80370586366a2b0c363003a004c718437d878a00148c08445088e45a48be856d11ba0df21e2c3c5108a24742b0912f0526461a48ec3f1052644ac223912c908b10f421f84910ac2169c8c84491a32e0a4c89b43c580ce019402c80dd078a10f421c843f0922210c8b9918f20c6465c146856721ba42f423c80370376108c7ed48438d9a031406180650aca158485d905f0e720da41df91548923440c2b09100878b019c1e290f90ac224621e2c3c50922460486b8561051a0fc2248c4470d8e1b3406280c309220efc32c838d11190f16177891d01ba1b1c36680c501860f1442289a9088e210a422c2ef0e721cec42283bb235a485a48ec06520aa415c223856120a50f1617780dd078a24724d4d1810aca42da48ec6cd018a030c421c4910b2f0efc1b487ce892345142b09148878b1b1c3648491095e46bc4ea40718b5a0fbc03189a900e20f142cb8f6b1ed23dbc2208f5b10861b34363891d00c603140618da89087018c1468f2b0ae2058446e86bd05263d0c23e8603139a3b622cbc063135201c42cb8f751efa10d42468f61051a3cbc421857102c2237435e82931e8e11f43018edf139b0b0c425484380ce018c79b820f1efa019478580c50186016436686c90d8e15941498f231e8e06ec07182ef1ea60efc1b4825f042a4b9442288430c6e1bc22cbc063135201c421980c50186019421d84371e123de47af84f50b2e1b34363891d071a0efc7a8491d911a196641483ba8b2f018c062801f0ae2237435e85fb0b2e0a4c46c8f4508fa180c46086591db923760b0801d00260d8c0d381348eb30c7c368c6d10eb1234e03188b7939a3dba397c5fd0d790f162d683ef1352158c03880c50186019c032806300b2007400983c511a61cbc7b58f0b1e6e3c8c7978f61037601147be82931e8e038445b91c906c6108c76f81ab117204d4140838d1d25108e177820f0586108a45cc0b500263aaa211c0a9011e108c380821501f522de03380631e6e0bbc7b580c500b2007c236860308f63dc41598edf09262372397c14107de16b44d483c511a6158c2b08071018a018c00f891d1e3e3cac7ad80451ede0a4c7a1872f0d7a180c23d82b31db2271c4258395116d1cbe0318f6f05263d0c07080651e0a06ec79583631b92372c0c281ab1db222e43974dcb80c63dbc1498f43016a00740098135013a3b6416188b69b930d8c35d8063018a030c00e801305020ecc09a8da9871a0edc7a7491d8ac60314061806500c6007400984371e063c747948f6503760a4c7a080e1123a47241b18da905020ecc09a838d076e3d326d4c0b500c6004c6d482c31d563b5a6d4c06310960e347458f4c923b018c0338f3305de3ca40628059003e11b4301847b1eba0acc76b8493138e00f405448dd938e02a2469c28d050e38f41b28e41098601c406380c50026007c8e48e5311ba0ecc15982570b3215f4316891d11a523761468365018a030c031801d002604d41c683b71cc623744e6c4371ec923760318f52878b16b41f789a90ac601c40a080c308d611e423b89cd23920d8c46e8dcb050e38f41e281a11b510f1600e8013003e0f1409a4da980c6372406280c3071a0edc7318da91ea5372e0a083ef0b5a26a4235847908ee273446e807123920d8c26180c5016a00740098dcb1c7a0ce41d98135018a030c1c683b71cb9398e0318f4e9cbb018c7ab4e3d80c63d2a6e5c9cd00ce018c71e4da980ce01940318f0f1e723c947b98f1909ea0bbc0dd807f0926372a46ec56300e236a472988dc80e3031c061806500e1394e1b2801d00264724718c3ad073204d26d4c0631b5247241ea8f4a9b53018c003833091bb0f0c18688dd07560ba246ec8b900c63724062806500b2007c159883911ba36a47298f2b1dfa3c6c79681bb1c62124c9404e53807a4af40474e31837607ba6d4c06700c60bbc1768f3091bb018c6e4806700ca016476c8ed11db63b346d481bb0926493245cc0c500c6007c15d82b3138e3b4c15e8ed4916f22dc1ce838d11ba22e470ec6851bcf4b0c90249cd87de10cc2d689a9098624da4e3c2bf05863c9a4a8c98312820c5446049378186031c20b854b11b33a9c73585e891a7031406183bd00c6236446986091eb1247606280c3077a018c48e89cd126e0a7c79d491d80c60c5448e8951053e182479f49a980c63dec7b68dbb1cb610ec21b8f771f023d8c14689a90d6e1ae436686c9052625044c18f4908f20c5417488c09353396c6dd856d0ea70584436437d88ee1af2010c2bf0151001e063806700c600843c7800706f916b63a981410866031c06189c7087a10fc2d689a50eae3a9c2a485cd1ca516b621980670b5a44148808df9220e18544d449c780c6379c7278f7a8b5b395c4d885ad0b56234635188d110291d4e3a980c70186379c8c084e509b2150a3a9c141107e0fbc061806500c6271c25589191bce460c7b59055051a2414149912d05de1d2c85b87390e7621cc1b484910732451c3a991848e97030c05a8161040608240c281a507861d2c7e849c782820fbc72b89b1138e031c05a8433099a0ff47408de70892460c3d086ff0f2e1d9440e83630d4623cc32f83589bcf050472b89b107de14344398975025a3974479869d0776244c6d6c8170eca48124e3c9b1018a030c8bd850d10e625d472e869d0732)))) (q (q (ReplayFast.packedGroup 6 0x14b46dd80c500ca018c009801f06420a241fa8f471ed63c2c24c81c309f20cc43cb83dd0d6e180c23d856d12a22304159820b1dbd0f766dd806307ea1e5c4c1883d00ce3cdc0328f0b1ed6016435e83dd0d5a25044c2831901421bc2198c0631efa0a26010852d01520c840038dbb00c60a244698477066205e435e86c708d90cc60318f6e851314b41908063051218fc3cb81571c7e0cc2144c52d064236ec062806500c6004c00f828906ee3d0c78284f3089e1af42b6860308f623044a882b304163b62227c0c50186018c3668da910d90a26219852d064236ec033806500c612642788437107a260c0c08f4105121ab4366856712823c7418c828d09ca3c0c79981bb1d3619d44e4428980c60dd46dd80c50026007c35e856d0c0611ec460895105663b5c105c289138d060625580c7018a030c0318477051a11e417488c1089e1af40c0820b0661113e35686cd130a25048d28db307750c8635c88dd0ad902a600380210a5a36ec219806700ca018c02c83211dd23bbc7708ee71de612640e184f905de10dc77b8eed08ee113c4a085610986260c23c8319062a3b2c054828d007a3b922b0c433018e02d426689750c6a143c7378984889f36ec06380b500ca018c1ee84cd1cc21e5c1eb816687bb1b3435e83d70ad9001e031800707ba0a4c77b43dd800e0f7421f829320590f7614990228343068422787bc8343018c2de8eee800f008400383dd034112d62ab8f2087bb0f7435c852d1b7610cc06380b500ce019414388dd0ada0a4c26686450b7212d421f910520ca466427c85ab12f912d61e2846b00ce01948c490d921f6416485c9179093a0bdc2d143dd8d7214b46dd8433018e02d4032806311ba15b414984cd0c8a0f747b583ef9e0a3c7c279855712e90f7603385b90a5a36ec032806307aa3c2c79b8e6509f225f21eac06309e225d42ab8f24800f001c0d0407180c6050474c843b1ef1001e010807107ba001c21980c7018a02d43248293099a0a1c19c86c70ace0aec1f784b506fa10fc23c90bf21be0f547ee44b5804214b46dd80631efa11b6010806500c613c44c28f0f0776193c40b8395071a1d94475920512190fbe0318f6f078a11e485c90d91faa0f5606d803705a64bb404743c5a2d611148c1437d887210fc8ba4071800e14b421986bd00e215b472481a0828310fc0a042fb8a5a36ec03280631e463dd4785855909f225d20d0c30d00c60a4c0d0806b05f624747b442fb887e3de20d0ce99123a050621e919080e3001c35e80c5018602d40b083db041215a432480398c060ce2010c14107de16b40388039087a10fc01081a1052646420d0c439087e0f14002814308ee1af446e80c5018602d4033806507aa0a1c14990df217e4414832803701b606ec02d86f30df24a5436981eb03420ce432291990b56039a0d0c2d903423f740c4909882870a4c8ba402180e200e41f785ad078a00840a188dd0ae1050e1f785ad00e200e4010843f0872019c03288dd028642d482790f10fb21ce41b48e8b228108de10984ac82870fbc2d68071007210fc01088dd00ce01940a190bf220a419489c873906d23a2c8af414387de16b40388039087e008446e806700ca050c81b9043207e0a34177903b00ca10fc033903f041e036c0618059034240cc03d81b905a61bcc94a82fb03a5050e1f78071007210fc46e81410186050c853828d01b606ec86682d30df21b4c0f581a1210e062423c8fc082870fbc0388039087e23740a0806701ba050c850828d0376430c01b805b0df21b4c0f783c321d20314061806703420edc83e83690969050e0388039087e11ac1be8479057608dc0a1807f1fad0df603880390b5a130c1f788b906fa105c21988d900e200e421c83ef06c615844a8842508da0c54473894f129617441178e131b9111b648189b9089308bc1ae88970b210df641c823785de10fc23581431f563f5c14684930e763ec20a1c0dd0066366a010c3c5028610fc21c8005018a019c0328059003e1af423b9173209e43c43ec856308da037417790b522da06ec301847b09260acc7e68021222d050e21f8439087a00148c8916f226a15c435e828d02c2436c301847d139a3f6201cc3ef0b5a01c41e2800500720fc40a18445088e4594146857121aa058446e86bd052644ac301847d10960b0c7e7414387e200148bd844322ce0a342b890d702c2237435e8293225a180c23e89cd1fa100e60a180392305036617980d8807301c40a185ad07de0df42b190b701b6050411b91670072016c03290550ac642dc0dd80db00ce43dc06280c30df21b4c0f783c3052644b439c83691d4508de032814320aa16b41f7807106fa158c85b806721ee12ac1fe828d0892435c3d091b50eca0a4c11b912c828701c422285ad07de0df42b183c5000a050c85c916b0f6e11dc35e8e8b22951ede03290590376036c03390fb000a031405a801d00260da439c9131071a1edc23b86bd06c60f5409a83b306711ede032905900ce43ec322918905ee002a0a1c0710b5a0fbc1be85631c4e01c422285ad07de0df42b183c5028224dc859814305261f6a0a1c065209a06ec06d806721de001439c8369227e38c41e183cd03de1af4398847b02861edc7e54e31818a030c1db40218066008249bc5ad07de01c449b837c9b970c544254937886624da6e4c9d5062a) (ReplayFast.packedGroup 6 0x59c23d81b5108d02c6032806306ee10cc06380b5099a1e5c82c40a38616000c21980c7016a119426680a3016207a403183770f2e192401a8fd522620db497682a283d3031c05a8433099a3924237806306ee1af43cb86490c86462417b80db00b245e489887ed0f1902c606380b508661334031837700ce1e5c87d40a38866031c05a8465099a0c2c0018067014607a432680b121ca0a344d440b18c9a18d406d8035018a030c032805900b61bcc37a86fb24fe475c956836d1f2a3efc05882ef06460da43af8fc483d3028c185800301b600d402d86f523ae0db47ea40a3818e02d42198465099a0c2c00180db006a03140328013003e11e4237832100b61bcc37a86f90df607b436992ad03d2028c16d809d07620acc12b85d907de413407e811e87df00d4033806500b243ec82c9179223203f41f740a381b6031402c801f01460cbc322864d056612d424791890fda45e2247c2f705e6446a051c63501b600d4033806300b20a5c31f848f014643cc87e82f10fd9028e06d80c5016a004c00f82ef063e0aec04e81a30566028a247d12900fe123a051c3c301b60bbc18f8555014641e22aac2ef018a030c15e87cf0efe442a25ac06700ca40f487990e3218243f403f82f5092e1cea247c06700ca43948209125219603f45f184b688cb0c2c00180db006a11943ae873088cb1534185800301b6030c00e81eb030a119423ec17d10a511b6001830b08ca064c08c846d08ee3f2c2228fd088db01947ca806306ee47247e981671fa236ec279886c88cb11e4227c11909d90c8605a8185002602740c380db006a030c033806500b2007416a82db02fa424c83c9083212241ec81883e905a603f41ee86f48617000c190830a886315642ae43ef87d20f721b6c19306d90f7603e821309710db606a808c8617018c0328119018600741858ed906da3c4c0be819d07b90db608c836d07de264c4b9817312450fbe4c9889c86db018c0328f0501fa06fc09e871b03da4a3c1858ed90232061408f817b00863d6c2398f670a423db41b683dd82ce0f564c9886c86db11f40318377018e030c0d486bd0aca264c2a1430b80c6019478280fd1d1a3c4c0df871106150c8603180651e0a13bc7b584f308623db2185c03b0f450bee33584e68513105c2cc820b8cea13aa0d0c5d913410606284850d1cae26c20b7c6b7090d037e03386990b7502a60b7805a814320743544021853e468a005c60d0b5d001e3068dc2800700842968dbb00ce019403180070016068400180a9093201c40508f471eea3c2c79b80e505de13e441e828d06163cbc932820f04be0da47a980df041615a206fc0c3016a0bec0b08e9e814302a42968dbb0866018c21d84f1014239844ba8161096902866dd80a08153018c2968dbb00ca3da47b58f050aaa13cc4ba80a18ea615aa001c52d1b76019400180a1088e414c279886d073a05844c2856b0a1e25d2050c3f1123214b4032917b225a415406f848f05de070c1468905006e02843a590b70ab220fc39d40a1818602d402c85690ad61b340b08201030a06947e8807905861b8a001c52d1b76019c032843f087a440482f80032269002e00380210a5a019402c80a1000a02a40058439087e0a240c08fe32086413c832832101ba11dc14691cb207640dc01b8479037a108c7cb41818042001c05080050152002c21c843f051214b46dd8181000644e20c0c0210016001c0508005015210e421f82890a5a36ec0c080032019060627c80050a5a36ec190879713060604198c0030fb10a262968dbb00ce0194800903f21e2441419084f90511002e0108007014202a4002852d1b76019c032800b21ee3ff481e844509e60c8487790fb05131e5c144400b8042001c05080a9000a14b40328059001641547f09041088a0c8406e82ef209a416423b828d239640e481a846b006e06f4828805b092a1bca005c021000e028405480050a5a36ec005900b0fb644b4190847709e61af4898864b051306044c1400b85de028406e80210386001c054852d1b76002c1b4836d06d60a24279886d073a0e544c2922911d50a26002901f228e0c84105856d0d7a05841e8847710c20a2432383c48513180c6e588888417031406186cd077d02a6002852d1b7610cc06380c5018602d40338065099a02a41058289203e44b482a90f70f2e237485b873906d23a148a342898866082c6fc852d1b7602a406380b5099a001421c879708ca23741448331093214b46dd806700ca40fc88390a109f20a34178883d0e76430a198c0dd087214b46dd806500b2000c81b904f037a0a3423c903b1f2e00dc2114003893201640e184f9107a000a144c439214e0a346d3400381ba0bbc0e981370de6000c02d420b8a5a36ec054806700ca0164144837d22724414832846b08f2037417781c3231a082c7ee42898a5a36ec054806700ca0164896905521ee0f1406e81c305de11ac23c91771fa2082e24a80330de6016a054c433087e398405489750ac2155c8118161217102a6284850d073a26c2050c0a9000e00842968dbb0866082c0508e6102c20a24278856107a90a26032806307dd0286219852d1b7601940318f471ed63c2c24c81c309f23df441e806300ce3cdc0328f0b1ed60fd406380b5099a01643cb8df911ba3dfc7328f2312fa03842e780a11309082e05480070042)) (q (ReplayFast.packedGroup 6 0x61c7d1404380c604640328167018600741d6817d10b6211c43781731bd100e629684f91b7621b200fc005002600ec00180fd0ac636ec021846b08f2007c43684f90071010e00285631b7600ec0098439087e019c878917302860cc200fc0030232001471085631b76076c009803b087e03f42358479007213e400f8e2d128100e60098003006a10fc033919722063f6c8c5849100f20fb415186f3096e0a3486e401f89f20232002c013000a007c29684f91b760234436401f8026001400f803b087e000c21e811900ca018c72b888d02ce076c2af87dd0e3a0e641e48958803f26c401c8e56800b10cc009803b087e000c0028119018e030c05a806500c6016c72484cd003e21cc0b380430c961e5c1eb8207244a0ecc35488f3119624ac40b833f0eca0d5c11781a08087004c00f80390eae00ea01cc52d09f236ec4ba401f80b6004c01d843f003e0df423c8fdd01a614a43a3401f818e02d4219805b099a000c01d8013087210fc07e80670c9a00e43ec90f105461bcc93f801f0cb100e6009803b087e1aa440f870f018e016c001843d0232030c033805908f2264c2a18043083e13e421091031fb600e42af405b80b6023e0328e4f0a09016e009803b087a10fc06380c3008613e42a1918e8087000c01d8013087a00d421f80fd02320194031897510da1aa40b3881f03b61c3c2af801f0a5202aa01dc0130006046401d84f50086264c4ba850f086602347304043802600ec21d8043000613d408c89930232030c032806310da25cc0b381f7113a38cc4914043800600ec00984f50232010c02d808f0ac607dc6dd889d0a4e25ca047c99312ea143c046c39d1309016e032886d0a0a14b42b1808c808713d408c806500c6059c02184791d1a016a046c8731cae143c446405b8232018c73c81ad108d010e4368119178500ee00180fd0026018c01d8f230376016c246842109263dd409e8f710e3611ac8eb8f6100860db42378ede80b7018c001811900ca00ec0b388371e46004c04683691ea63df40dd806700c63cdc07e80c7018601641498f4705de038406881370da613bc27c8e5b0a920314061854d00b5023641b81bb00c603f402c808f255e0384046408f80ce018c79b82ef011b3d1c1498f7c8077004c0018063007601c47ba8435091a3d84058808d01aa023c07e806300b24abc03c807f1dbe11cc7b8408f80c600ec7ba80030232031c06181c3014639b2046c063011a0314061808e8163019c0318f3705de02c206ac06301ca02c61498f46811b018c058403b80c60fd400980030866031c05a80d5099a00ec36583d71c9900ee21980c7016a000c00980d5099a019c0318f3701fa030c103818502763b7c01d818d09de04fc38d872123ae499404680d71e8e19147bf8e65050e039c797413f80c60314061808f027d06360318013018602d400180d5040e031c09d8edf030a3a54001803b01fa004c055801e8277018c1fa8433018e06a414e8f7c81ab03f40618063003a15342b18dbb1ef6070c24c84f9003e21b439181f70dc2227429d817d1e2e06342908edf08de3dc2058c3d11ea5028e4c9854a811f1dfc7a9405b8ebe07ba01cc03b00f203f40dd836d01aa1c0437e92b70a5e074c12d813a803f070c27c813c8027028c185800300720b3c009912d088e44ac23c8fbf01a600d400f86f500b5007e0698035003a475c0468185031a0b6c842401388660b3c0518003061600d406e821501fa007c058847912320bbc15186f30dea1bec94a81ed255a0a34482820f01f6168406180b50026105c08f8185013a0aec18d831f078618d4100839d0bd1007e10a80dd0186019c02c801f07e23f5423590fb22f20bbc15186f30dea475c8a583d10f6a097c8c3401f81ba00d406280c300b61bd48eb828d13520bbc00f8fc51f5e0f442cb401f803e023c36b82bb057e433c15890c684bf070c24a421581ba00d40329055088e414c02d90590dea475c23c8f95011e0b0c146903881170b0c10782ef0e82022c1e187010e3e08546e3825f06a60da41cf408b8586022a167c44f00050ace18a83ca80730acc1ed8038859b45ac221917e8073031405a85fb00710ace14983db00c60ddc21980c5018602d41f882cf059a0acc10042cd87660b32167c0c7016a472c32484cc859b0fc41ed806306ee031406180b5067219242618e4b05670e341db914a81630fc423c83c4815306a435e40a3814602a48528293217102a600180a30616030c00e80a9030a11f4001830b014602a40c28067213e0a8c85586fb255a0bbc06e80b50026027415d831b078642e4033909f01620a3484d40b1818a030c2cb40a980ca40d407e806705ae427a051c30b00ca028c15980b1015206ec829844720a902a61858003006a019c03280a921ea414c89580fd059d02a6185800301b600d419080a881630b34190830b0566000c06d803501620bda190c54d08610bde032829320b10b3615980a30616000c032905301fa036c16642b38146000c061801d030a061c159817d21290ace00e81850186000c185844302fa0aca16dcdc522390ace0c380db00ce019402c885320f640c48489097037611cc849829300fe122c84281e985460bbc92340b1837602a2051c0c50186019405181bb208a02c41e683bc8163028c0dd8065037a415c001806306ee046405891c908da) (q (ReplayFast.packedGroup 6 0x2caa482c12909d9240e60b8525184123ae285850f1a391916298864491d335cc2928d8691cf14dc2988d5691bb23746b68527165d237629285291649236604b8419090d234e60a8525183923464688abf0a4e304a468c525119714a455e48c198e6149463548b999e6149467c48b395ee149457c485b8a6e353a2c7d1fb0e4e0d6c42d858e91571394453c3fd107d22768db86a2912f0464902486f8b0208f42cd45c18bf215f42e085988fb30ff408c87d890db1a6433d47d98fb236e2430c26b0b0a089a42dc3fd023213aa32ac4a70ca9214e0708e3a909746a46d888150aa646ac90b484783ca0f22422c6150ec249846e143258bfa0c92421c6eb0d492106302830d0cad20fe6de8e148f530c343d4483d8ec2498440f48398a4a2c8241bc82d103f185434386be90370cf445948098a661afa3fec4250a1a1a9c40e87050b5d1fee2ba868123711fb619e868f0d650cde19b865a8fbb130c2d647db8af6185421847d9912e0d723e7d2f30cb51ef62ec865a8f7739142d147b78192080238fc71f2351035619a80d48f6b130c2b747a983b60f2a3d1c4c30ca11e8634086a48f2f07fc2b6478d845e1dfe19e83568ee308a43a047618af618542f7475f83b611b23a3c33d0e8d1d7624e8ea88eaf225c1ad4753861a0b823a5c4ab0ad11d1e11483568e8315f42e0859a891f1724247473b8d3216d239cc4a70c651cbe1fd88348e47091c17047218006258a38fc33d12651c4e235849f09ca1c4626d878e8e1f143452f418183021412380c49f09991bf605d878e8df3079454146f58d3216fa371c5e708ad0fbe1d583ee8dc305cc58446d7824600ba327d2270d5119363c7849f090d192e06583be8c8f07944f746458a663512321c4191035108e33f87fa81af035c211463f8a1e14346a9462d800625ba315c003127d18a60f28db08bef000c4b545cf805200ac15c80cd0f1d157606480cb0ab917160b488088b7b1b1c35e45ad8d9215a22d3c6e71001168e34586c08b2f04640b481b288fb130c364847c800b15ec34080048b2308843d245618776480c3d2455f82fe489c1dd455d85721556016878e82831a040a08e088a8f1244198c331105d150e90486c08a4710342e244b78ece48120c9c67f03261fd225ac5dd05ed12663f98495900618e2248c6870c1a1afa247c6930b6912368fd835c8917182430a8d3a88fb0cbc32b446d8d9215ba234c0c9041111964048221253d115641486a6886310942d743f18af618542fb43ef86560ba209cc1391a790f7625f856887b7171c2cd43d78c121bc21eac71706b10f366d691a8878b20ac304837d8e0e20c4360436d8836094c2ce4331868a0eea192c33301a90c8e40b83ba864317642cd430b800623a217bc2470b3d0b8e33f91b885b71ff441542d78ba616e2167c5d90b3d059e03a8166859b0cb417442c1a53a1b0215fc60d235d0ac6345923080171a1c00542a387d21ea2150c2c11bfd04ee255813a853b017c1ee426586fa0f1212fc0371b8d096e2688522843b17ec3b840a383a2028a0aac1c702a907c606982a083b301ec03f8e191c2e01f470792f11c1a07c4711866f0cce076210ad269039e055a101c1d1016107be1d78e0483db01e403e88ab111e063445341e980f601f440441d98b5616fc3e141a1845e0b220c9c3450d4906363ff822f0e261fe20c0ce1105d505f60838992828703a43b041418ffa1a9a09fc3030c5904ee21e82cc827318343048d3880d704e47bc806b1ef904e60a083f0822f19ec1fc80e78b0a00ba06dc67f11a103563658656816b087423440b1822e481a055c1c701d21eea051c4a50a8d02360878e3881170ecc038c6c90e5d016e31480cd0c550166028809c8087012c22a8076806b080c1408200803b1a042ba8e1f0d49004e2ba800590821a92001c06700ca10cc0018013000a007421f8035087210f481f904f20be419423c82931f2e410c06980431bf2419c2d5828d20761b5c0ec80e68087019403380050026000c00e843f207e018c192843d20be10e482790650526410c23c8f9701a611dc01a811900b2418c2b191c902ce40dc14681932076010c823808b071e38c202cc06500ce007421f903f20ca10e4827843d20be0a4c82182ef08f23e5c069846b20ba124c03f805905461bcc0e981c11d1a40ca00ec06500c60464785843b086e3c247818f0f08d611dc23c82931e0e3b3477f805b00e236ec78684f100ca018c061801d10da25cc0b3852103ee05f477c407180ca018c19281190ac647240b38efb051a064c77e884705860ecc425405b932615842788180807704644c940398f1e120a00fc1bb01c204da002c00300260464033803b087e10f4002801f00e2440401c8e21052644d406e82a305de1bcc94a828d21b61f3c10782e280730014009803b087a10fc00f8067220201c40018039231e016c2b885a700ce440406e82a305de1bcc94a828d21b645543e7820f07a20b8a02dc013087a10fc4218844803f000c08c806500c6007c0b383d5000600ec00980630232019400f8167106e10e421f806700b2108402d90f1028642d43ec80db037607a202dc01308421094001803b00c60464032801f02ce20dc21f806700b211e402d8fab217e42840698293214e0a8c17786f3252a074c09c826480b73a34031811900ca059c0d688470326) (ReplayFast.packedGroup 6 0x21cc1ca88f3071a244c19e8f2f245226c24d0cf2f0006258c4d8806709ce263433586751342004c4d285d30b753cbe1ce88729e5b0d0c1b74f2b9c6608a414c82e09e5317f436583330ca53c9e11182b88faf026c3eb4e5b8ba6396a1b6c60306d912d630084b4926317fc4984f058c023c120aac10702a9035e03080d69c6f06e471b474380f61d0a792c1bb1de53c8602480769e3f17443574f1d8b3221bc2014f11875e46c26f6c3af0d79204e1d991b0864317e419042fd90261a9207ac2fd01e921de2be8dec8f9f14c490b47398192032c31742798bf2176413c83b10496166c33b881084f3176413c8721882e17e436484c30f9e19442e0873908fd09e643b85f90bb221bc7888417080e167c2cc82290cea19dc33484eb02463c6c0178065018603141de82790e413c6e040808709093c5e1328f7c9e2b051c281427984f20dfa789c5251a613c462ec85f90d9647e491d4db78d3609c42dd44078afe101a43bc5f9083a36da435c8770a1e21aa758c67f1d613c3e1d681fd03693c36296856c8e430c2c315862d0006242c3908e3f067a1c7c2ab87669e130c040e481cf03613c1e424812915f13c162c0823f0b353c0e31382b888d302e42344edb838a481a473c8e71db635b277fc4a90c650ca617382e906520ae277ec12903ee15b40d6820309cd3bee2a1929e9df30a7c1d242c5853e0b1208bc4d9022d3bd614c816907491e5615e83c6804f102401342c3857a1e92104c1c90f2a0822150c2a122123edc16190c48cab021c77a44bd897a19520e6c2f90569052e14f83a0821f0734087814a9def06c40da8e7302ad3bd61fb802e9de703f409e4ef186660ba2777cee116a93bb6014927902ad1d9e3b383569d0b02dc742451f8eee183c28f83a29d631a247584ee9861218ca4e2c68b13893b9e081801e8e9f1dfc3a789c49dcb0a7c7654af78d363b7433d4a5994b22bda771c1130cf53b865f3829f186d3b7e1a4834b005d3b761a6834f005d3b6e2998d4c9db31b0c94e83a49daf382c1b38349005d3b568d3802f0246139a769c09b09053b4616083a49c7738ec53b853714d5141e0a485069d9f1cac4174ecd8216043433d4c678cfe319a765c591253d3b1e19f833d18813a2670183ba812302440d8433186623a22762c60923e13b0625581db0ae11f8e3f184829d7f20b48da8e149d7b27f428689fa9d73133c90e47bf8d3216da27ec5030f7e13f275bc5e508ad3ad620584bf244213b426d8eb50d6e121c23f81a523b615aa75ac5710ad206948ed84809d67000c45f4eaf85323aba758c6871ac53abe23085f49d5702e405b83be9d4f2f041178c329d4b15dc2f74e778d1239da751c4c908bd3a7e29692168863181c2184e9b8bc61aba24ad1b509291996117868b0f1a38fc19e87170a26199274cc69708cd3a5618a89c898cf1a243458c668fc712943f14e938bce4662746ce430d813a2e34986c724653a1605d854a8ebf14b43af44bb898a12ec0674e839d06353c9068a829d0714346968e17150536e62858a6c8eaf08bc3ab8db89d0349646dc4e7f8cea16ea73cc6990cf6039e2c180e683bf17ec20581de9b8f16146e34e77a35614dc3614e6f8a6e2e52736c3fd138d39ae19889cc822f1a6408b44558cfe1152050c0a10b19108e13d8423105d39a627583fd12d325a46dc4e65862a46942ad83ca855b0cf41564e6389b6139a730c50b14d1397620284ea849308ec124802e9cb71a6c13885830b75394e2fd84869c9f039413140a18dee0282400c8010d51206e342881a9bef1a8c400d1b71bf51eee6fb88008dab18243dd453b81a21b5429d4e4d8a6e485a725c097036939260b481ae934f269c2f84e458d2a119a3ecc7d10fb2264a720c3fd0fa1352e29885331a9538fe90b92090efd163e117858e855b08bc1564e3d880a139271dc5310a6629a21bec37d1c6715dc2f84e31867a388e1178e069c430c548d28e0f078d387e2928bea9c3304c46664e1788162412709c5e704cd384605d85489c1f1bb43c44e0d88c248d2702c609130937fe23083fd08fd37e630485a29bd31a1c68d4de1862a18ea429c1bd10a5372e304868b0d7d372630483151309371e13585ba8e8317e43a04dc58bf2167a3b8c5f90ee136f630486389b6f17646dac24d0b3d36b66db86a4855b0ab41ab441b8bfe006c04b841b0c9936a62bd86150be1369e19e868506dd13fe17584fe9b37020404380b301823782433c00310cd131e26384829aaf160411e859c9a77048c2754d398af6181c2f84c218d0a1a0c5e4426f8b7616d4137862e9827284c2848a148f97139435b87ca965f2cbc50c4be3850e0f8a597c50b14292cae0e481ae9643182406d4a598a16143c52c4af9816602f41048dd695ef29742868a6a8c9b19342424abf862a0f1a55ec6830d0a317a4e6c6091d11254634d82710afa171c2db4663899e198c4a849c99c8a1b024e3c4cf09c926a63048817102a1fcc8d5882b0a2a3a224c2cdb50775260e30686388a4717fc291497d857a18ea4b5c5370d7d254690f84ea92971364406493f8c1217bc32e86c0926f00745de4933884a002a495c67f1255193e327835c92570eec8dc88170cc239f248ec22f1c26046448e892387fa13b248ec22f1b7e39dc32f89689233013404e490d8cea139241cc90d0a5220e2486cd690a4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20548d58bd1242e14dc60b4b51897e2d42800c829186a1d2c3638c370d9a2fc41dd88210e3a400431b83c6a0031b1c8d78c369e3f10d44804b518e961b345f886c7186e20a461a8f1f16a21bae18a86eb07753c7e2058ea115850bde20685df05ed22a62ef8fe68e971d2c5f88f9715851d2e3a58c3711520bf633f82fc8e971d2c3498f1e8e971d2c6178829186a3ffe30686870f753ff64c984d909fd20a641487dc95872b0c2938c168f6b1b243da48fd8a5a0cc2414c8fd186e0eec61b852d10513fee20b85c0920315d42d748fd8bf61b2447e8901098615c42f180f48887110c8bd47238c020eac19587229ff31a0400e83fd0f42205c47988149ccf08bc7334ff79fee367c30a8da09fef18243068d9c9feb3d2c16f4ff38aea1244229800a892b182424a8e148f771eec31c48058c1a201207ac0f50cb51eae03e87aa9fe30ff420b8e15166913fe27f856c9fdf140c08384fc9fdb09648f6435b867e0d6a4c2c60d13093fae1a1860e80630d541d180ff0f4a0e8c01889c29f3308bc8da87651f3216321fdd21b08aa20842a983fa9c07380c90d421f843e0d427f4c1bb03d5166e362859a9fcf10347b14dcb8d024b7a3dbc0b90f6d081e75f8dca817b182471940b3816602f41034fe5853e34e27f1c5f11be60e827e2c81904a23f1276bc3af04a23b5a7f0cedf1fbf055c33d4f1d8cce09826dac5fb174521be78e886f1032100c6da4fdd8efe48242d14fdb883213aa7ecc3b3035d3f5e19785fd1fab130c32d43f787ee1e3a715c6bb1c55383e18a82b31c1e18ea7e9c4bf090d3f468ca863722793f3e6a58d6a83a307449034fcd8816121a221cf6108863daa7a3cb870a4a2e12053cf47014d20162ba8804846f0bcc11b4fcb8c0e18e21ded26f07793f16300859c90230ec44084fc181c23aa27dfc37109e6485a7ded1a324ba0aa4018c03102f53dd61fe84610fad093e127813306cd3ab675680de9dc711fc24280ed01393b4e3018ed28df7180412383da81f7038407d413d875a0f8a088c6d90df503ee17892e4801f0444771400d801a003c09e926b01f507560ea814c8e231294388423780fa08da463c8c71349235e273920b11ad3d867ba8f61087a45ba7bac43508723dd24b9c5fd065e25ca7dac3b50d793ec65e68b5d045e31ca790c0f31e4137a63448de89ecb10f421a8f6490db13644364faf845e3b927d6c71d078d21de2ff887684af17fc12b4faba352480c8d14dcf810202146e74f458102020c7a24257882e3c6a00ac015004a095a424c3b1026221227d4c72f242d095e19782569f4f1ae457c459b865e194a183c5f9060d14762ff859a876f02fc05e851d076d3e96043808109013c0e1c3851c995b09c419785fd0b9a0a5c1c6804705d20b7c35c865b0ca603cc781801900ed082e20b820b12610f5670a883f0fce197c1ea489d913a3852573cae7195a2b962948ae495cf149c2928ae69aeb121c24183fd08c235d2459c8b30a52149c6784fa3a442102c26d864c9f4304a447c4f9d8b0208fc4984e8d882e39f675087130fad25ce1d7824305c10d0674683c882370d0408d8358895b25cc1e441f1a5da07c20e1c1c3095925fe8da897f1cf93e6e34292c30efd3e66330835680df01bc1f6421d8bca0cbc10e4f9783fa15b2225c44b0b151fb62ba87ec9f2b1a1417e4f93944608bc54840f581ea19427c8c69b06fd0e9e19f829f074d36b62bd86071b593e3e37287628ea7468c1e382990ea53e262bb8f890d493e361868dea9f170ff43314f89902e205441f83fd11e51cee2e9873a85a703741694f878b8e15f47c2c5ff24753e0e1238f7f8c02166a07ac4a901e93df606e82ed042200dc15e831b0da208ca0a2c4d90d3a0514281478b81fa06ec3c547c989b2264c27280550f91209626c88249eef19fc41f4f7193263db602a84e49ecf18242f84f4789523d1a7b1c5ff0b3d3d76261847e9e970c0c15c4f498ad203dc2b64989931218f27a3c3090c5d3d161d681b09e87085418e47c9820e1f22019c03300d9054e342868318a5044e08981529e832d4c0bf8b709e7f01f403d8f9a84c7084415e82629e7b28642998a149e772c1c2988b048f331b1c2b840e381c61e620a8c151029e02dc00b807687b715f41ed437380ba017c1b94ef3a56e14bc2698ef282b3056479cc107029d108e28584229e6f1a0430a86be9bab37543614f2b8c1212546fd48058c7220142c544538e0a20c2183c3350d961d042ec865b0ca6167c25186330dba0c1c14b83990096114c03b46e9800e1ba44194deb8aee1bdc3838f2b0b1926c630491ae893312642f7405780ae19523a7c68b0e9d26663458deb242d10a60e184f31de50fb624983ed085125ce4d8878485af019c16b496381be25cc4b18e571e6e266429280de9e6f037c28584549e6b395c34a89629e6748240bf4f2f84ba16c26d9c6a1073d26c63bb89a4935b19ac91049738a4a25ca4d2c33f074515462a8863892eb10e48b8496381be14cc298897290e714cc4af40df9e5e26c4439897501be26944b189ad0c1a0cc42968dba92c7018c00189630bca36ca798c0631b67130422f40df90e625d4032800312c6174c38480de934318ec4c4cdb30d49244e19f86b291e71d9419f86630d6521ce79789b110e61a0c1c68395122623cc19e8f310232268426889889e63) (ReplayFast.packedGroup 6 0x462427a90688deb18ac0328dbb0e1214b437a89590d8e384a37ac6f50a8e253a37ac06710521bd20fcc95512ea07e4315497581be14944a241f9899218ac03185e51ee102460fc8090827704ec7bc897522fd36b67fb9162827704ec7b28f6e94e70d0c19f8bcc851317fc14447cb8bb610443e586ae8c1718147ee44af8c1612bc31c49018cd648da2f6d16322a617b488948b1a5e20b823f5d175230610d48c84729964a14dc58d4189a1523f0c0c490888cef17f414d465b8cb613e427991468cb7452427a915c8c47180c7e945f18ae2072c2b440a7814e055a2ccc4c91d6d15e635288170fe6268415e85f084c71a0430387a10a5e1fec4d0881d04c61bb407286388a5f1a046d644d58a1a29ca265c4cb0cad134e6a08c010ac2328225bd1a9235a168a249c07d05da4b92227ca5914cd0fb603e80791f710f9624983e507d9016636484c30cb6120c0758058880718042eb85991e0a100a124c67909b61374124881085ef1cbc003421d89e213cc82241b98cda19dc2db40598906016423f417b8136180c32640ad84524a7a018c3b303722cd425b83af158e2bc419f88b1116a00ec58d86b90d760aec018832f043a130c32d8657161e17343028b3b0d1a15d421289010fd646d43b287770c1e0d5c26884d309aa198c11582310a5e0ff439487491c2a26943d2817b015a0aa2018c3b303722cd445888b515e20eac58083af158e00ec58d82bb16820bdc11582310d123b9c0bf844f07fa403c4168835236a1ddc38e8ff10b1626943d283c7006215e40bb82ed0c45403e344880b167d3b9e3b18765235637943c286c10d86202c3d283c9078e184c30881bd1dcd113e227817e9f1f137409a42f787660ebc5638af100760bdc58d4df189ba3d6a17bd29f0ec646ac3448df10d86145c59241b9882e0ecc57883af158e00ec58d86bb0df6091c17b81b9167624c41058b0f16821a342b98119167e05fc7c784308f93203433a8930895b05a425644b78766237201dc3b3096e00ec3e488dca01b149c60c500b8a4e3052804c5291431401e2928a1684434814110925c8e8b1d1492e4f4b8a4a2c1256ec5271ac900ee7a58add067e00ec33f92289acf2ca42938d66a00b2c1c7fac5271a453d2e25b83b3075e2342773c0e10f552b7e2948bde95bb0ecc25b8ae687ef129c1fb44b7807612da564c6b90ad215c42969006896f2b2456f84b706861f2427783b3075e2b7480283590ec61d948d5876d1bca1e148d1925d03d21a2c73a86c1242e27141e3849d05ea3b9a56ecac915be1ae43428f950d4a076c40a856d235614b491647bd848e0cbc6e286531e0a1ef423c8ff4896f2b2435c8f4b0f922b7c1d7803b096e264c26c874b09fd12de5f384b7240a076c3b1856d23563a7a564cadf075e3d2c1d987c91592402c296900900763ccc56e852718e1402e35c856d03b600ec73a90088f931a543e450099796149c559500783b63ea27cbc53f0a0d16667cb8598a00b306c2938ac6a0071a747788993026a041c6d7500195023fce29389f09ec327742938a168f930ecc3e44f4b87661a743e4c3af09b21f22658c5271961052629f81490a0900d61d986b50d7603bc01a4adf9ec20eac1d783b31e96264c08c8ff315be149c6454ff38abe2c042938cf69ec30ebc1d583b3156f3d8455b415d8ada05740e38f489f2f2064129859e9ee3117c3154ac9987e149c5644f69a38e14127b0c52717d53d267a482010ad93d2e26c8f4a81d303a41004f5f83160f227aec5dd1f053d6e04c81349e971a543e4c7c90a05191e3238a869e673ccc91642cf845237c20dcc247059d00c64d283c7079206e40184187830e0f2279fc6770cda19cc33c822325e23d2c2db4e91824204ac017459b8bc6166a3dec5f90f79202634488088f9b072c3e6449389263a423cbc6cd0f2d3c863668f9685ef180c17b424f875e093a069c5fb1eb900ce0698032985f17f461743dd8d8e0f7277bc0791e7d3bc626c8f709cc3199c33785bb00b50ca62fe83289c931b1474d4e438d061ff2009c681002530de35a8ef6986b39845404c2f87563bc2614cd150a66348a60bc053243130360b18f208887110c7b0843f087610dc7af44438886303422284411ed130368b284471eb5110e221916697e31b1c2b44bd1825e048c0734b518bfe12fc206847e8c8f191c52a4ac3825a264a31ec30d095618f250fc5fd23811b5e910866b08cd190e2ff8417080e39c433a858109d6190c36b4903882e241225ac417096923ee395836e8a93085c7a544a1a3aa128405b854890531814198427384e6089a0e9c9031586287c47d8c370d8e074c2968829186a2f4460682750ba22d425e8cbd1182e23ec61b8bf117ff17448f94bf197fe23ec61b81d30a5a20a45f88c34982f2ffc47d8c3703a614b44148c350d262fc602d8c2f0c1a10947f991890bba30a25e8ca1f11f630dc36381d30a5a20a461a8e8b16a330bc2b884ab1ca9287e0fb8a1e8f5f1a241e38e430d85044e08987af09cd21be2ef886e91ff046472448fb83a61d2e29686588e5b15f449841d3a0022d4460b8a1f10521d2c3638c370d9a2fc461a854d11f623fc1dd881d102a208437691ab0e3a18f431c8311063218441c68bd1242e400c0e9853b0e5a0f2429381eaa00706f41e44c17943e2ffc1c6874b0d8e30dc33f850d0d46)) (q (ReplayFast.packedGroup 6 0x296a76bc6590a9e3fd479d4aa389ce13b433c83fd0d0a0eec6df8817104208a43bb8b2b0e3a0d9c92e8f950c560ebc0c58aa29dab0e5452f4eb7961a3ace0b98d289d5b3a8c5c240bd853e02f2751c8490262384a748c7ad18761a147488c9a9d27026c4ea413d8d9a07f409e4e918262070c2768dcb8452372a73cc2a51b4d08de1a1867f096e46a46d88817102a208415881bd0eee1db438e849d23460dbc1e380e1046d349618a8fac8c63182431846e18dc23492738cc5d05fa312272fc223056d1e8629387a097f314a45fc4e578aea3fe2709c24909cd37f614f8e329b970ff46df4dbb89b225026d1c87909cd34e6579852919b5325e2948c5698ab2b842948c98982f11845e8c29f0fed2e16566852718a91eb65708527192d0cb63d68d3083130c540c440cf864e0cb40674b2b95e6149c66c4af78176032c10049d589ce1374233c467036526fe202802e8c7b18f475049b98efe481411481190f5126861fe86631035260e38e87a88b4f0a7c3038d390b4e37823d4c8f90f5223b24bcc80103a525be4b78c028de30ecc3784829993634dc69a8cdd18b220a45fd49758cea16fa4b7c22f172125b60e78b2a92cf3bf409481f709da11e42b849659a5a149469247ad8a522c3a001c0030f59258e0018c168493000c124495f80063a42201c003080525660018bd081eb000c07a46438006190a4aac0031dad253e0018fc483f7000c0fd40e78006039a4a0c0031cf124360018fe080af000c02b490b80062bda40cc003103121be001886e822f000c08b46558006195245fc0031da922360018ede8977000c25d488980063b723f4c0030fd11e9e00187a690ff000c8e140cf8006033a017c003005d21e600191a690e70f1c14c830d0829219e114879a9067181475248298d0a0cfc914873f10863e5408c8169062a076c7ec8b88824f049c47c482384520fba408c46101a518b6255862c8f4314a4691479b865623b23cac91d1709014602881428deb07dc47c46f18c06026c17346318dda3e3431d462d88c21f922fbc09b0365166e2fe859a8a8f15d4225433981d60ce2233cedb036910c60e2819b04010ca604d88f903660ca40148eda820f041c0a6400f801e05321f3c57b08610efe36691fe811f0f9c1ff400380060e641df808f10cd0efe41483be88bf0cfc6e543cb899e139a1dfc0030732219a17dc2290e3d0b5e2968f2080cb01941b340678262019a0e1c1311b46204206fcda306cd031e17d91f2818b181c6f040679022019633c84ea80c7090c40840038386219c03180030386174c43f40038006019406280670b72031c317406580c6070c43f400380c6019400185cd0bca259a061c6050de101960e18f3110cd018e16b806300ca1b1435786950386030c3ca88668187000c06f8e57079621ca032c2d700c60e3c06280c3077e1684063863103862224306916280c70b5c2338065137e018c001896f08be12ac22e83fd100a3cc44ea42d780ca070c44685e705ad119e03284670bbe1774316446780c637f416b43cb9e6a119a16bc1c310cd01960e188670dea177c16b85f70796168406380c50c62151c30680650a5a36ec4bc45f785ae000c3d085f712ca1e6c4868e708f430b5c0e18867082221e23cdc5e50bb225923cac0631d450f2e001806312da26e42ef8dfc85af15d43d08817236a0b5c1e5462b8f2a468a2fbc0630bca1172047c4bf011d13ce09884ec8797070c031886711121794411845c85af1e8440e86ed102e46d42ba85890d42168403380630c6a20cc2c5822907fa261418682970bd21164255898283870e340e1406580ca0cc416b84f109e6416a0fcc3b305c1079e34083ca8387000c31581c3073a25ba0e1c62b03ce070c3158003121617dc2ec833d0d0a019c03181f9052e08a43bf871f0ec646ac3b692171f7e14b46dd895e83f307e418682870f3618ac001890b038617dc3b28891240917de19e86850006019c03189650d4a3e6c48e8817045222fc3b2832f052e17344b385f7107e3e2c002483b865e23b21e5c60713410c2e3028de0838718ac0e181e7872a0c2a0e1c0030c56242c34281f912da25044b286a5102a1db48d5881d0dda1a8441d806700c60cf449582290456079c186831106320a5c2f485a1079618e490b8611138a070c8f643cb8d0a1a9440a91ab0c6e168a0f3c0030c56242c342833d03f248a408c86a510421c74032806303ce0f2a4a0c62b000625b448581f9072a0c2c4a08229048e3acc18a879e9283000c315890b072a0c2c19e86852452224608c820a8cb7196c82446f580c6397a315ce17072a0e7437a8063199a04642058459097e3ab434286a5102e1d94902862b1121243e18688ed8766026c30182e88deb1bd425f882980c6102c22c46f581be1494487462b8a4e23b216bc065129d07e60fc808f811e258a0fcc1f905ae1bd44a042d7905207e431a80c7018a019416b862b0b421834318894fa30a13e4833462b80ca18ac83284f9230518ae4a785d30c55251632d904685af20a40fc894512b219fc3538815235618ac24882d70d7d251631a862b018e0314745894f0c6218347494829928a20a44ac494583f21bd44a086890d4a20548d589550a6e25124aac1f90c560cc424882d78c0a0b5c4a7482983f21bd44a086350c56031c0628e8b129e18c430680650bce) (q (ReplayFast.packedGroup 6 0x31aa7b8ca9f0a4e2d9a5aec9e50a4e29a254eca9d0a522d7272eccb90a4a32ba1a4c34906960d847ed8e5d005d313e55f8c4e8c6f0f1c31b84b6810f38640434efd8532089a043c5d3010e0ede25f8efc84773ab492e8db10316276a043c5d307064884666866b0cea19e40998087047609ac11381710b6d021e91084db09ba174c15b887923ba021c05f83b70c5e17b441c4db99d9e202a541cdb91505202630488089edf2a0c29489ea95bb2b745938525163d311e6fc8a8c939f182425b425591e6311a120c13100ce13ac12a82409377273c3ff89ba9edb053c79c84dd09cd2bbe56d8b3d155e00845774f69958214a460e4add8a522b72596cb2d0a4e35aa7b2c6830d0a31827adc40b0c06488466684db09ba3d6c326426f8cd619d41374f4b894618ba6e2c4111b89216e209805309d91916322885a97b74a7c3bf8c42916322c414b4b4983a62f6c5a4802117913b7e3408ede9a7719d469d88189e772ed466180211b1d3cd6209840111193cce34c84d91fde264a27ec71f17d9137e01584df09f93cc633c834b09f93c562608efd8816115a773c4171ec53b7e341868518c51d1e3a388ec8f7b17f43de43cb8796183a120c24110f13b761358878838704c401381c309ce137443f458390da16142c14e918d42040a4dbcc7b136e26ec15d8e9097cb365463d8bb91d5a331a5a9c1d316a600845f24edb808e0a5a76bccf9046e32e276ac77716f6340c0108c8e90972bec4258b269d6f2b542948c7287831ce41e04c3788f230dc6e54e91896e3a4422a4eb38c0a1e8a756c29f1f553a4630e91a910421c7425b849d1b6239c61e381bd1f8138a607385b68c4b18942dc44e189c233ea712c24b0f911fc62ff87f09c2710442728f6309b6384626e8da690df0a24091886e9b971b348de4da7849a08f40174d658afe16045514d3995ee15ba698caa312a9348e208890499f71a7478a4a8593da07945424cd98a5233ea3f8c4170fe101663d185fb19b2016268ac6c91fad0b0e90d88210e3a205c3bb8e0305860f1a66dc6c912cd33663028e2885c3088c170485b90b63592475c8eb1a5d02de05b8e10992f05c41134c29985200ba274c04909d1316601d82e68b0719d42c184e7154704cc5514c579892139c272840512bd312626d887912be10642764c3b8b0a19d42c1895f09cd30a67b684e68f471b242fd87a290a71b244294bc78f4e1ed233bc32f0ced2d662938d429657149c53b4b0799f214a457d4acd8a6e48b21dec3bd02ad2b2633a895909cd2a8e092802e93072c542938d4492df2bec2938cf28f3b1e7494f49218246000a487c42319cd21062d18841078d1e8644b89928f0708a448747438206184408187830e861b8608186e10f0734c42928d2a8dc3040c37086108e97130c56441038f061e843c181030a4e1d2c3cb8a5a8f070ac408187831e962c1a3c1c74b0f05214e2fd8fd48f071e5c4f1462983fe389a081c2b10206214c3c1862918aa34e449082fd03ca25bc92e8777064525be0b98d2292432c1c17e85570cb118a690d84550c52205c41087770e3a497479d817319b2211c69147838f062caa429cacd1892325c3c1c78312420f223c1c7832356214c916492183b6389a314cc8715c218a464c42b185620eb408186cb124225bc4c1920b0ce21eca4c1c52514b525be1cc8a5c92430ac43a1c1030e7f1b2c0fe8e2485631cfc3a186e10562336c2118cd7241a292a158c2b11242483432c8965985214c429b8d169243113c4c98119026229745098f330aae39d2158c18505611b8637081028e87040c3a18c99084632549068a388e871b244b38a3885630d0c8d482b1096e38b43778817104212743bb871d23460e8c1e382ed0e85214e29687dc837f076c0df48298766161a39fc1030dc2315c2118a27241a314a370c6c912ce184e751839e837f14b43da4103820606fc308cb0f0753149c6954359853e0df20dfc103037e0bce69585251a621b344b38a66837f040c69581bf0206338c6018d3718ba1a2c1798129241a348429b86c31c7e20d4114898312dd0bce1cf81bf820604c44b88e12820706fc1d487ad05e62e141dd88170eee497475b83bb102e1ddc92e87650686040c293818f06b22fda179cc5917f61b8439f41bf830a0ea40df83ad05e61844414810318021cfc2af891d02d204642fb8b8e82070d0c34283bb235e196440b88150c261ddc8d5876d234649741b8836f0382040c109892090532f1c48e892b10ce2d62308c3ad18b22fec39f855f02d204640d781fd12c90bce64d8bd9123a24ac4338b64837f06141d488290776205c40a877723561db430888530d0a0d0c92e83a106e20dbc17981bf0206084c8d78659093a24846708f9510861d0e07087429243196492e86851016145c5fb891d1f79214e1dd88170eee2f1c738891d0abe26940ed8b59023205a47ec4611877620543b691ab1942248461d8bd9190e46bc342892b1b4e19640038f951086184442943a99d5a3a8c7488aa31daa0ea458683bb102e1ddc759925c87533b6c3428ed70d9a0ea41a186850776196440b88150a5a1ddc8d5876d0ada15a492e8fbf05d63da428b8d1487530ea42768dcb01bd3b6e34286a308aa0f5c40b877724ba145c6934ed59a6a46bc3048d3295473ab47518e911daa2a8c09683bb0cb2205c3bb925d0a2e) (ReplayFast.packedGroup 6 0xff427284cf1fd6045c659468d958227b42938a7a8c6f318448e8b5a8c272e4c70a459f864e2d22032c0650d42184a081c84900c7040c03140658d4201941cf4593882e10762ec8f628813065415942ef84522242131c5d90e410196712806481d724c412b8d6504150196075806509a908ee2938c6880cb03ac45980eb04c601945608edf0d46205c3bb823b15cd098e5608edf0d46208438e864707922952075c065158203ac51982631dbe1a8c51988170fe646d45178e1507fa27d40698c171449098e76f86a3103a1c14748893304c63b7c351881d0e0a1bb440b91b51c2a149c5188ef318dd098e56d8acf07ce2b5a075c06515820bbc131841d08123b7c35188171daa3b7c3518817236a38541fe85770fe6149c6458feb099e13ac09985fb12aa034c04e846101d620cc265442d94060084520441d9dbe1a8c40b84090eee149c11d8a3c88133b7c2048af315f62bf457a85770859102676f86a3102e102474886a3102e15ec3bb823b15c6185472144098eee2aac0108aea84c73b7c351881d0e0a3a441318409083a3c7c2bd86a3103a1bb43828817236a38547798ced085b18543fe441d87ae342a204ce911dbe1a8c40e86ed0a4e102420e8a03018a2a3a20ec6a3103a1bb43828817236a38547798a7e88133b7c35188170eee08ec65842639dbe1a8c40b87f308122a8457d8afd15fe3f9413144099dbe1a8c40e8409083a1bb4382860707ce3784552441d8d46205c3bb8aee8813273c59c42ef80ca2b0452a8edf0d46208438e88170eee2a4c5038a8d0ff618ac52240dd8c6e2a5a032c6a1073e01940f78243075e2b0476f86a3102e1fcc4b98299065e0d4c21680dd1b5220548d582ef19b22a1471642ef965209ec58b41ef8bfa0ebc5d1814f8772055a06ec5fd05d2011c31a82bb029e0814323909d214e428479182ef04be03743ac414f8bfa2e8c04ac3b903050196350839f012a2b043508247029e07bc34f8065081210742c9894f111a138c33d829507e901961d78e0b0d1a04cc032414f83de18042038f050b3e107469840958d420e7c7488ac11dbe1a8c40e8705029e0254499cc7b18ee31e41f38c60812b0ebc1218e910d4217a476f86a3103a1c1440b91b5126638541fe80650266025403b8f16926731f46408c650df315d4499436b93d61be4529414f84860ebc705814f1d222b0435085e91dbe1a8c40b91b5136e419472985771c2a0ff427284cf0c1e0dac78b82832209394e35085e91d223b7c3518a971ca62a4c2129182936f3b7c351881d0e0a2a344db8d011e3f34141f38ce6936f273c4db4ef38c0e3c7c7e54e53902a46ac0038d608f7b17643de44c78bf6131a194c3b30651132e36484ca81230eac0484241909209026e2c5d71b89070e42481c28cef179433b49558986394a3e6c0f70f99035e0828ef2807b00f406b494f83de255246bc0b111ad190e12b86428d1b07bc4a743e78d1a0f9a5abd1b5123a15dc70a8b5b16ae0ff4757c68311e5398679c814f1b9f13742754c4f8c563312623c9f30042283a5edcdfb17270ff411487be9583021c6d949a198f224745b048b18f5208a45ed4877988e2a3a3dfc6f11d5e1f5a26ac9df0a5228b21a4c57700b10c9e35488170eca46d42bb89a11c290b364918e148573402c56042af939e2a3a13fc66b12e9093e2868a70810f0e5404340958c060254166401b8036026402a864c849338f45514237a2963d5c21c9142810f0e4c04340c385d20b9c19382b8810f021c06183830772136434c83af0486382c3018dcf0206093c0738fde81871a8406185cd010e0e0c33f86031b9e1bec2e98743048609fc14986a5102a46ac11b84d50a1a202c5384237875e382c30182e90132039c33f86a5102e1fcc3bb827d11da168415783fd049208dc44e87be855f0a6430185a109ca19ac43c8349055e118423f8f4b0b7d092633f86a5102e1ddc1eb824886930d2411b87f70f7f26dc4b74349905609265198c4f1f16045e2938aec820719e41a440c38726021c061827f0c06373c1d7824304920e0c37d86a10206382c08b80650266039c272866b0b7509fe12192f104fe09f208bc6031b9e0ebc1218e0b07061bec1fe84050832223401780e704d621dc08b8e610f7d21de33f8abf0a1a29b441f8a70849317f419788b1008e0ba2061c393010e1a841db80c31e2a1b3a061cf110ce24882043c0870b8e21da043c383072a0e4c12480870d423ccc5c981031f5a17340614fb98a4e31b2061c0c30f453eb633f850d14e228a44fe8a3b23d200825c9cea30d9213245c985691f2b2bdc11c4be58b9a3c52124cf33010e17341248abf8772457a124cf1514b1021e1ca83830726021c33f86a10d4a205c8da85a11e662afc7c6874309aa2f947ca88490262092427583fd1c2a08de11b8c809f2b19fc35288170eee2bbc2938f94846f08dc6684abf810e19fc35288170eee3a8c55f4a8994fe14945444f959af631bc65a8ead174d3e362e983b6957f2a242948aee810f0e0c1ca8f8d010e168455f46378c6e46945034abf8d421d0c7ca8393157d313e92e84550a2e29f255fc67f0d46208438e83d7189e19fc35188210e3a08dc6488abf16dd08de11b8a549f2b143451d8a2913fa29b45388343053e18242bb8fe29f1b2b0c7994c4f989e2d827c5ccf5046e32ca7bccad50a4e)))) (q (q (ReplayFast.packedGroup 6 0x1db419e8373103a1c143bb81e91d5a49746d88fab1e5a2ed43778e37042615ec7218005084e035c07d442d8d0a210a1edc6850d4a205c2bb889d064e0ff427284cf1fd62f7c2928bdc87ab0ecc0948e9286d7385c03142cd84ae3e74624880c814b018c05282398bfe095c20b880d1aae31220f1c12d1321077636484c91bb611fc3ee84a5047102960ee80a500c604b4276868503c5077605281dc848315dc2c58e6d0d65077634281dd023213b40f1c3fd107e25ba0eec6850d4a205c3b29205156d029603189030149059e6d383da82371ae44b340a580c60e5403180a50252045c37a811b02ce143474841678d0a04a408b86a3102e20748da87650e0a482c66d84ed1d220ff470a894d17de34146798f1f067a0d5c6808229189209ac71a82991351045e0fb8167136a06bc35c8dda814b1a140318117233e029444a411780c6045c09481dd082e082c120822909f90776094841704160904114871f1c3d045e34286a3102e1fcc3b291b503ba33e42bb8e151bf60ff411480670f7e045a0eec90f0d0a0c9c6fb883f04520ff4292806717d5029648283fd236a385469188b880c7029451982cd09de1a140528a550d4a208438e88152356205c3b28881110a018c1b589ef07aa15341e485a3242e0f1c0ee81e3093a0bc4293853a87ab2a1c28787b114c50dae751836a859b1a1405286a5102a46ac5388e4d14f909460e981191bcd070e2938d48814b02944a58250814b02945178251059a1364751899309ca070c5064251814a0944166c9df0a4e28aa128c0a500c628a42858a2d0a1a3ad451341c382320ff41ea40eb8efe08a445440a580c602940e1894b01d6389412840eb8d0a1a9440b8765082213944c6810d09b6135c12b80ea8387029403181c3059a3ad44a5825184a2100e7cd82290f91094650a850d1425029605286850d4a205c8da877704a2136427283fd1c2a10b2128c063080618f4031840304a20ede20583b689af333408c92051ec1100e05280631d460b3475a84030e1e29b2201c6850d4a205c3bb8011188d03ae43f80ea87ff252c65341bf96b22c4a08dcbe916ea38c467340a5814a046c1ff868509ae1a9440b8815104246d48d5871d08061f441fe8e1510ee485c0df83c88807100c03185a90c7b1e842938a5b0a1a29a22d4c6850d4a20548d583ff014a0ebc2d4863d244246cc36488768c7b1a1431e83430e4116a6201868513d618f41a189e089af294c2bb86850d4a1ff440b43ff814a046c201868500c6094426c88ab1edd09461288529165509464f4850b13c9046e12880ea814b100c321806280231a1435288170eca48147cd8041102a1db419e83730fe615dc3ff883f04560294307811b0a4e0fac2d4801109ae1b7c28683fe8c871a143528817236a190c7ad8a130a1a28543e8894b0da1190e34286a5102e46d419e92290232264c27683fd1c2a105c32147a193ca14344f1464394da14347ad8a5e88073a8c2018642814b010435288170fe615dc3ff883f0456183c08083eb014a3692201c6850d4a208438e88152356205c3b286a11372215c3238a1b0806202c51046478d4a205c3f98646859b1a143528817236a0b3450c8b2f0a1e136450984e508221b461fe8e1514350b3634286a5102e1d948da9205023213b44c98a59059a104454146478aee20fc5c991b88c87284419e86851d1a294c31ec6a5102e15dc41f8e6d0c1d18662be886c8b2704bc0918818880709e42eb8dc50806104478282531241019675086551da5018e0318065146512de31e88ec81bb0ff408c8c4480cb01944a5806301ba01943548817236a0abe3e883fd1c2a3de2125ceb7153a247441940dd80ca48546d94087853e1854719406380c6092c15780870d0a1a8c410871d103a1bb406e4087896e090c043806500760abc031824b0d0a1a8c410871d102a46ac40b87770fa20ff430c86010ea6164a30cc6850d462a4c40a91ab003a36540038d8e8b2733440038cca855f018c52a424b8d0a1a8c40a91ab00ca092c3648e9f1ff9092e031824b055e019490a84b68497018c25b80870d0a1a8c40b80650c32092c2c946199a1246d468184d59c8239ea25bc68500c61a8c40b876500ca0dae3d081d2855f191c6d8406380c6252c03242358bb2190a08bcbed0f1a2de2031cdb3010e019403191a9102e46d43e883fd1c2a46a440b8777096e185479d406380c6045c08182af03de0dac6d8411789aa0192031c6850d46207437687050486021c1a982351a02018c0f7805b1a0a183408b90e080c72c1c4a68062846b1a8c11a80648c2f00fc0ab44d58d0a1a8c11ac817236a08467208e14822f15ec30c852f0c0e079c7e582110af2039418d86d1046901960328617022e28cc08b87fb1ef21fec08b806515823b7c3518817236a38541fe84d5076f0edc25f829508b11f9625f84e50d721f94388856890672acc2948bcc8c2715dc30947fda36a38541fe8a37138e3faa08bc1170ff701943508e19073d167e3ac8e150b3e0ff42794759972e0084654468d989e2eda08bc065022e185e2ef841108ba0a2c7b1411795821a3408b861713d6149c53c47218a4e28f230bcedf0e41109e2bd8617084e16ba390c6a3102e46d470a83fd0af613942678feb0d3f28f429389e08c3315ec30c8f2e822f2a34346857515823b7c3518817003a) (ReplayFast.packedGroup 6 0x18bc377464b819a192a377c0850772274c470893d131e276236fc68b0d8223ec41744418fd611048b8843b22d51106220843722fd1b467ab9159087a452a346c5e91b59191e6cc80071b25190e8aa8f53087a451a31ec0111532282c4f88a9b1516295c30481e51c1d18de527853114a117c67a98439228d16a679a84ea894b129454d459f8a4a36322bcc5251af113f62908f7284cb099478b44f1966a149c6b943038b0a16e411383031e9513be33c84db089f2a8c1b342b185622cfa1f4ca750a6e2a021e0c3c1089d04e62458138878329641f4425f9d22299a088c11104bd0c2618483c084cb099445b4375879e0dd421a837689af357c29b8d72894b319c24bc6090f750fa6545850914e90c9e6a58d550a6e3f3a17dc0cd25890ac62938d7c855f13644c986951fdd0aa62ef8e1284ab20644448e1a81db095c20b8d3a804f009c105404f9d0a15aa013c257082e17fc013864d009e000c7ce809d017603b43c791f483c71b243ee84c301a617c475d40e98d92389c26181e30be203a2128c57b0c2a207c27885ae849714345364217a36a1fcc70a8dff1d49084633f86090af1078e26187e30fb9061e6a380e71215018e2fe8062814b23b437882f91e4d02863fb8e3307d2125c3c8405791da10547508ed3042e173c02b4063865e09c42e68edb05d1004e4d2818702fd0046008801300c63ee456c406380c6240c031839500260044050806303ee074c7d089a0814300440098c750a4a31b2009c0a500c60e54008806300260eec40b91b5241a0aba009c01300223de403180110142004c6308683189a336c2138c7b16be0c54421401380261f44093c3fd1eed004e00881270026205c8da8e1507fa0284031807509da04a41588b850cfe004c40b91b51c2a0ff440a857716ae078c1ed850d07ad049e33f80110142018c21386030aee1a9441f91b9102e207440a83fd04523c6c27286710cea19e426d8c490c9a0ee409387e505aa2e1411381e30a1a0a148af41e3979223cc61e41278c0615dc6da863104aa2f4a050c0a100c6078c00880630422028400886a9102e1d94031824b024e14a42928ad08243095c1058931024204ac40c424b8252082c114824b0a4a2f3494f8c4084972f2c109d29f187d028603183950022018c10880a10022018c3548817102a092c128920d0425094629288c11f622002109c77704262f3c5af8c4304770a7c3d2421396ae2f2a050c01100c60284108c211024e14942948ad10423385c906919c81430284108812784762b4a050c0a10d52208438e88170eca04a41288126842314a405086a910421c7440b91b504261a0c1288eb704222b3a128c683241a04a43d48c2118c208a449542138a4a14a405086a910421c7440b876515a204a4093c64711622f3a050c6a9102e1fcc8da8c4b189a14a42bb80a11c2a2e4c56540138d4a1a0c31b8c208023004c03181e30022074c34286a5102e1d943bf8229067a48a408c820b0027084c0088013024e074c7cd86850d4a208438e88170eee1a3434286a5102e1ddc40a876d067a48a47cd804106e6247411588d516de49748d18f2d10860dc471b82ed05520a943a4857501ae244a093c0111a06084c008801316fa24740e940138426018c1668011024e018c34286a5102e1ddc0e9833d2452004c293818f24ba32ca009c33d0d0a48a408c86a5102e1ddc7cd8229115a2cc427384cf0cea19e46248013166e2bb41358efd2345049e008868500c6049c352881710421d9438e89b9072a074a093c063241a0044342806319d60bec67e81f7024e094447c42fb8a160bea129c20b082e3e74129800285f7004417d8d0f0d0a1a8c40b876500c6385c1ca8cdf03a612cc4c4830d0e8d0bee031920d0022018c6758cdb0022018c67e850b02520e5419482fb03a50046008894b00c600441938ac30d0a1a9440b876509b2139c3e8811907fa481441f82b8885b021404082e686d715dc5ed883e864f004490680628563389c9258954824f07dc09340118022084e1ca8062822f17fc20684bf1fa603ee74e845880230044052c23900c50046052806301f6084c158811700220ae434286a5102e1d949028119199a3a4428689828023018c05280fb04260ac408b86850d4a205c8da8815002209041a18326822f1a14352881d0dda04a408b842709da3a441fe850d107e35745cb86091bc10ac634286a5102e1d94158836b199a046490288d085631a143528815235604a427683fd107e102c1584213842603ec4e786850d4a20548d58d5d1c9a35c2213c1290de9084e03180fb0d0a1a9440b87650aee227410983fd09da04a44e783da80eb12fc03a845887b740345624327956a149c5ee40fb814a03ec36486850d4a208438e8815235617ec26188408427481475c881a81f703ec052821306d60c9c7b486850d4a205c3b2920507b62c9c0ca8db087b714a4425432786d60c9c46843d597f22ae21b5c6850d4a20548d582b100222342158c2b11a9e143c68c42b18a1a09ec69642138bca3c5207dc6850d4a205c3bb80630d4204a41b583d5056203ec28684ed114e1d6207dc0a500c6336c342836b07aa1a9440b87770d420ac440a91ab236a167c1ed842d01f6168413d8ed681f7084c75680fb169d084e34286a5102a46ac13d8cb881f73e6c34286a5102e1d949028041102a)) (q (ReplayFast.packedGroup 6 0x46d470a83fd103a1bb43f98ea50c7218ec23084ab061a11fc35b83e2870703cc917429b9bf6074c48e829a86e305fc47f89a486cf0eec40a876d102e1ddc33f8f891cae39e43d24365a29616ac87540d581aa00421b1c40b06c50c9625f840b0ad2139427685710e22492c24042a58c0a085a06ac67f054a20fc1fe80d507560eec40e86030c620c940dc836387561b348d984e4864b0eec15280d50756180c40e86cb066637ac30286170f650a9601b883903a60a9406a83ab0776205c3b286cd0a4e31b4902818f023a46c2152c0d505760eec40a876d102e1ddc56c8325167a074c19e867f15da468c15f82a506dd0c9641c80d503ff130c13e832481ab00dc1e180d503fe0eec40a91ab102e1ddc3b2867f0a4e0d7c5d28577107e0ff41b1836524ba202c0c78f4086cb23cc5a143638776205c8da8dfb0aee207437687f316e22d143048e051ece08ac727863886bf0eec40b8777236a24740e985771bf608445a98bd283ff035401b83bb102a46ac33f835f03fe2ab44058aae81ab00dc06a43618816166206ac0d506ce0d8c1b2836086cf03541af81ff06c10d961dd88170eee247429481d300422f321b1c3630a522da21b1c91d15bd07fe1dd88170eee24740e98021156503562fd84c303fe181406a41ff898617ec1dd88170662085c29681d30f6a24740ff8a0686c30d84292852715510d865cf8529154d0d7e54f891d15690d663c583708697205c41087650eee1c74009431982e63d0a0e3c1c7123a2cba124c58504910c0e26d8e3c81af24043e5405d80ba035a168c3b31d250a6e5b7845f177909f630291ae84e718fc475426f89a2244a12fc6750b2613aa0a6cdcf029909261a682728487136467d813484670a6429740f181e20ba2103c52d0f2d07c60f887b883df0fe40f742018cf6089c43c41f38bf2175c14d41d583aa0dfa0f7c21b07c1073608c8026838f280428589fc83732cb42948525164506262928baa806f0e0c01b4171838e0a5a0a0c7011b2d04ce34186811ab104967e58e0d0281045631c81118956085a077c4c31d0e1e8a06fca0100e714a44ed40379c4a01cc1c9803703de0e541cb817100e600dc51a868b15320d6430286150f46173454a40bf8e9636d2039c393072e00441ca8a8b07260e5c1ca8ea3002214a44f8406d8dba132a025c5fb09823f3201bce2507260e5c03980111fee00dc6d08d9f190a33542bd88450d0e370c4168feb0a3235fa01bc073072600441cb8ff70772016c02580bf0486434c15d843306a6037c8b18293050a0a5489190ed1eb20c6401b811100d9037e1cb839306a634446868d070d0e0df48b18293052a448c7be8f58817f00442198353017e037c7518b4081bf149c6bf40bf81be02fc07781150d0e183400385750dd220b44178831236a1cd43768e7b0b6216bc6f08045041e023c11986d90f25045663f8bc106860c541e38e470f0a1ddc1d185171af103be6678b730c1a001c073d1ef1bc102fe32380bf1775037e6868d0718a22e04649860d000e1ba41a1882d10621ddc376897d074102fe692883480e7012c7c68393072e00441dc80bf00e61b3c1d791b10a82239c74b40bf809601cc12183af0ba61a646e383950312137c08a8ddf089d01ce039836501dd01ce1c98397017e012c039867906c216a2039c393072e02fc025807306c6037c13584e709da104c43c40df817e174c27384ed0cd619d426d84dd082638a464b802e80e70e4c1cb80bf0096174c1b3807304d60a0c06f845c80e70d9c1c98397017e012c2e9813300e6049407389ad0b7504ce1b38393072e02fc02585d3052e0734092813301ce089c12441898ba6217c28287090e7612a413741158cda3cc2077cccd0095037e2008aa280970e5c1c986ef0c7a0e5406f80470516012c1d88131036a06cc1b381f30696481a025c0df05160a441ca8047052a081c02583af06be3802025c393072e0e5406f829505220a2c1418011040e011c025836703721ce43ea811504020622025c3950c7a037c35c825f0096056c03b80ef0ae1097e06f8207072a0a5435d8047090a121c24f826f09d5081e1ca80df052a0a0c38940df81be081c12f847904fa090c1d7830305a20d7e79f836685a3037c103825f08f209f41818243075e0d841684303875e090c23b82e685a34bc414b830305a2030a13ec20702e209f41cb84ab072a129213ec39707261c3c4c9425f840e037c272866b0cea09bc25185b4840f037c1ca839700d6097a0c4c9f11536295c0c48a0a82e30e4c00840df850a0a341498393072e081c06f835f09ce137426d86750cd6037c1d784ed083209f4017822702e225d2103c28d05260e541cb839306c21b841dc8011030609f42c180c107fa081a13ec08504fa02fa103ca9915362a4451a83e9040d13be54c86091535092627782488c7b0e5c1c986ef0c7a0a54141871f06c6139c3358e7e8e3f0e5431e829505160a0c06f8713809201dc3ea85b88c7b3a8c1c983b9072e0e540c186cf1e2218f2387c4d907720d840928133017e060c4a045f18e26121219bc04b00ed071e025815b066e01da089c1c702250306060870f0be11bbe02d801107721a32060d13f1e9a10fc8a040bf802202fc06086ee894b129454c470f888a10dc7a7470199920a7c5dd46f58e0212121acca9914922a441ac8a0a8ddf) (q (ReplayFast.packedGroup 6 0xa741c38cd681b30a7466b800d0d960f92006c00d1a36347c3068de901b234841dd83671a39036614e80d887cb054c3de8d18853b0a7464a43678af6205c40e88150fe61c148d58e090b5e1afc28a83e485831a9440b876506ba04644c8429d801a37a40a98d19067e0a7477d86c1045220b441a87770e3a004c1d083c716060a6418682bd170618040fc429d801a346c30a8d1c82a732540a9822f1dca34720a9c00d1a3637a464a81530582347c14e8b8285830cfc2ba800705ee3ffc41688350ab646d43b287770c1e004c2c5817f134a04041f5851b0b6614aa14ec95d12c2003468d8de9192a054c14e8d21071e17f42cd8c530c0a3f742d18229105a20d43bb871d00261d4c1d98b02853b0bf42b0891d235e196442180e1037a0bd4306875c82a7162466b80f987360e1c3a1400d853a003406cc39b19ad003614e844f01f2347c0a98d1901b218142d0896112ba003407ec03717e900362d188350e3a20bc395882d0eca3f7419e9205138a0f1c1e4822b046247b40dd8f2501fa0c4438d800d09710a7606c8605053903e606c860501f20a768d78d2081f30a7419785c901b2189c14e88531a2e14a458183b301361f1c07c8414853b054c68c80d90c0a2e0c01b8bf5045e0a747ee8c52853b2e0c01b8bf502a6346448e838f1a41054e1b386fb17063fec68f81531a420e6c66b8c530b8e15f428e8315006e2fd4114879e82a7314c06c860502a600dc3968bf50452150c3bf42598582008206cc03717ea03646908259053a34644a88f9b18a50a7668e857705c5096606c8d211a3a00dc5fa82290e5a34641178b830cfe0eec40b881d107e1fcc37683fd0c0609642e68d1f0c1218e4318862d1d490966690872d1a32044413885b881b3347401b8bf50b42096468c8577085e347c304845304620e3c629833d0d1637e4209837d105a03643b287f30c1e1cf49028ea507e6040414e4453806e2fd47ee844f871e314a12cc6930ba2347401b8bf50afa1bec4a885b71706314c12c833d23da104c3b78d1f0eca1dfc114822f0e823462209c68b1b720dba207c39d0ba219ac8f982050d5e1ae44ea40138e3a1c5c38c8012880314cc3d743e996361ebc58043d9925625e21ebc1110bf60f5c33a83d91e36256427543d982220f5c33a920b08160ff408883d70ae62b246fa886b11050f5e2e68db6854b130c36485fb054a195a1d8c6cd062d0ebe117833f12d106d6094811b03ee06d21cbca0b053e292210ec21d0cb50e567a7843b1ea10db67c98a0a808701dc02184e8847f08fc1b684e4847f18042c0823f0b390db633a836d10f10e0e344881f08a61f6a1b3c5c70afa36da1afc3030f9238444064329906a09ea18dc4951eea1262184ceb10d850bb63048ebf0d810a8e18188bf083204bc276429b8236377213fc6a10a1e149452d87b1186909de29485250a162c42135c5172459079e042808105c9071e1148119065105ae04c840f0c4504563048114819703240658632827b48847c78ccc80eb00dc2059221199a188c03a8df0823b1d943bb83708223004400ec03700390396304880b092e0444416408f85463a9200ec3bb102e04f404783fd236a385406a801d0c06026c1d6867f01ca06cc0b4811d07b223b41148dbe81cb0464072413d81aa00741dd8817236a23e408c808f07fa3854072c6030136074c4118daa811f035473e801d81aa0eb400e808f0d961ecc1e88156811f05ac27680d5003a07f40fa83bb102e20548d581190fa21d940e381e707ae09fa00ec0d5003a1cfc04783bf08ee30da047c0d5075a023c7a2829b027a13ac13580030cd619d439c80e4827b0a6c00e86cd01aa0c942c48e91027a09da13fc35f1e8109de366832504ed04f61428293027a0c2413f84e48537007436680d512ce0eb419285891d22023c35085e905da0a6c787804708f604ea176cdcb043e05e214dc5890d42007436680d5064a17a47488277877e3034132421f870601da00ec01d02d70eec1fe8817236a38540e98f9916de0d9c5b0401d8fa20072047c12f1c95007600e80d5075a023c3658276811f03547a283ad0776205c40a91b52356023c0b58e4b03ce37ec70a822907fa09ac2758003019219e415a886083cf074c7cc8baf04f62e6a0b5c3bb102e007433f80d5023204a40e383b1102e1d9406a83ad06be3d043048394811f0eec40b91b5011e248c73d8e1506be2ef2047c3bb102e007433f80d5023204a40e383b1102e1d9406a83ad06be3d040b58394803b03541d681e7011e046433f81c70d46205c8da801d076217ec3658e15237e4962047c1af12da02c4273401d8cfe079c0e386a3102e46d408c83b11c2a0ff406a8f45003a37dc1148d7712b204bc091830924b6023c3868edd043e19ea047c4e51c6a21e200ec2fb01aa0eb4774801d0d961ecc19a803e803b03541d681e70cfe071c35183e9078600741fe808f023225b4135408f803a19fc0e386a3102e46d4047829a84d70f840d741e781aa0eb409481af12da235a072c26b0b7d023e02285751dbe20743768705102e0ec41cb860703ce14bc7798fcb075e16bc17680e5011e0c6c9568792872f205c3b283971e810fa640b8a1d0eee1d947cc837116d90f8605884ea8763074c7cc922b16dd0ebe3f98f99057a38cc0e943978fe63e640e98a0f14423f9450e4395902e) (ReplayFast.packedGroup 6 0xe3c0fa85dd07fe0e6c55f43ff947e0ffc1ce8cc087ff07d464c850d07fd07d664c8cb9093e33040888a3f03ea14340a28ca683eb00dc65c8bdf093e330451f8ae7096e04640fa8c8d123a1aa45b48817104246d438e87a9045212ca0fac1f511f2132a25bc4b7191a0eec48e881716d2219c6d544b78c9e2474354822916d2208438e81290f51037625b80dd0f51132e48e8b68896737ec65e449f873a28fa24cc7df092346ac00344338bbe127a206c5251501101e2928a8a87bb00dc0854381902a46ac40e86ed08f50dbe29489e682cf0e04085c43314420f7450984911432042c50a8f3d0d1212640e9410b881a132c50e85d107ba284c2198a2109222864259885706de099c50d86b70d62186420381670216264a265c40d09960e3c15744cb8d0e0f7450984331442124450c84b31e7a3942248c40d08661b1c2458a1d14420e6c50882f71d823ffa245c69317fd103651182111436215c1af43dd87ba288c10884cb14350f761ee900714310f7674584bf07ba2874296848b1436176c7f3840d05161162245c4331442124441691b51cf60ff437144338916137436b852b1426286c26f843289bb288c1088a1b04c6105c2e08a1d077620548d585151e7a3cdc0e9448b93ba146480444338866146450c84dd1e7a14740e9852b1436122c3e385411d8514ae2ea849e8a3b288c13c8211143514662fd885704c61b242618a1b0422288c07acbf10f32178c07a44dd89ba304a28ac4df1296286a26fc2110a29137626e8a1309be145651184e98d8a1a5474d44df8422143c50d8263143113767228a230422374c50d43eb8b860faa1b7d0071432162431a87d104ea0ff41b785d1143908463508a230422284426dc387003908461088a2289a7014c08644cb90ae0aa2019d15320963d5c7e4914b0066457a262c527161d12e601b8c02895b18540e944a98d0e27221f4c72907d112961818c2886371824301831a8947074c7f28bde893f3e1420b825704bd12662598ec4892f0cd442943db87b6125c61581d30cfe20fc1fe89051441125e24b83da859b1314917409d804e105c2ff812b06060b34326809d0dfa3b8a24bc3bb103a1c1433f81d3092e3ad44a58c01181e1f6c7c38c30892f308c2928c1886eb10cc6da84c312aa011c1ba448b8916185450e842f14460f5c7b0448b9ec21ad435c881313e6283c6fe87f90e320084506838f0915125614f845e891746bc51142118786074c1dd88152356084450e86151b8508460e9848b13e60eec40b91b500221fcc40a91ab092a286c6fd85770422288400883bb102e074c3f988152356122c24a8a1b0aee17341eb81d313ba14a402c8a18892b125450e827d12a112560e9881f0ec2145450b448b85760eec410871d102a46ac33f81d31422215442882fd235e48b41e3880b037a186c30e8fc089132c6c2128b0e890f19d42ca84ea83670ecc04d81b30de112162bd8615053e0d0c7f144818946115a0c0c037026901be0c0856a806710fc27a806f0065043609a810d09c902ae02681a501560e4c8f5431b8aee026c6ba84ab063511fe14f860907423f8c38c865d106a202a162c2c51bde1d4223dc6090aa227320d9c1b30532171222fc57706fa197c7f1444f91da152420a43eb8d261aba184c7e31a7238aa167c2470f91082e33786fb0f7a3e0c02d8157052600fa0f9c55d240d010e0218cce8317062c08c817f0ec61d946f2878510e61e920c5c09b076623e40d981db0959010e1f5835304160c340218ecb0532062c20a8bc1053e3672021c20b061a0d4c0218d0d089e1e9438c87770f0a0b3c6c4830908be2f0475383151b26367c0f9827888bf1e0c105444f8452082c14c82bd17821bc4184c3530315082e1a980431a1a0f1c3ce87850eca1ddc0bf87a502320a64114818b0de23a9c1058d92859f010c686883504f6358c4238b3b241a2a520c5c0431a1a30cc59d8013106a0b3c0bf8e750ec637940c589a4859f04644c98d63061214dc6bc423b813608ec3c287650eee05fc2cb89a484770f241e381db061a161c4768169059d01b63658a1e8087333c021844f1675010e11d80430c02272c036845384f2175c437406d8476010c3008ff700b60a9c6e5845e8087364c0218d9d0aee0e1c63f83431fee1a2c360882d0fe6183c75285191af1010e11d85fd06661b2c1d591b10ce215e46c483610c52214c03686db0086032c2448182847735e4229845f04762f0222fc5791b110966345825888a7149c59d444f8a4e35e21f5c037186508ee11d8393186508ee6ce8ccf053e35e411d877b0e321c1c41a873f1b3e3fdc4158515134d0e56344860912d50a76321829d0729087610e894487cb00dc0e9436f9436201451041f98bfa07e21b3cbed18460c545a6429d888e10fc8a2412f825e21e206cc367161a0a746a0836f19c20e4c06c836f19c20e4c600829d1a820eec40b876507ca08a494f8ca087cb0dbc670839318020a746a08ca11122157a1b7c36f053a35048d78d3d053a350430283c309162544008436f853a35041b38b0d006e03621b3c5271a510c1e2c8817e853b0e7453241538d160dbc767921681fb1cbc13d40d99a6a300448e8b8f01b208a47448ca081b31a84378829909a5003607e829d19ae054c68c800d01b20c1c114836718a61dfc3b18de5170632540108d1c86cf))))) (q (q (q (ReplayFast.packedGroup 6 0x37c0aec0d700ce291206fca41149229140ae80df13ed05760608817065e0a9206fc91d07b903061dd8a48812b01cc4a58a4080e700dc34f8a49021624744fb83bb102e1fcc8da867f06d62912033c3230fe601cc8da867f00ce0dac03983bb102a0c8c8da85770b160ff401b867f021623cc0ae4067864646d40398dfb045215dc2c583fd0776205404a854d01be19fc4fb88f300ce042a039c0c1012a1a840b3884f1406066404a807302cf00dc0b3852514f20bbc085416794823a340aec52913c103061dd881d102a1bb48d5847b018200dc1dd881502160c8c8da867f151e15dc2c583fd11e6291a060c037021603041778a4681830e041dd40958a4a0dbc2a682bb012a030206dc52514790306350827f0a4a036c59088710c2a2a2453d819907ae29e204ac6a10a6238ec4ff8a3d012a205c40e88150eee1bb48d5802104fe11ec51587b1151209e41fd8a790c6e3e640b340958cfe09fc3514035806a002e1cd838f0771001e0058006806b0b3c0ca80950d8e180c03181570d7a00d40608f5703e23f2416a82d905ba444c89090d105a61bcc3f089c30916016c11b86d108d617b2060c6c7071e0254031803502ae204c2e8829d018212ac1fe815d16ba149c26889ed13be15d40b8415d9ffe29ea0a8c15d043a2d7201ec10d09d900d630186c7071e055c35e8063008e0a2c148815105060a54868914b22423f2482590eb007a06dc0dd8035216102563018275007616f41c7839b052a0252167c19503f328240fc89fd04ea1744502849909a907e603181951412122c1c78a0513ea07e43ef87631cf6083e1fe889709d907e637286f8832b178c0ca827513fa1a2442987a3061a18141cd89c913f106562f18d1482e30cf4345844a80c7298c01b810b059e292c03181f90bba16244348865015a0cf40b880d90c1237e436a84131fba20b418a820f04521d944fd8f7f240a15cc020819482e307e42c48037021602b41678a4b00c6177436285f902e2181430a865314c20a1c3a041718bf21a2c19e8fdd0b462724114882f061a10743958fed02e107e6031839b01f215dc01b810b00c621a44328a4b090a08c411581f901b206541c78a26832b18246fc833d0d1620b441a87650fe6183c38e92050bde0fcc08083c9032a1e020fcc4850452292c01b810b05c603e4031838f065e166c51386050d16168c1be882d106a0a643b2871d03f248141e4819513c5121617180370216018c24280d9071e166c3058a26890b00dc08580f90c1228e477d86890fb20032171c0f9006e042c4fd822f1dca28e2167c39b00c70f74167848501b208d41678a6701f20eec2bb811105c6247440e822913f60ecc2fe832f00c637ac30a8a60890b26c453342cf94ce0b3c19ac9b101b10b3e01b810b13c6299c1dd8485102e292c294833514ba0a94167448593c60eec1a58a3888a718542fd84c30fba085c2968836886b05fc085423f882208fa077c5fb01dd094e12b825286bf095c1af436787b630e2196c05b0d190946343825081d317ec07441dd8bf60772077c6c901dd0b3e13180f88417142c00641398d62082a056c0f905120e3c1b382cf07760e1c40e86ed102e1d9419680d9027210d4056872c82730cb409c91ae886b321c5b283151bc2261430289511939102694f8913045215cc498436792e20d7a177ce8905de157a196c263071e09e420b841d04520cb41dd88170eca4a7c62a42ed8a522b82144c0f90fe217642ee85c701b2317415f8c5a81f3326c176828901f233741b38d370cfe1a94744856110860d2c1148299061a0af458481f917110e2e26c86cd132615b47788f2123d61402144c2890e860d9e1ce8a5e85db00dc5fd42899a66036430491af071e34da0b7c289184a0ffc1198c230d9605bc3de84db183908ce0e9816f086a05bc37d8c1f04660ffc0b7872307160a642978c2484670ffc0b782ed183a0d9c61286fb0e4608cc60f436782de0d9c176cbcd05da301c348816f0c060392176cbcd0fa20ff434582ec87ff074c2048c2302de0ffc60f86fb086b307418d88d08813102461283ff183e23440b78e8d07ae3072204c3ff085e307a1ffc16f07fe0a2461283bb10421c7440a91ab17da0aec47888f5235e48b430f86211ce20f221ffc289057e30921b3c4b51839002e2ba860d105a20bc41891b50e6a1bb473d800b086a18e2165c68f0c1a3a52144c39d143105be0b78c2505120e3c5e6428983a6065c611816f184a0e6c1b386d517d9065e0cb8c1f02de10bc612419781ae074c0b78c25169a0e3c2428bcc82df05bc60f8681169a065c61186a5102e1fcc251419791a21a840b78c1f0d0223dc35288170fe606640cb8c1c833317e4229416f9f0e30740b788d0832f035c5a6808703a505be1dd88170fe605bc5a680d707ae308c05ec0bd03a505be1dd88170fe646d433f836b03a503ae075822f062a0b2c0b7819906b905be3b28785032e0aca075c22f0ea20aac8fd878908120d72027c40b0f6212fc192816f1232492c02740d78512035c65c8111093e330206bc12501ae0a24620803717be049434286a5102e1d9407540d781ae3302144c38d147d04960fa8f8703ea32ec0928cbf0bb212cc66083ff0d021a8c40b87651dce08a401b8bdf06ba04641444125896633041ff81f50d021a8c40e86ed0bfe105c0928cbc8967) (ReplayFast.packedGroup 6 0x266a040c39b136501ce2ff81ec80db136c036406f88f6074a036c06d123a00dc70f83fe80db00dc33f86a5102a46ac48e816f00cb0fec2a7922c80a717ec29c403b82e205ba017c0ad180500ae4a5802b0c06264c3e884d9005e11cc23587e300dd00be00a87b1005e00ec29f830301020ee429e814f0c0600441968053187601ca029c6991de2264c26c8ecd121a033c029403b8fa211e44c9856b01561412017c015029e180c01d8483239200444c9801509b2141427f817d0d62377c30187b1002a136425283b9065a1a6410d80648057005401d814f00e1009601d80250bee4834015801500e60c0c78184d9005e048c0368963014901b678e8025002a01b4175882880db1414036802501221ec48ed91d51da501b6906802f00560054036807280a7005401d84d90d3221b41a8821905c100be906801509b2199c7f7402ba41a00541574025a41a005426c810f004a1a542814025a41a0054039832b082a483400a80731326067c195819b010600ec3f783e30d6e009409184d90949009697a82e8804700940118150802b1ec4017828d005600bc02980150d3a13643e881ef01330a2c0bc402b805e091400a80990212008c01589928213026401d91b10c0600541c68dbb05fe079c3248d9b1326159c6eb818081330e3434e8daf09c20262059c29302f100be0a289930c0600bc34e8dae8057136470d818712b200aa017c03b085a005434e84d9028e1f4402a809907f200bc11186f1006e090a04cce3902ad01961118c5880a73bc400a81391c3615fc01d8601048e10b42708254802b051400a8065069e0d341a384d900a62f0c09a817b1051005604c834d069e005404089be802b0264032834f068e136400a8f97132604241c68134802b0d341a3834f007613643d88603094a095c0618d9b002a079a04cc34d00a501961a6806500a700ec26c860301323f6c02980c280cb19cc01d91b1069e0d341a380b31326159c2b2882500ca04d2059c34f069a00ec1ef80b3036a00ba059cf07016506d60da840507be05143eb8204836b0d341a786550fa105ee1a781d10a0e481a078c04701e201da0a8c02f15f204d209fc03b236100ae0158037200500ae01480230056257a097c4ed09ca38d4097413b89da012401e412b82160c1c06d411b890204fa08bcf0b1ef613e47b540a1852604ea04ec6b90d761ad48e083ab040a02742b18f4903921ae435d86b523820eac01d86b902a1027604e86b90d761ad48e083ab0612081204ec6b90d761ad48e083ab0f6e2bdc3f481cb040a026404e84790ad1027635c86bb0d6a47046f6803c80970284025809d1d6a0c0c07d811707fa13cc0bd8211123a3af208bc04b013a028407d8eb500c63ddc12740fb920a07dc0da811b241604a423c81af040625da050c04b013a3ad41af80f90a1a092c6ad839919b6109c6738d5d1b922e5a04ec09d009603ec341850d0d4a20548d580a1022e20fc1fe812b160a078c1ca80d8825713b403a804e822f2c2c4f78ccd025a04640e9855f15d9028628685270142349c53e8ccd025a04640e9855f1965028629386830d4a205c3f991b50a1a20fc6fd804501420a6408b8a5b06c226c453f411781aa1a0c41f83fd09da14341c28117009e1e545fb41178d0620fc1fe84ed02561a9440b91b51bf608a427286750ce219ac40a82410676180c78d8c5704d2080207dc09d01aa03ec2bb81170a4e19fc41f86a507fa205c40a8b5d070a30144798ca4822f03ec04e8117006e2aea08bc67f0aee20fc35283fd102e20544798ae2813b045c0dc809d162906e6293809d1a89045e08b804b0a1a06e4293809d01f20d844d88d70837306e44518b0505522c7a0dcc09d01f2102c0ee8b330a6e39aa04ec09d024f00dc0604117809603ec28681170a4e2cc404e89ee822f349c6b78997047e045a07dc1c31631012e02580fb024e385c53586830d4a205c2058ccd0eca13cc08c810b02e305fc06b41278d421494287850b001a385c61a40fb80961a841e08273025213b407d850f041503ee33f83fd107e105c741404b809609dc0df850d200a0cc441c86150c12359c5f281b88097153c0258839037e19fc28686a512ca207440a89b10e0a46ac19382511e2a172c6b3404b8096153c746809b0c060c0c07d8e830c9a049c6a9404b8646153c0b8804b01ae1ddc07d8d431aa6145c77c40fb8a1a38ec70b89648097153c41c81bf0a1a25944d8840b064e012c26080fa836f00dc0b741719cde2e7a0b3c4d91fdd057694f80d681bf37ec0e940db812a036c06b409580ce0e6c01b8067012a042c06f8a4102ba291c2648e990b5a289429686771c7e08bc4fb415d80ce02547458a430c1a28dc34386c705ee3b043dd40df946e019c7458a430d8e176c13186af148e19a434b8a251eba0b2c4fb4095806e025408540c1882e009c26987c8812b28f452280670d8e149c4f0815d1482037c11780c1148e114c04a40c1818246d440186091e56378425583bf146d057618185ff082e2034276864d0ce206ac18b40df80ce065401a8a46818337ec01b822f021502562178a4280e700dc1cf406780ce01cc5204067948a019c04a80c1102e1fcc3b085231485019e04a8a4908c229140338b5101ad0256060881d01be291c0318a45012a28ec38283e71f0e290a06fca4901be098c0ae40df9492)) (q (ReplayFast.packedGroup 6 0x2e9c48e8d7081231dfc109408d839a0d72041c41b01da24c203dcb410c122cfa00dc00b081a2a2a005c00b00f6295c54c80370216006c3cd8a0b010601cc548408380f6295c005801b075a1b3418b866f1261006e03389f100162a6401b810b0036282c1cb80830ed21d8c15587071bca36a41d3804303221cb40d08a908107020c01b84348037180c03d8a570756020c4f8800b0d9a0d8c8d88215150205cc6f1831d003603c2041c9f1001601ec52b86cd153200dc0858119004e333454880db1f5e282c1d58603236646c47ed8a8101e20c62005c00b00cd01f604d8f0e801700dc085833f00f6295c366807d075646cc04181191532002c54882291cd1020e033807b14ae1b3403e83ab006e042c1148a9900162a441ad87690dee46cc740407d806e002c505807d152101ce7d780da801701cc04187631bca019c005803702160cfc54c814b1415020e11480370106042a039c229006e042c246807b14ae01cc1d58139076101ce0338a0b0fea2a641318a9b1fca01ca041d29f01b502062fe8ea11da60fdc328407b80f640041d98037021601fe11d80da80f701ec54d8a8100fe2a44131840680ff282c01b807d821608bc54c8ee501b501ee54c8037021601ec03e8a0b06da0c54162806680fb01ec5488a991502149c18d89f080f72a0403d8e8d1fe501ee505863515322a044a58a7509de039c1ca4079823206ca039cf870085002e08c82528003002c00080730ffe1fd41a287270d523854720804a80e7000403d807d00e5002e000807b00fa002c039c3bb102e1ddc1d28934801700040c9800b000201cc1dd88170eee0232039c00100e61f0c03c865d0cc21a9440b87771ff601f41d0892c80f301fc03e85f480e701fc03e83f08017000403f807d05b60eea000c0010102002c43140018002028c426800b873a002a000c00b073a01cc000852910e901ce005807900e601f404182c709161f0c248874c8107020c048839d0155024603c807d0559020e1c7839d10b101ce01b800b073a042a000c001013e0004040889b0146223c005807900fa01cc36288af058e1d346f2808280e700040408353014602440398fb48147028c05280cf0a4e262a067c0a5019e1fe438c852700f601f41d28926819f002c363807f00fa033c1f8814700fe01f441583f113761f0c34985c923e5033e2938994814b000405188a5019e1c2c05240cf80161b1c00088a1012201ec03f825b027e227a052c77d0105028e00085290a4a228204fc0371125023603d807d074a24e2041c00100f601f41d288988017020c000c00112760204000895b006e241c00588df00f601f40f4882708ca1ddc08c82290f0a1ea2005c0010102256c03d807f00f201f401b8907127607a4232877b045208bc155870713820b1c4eb83210f8a2742000c081019e0e3c005817b00f601fc03c807d029e0ee40468001117a422c8868fc703461f1c49c8315223e0be419c400182f6002c1dc814f00f601fc03c807d074a1c64845910d1f8e20d40cf819d202642b400091510d86080c33e8e5e8003000448a85251221000603d807d074a1de439581850d160d0c04f80010aa60d62046c9490a4a251a005c07b001614b41c7808d123e242492e929d242d023601b838f001614b403d807d011a239408488e2811b05ec005852d071e02341dc80a3014a0e7442e40a582f601ec03c807d1db21194343868b1f3e08a411787c308ea245c0c685c90935023603d807d021e22f2005c00b014a0e3c03e83b92221002e0bd807b00fa002c3e1808d119a22f429983a511861dec383817d11b61b142e4826682fb01fc03e882b11a9023600587c300fe01e403e808d123e10bc49c82c70e9a46ac373893f1269023600587c302f601ec03c807d074a1dec1558707011a06044d587ff05921dc44d1408d80161f0c299807b00fa0e943bb87850ef61c1c046817c831b01ec03e83a50eee1e141e3839d031905f603f807d0aa60f244ab882b12a5023603f807d0d8a172404685f50be615cc302848e811b099c4c0400b801605f40cd800b014a05f434a807900fa3edc1dc81cf072202c404685008337067c4c9417d833605f403d807d0a661a1c768892483370294005819b033a06d403e90a308de443c2ac8615135506d6052800b0336067c0e7847307c1066e03c807d07da16ac7d983051f6d0296052800a831b213443183151115002e0bd800b056a0adc0668554830301ec03c807d1292035c46689af074a203c163400b80fa01ec005908082fb01ec03f807d01ae26ac1d28df30be505ee03f817b00f2026c03e8fbb07663c247e3417b82fa026c77b817b25ce10520bdc09b02f505f62ae8301014a026c03d80791f3d05ee03c807d1f6d05e638c8328819f1b1c067881300fe01e403e81d9013637440528dd8819f020401b86c7019e259c08540cf8d8e259c067414787d61f0a087c8bb02131a2c76c40cf80f201f4431884d10ba07a43bd82ab03420b1c055c87b04c6222a040c39b010102962e781f2812308540ec40818102020e45a8527133502064e88037120e02044e087ff0ff21c640f4893a81033a3446f89d1010201fc03e8037120e020c4e0826313ae02443b183871236481408c8993130e1a441e240918102020c4e0826313ae01fc03e86e71055020e03c807d03190206040839b0a4a) (q (ReplayFast.packedGroup 6 0xdc4d881d319663a2402cc229010500d64ce800b00b235fc01a81991ae500d665b800b00c600d467b4063996e018c638834300b235fc2fd800b0d9646fc6be857700de2ea401087790726163c60d406f8d9617ec1d686bd013630bc1999287089e060c1478f2880c70e1c65b8cf7001600d60318ba9031600d2031c03500c632da02cc0591ae6105c00580591ae6267412f80591ae617fc92140598016016465b8ba9006e306c031c33f00c5016618d8d7c806b00dc60d400b817e035404a80f918e20cf403780ad1afe2c9401a80591afa002c6b980eb0aee2ea40158d4d0d22043408c9205196e1d9411087851ebd043627384ed099e0ff4225400b8472002a07cc38d001503561ce800a817f00dc0058095073a306a056c00b071a002c1ce803500b202540378c71029e02fa01ac06f001602541ce8cf68017002c0938a788017016404a800b0d8e01bc5278037021602b4515803514fe0354117879f1fba0c340be40d5806a29fc04a8059032a002a01ac03700de042c527809500b2002c4f380eb014600d2056c09500b20e3c00540958776208402c806f01f2025406a80ac812b293c4f38013012903e605680d9806e042c06ac38d01a902b601b80ad182a08e408540ad8cfe02b44f38b1f024208a416040ad815a19fc20b83bb102e20543b28663081208e406d40ad877620840378cf3002632ba051c04f02d604f202cc059071e04344f380d9021a01bc05180f900b202b47d484e91c7504361ce805881f301bc459405980de22cc02c8d6d163a00dc0b783bb0696035a02ccae5006e232c02c822911ba4a7c3b287850ec646ac70183c90aae48b202cc8dd0f9214a402c83bb102a46ac58f806d154e005413d8b1080b301bc02c80d518d502b6056852901f22c941ce89e681f302b429489e708462c440a2806f002102b601b816f00de035c6788b1d1ad602b4634834b07760e3c6b640ad802620d46fc8d68811f2e9448e8d6e80df0e1c037808f006e02b407c840311a103e656880d98a5231a2056c08f006e0364056800c81b3263420887c910b60e6408640ad811e02b411c8a2a815b023c01b840312963014286810b040e1152047c0d5073229e2037c39b02b9018e7118d7c809f013c666405986d20042022cd8100da2eb2013c615004d00be6c786091b21009e3068d94803f13dc00f400d801a0e74031400d805e00dc013806f01f20eec40b91b500b2037c0e98e15008a0eec40b91b51c2a0ff440a91ab103a1bb43f987d1001a023c0f180d880b300bc03780f902220eec410871d102a46ac40e86ed102e1fcc3b291b5004e24ac1148231015a043c012800d00b20e1c06c8181011f38543048dbd072a023a087c02f00de03e433f891d0776205c8da8815171a38542bb83fd11e6043a0c0c0dd19bd02b633f83bb102e46d440a8181015a2c2a0c0c67f0776205c8da88150a4e349c056ce150aee0ff447987ac80df00bc013806f0b12100c05641159362074a037c03703a6098c19a4027822a009c1b480ad006e05bc2928bf6804f045407c802f00220e4c14486850d4a205c40e88150eca1bb48d5802704f20364201806f0465009e1ea8897004d045601781110776208438e881d0dda205c3b291b5006e060406c818d0c060054025811507b234bc0e982290a522c2c04d80dd07de337a0c6c3bb102a46ac40e86ed00da2e3423d8b86830300bc0368f47005e04441dd8815102e00dc00a800d00961a0c1ec8229030234bc294883b161506063f991b50b120dac70a857707aa0ff447982ed03e905ee17e81db06e100be25c802f194505e64988417049a08f44908da6805f0cfc1d48b0f005e05ec67180d9031605e20bdc2f30c2105e65c8847f1a7d00be0bd8ca3006e300c0178b911a5605e4671818b098905e61c48062805f00dc6018ca3005e03e4117817882fb1814029402f82f60da401b8589005d05ee695874304c63c4a0bccee51a7d02a625d81fb0ade129c054848282bb0e6400d414ba31a465c2909098828f264c125413f843a00041b29162811305740b74001800204fc6ac400194de0e34631814719d200dc60580010112354408880430d8e32ac0c58b17002620d490b852d0ada076c73a818f0e89022663180371816052c90b87cf0111052e0a38ce9000220b441a87650e3a26e44238b16800304fc6ac814b006e302c5cc822f071e318c6b08577028e33a43c687650f0a1d8c8d58e3f0cca0f242a98000829704fc6ac8b99008600dc48e8c0a827f29bc1ce813e828f0e6c021813f09b6356209fc043006e04fc605400192f6485c1e485a3093a0f1c07081bd05e2000209fc3bb102e1d9409f929f195504fe114812114dd04e6315877e826f05bc6c58bb3058a035a087cb65006e328c07c891d17b10006000853a80bb000402e401f8002007a084c001026d03b6000870281a3000406840e780024b92067c0011d51016607380ed019e00dc1dd88170fe6074c2bb85cd195a0f5c02c40cf81da033c073822f0b9a32b41dd88170fe62e341eb834881db0eec40a91ab102e46d401b80ed03a62ff470a881f07fa1f44006853717ed03b61dd8817019e08bc2fd84c301da2e345c58615042d03b62fd827d08f9039e11480cf806e0c8c8da876501be37ec94f8c9e81571ed43d38052814b05e43d240a3949e079453b409f9832) (ReplayFast.packedGroup 6 0x2414730854107361b5c22e828b050604bc08d83b9027d007600b839d002e102c09d85e708b9005e01b8023001200740108111002e2b72011c5ff0046005c20584e5199a00f433a8e2e8047333408c801d00121ec40108023006a3b1c55e922880473334096801d002e2342010c01711ba007600b8075009d005e75a840b09da10cc09881190816241400580090f6200740888016803b102c03e401795063d9435388170a4a1d9401d4009871a00dc004840b003a005c01e401d801200dc666840b009204d4026801c80133ad43d8840b009200241dd88170eee1d9401a8f1b006e05bc01d808901ae046411484eb1cc606cc33586750cf2193404b800304d2089c15a925b0192008c1bf4009871a00dc00480a3071e2372004c38f08161ec475a8387001213042f281df08b6239c00584610bca0a4425e878f1cb6010c292883d1b15002620584ed1d6a0e3c36787b10a82239c024800b00fe06ac35e8671085600242cf92d9052200847e88ec880ff3e8c024c603071e1adc19280490bfe23a4024838f001600dc30186b7064a17ec2cf8525176605bc1178387026e0c5467f4049809217fc30186b7064a17ec20583bb103a1bb403f869b04e20e1c041806d011e13ac00586750a4a16dc6c2830b19f1023e30186b7064a020c03680370776205c3b285ff0232002c469852502e1020e30186b7064a00dc1dd8815102e17fc20587b10106002c292816f17562e5406b85771d5d020e01a8bae80ff180c01b85ff0106180c35b83250bf617fc1c7803708161ec41c3807e80930e1c02485fb0c061adc19287b10ba60e3c01b85ff081601fc041c08303a62ef45db8e5716dd020e3d885ff0c0617ec35b8325077620548d58083000201144048bbe810700d415f8bb080ff0eec40a881700da04cc03f8d0117de340c2bd88f3191d01fe03681330776208438e881d0dda205440b807f010601147328d90810715ec062836711e6331a03fc06d0776208438e881d0dda019e6ca8e651b0501262e985fb0bfe0e3c01b804300fe0e1c03380490106074c2d3836681070cfc0418e671b2d020e19f85a71c463662024c5fb19a6012466a40679a0e019c688407f8c060e3c35b83251766102c2948ab100fb241400d406797e6388c19f8c92809317fc30186b7064a031440180351b0e3e640b74023820e0532010c73900b6058c0248107006e0a0c72d802311121dac7c8401d8be23f32008c35f00220e64010801d001a019c0a38a2f02323872033c399003a002c29389eb004201f41cc807f2436205c04183cd02321ddc35083ad03fa06bc0b4925d00cd020e00e8b5f1ef20eb40fe8c790106310a03fc01d00fd01f600e807d00ff008401a8c730776387440a81192356264c322921680fb01fc0fe86cd0756180c03e8813013620a47768e7317c6030a03fc6cd075600848d9807f243a387203fc02100fe180c0058281042a0074621817302da3d0a03fc01d15aa2cc419e83bb102e20548d587770cfe2ba400591af242e468c2f5851e80430e4c010801d022a30aa02cc527001500861c9800d0042143c085862902dd00861c9801d00b22f3c5a781d32436205c3bb802117c101661c981ff02de00d6292800b806a0e6c0058059149d01ce0d88ef505c9018e30481d28017002c02c83dc8017002c02cc39d0069015e19e87668017002c4ff8a7d00e60d7c53c400b80160ecc03f4035806a0164031891d00ae00dc5ee4057806a0164031806d011e0eec40b91b51c2a0ff43f9805710222f42031c057001608d402c808f00c60a7c01a80370ac23052031c057001624a40cc8cae80b3002c048809f00b23a3465740598016024401a83bb102e1d9402b8059013e00dc01a83bb102a46ac02b8063182a2fac13182fd245a0ffc2ab83fa813f002c048808f006a0eec40b87f3236a19fc1b5409180c62ddc01a82fd0776208438e83c701c2231440a91ab245a06f402b8635235e0bc4047861b019d023e04f8091006a023c1f2409f80ae002c4cb81988123018c01b8cf500160ecc659823b03a5016694f81c702fd015e00580591d1a015c02c80350776205c3f991b5001600dc0e980bf0c26305202bc00b00b200d41dd88170fe646d433f80571af60dac6b84057806a018c00580590776208438e881d0dda205c3b291b50122322c02b8d6f125608a406e4057806a0eec0058059103a1bb47028dbd061a12ac02b4091806a002c056805880f34a7c0bf822900f1016604f80d500b202445d280350776205c8da8ba11c2a0ff42bb8765102a198c5b3867f1225024601a8063123a33cc6e48d6e80b3016404f80350776205c3b280d5253e32cc70280350776205c3b280d5253e0d4c04f8b67062a024202cc0590015035604f803500c600dc5f581d31b922d2a05fc0df1829027e04f80371831027e01a8353013e002c02c80350776205c3b2929f196902561dd88210e3a20548d588170eee26942b082fd245a0f1c8d781c105ea038424e87aa8123018c5f5929f1915018e01b8063012230546578095006a002c056c3bb0abe3a2440b811904521ddc0d9409580c602445d08063012232bc01a8d6f0776205c3bb8021070e31aa048c4db0069020e1dd88170eee157c47f83a680c7018c01a800b0776205c3b2808304520e1c04840638016018c01b88ef03323062031c0350016)))) (q (q (ReplayFast.packedGroup 6 0xb4002835f077620548d588170eee1d9403e8037002a00f40148d0500f20f6a01ec04b005a000c1fe835f001200441dd881d0e0a205c3b291b5001a00dc00a8bb7169e4a7c0bf8229023209244c9803c809701141514029808a00b41af83bb102e1fcc03e8037002a1bac5f78d031fca00a46804045800a0d7c00a829b10f900b61af8015125e0d7c00a8b6b06be005401b8be1198a00a40288cc280530024008800308321014444800500fa002c56480291c3605241de402986be0eec40a807d009639dc016400586be005400580050a4a360a002c35f002a002c027807d0776205c3bb8037005214940228e5d1b020cfc1d3851b000900a6014802500ca002a027c07d06be005400483bb10421c7440e86ed102e1ddc392800d0016013c012809100d202342928e5d00ce33e44cf8d85175612bc041822d074e0a7c15980af058d01a6005804f012208a4906835f002a0024008827100fa000c20284190776208438e85cd0c4a1e3c0498077052e0c3429283c719f1013e034835f002a013a046c07d006e0112034c3bb0132205201cc00900161494092402f80060ff400480110d3a1a6c025802f011a00e41af8009077620548d5807d002a483c04a83bb103a1bfc006919b084a12ac2268069053902361af80150002356c028c615235d00e6017800900221a74025869b00060ff41af83bb102a46ac40e86ff001a005401c84ab2336025201cc039011a0024008869d00960044006837b052a045c8c0843d231d00e6017800900221a741af80150c8900be01780ef005e17ec3338ba30012004434d8003080a181406588fd09861b240458df50bf61ed40548051019a00e2046c27d005e00541af800900221a6c34e83bb102a46ac3d1808d0002025613d8d80811b0024008869d009600441bc8dc0805f0024008869d00961a6c1af80150d4217a402d9199004f009c017406586be00540c440038fa2000c014c00900160eec40a91ab102e1ddc04a852500da0492001ce7d120a0024008800d012e019436485fb098625541ba82cd11b2011c0d581a90006028427580ab0f6a00a4134834d0cd60752032c35f0012003400a89050496023404f835f002a01f45bd803700ca2d3a04fc3bb102a01f43758017013339dc005406580ca2daa046cbb906be023204bc35f07762074376807d002a3e944a688cf1bea12ac8d289bc812b0d7c1dd8815235600dc00a8acd181102461dd88170eca00dc01a8088811f0a3404c406780fa0eec410871d103a1bb400a8bb700ce340a046c07d006e00541ed8d050586331a03ec38700f901961dd88170eca20548d5877700f100b600a8ce7058632a200ec265001900560328015077620548d588170eee01b200ac065003a04441dd8817103a1bb4410871d005a205400a800b0a4e39dc571402d8c060ecc04d802d1cc6119c326802907fa030c114897e805b026c1d98765236a180c08c8dab0452030c016864d07fa385411488ed065e0cac66880dd1921019608883bb102e46d401b80df04521fcc0e9801d0aee38541fe87bf00160eec40a91ab0a4e005404640458a4a0ffa00ec4db006e019400e8045123a0f6c18a8e0503a501b64d2922d0a2e002a032c0650776205c3f98045003a00dc1ed80bd17ad019648e801d80ca00dc5a38b630776205c3b2817f0232011440a8b7f0016264c00e806d0aee2df2032c037008a0eec40a91ab00ca0f6c33f880b03a5020e18883c680cb01141dd88152356205c3bb876500ca020c03c8b7116de19fc405407985fa05ec91681db0d723c32036c68304dd019602283bb102a46ac036881d0dda019406b847b16dd019602283bb102a46ac40b806d0eca00dc33f806510160ffc4648079011101b60328bb0808b020c19185fb006e01140368f990986074c10b860501dd0116004800d0bf60f5c19191b5008a03ec26188d901220ff44aa80d306ea050c0d587b51cc6476a022c03707ae0eec40a91ab008a023c5a340458b12002c29280d71cae0112049c093098d024670a8936811f01940cb40838776205c40a91ab01b2020c117877700163dc419f826b074502365668aba810700dc1dd88170eca46d46fd858d0cc20d5c0e9407f85fa1d7c32c407d8012004203cc22b012901d603a815d1a0d01d603a800b0786332419f807d1abe135c34486c3105a1ddc03c83a080fb3324278818b132604640a0830680f305046838527166a062c03ac0371859013e2928d4e809b110c22c800c804727942688022809307e4501403d9c2a2ee45da83e7172d008e4ef89e513d627b419e86910a8d005e00e8ced001617ec00b86c51286149467284c301e900761af8ce7006e2fa400e8b75045e322419f8e0719d5007600e835f19ce33942948af5063633aa00ec017003a122c000401d801200341af800719cd005e01b8be919de005c00e8ce7004615dc6754023823233bc33f803717d20eec40b801d19ce008c1aa83ca804733bc01b892b17d1007667783bb102e1d9401b8be9003a29340908229011900765268943003a008c673401d99de007440b87770eca00dc5f4891d16ea01e464440238252398c090848702f100761dd8cee802f157c6444009806e0edc00b839b244219ac205801d120a179c3578fa7002e4884335801d0bce0a8c6e380088043231c06b4009802e179c004840b0f62) (ReplayFast.packedGroup 6 0x5403740038092000a03cc01500f1022e00a8468810f00540a84085802a053a041c003002a103a040c015041101fe00a843080fb031c001407b97e2000a03ac59b000501ce00a87cc80db1e6400140679c92000a032c0150769018e357800280c31ab400140598d8e000a026c6ab0005012e3498002808b1b140014043802a340a00bc015002d00f600a83b8807300541024031802a1f4a017c39d000500a600a8f94804b0e3c00140238bce000a00dc5dd000500660ad80f30de900561cd80028023004400a8f4f007a451a00ac03100b23d4a008d1411e9a00fc89f400f8ba2000a006c5e30005001e001838f1b9a008a001c35f000500160eb854a8007001c001801100f5000e007800d0022000c03b8037012601d404f80050d12010c03f837c801b00240088015006e003403b809300fa05bc04f827b0a660094416882f0eee1ccc27d83a0802b040c00a4011810a01841a98003001e004400c831b00890046001803900163ebc033400d800e0034014801b0c060d4c02680850021006e0038029084e006a014c00700c200e4014800d000608bc19f8080805b1a240164029810a001c006818500ee018c025802f00520194030c0fb003500b603986c28053018407e840104f602940f080e1105a1d943bb929f02fe269402080ff0012047c0368715092500360068037002a00b2006c03700060aec0068077012601f400480050052010c007849500ff1734759400d80fa021403f80770126000c030816f0a4a03f4200827b001203840f0830f105a01b400680ed0fe608342318082810b0e6400d408397a2003a03dc037002901de03d807700350206703800e80f748340038077932601dc34a839d02cd01e690b8c4a804f009c8a6915b00d6458203bc38f000e483400d4075801e00b403e8099095a117a022c045006e023c0c58366800b001401640738a6e002a038cf8109fa3c62037ceab0c961332006c41f001901b6210800c80d710ec006405988720032029c43d001900fe21f800c807b11140064031886e0032015c447001900a6212800c804b1424006401580560d9c01486050bfa001c00a86b1001614940b780250986026c02980930fc611b41e98774805300ac1b38029000600d40b786c900fa001c04582a7001e117c14c84c3082a1904040401585760054003402b801e00a4001831b000d00a67468006800b0014007807d04b201e403e800f06ce00a41c3807e80533a5432f847e802b00b40458018800f016400a808d0056001c04b85cd092e214c18680a8802b0d7c0018059007a00ac00a800f006e00a419f8e23010a180c34480e48057025c00585271296000c3e883fd007a003c018802b010a0ebc24a802900f62b0c0744031812e001c0058527007a003c4a580030fa20ff44c981190d320e4c1c58029067e1d5c0428261007e01ec0534007800e010c018894b0fa2000c1fe800b1cf6149c3ef8085007a1b9c043800e806300240068043001e002c29380a107060052003c043012e0024301800b0a4e00c4003808d1b6a00fc23e802b0ee6028c747400780120034021835f000e000a034d15f09ea412a033c52500c9014622b84410019013e035800c804300840b7403f870e0eac4438333009e01c40ab8807007e0f445e3404f80de025a00cc5fd0032013601c809b004a0ecc0c5816f0126100407e827b061a076c416877700e500660378011806a0242007c00f002201dc027805900ea020a007c00f00d2020c03382a3003200240368051002201dc71084ab0156000c11c84170bfe087c02640ab801e01b4008807700a20c541e387851f320f92034c037030a003c0368051002201dc0e980eb000608e4060400f801e002c292806919b6006a03ac18b07c9000e001807480f7000c03d401b8006006a054c00307d1028e00184888143000c39440438006010a04fc0031ddd00c600180308133000c77040978006237204ac0030a21024e0018c108123000c67f408f8006344a046c003168102160018ab08107000c59f407f80062fca03ec00317cd01e60018bd480ef000c688406d80063682034c0031b15019e00189d280cb000c5d9406380062e02028c0031789013e0018cd28097000c5b940458006335201ec00315e100be0018b9c805b000c5aa402980062b1a00ac003163500460018cd3006e074c007801103fa0e1c64183ad023a20b416b92168023000c01a8d8a801f000c158400580c60d9a001c35f077620548d588170eee000c01b80150016149c15c806d15d1000e00783b30c06026c0018415050e0b9a001c005001e0ecc3018427000610640048011011e23b407880b28023003c0178003080a1064008822309c60b42008c085117d003e0178003080a10640048011008a222401e8029056e02d415a925b044a03240ab837f1c36003a014c02d001200440018419080a0114444835f0776205c3f9876500fa00dc00a802901920ef402581190246138c0bf818703a62d3c613829f1b51012e004801506be003401e814713260044014826d019a03240228003080a0a8c2738e350162002c3c7828d0a96052a01ec009071a0042014c0090022000c20c8405008a222401680050776205c3b28029007a4a7c0bf82290232368c36485fb04d20924113866f01de032c77f80a8807b130c1af807d006e005403f8bee8053)) (q (ReplayFast.packedGroup 5 0xbc00d8293051a04ac085829908f20a8416f8002805701dc03e8029a29605640344023807a005427684e50cd6018c0118011981a004200ec5630092087200cc03d00320074006c00d00fa01440048004803b006401e80490039009e0b28336803b01dc2a0821c803301b40db806d01ae00f41a9801900160074013817302ea05dc29b802d22ba42bc8ab882d0eca022401d80410eaa038a013c537211d007603b89b50439006603b8540802b002402c80450d6e00bc00a804700320054017828300ee00947b6806100b201140288337017202ec05b862f006200aa00ac077004a00bc7b6806100b201140278015003a11ac23c8032803f007c01b84ac803f007c01384cf138e0ff473d87e70e2e487490240278aea0cf434387ed08961d8c107401f8c2a007c1af8042803f0d7c013833d0c2a007c8f680291989007e30f86210d0e169401c87790e56007c4e240398d0e188430f80270b4a00e401780db2346012c15e8e4680970cf431587850a3e002a01cc33d06ae015c3a78e3f0f3e1d8c0de83130d66041427b8108803f0cf43bc87190eee47ec39b88350f0a481408092170792007c1e340298ede1cac3b287770f0e04e2013c6150c1a1814013835f005e01d45014027805e2a5a006c023052a009a002c15f0096013c0308161000a11c400686bd034e00a2006c3f5079e01ac1bb40058096058400285fb005206942414005804201dc0af804b009e01840128085060600dc02a815502c20ff40148813034e048c02d800500f6022c0438081056a0032002c005004d00a603b8039005201ea025c15f006e058407b846b08ee01cc03f800b0096151403086bd034e0274032404b829601c401f806e8043003c010403180963962010c0250096018c02c802f007200c409880208063012c0318059005e00c427684e7010600240238479004d008602c800b03b60464292816f0076035c01087631cea145c8d5807880bf097417886de80bb15d4046822b0462038402e822f067a1a2c047805f06e61b7c3b7860d0c1e0c7c95685530a261782047c0e1011a06f406886d30aa607aa02ec1bd067a1a2c24e85350b4620b441787650c1e1cac90289c500ba1cc47f4408d8aea0cf43458e3f242e054c4cc8dd51f5208ac1178231105a017c12e81bb01c21d94902805d0e621d6c07381eb063e12c472a406fa2f2461c290909680a701642b6400585f60012024c077022500c64038030805700f409f40278092009c015806b1e9d01267a89145007e4552013cf5300a6451a006c037001a012400d8077051a0a1471a84e70232002c013852502de112410e8b948093012c0078dc6802b) (q (ReplayFast.packedGroup 3 0x3dc2b18005001613b4273846b002200540138006802b453c8ae8521211900460e280b0800f02543e0927f000e00fc8a4904508524042003cf551e0210a47754005800a0042001c009007a006400a8007002230340018f5722be00fc8a54007807a01f400384ec802700dc00b80d718be05bc5398d4f0d16007c2548dc306823bec02f88350026017200cc06d002b01dc007802f14d5003e0048019007a003c00a807700c619ac01484e6801f013403b800f007a00bc7b6806709420872007c03d003a008c0158003000f014c2738203001601dc01b83fd005e003c00d810b08f206b4003400388a200dc01e81190986) (ReplayFast.packedGroup 0 0x128035007a01dc007800900060084000800506be004a002c049001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35091 : (runProg 6 (evenMask 217) (s35091,get4 s35091 0) p35091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h52 h63 h64 h84 h92 h93 h99 h102 h106 h108 h109 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s35091 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R Z7103 u108 108),(R u1 Z4 1)⟩,⟨Z805,(R Z4777 u12 12),Z805,Z805⟩,⟨(R u106 Z1740 106),Z5360,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u126 Z2816 126),Z6216,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4033 u12 12) u117 117),(R Z7334 u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1003 84),(R (R Z4881 u12 12) u109 109),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5503 u117 117),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z3020 57),Z6512,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4300 u117 117),(R Z7623 u108 108),(R u1 Z396 1)⟩,⟨(R u71 Z1169 71),Z4989,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2238 u108 108),Z5638,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3375,(R Z6755 u31 31),Z3375,Z3375⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4607 u117 117),(R (R Z7827 u99 99) u108 108),(R (R Z650 u93 93) u109 109)⟩,⟨(R u92 Z1421 92),Z5245,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u121 Z2542 121),Z5838,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R Z6881 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,(R Z7155 u99 99),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z4796 u12 12),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1770,(R Z5399 u117 117),Z1770,Z1770⟩,⟨(R u63 Z2843 63),(R Z6288 u52 52),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4091 u109 109),(R Z7419 u108 108),(R u7 Z303 7)⟩,⟨Z1034,Z4924,Z1034,Z1034⟩,⟨(R u71 Z2012 71),(R Z5529 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,(R Z6616 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u106 Z470 106),(R Z4375 u93 93),(R (R Z7703 u31 31) u52 52),(R u106 Z470 106)⟩,⟨Z1206,(R (R Z5032 u109 109) u117 117),Z1206,Z1206⟩,⟨Z2310,Z5678,Z2310,Z2310⟩,⟨Z3428,Z6788,Z3428,Z3428⟩⟩,⟨⟨Z684,Z4650,Z684,Z684⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5286 u109 109),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2613,(R Z5869 u117 117),Z2613,Z2613⟩,⟨Z3653,(R Z6925 u99 99),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3955,(R Z7241 u99 99),(R u1 Z43 1)⟩,⟨Z899,(R (R Z4820 u12 12) u93 93),Z899,Z899⟩,⟨Z1829,(R Z5424 u93 93),Z1829,Z1829⟩,⟨Z2911,Z6360,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z326 71),Z4218,(R Z7494 u99 99),(R u71 Z326 71)⟩,⟨Z1082,Z4946,Z1082,Z1082⟩,⟨(R u102 Z2068 102),(R Z5570 u93 93),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6688,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4434,(R (R Z7772 u31 31) u108 108),(R Z518 u12 12)⟩,⟨(R u57 Z1245 57),Z5054,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5705,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3503,Z6831,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z720 7),Z4687,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5305,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2693,Z6020,Z2693,Z2693⟩,⟨Z3725,(R Z6988 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3998 u12 12),Z7284,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),(R Z4844 u12 12),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,Z5475,Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z6440,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4248,(R Z7563 u108 108),(R u7 Z342 7)⟩,⟨Z1124,(R Z4967 u93 93),Z1124,Z1124⟩,⟨(R u121 Z2125 121),Z5595,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3325,Z6731,Z3325,Z3325⟩⟩,⟨⟨(R u92 Z584 92),Z4479,(R (R Z7793 u31 31) u108 108),(R u92 Z584 92)⟩,⟨(R u92 Z1317 92),(R Z5218 u117 117),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2488,(R Z5807 u117 117),Z2488,Z2488⟩,⟨Z3551,(R Z6859 u108 108),Z3551,Z3551⟩⟩,⟨⟨Z768,(R (R Z4737 u12 12) u93 93),Z768,Z768⟩,⟨Z1652,(R Z5334 u93 93),Z1652,Z1652⟩,⟨Z2709,Z6100,Z2709,Z2709⟩,⟨Z3776,(R Z7046 u99 99),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,Z7120,(R u1 Z11 1)⟩,⟨Z809,(R Z4781 u12 12),Z809,Z809⟩,⟨(R u106 Z1746 106),Z5384,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u63 Z2827 63),Z6236,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z247,(R Z4038 u12 12),(R Z7351 u52 52),Z247⟩,⟨(R u84 Z1008 84),(R Z4886 u12 12),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,(R Z5512 u93 93),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6528 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4319,(R Z7634 u31 31),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z4996,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2247,(R Z5643 u117 117),Z2247,Z2247⟩,⟨Z3385,Z6759,Z3385,Z3385⟩⟩,⟨⟨Z654,(R Z4622 u109 109),(R (R Z7832 u52 52) u99 99),Z654⟩,⟨(R u92 Z1426 92),Z5252,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2560,Z5845,Z2560,Z2560⟩,⟨Z3617,Z6889,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R Z7163 u108 108),(R u65 Z31 65)⟩,⟨Z864,(R Z4804 u12 12),Z864,Z864⟩,⟨Z1787,(R Z5404 u117 117),Z1787,Z1787⟩,⟨(R (R Z2872 u117 117) u127 127),Z6304,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4103,(R Z7442 u52 52),(R u7 Z309 7)⟩,⟨Z1046,Z4930,Z1046,Z1046⟩,⟨(R u71 Z2023 71),(R Z5553 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6636 u99 99),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z479 106),(R (R Z4392 u93 93) u109 109),(R Z7712 u99 99),(R u106 Z479 106)⟩,⟨Z1212,Z5037,Z1212,Z1212⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5684 u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3445,Z6798,Z3445,Z3445⟩⟩,⟨⟨Z692,(R Z4658 u117 117),Z692,Z692⟩,⟨(R u126 Z1539 126),(R Z5290 u109 109),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2631,Z5968,Z2631,Z2631⟩,⟨Z3665,(R Z6939 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3976 u12 12),(R Z7262 u31 31),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),(R (R Z4824 u12 12) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1839 u52 52),Z5431,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2920,Z6380,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z330 71),Z4225,(R Z7513 u31 31),(R u71 Z330 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4952 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2073,(R Z5575 u93 93),Z2073,Z2073⟩,⟨(R u126 Z3304 126),Z6708,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z538,Z4443,(R (R Z7779 u31 31) u99 99),Z538⟩,⟨(R u121 Z1270 121),Z5199,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2452 u127 127),(R (R Z5792 u109 109) u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3521,Z6836,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z739 71),Z4703,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5318,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2697,Z6040,Z2697,Z2697⟩,⟨Z3739,(R (R Z7007 u31 31) u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,(R Z4003 u12 12),(R Z7292 u52 52),Z141⟩,⟨(R u84 Z945 84),(R (R Z4868 u12 12) u109 109),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5481 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2955 121),(R Z6460 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4266,(R (R Z7601 u31 31) u108 108),(R u71 Z362 71)⟩,⟨Z1128,(R Z4973 u93 93),Z1128,Z1128⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z5620,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3331,Z6737,Z3331,Z3331⟩⟩,⟨⟨Z599,Z4495,(R Z7800 u99 99),Z599⟩,⟨Z1341,(R Z5228 u93 93),Z1341,Z1341⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5819 u109 109) u117 117),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3568,(R Z6864 u99 99),Z3568,Z3568⟩⟩,⟨⟨(R Z779 u12 12),(R Z4744 u12 12),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1666 1),Z5343,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2713,Z6160,Z2713,Z2713⟩,⟨Z3784,(R Z7059 u31 31),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3841,(R (R Z7138 u31 31) u99 99),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z4786 u12 12),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1752 106),Z5388,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 Z2833 63),Z6252,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z287,Z4058,(R Z7370 u99 99),Z287⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4892 u12 12),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u7 Z1987 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),(R Z6580 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4339 u109 109),(R Z7657 u31 31),(R u65 Z427 65)⟩,⟨Z1191,(R Z5021 u109 109),Z1191,Z1191⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z5648 u117 117),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3412,Z6764,Z3412,Z3412⟩⟩,⟨⟨(R u46 Z661 46),(R Z4632 u109 109),(R (R Z7844 u52 52) u108 108),(R u46 Z661 46)⟩,⟨(R u92 Z1430 92),Z5256,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5854,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3635,(R Z6894 u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z3884,(R Z7181 u99 99),Z35⟩,⟨Z884,(R Z4808 u12 12),Z884,Z884⟩,⟨Z1791,Z5409,Z1791,Z1791⟩,⟨(R Z2876 u127 127),(R Z6324 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4113,(R (R Z7459 u31 31) u52 52),(R u7 Z317 7)⟩,⟨(R Z1070 u93 93),Z4935,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2038,(R (R Z5561 u93 93) u109 109),Z2038,Z2038⟩,⟨(R u126 Z3195 126),Z6656,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u106 Z485 106),(R Z4403 u93 93),(R (R Z7716 u52 52) u99 99),(R u106 Z485 106)⟩,⟨Z1222,(R Z5043 u117 117),Z1222,Z1222⟩,⟨(R u63 Z2404 63),Z5691,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3471,Z6806,Z3471,Z3471⟩⟩,⟨⟨(R Z702 u110 110),Z4666,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1545 126),Z5295,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2635 u52 52),Z5984,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3689,(R Z6955 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3985 u12 12),(R Z7272 u99 99),(R u65 Z68 65)⟩,⟨Z908,(R Z4831 u12 12),Z908,Z908⟩,⟨Z1856,Z5441,Z1856,Z1856⟩,⟨Z2925,Z6404,Z2925,Z2925⟩⟩,⟨⟨Z334,Z4235,(R (R Z7537 u31 31) u52 52),Z334⟩,⟨Z1106,(R Z4958 u109 109),Z1106,Z1106⟩,⟨(R u57 Z2095 57),(R (R Z5581 u93 93) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,Z6716,Z3317,Z3317⟩⟩,⟨⟨Z544,(R Z4454 u117 117),(R Z7784 u31 31),Z544⟩,⟨(R Z1282 u93 93),(R Z5204 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u46 Z2456 46),Z5797,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3530,(R Z6851 u31 31),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z746 71),(R Z4715 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u92 Z1638 92),(R Z5323 u117 117),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u84 Z2701 84),Z6056,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3752,(R (R Z7018 u99 99) u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4020 u12 12) u109 109),(R Z7300 u99 99),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z952 84),(R (R Z4872 u12 12) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1956 102),(R Z5486 u109 109),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u121 Z2959 121),Z6476,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4285,(R Z7608 u108 108),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z4977 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,(R Z5625 u109 109),Z2194,Z2194⟩,⟨Z3341,Z6743,Z3341,Z3341⟩⟩,⟨⟨Z606,Z4508,(R Z7810 u52 52),Z606⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5232 u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5825 u109 109),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3575,(R Z6870 u108 108),Z3575,Z3575⟩⟩,⟨⟨Z787,(R Z4749 u12 12),Z787,Z787⟩,⟨(R u1 Z1675 1),(R Z5348 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6180,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3801,(R Z7073 u31 31),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,Z7151,(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z4792 u12 12),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5394 u109 109),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2838,Z6272,Z2838,Z2838⟩⟩,⟨⟨(R u102 Z292 102),(R Z4067 u93 93),(R (R Z7393 u52 52) u108 108),(R u102 Z292 102)⟩,⟨Z1023,(R (R Z4899 u12 12) u117 117),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z5525 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3058 121),(R (R Z6596 u31 31) u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z440,Z4362,(R (R Z7671 u52 52) u99 99),Z440⟩,⟨Z1202,(R Z5025 u117 117),Z1202,Z1202⟩,⟨(R u46 Z2300 46),Z5674,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3422,(R Z6777 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u46 Z670 46),(R Z4642 u109 109),(R (R Z7851 u52 52) u108 108),(R u46 Z670 46)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5280,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R Z2607 u122 122),Z5860,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3644,Z6918,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3907,(R Z7208 u99 99),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),(R (R Z4814 u12 12) u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1822,Z5415,Z1822,Z1822⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6344 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4194,(R (R Z7472 u52 52) u99 99),(R u71 Z321 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4940,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2055,(R Z5566 u93 93),Z2055,Z2055⟩,⟨(R u126 Z3203 126),Z6672,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z512,(R Z4411 u93 93),(R (R Z7728 u52 52) u108 108),Z512⟩,⟨Z1232,Z5048,Z1232,Z1232⟩,⟨(R u63 Z2415 63),(R Z5698 u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3495,(R Z6816 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z707 7),Z4682,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5300,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2662 u99 99),(R Z6004 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3697,(R Z6975 u99 99),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z88,(R Z3991 u12 12),(R (R Z7276 u52 52) u99 99),Z88⟩,⟨Z917,(R Z4840 u12 12),Z917,Z917⟩,⟨(R (R Z1866 u99 99) u108 108),Z5448,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2929,(R Z6424 u99 99),Z2929,Z2929⟩⟩,⟨⟨(R u7 Z338 7),Z4242,(R (R Z7550 u52 52) u99 99),(R u7 Z338 7)⟩,⟨Z1116,(R Z4962 u117 117),Z1116,Z1116⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5590 u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3321,(R Z6724 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u92 Z575 92),Z4462,(R (R Z7789 u31 31) u52 52),(R u92 Z575 92)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5210,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2463,Z5802,Z2463,Z2463⟩,⟨Z3546,(R Z6855 u31 31),Z3546,Z3546⟩⟩,⟨⟨Z754,Z4724,Z754,Z754⟩,⟨Z1646,(R Z5328 u93 93),Z1646,Z1646⟩,⟨(R u84 Z2705 84),Z6080,(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3762,(R Z7027 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4026 u12 12),(R Z7313 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z4877 u12 12) u109 109),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u102 Z1963 102),(R Z5495 u117 117),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2963 121),Z6492,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4295,(R Z7615 u99 99),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),Z4984,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,Z5632,Z2207,Z2207⟩,⟨Z3355,Z6748,Z3355,Z3355⟩⟩,⟨⟨Z620,Z4598,(R (R Z7821 u52 52) u99 99),Z620⟩,⟨(R u92 Z1376 92),Z5240,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u57 Z2515 57),(R Z5830 u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3593,(R Z6876 u52 52),Z3593,Z3593⟩⟩,⟨⟨Z798,(R Z4771 u12 12),Z798,Z798⟩,⟨(R u65 Z1694 65),Z5356,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2809 126),(R Z6200 u31 31),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3809,Z7096,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,Z7106,(R u1 Z5 1)⟩,⟨Z806,(R Z4778 u12 12),Z806,Z806⟩,⟨Z1741,Z5361,Z1741,Z1741⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6224,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4034 u12 12) u117 117),(R Z7336 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4883 u12 12),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5504 u117 117),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u57 Z3021 57),Z6516,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4302,(R Z7627 u108 108),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),Z4993,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5639 u117 117),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3378,Z6756,Z3378,Z3378⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4610,(R (R (R Z7828 u52 52) u99 99) u108 108),(R (R Z651 u93 93) u109 109)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5249,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u121 Z2547 121),(R Z5839 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,Z6884,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R (R Z7156 u52 52) u99 99),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z4797 u12 12),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,Z5400,Z1771,Z1771⟩,⟨Z2848,Z6292,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z304 7),(R Z4092 u109 109),(R Z7425 u31 31),(R u7 Z304 7)⟩,⟨Z1038,Z4925,Z1038,Z1038⟩,⟨(R u71 Z2013 71),(R Z5530 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6620,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4386 u93 93),(R Z7704 u31 31),(R u106 Z473 106)⟩,⟨(R Z1207 u20 20),(R Z5033 u109 109),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2321 u61 61),(R Z5680 u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3430,(R Z6789 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z686,Z4651,Z686,Z686⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5287 u109 109),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2625,Z5956,Z2625,Z2625⟩,⟨Z3656,(R Z6928 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3963,(R Z7244 u108 108),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),(R (R Z4821 u12 12) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1831,(R Z5425 u93 93),Z1831,Z1831⟩,⟨Z2912,(R Z6368 u31 31),Z2912,Z2912⟩⟩,⟨⟨(R u71 Z327 71),Z4219,(R Z7497 u108 108),(R u71 Z327 71)⟩,⟨Z1088,(R Z4948 u117 117),Z1088,Z1088⟩,⟨(R u102 Z2070 102),(R Z5572 u93 93),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6692 u108 108),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,Z4436,(R (R Z7774 u31 31) u52 52),Z519⟩,⟨(R u57 Z1248 57),Z5193,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2449 u109 109),(R Z5789 u109 109),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3505,(R Z6832 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),(R Z4695 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,(R Z5307 u117 117),Z1606,Z1606⟩,⟨Z2694,(R Z6024 u52 52),Z2694,Z2694⟩,⟨Z3735,(R Z6990 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3999 u12 12),(R Z7287 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z941 u20 20),(R (R Z4845 u12 12) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1893 u38 38),Z5476,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2947 57),(R Z6444 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4255,(R Z7571 u99 99),(R u7 Z343 7)⟩,⟨Z1125,(R Z4970 u93 93),Z1125,Z1125⟩,⟨(R u106 Z2171 106),Z5596,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3326,Z6733,Z3326,Z3326⟩⟩,⟨⟨(R u92 Z586 92),Z4486,(R (R Z7796 u31 31) u52 52),(R u92 Z586 92)⟩,⟨(R u92 Z1326 92),(R Z5222 u93 93),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2489,Z5809,Z2489,Z2489⟩,⟨Z3563,Z6860,Z3563,Z3563⟩⟩,⟨⟨Z772,(R Z4739 u12 12),Z772,Z772⟩,⟨Z1656,(R (R Z5336 u93 93) u117 117),Z1656,Z1656⟩,⟨(R u84 Z2710 84),Z6108,(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3778,(R Z7049 u108 108),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R Z7121 u99 99),(R u1 Z15 1)⟩,⟨Z810,(R Z4782 u12 12),Z810,Z810⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5385,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2828,Z6240,Z2828,Z2828⟩⟩,⟨⟨Z268,(R Z4039 u12 12),(R Z7364 u31 31),Z268⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4887 u12 12),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u7 Z1981 7),(R (R Z5513 u93 93) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6532,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4322,(R (R Z7653 u31 31) u99 99),(R u65 Z421 65)⟩,⟨Z1177,(R Z4998 u117 117),Z1177,Z1177⟩,⟨Z2248,Z5644,Z2248,Z2248⟩,⟨Z3386,(R Z6760 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u46 Z656 46),(R Z4623 u109 109),(R Z7837 u108 108),(R u46 Z656 46)⟩,⟨(R u92 Z1427 92),Z5253,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5848 u117 117),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3619,Z6890,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R Z7167 u108 108),(R u65 Z32 65)⟩,⟨Z873,(R (R Z4805 u12 12) u109 109),Z873,Z873⟩,⟨Z1788,Z5405,Z1788,Z1788⟩,⟨(R (R Z2873 u117 117) u127 127),Z6308,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4107 u117 117),(R (R Z7454 u31 31) u99 99),(R u7 Z311 7)⟩,⟨Z1047,Z4932,Z1047,Z1047⟩,⟨Z2030,(R Z5554 u93 93),Z2030,Z2030⟩,⟨(R u92 Z3106 92),(R Z6644 u99 99),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4394 u93 93),(R Z7713 u99 99),(R u106 Z481 106)⟩,⟨(R u84 Z1219 84),(R Z5038 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z5685 u109 109),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3446,(R Z6799 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z695,(R Z4659 u117 117),Z695,Z695⟩,⟨(R u126 Z1541 126),Z5292,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2632,Z5972,Z2632,Z2632⟩,⟨Z3666,(R Z6942 u108 108),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3982 u12 12),(R (R Z7263 u31 31) u52 52),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),(R Z4826 u12 12),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1841 u52 52),Z5436,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨Z2921,Z6384,Z2921,Z2921⟩⟩,⟨⟨(R u71 Z331 71),Z4226,(R Z7515 u99 99),(R u71 Z331 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4953,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2076,(R (R Z5577 u93 93) u117 117),Z2076,Z2076⟩,⟨(R u126 Z3305 126),Z6713,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z540,Z4446,(R (R (R Z7780 u31 31) u52 52) u99 99),Z540⟩,⟨(R u121 Z1271 121),(R Z5200 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5793 u109 109),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3522,(R Z6837 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z740 71),Z4704,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5319 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2698,Z6044,Z2698,Z2698⟩,⟨Z3741,(R Z7009 u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4004 u12 12),Z7294,(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z947 84),(R Z4869 u12 12),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1951 102),(R Z5482 u109 109),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2956 121),Z6464,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4278,(R (R Z7603 u31 31) u52 52),(R u71 Z363 71)⟩,⟨Z1129,(R Z4974 u93 93),Z1129,Z1129⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5621 u117 117),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3333,(R Z6739 u31 31),Z3333,Z3333⟩⟩,⟨⟨Z602,(R Z4498 u117 117),(R (R Z7801 u52 52) u99 99),Z602⟩,⟨Z1355,(R Z5229 u93 93),Z1355,Z1355⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z5820 u109 109),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3570,(R (R Z6865 u99 99) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R Z780 u12 12),(R Z4745 u12 12),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1668 1),(R Z5344 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2732,Z6168,Z2732,Z2732⟩,⟨Z3786,(R Z7061 u99 99),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R Z7139 u31 31),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z4787 u12 12),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1753 106),(R Z5390 u109 109),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u63 Z2834 63),(R Z6260 u31 31),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4059,(R Z7377 u99 99),(R u102 Z288 102)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R Z4894 u12 12) u117 117),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u7 Z1990 7),(R Z5519 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R Z6584 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4342,(R (R Z7658 u31 31) u52 52),(R u65 Z428 65)⟩,⟨Z1196,Z5022,Z1196,Z1196⟩,⟨(R u46 Z2296 46),Z5650,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3413,(R Z6772 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z663,(R (R Z4633 u109 109) u117 117),(R Z7845 u108 108),Z663⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5277 u109 109),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2589,Z5855,Z2589,Z2589⟩,⟨Z3639,(R Z6897 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R Z7184 u108 108),(R u1 Z36 1)⟩,⟨(R Z885 u20 20),(R (R Z4809 u12 12) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1818,Z5410,Z1818,Z1818⟩,⟨(R (R Z2877 u117 117) u127 127),Z6328,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4114,(R Z7461 u99 99),(R u71 Z318 71)⟩,⟨(R Z1072 u117 117),Z4937,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2047,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2047,Z2047⟩,⟨(R u126 Z3197 126),(R Z6660 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u106 Z486 106),(R (R Z4405 u93 93) u117 117),(R Z7719 u108 108),(R u106 Z486 106)⟩,⟨Z1223,Z5044,Z1223,Z1223⟩,⟨(R u63 Z2407 63),(R Z5694 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3472,Z6810,Z3472,Z3472⟩⟩,⟨⟨(R Z703 u110 110),Z4667,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1546 126),Z5296,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2646,Z5988,Z2646,Z2646⟩,⟨Z3690,Z6959,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3986 u12 12),(R Z7273 u99 99),(R u65 Z69 65)⟩,⟨Z909,(R Z4832 u12 12),Z909,Z909⟩,⟨Z1857,Z5445,Z1857,Z1857⟩,⟨Z2926,Z6408,Z2926,Z2926⟩⟩,⟨⟨(R u7 Z335 7),(R Z4238 u117 117),(R Z7538 u31 31),(R u7 Z335 7)⟩,⟨Z1108,Z4959,Z1108,Z1108⟩,⟨(R u57 Z2097 57),(R (R Z5582 u93 93) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3318,Z6717,Z3318,Z3318⟩⟩,⟨⟨Z545,(R Z4455 u117 117),(R (R Z7785 u31 31) u52 52),Z545⟩,⟨Z1288,Z5205,Z1288,Z1288⟩,⟨(R u46 Z2458 46),(R Z5798 u117 117),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3531,(R (R Z6852 u31 31) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z748 71),(R Z4716 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,Z5324,Z1640,Z1640⟩,⟨(R u84 Z2702 84),Z6060,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3754,(R Z7019 u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4022 u12 12),(R Z7303 u108 108),(R u84 Z183 84)⟩,⟨Z958,(R Z4873 u12 12),Z958,Z958⟩,⟨(R u102 Z1957 102),Z5488,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2960 121),(R Z6480 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4286,(R Z7612 u99 99),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),Z4979,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,(R Z5626 u109 109),Z2196,Z2196⟩,⟨Z3351,(R Z6744 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z609,(R Z4590 u109 109),(R Z7812 u108 108),Z609⟩,⟨(R Z1365 u28 28),(R Z5233 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2507,(R Z5826 u109 109),Z2507,Z2507⟩,⟨Z3579,(R Z6872 u52 52),Z3579,Z3579⟩⟩,⟨⟨Z788,(R Z4768 u12 12),Z788,Z788⟩,⟨(R u1 Z1677 1),Z5350,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6184,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3803,(R Z7075 u99 99),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R Z7152 u99 99),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z4793 u12 12),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1757 102),(R Z5395 u109 109),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u63 Z2839 63),Z6276,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u102 Z293 102),Z4071,(R Z7404 u99 99),(R u102 Z293 102)⟩,⟨Z1025,(R Z4901 u12 12),Z1025,Z1025⟩,⟨(R u7 Z1996 7),(R Z5526 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),(R Z6600 u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z446,Z4363,(R Z7672 u99 99),Z446⟩,⟨(R Z1203 u20 20),Z5027,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2302 46),Z5675,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3424,Z6779,Z3424,Z3424⟩⟩,⟨⟨Z679,(R Z4643 u109 109),Z679,Z679⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5281 u117 117),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2608 u122 122),(R Z5863 u117 117),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3645,Z6920,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3927,(R Z7211 u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),(R (R Z4817 u12 12) u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1823,(R Z5419 u93 93),Z1823,Z1823⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6348,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4195,(R Z7479 u108 108),(R u71 Z322 71)⟩,⟨Z1076,Z4943,Z1076,Z1076⟩,⟨(R u102 Z2058 102),(R Z5567 u93 93),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u126 Z3208 126),(R Z6676 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4415 u93 93),(R Z7729 u108 108),(R Z514 u12 12)⟩,⟨Z1235,Z5049,Z1235,Z1235⟩,⟨Z2423,Z5699,Z2423,Z2423⟩,⟨Z3498,(R Z6820 u31 31),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),Z4683,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5301,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2663 u99 99),Z6008,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3703,Z6976,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3994 u12 12) u93 93),(R Z7277 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,(R (R Z4841 u12 12) u109 109),Z928,Z928⟩,⟨(R Z1867 u99 99),Z5449,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2930,Z6428,Z2930,Z2930⟩⟩,⟨⟨(R u7 Z339 7),Z4243,(R Z7557 u108 108),(R u7 Z339 7)⟩,⟨Z1119,Z4963,Z1119,Z1119⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5591,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3322,Z6725,Z3322,Z3322⟩⟩,⟨⟨Z577,Z4463,(R Z7790 u31 31),Z577⟩,⟨(R (R Z1312 u28 28) u58 58),Z5213,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2469 46),(R Z5803 u117 117),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3547,(R Z6856 u99 99),Z3547,Z3547⟩⟩,⟨⟨Z758,(R Z4734 u12 12),Z758,Z758⟩,⟨(R u92 Z1649 92),(R Z5331 u93 93),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2706,Z6084,Z2706,Z2706⟩,⟨Z3763,(R Z7031 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4027 u12 12),(R Z7325 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z4878 u12 12) u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1966 102),Z5496,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6500 u31 31),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z387,(R Z4297 u117 117),(R (R Z7616 u52 52) u99 99),Z387⟩,⟨(R u71 Z1163 71),Z4985,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2210,Z5633,Z2210,Z2210⟩,⟨Z3357,Z6749,Z3357,Z3357⟩⟩,⟨⟨Z621,Z4601,(R (R Z7823 u99 99) u108 108),Z621⟩,⟨(R u92 Z1377 92),Z5241,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u57 Z2518 57),(R (R Z5832 u109 109) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,(R Z6878 u108 108),Z3594,Z3594⟩⟩,⟨⟨Z799,(R Z4772 u12 12),Z799,Z799⟩,⟨(R u65 Z1695 65),Z5357,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6204,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3821,Z7099,Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,Z7110,(R u1 Z6 1)⟩,⟨Z807,(R Z4779 u12 12),Z807,Z807⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5382 u109 109),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2825,(R Z6228 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4035 u12 12) u117 117),(R Z7346 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z4884 u12 12),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5506,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z3022 57),(R Z6520 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4306,(R (R Z7628 u52 52) u108 108),(R u1 Z402 1)⟩,⟨(R u71 Z1172 71),(R Z4994 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5640,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3382,(R Z6757 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z652,Z4614,(R (R Z7829 u99 99) u108 108),Z652⟩,⟨(R u92 Z1423 92),(R Z5250 u109 109),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R u121 Z2548 121),Z5840,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,Z6886,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R Z7157 u99 99),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R (R Z4799 u12 12) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z5401,Z1773,Z1773⟩,⟨Z2857,Z6296,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z306 7),Z4095,(R Z7437 u99 99),(R u7 Z306 7)⟩,⟨Z1041,Z4928,Z1041,Z1041⟩,⟨(R u71 Z2018 71),(R (R Z5551 u93 93) u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6628,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4387 u93 93),(R Z7705 u99 99),(R u106 Z476 106)⟩,⟨(R Z1208 u20 20),(R Z5034 u109 109),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5681 u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3441,(R Z6791 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z689,Z4654,Z689,Z689⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5288 u109 109) u117 117),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2626,Z5960,Z2626,Z2626⟩,⟨Z3658,Z6934,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3967,(R (R Z7258 u31 31) u99 99),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),(R (R (R Z4822 u12 12) u93 93) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1833,(R (R Z5427 u93 93) u117 117),Z1833,Z1833⟩,⟨Z2914,Z6372,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z328 71),(R Z4221 u109 109),(R Z7503 u31 31),(R u71 Z328 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4949,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z2071 102),(R (R Z5573 u93 93) u117 117),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z3301 126),(R Z6700 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z529,(R Z4438 u109 109),(R (R Z7777 u31 31) u99 99),Z529⟩,⟨(R u57 Z1254 57),(R Z5194 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5790 u109 109),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3517,Z6834,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z733 71),Z4699,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),(R Z5308 u117 117),(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨Z2695,Z6028,Z2695,Z2695⟩,⟨Z3737,(R (R Z7002 u31 31) u99 99),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4001 u12 12),(R (R Z7288 u52 52) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),(R Z4846 u12 12),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1894 u38 38),(R Z5477 u117 117),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6448,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4259 u93 93),(R Z7581 u99 99),(R u7 Z344 7)⟩,⟨Z1126,(R (R Z4971 u93 93) u109 109),Z1126,Z1126⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5618,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3327,Z6734,Z3327,Z3327⟩⟩,⟨⟨(R u92 Z589 92),Z4490,(R Z7798 u99 99),(R u92 Z589 92)⟩,⟨(R u92 Z1328 92),(R Z5223 u93 93),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2490,(R Z5817 u109 109),Z2490,Z2490⟩,⟨Z3564,(R Z6861 u52 52),Z3564,Z3564⟩⟩,⟨⟨Z774,(R Z4742 u12 12),Z774,Z774⟩,⟨Z1659,(R Z5337 u93 93),Z1659,Z1659⟩,⟨(R u84 Z2711 84),Z6124,(R u84 Z2711 84),(R u84 Z2711 84)⟩,⟨Z3780,Z7056,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R Z7124 u108 108),(R u1 Z16 1)⟩,⟨Z811,(R Z4784 u12 12),Z811,Z811⟩,⟨(R u102 Z1750 102),(R Z5386 u117 117),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u63 Z2830 63),Z6244,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4042 u12 12),(R (R Z7366 u31 31) u108 108),(R Z269 u38 38)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R Z4890 u12 12) u117 117),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u7 Z1984 7),(R Z5514 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),(R Z6572 u31 31),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4334,(R Z7654 u31 31),(R u65 Z422 65)⟩,⟨Z1182,Z4999,Z1182,Z1182⟩,⟨Z2250,Z5645,Z2250,Z2250⟩,⟨Z3388,Z6761,Z3388,Z3388⟩⟩,⟨⟨Z657,(R Z4630 u109 109),(R (R Z7838 u52 52) u108 108),Z657⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5254 u117 117),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5850,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3620,(R Z6892 u31 31),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R (R Z7168 u52 52) u108 108),(R u65 Z33 65)⟩,⟨Z881,(R Z4806 u12 12),Z881,Z881⟩,⟨Z1789,Z5406,Z1789,Z1789⟩,⟨(R Z2874 u117 117),(R Z6316 u31 31),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4108 u117 117),(R Z7455 u31 31),(R u7 Z314 7)⟩,⟨Z1049,(R Z4933 u117 117),Z1049,Z1049⟩,⟨Z2035,(R (R Z5559 u93 93) u109 109),Z2035,Z2035⟩,⟨(R u92 Z3115 92),(R (R Z6648 u52 52) u99 99),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4399 u93 93),(R (R Z7714 u99 99) u108 108),(R u106 Z482 106)⟩,⟨(R u84 Z1220 84),Z5039,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2401,Z5687,Z2401,Z2401⟩,⟨Z3469,Z6800,Z3469,Z3469⟩⟩,⟨⟨(R Z700 u110 110),Z4662,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1542 126),Z5293,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2633,Z5976,Z2633,Z2633⟩,⟨Z3668,(R Z6950 u31 31),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3983 u12 12),(R Z7265 u99 99),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),(R Z4829 u12 12),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1842 u52 52),Z5437,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2923,(R Z6396 u52 52),Z2923,Z2923⟩⟩,⟨⟨(R u71 Z332 71),Z4227,(R Z7518 u108 108),(R u71 Z332 71)⟩,⟨Z1103,Z4954,Z1103,Z1103⟩,⟨Z2081,(R Z5578 u93 93),Z2081,Z2081⟩,⟨(R u126 Z3306 126),Z6714,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z541,Z4448,(R (R Z7781 u31 31) u99 99),Z541⟩,⟨(R u121 Z1276 121),Z5201,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2454,(R Z5794 u109 109),Z2454,Z2454⟩,⟨Z3527,(R Z6848 u31 31),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z742 71),(R Z4710 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u92 Z1633 92),Z5320,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u84 Z2699 84),Z6048,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3742,(R Z7012 u108 108),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4014 u12 12),Z7295,(R Z163 u12 12)⟩,⟨(R u84 Z948 84),(R Z4870 u12 12),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1953 102),(R (R Z5484 u109 109) u117 117),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u121 Z2957 121),(R Z6468 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4282 u109 109),(R Z7604 u31 31),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),(R (R Z4975 u93 93) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5622,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3335,Z6740,Z3335,Z3335⟩⟩,⟨⟨Z603,Z4502,(R Z7804 u108 108),Z603⟩,⟨Z1361,(R Z5230 u93 93),Z1361,Z1361⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z5821 u109 109),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3572,(R Z6866 u99 99),Z3572,Z3572⟩⟩,⟨⟨Z782,(R Z4746 u12 12),Z782,Z782⟩,⟨(R u1 Z1672 1),Z5345,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z6172,Z2735,Z2735⟩,⟨Z3787,Z7070,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R Z7145 u99 99),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),(R Z4790 u12 12),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1754,(R Z5391 u109 109),Z1754,Z1754⟩,⟨(R u63 Z2836 63),Z6264,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u102 Z289 102),Z4060,(R Z7378 u99 99),(R u102 Z289 102)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z4896 u12 12),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u7 Z1992 7),(R Z5523 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),(R (R Z6588 u31 31) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4343,(R Z7659 u31 31),(R u65 Z430 65)⟩,⟨Z1197,Z5023,Z1197,Z1197⟩,⟨(R u46 Z2297 46),(R Z5672 u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3415,Z6774,Z3415,Z3415⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4635 u109 109) u117 117),(R Z7846 u52 52),(R u46 Z665 46)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5278,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2596,(R Z5857 u117 117),Z2596,Z2596⟩,⟨Z3641,(R Z6910 u99 99),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R Z7195 u99 99),(R u1 Z37 1)⟩,⟨(R Z886 u20 20),(R Z4811 u12 12),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1819,(R Z5412 u117 117),Z1819,Z1819⟩,⟨Z2878,Z6332,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z319 71),Z4115,(R Z7464 u108 108),(R u71 Z319 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4938 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2052 u38 38),(R (R Z5563 u93 93) u109 109),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3199 126),Z6664,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z487,(R (R Z4407 u93 93) u117 117),(R Z7723 u108 108),Z487⟩,⟨(R u84 Z1226 84),Z5045,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u63 Z2409 63),Z5695,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3489,(R Z6811 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R Z704 u110 110),Z4675,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1547 u93 93),Z5298,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2660 u99 99),(R Z5996 u31 31),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3691,(R Z6964 u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3987 u12 12),(R (R Z7274 u99 99) u108 108),(R u65 Z70 65)⟩,⟨Z910,(R (R Z4834 u12 12) u117 117),Z910,Z910⟩,⟨Z1860,(R Z5446 u109 109),Z1860,Z1860⟩,⟨Z2927,(R Z6416 u31 31),Z2927,Z2927⟩⟩,⟨⟨(R u7 Z336 7),(R Z4239 u117 117),(R Z7547 u99 99),(R u7 Z336 7)⟩,⟨Z1110,Z4960,Z1110,Z1110⟩,⟨(R u57 Z2099 57),(R Z5584 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3319,Z6719,Z3319,Z3319⟩⟩,⟨⟨Z573,Z4458,(R (R Z7787 u31 31) u108 108),Z573⟩,⟨Z1296,Z5206,Z1296,Z1296⟩,⟨Z2459,Z5799,Z2459,Z2459⟩,⟨Z3534,(R Z6853 u31 31),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z749 71),Z4722,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u92 Z1643 92),Z5325,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2703,(R Z6068 u31 31),Z2703,Z2703⟩,⟨Z3756,(R (R Z7020 u52 52) u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4023 u12 12),Z7308,(R u84 Z187 84)⟩,⟨Z969,(R Z4874 u12 12),Z969,Z969⟩,⟨(R u102 Z1960 102),(R Z5490 u117 117),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2961 121),Z6484,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4287,(R Z7613 u99 99),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),Z4982,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,(R (R Z5628 u109 109) u117 117),Z2198,Z2198⟩,⟨Z3352,Z6745,Z3352,Z3352⟩⟩,⟨⟨Z615,Z4594,(R (R Z7813 u52 52) u108 108),Z615⟩,⟨(R u92 Z1372 92),Z5238,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u57 Z2509 57),(R (R Z5828 u109 109) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R Z6874 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z796,(R Z4769 u12 12),Z796,Z796⟩,⟨(R u1 Z1678 1),Z5354,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6188,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3805,(R Z7088 u99 99),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R Z7153 u99 99),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z4794 u12 12),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1758 106),Z5397,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 Z2840 63),(R Z6280 u108 108),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z294,Z4086,(R Z7407 u108 108),Z294⟩,⟨Z1027,Z4922,Z1027,Z1027⟩,⟨(R u7 Z1997 7),(R Z5527 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3060 121),Z6608,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4370 u93 93),(R (R Z7698 u31 31) u99 99),(R Z461 u12 12)⟩,⟨(R Z1204 u20 20),(R Z5029 u109 109),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u46 Z2304 46),(R Z5676 u117 117),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3425,Z6785,Z3425,Z3425⟩⟩,⟨⟨Z680,(R Z4644 u109 109),Z680,Z680⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5283,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R Z2611 u122 122),(R Z5864 u117 117),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3649,Z6921,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3939,(R Z7220 u99 99),(R u1 Z41 1)⟩,⟨(R u84 Z894 84),(R (R (R Z4818 u12 12) u93 93) u109 109),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1825,(R Z5422 u93 93),Z1825,Z1825⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6352,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4199 u93 93),(R Z7483 u108 108),(R u71 Z324 71)⟩,⟨Z1077,(R Z4944 u109 109),Z1077,Z1077⟩,⟨(R u102 Z2059 102),(R (R Z5568 u93 93) u117 117),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6680,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4416 u93 93),(R Z7730 u52 52),(R Z515 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5051 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2432,(R Z5702 u117 117),Z2432,Z2432⟩,⟨Z3500,Z6824,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),Z4684,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5303 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2664 u99 99),Z6012,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3716,(R Z6983 u31 31),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3995 u12 12) u93 93),(R Z7279 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,(R Z4842 u12 12),Z935,Z935⟩,⟨(R (R Z1868 u99 99) u108 108),Z5452,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u57 Z2939 57),Z6432,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4246,(R Z7561 u108 108),(R u7 Z340 7)⟩,⟨Z1121,Z4964,Z1121,Z1121⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5592,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3323,Z6726,Z3323,Z3323⟩⟩,⟨⟨(R u92 Z578 92),Z4477,(R (R Z7791 u31 31) u108 108),(R u92 Z578 92)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5215,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2472,Z5804,Z2472,Z2472⟩,⟨Z3548,Z6857,Z3548,Z3548⟩⟩,⟨⟨Z761,(R Z4735 u12 12),Z761,Z761⟩,⟨(R u92 Z1650 92),(R (R Z5332 u93 93) u109 109),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u84 Z2707 84),Z6092,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3764,(R (R Z7032 u52 52) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4028 u12 12),(R Z7328 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1000 84),(R (R (R Z4879 u12 12) u109 109) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u102 Z1969 102),(R Z5499 u117 117),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3018,Z6504,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),(R Z4298 u117 117),(R Z7617 u99 99),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),Z4986,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5634 u117 117),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3372,Z6750,Z3372,Z3372⟩⟩,⟨⟨(R Z646 u93 93),Z4602,(R Z7824 u99 99),(R Z646 u93 93)⟩,⟨Z1384,(R Z5243 u117 117),Z1384,Z1384⟩,⟨(R u121 Z2535 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,(R (R Z6879 u52 52) u108 108),Z3595,Z3595⟩⟩,⟨⟨Z800,(R Z4775 u12 12),Z800,Z800⟩,⟨Z1712,Z5358,Z1712,Z1712⟩,⟨(R u126 Z2813 126),(R Z6208 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3823,(R Z7100 u99 99),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R Z7114 u108 108),(R u1 Z7 1)⟩,⟨Z808,(R (R Z4780 u12 12) u117 117),Z808,Z808⟩,⟨(R u102 Z1744 102),Z5383,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2826,Z6232,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4036 u12 12) u117 117),(R Z7349 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z4885 u12 12) u117 117),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5509 u93 93),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6524,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4307,(R Z7629 u108 108),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),Z4995,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2241 u99 99),Z5641,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3384,Z6758,Z3384,Z3384⟩⟩,⟨⟨Z653,Z4615,(R (R Z7830 u52 52) u99 99),Z653⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5251,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2556 u117 117),Z5841,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3616,Z6888,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R Z7159 u108 108),(R u65 Z30 65)⟩,⟨Z859,(R Z4801 u12 12),Z859,Z859⟩,⟨Z1782,Z5403,Z1782,Z1782⟩,⟨Z2858,Z6300,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z308 7),Z4099,(R Z7440 u108 108),(R u7 Z308 7)⟩,⟨Z1044,(R Z4929 u109 109),Z1044,Z1044⟩,⟨(R u71 Z2019 71),(R Z5552 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6632 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z478,(R (R Z4391 u93 93) u109 109),(R Z7708 u108 108),Z478⟩,⟨(R u84 Z1209 84),Z5036,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5683 u109 109) u117 117),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3443,Z6794,Z3443,Z3443⟩⟩,⟨⟨Z690,Z4655,Z690,Z690⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5289 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2630,Z5964,Z2630,Z2630⟩,⟨Z3663,(R Z6937 u31 31),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3974 u12 12),(R (R Z7261 u31 31) u108 108),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),(R (R Z4823 u12 12) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1836,(R Z5428 u93 93),Z1836,Z1836⟩,⟨Z2916,(R Z6376 u99 99),Z2916,Z2916⟩⟩,⟨⟨(R u71 Z329 71),(R Z4224 u109 109),(R Z7505 u99 99),(R u71 Z329 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4950,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z2072 102),(R Z5574 u93 93),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 Z3302 126),(R Z6704 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z535,(R Z4439 u109 109),(R (R (R Z7778 u31 31) u99 99) u108 108),Z535⟩,⟨(R u121 Z1265 121),Z5195,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5791 u109 109),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3519,(R Z6835 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z736 71),Z4702,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5315,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u84 Z2696 84),Z6036,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3738,(R Z7003 u31 31),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4002 u12 12),(R Z7289 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z4847 u12 12),Z943,Z943⟩,⟨Z1897,Z5479,Z1897,Z1897⟩,⟨(R u121 Z2954 121),Z6452,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4262,(R Z7584 u108 108),(R u71 Z361 71)⟩,⟨Z1127,(R Z4972 u93 93),Z1127,Z1127⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5619,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3328,Z6735,Z3328,Z3328⟩⟩,⟨⟨(R Z594 u108 108),Z4494,(R (R Z7799 u99 99) u108 108),(R Z594 u108 108)⟩,⟨(R Z1339 u122 122),(R (R Z5227 u93 93) u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2500,(R Z5818 u109 109),Z2500,Z2500⟩,⟨Z3566,(R Z6863 u99 99),Z3566,Z3566⟩⟩,⟨⟨Z778,(R (R Z4743 u12 12) u109 109),Z778,Z778⟩,⟨(R u1 Z1663 1),(R Z5338 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u84 Z2712 84),(R Z6136 u31 31),(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨Z3783,Z7057,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,Z7127,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z4785 u12 12) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1751 102),Z5387,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2831,Z6248,Z2831,Z2831⟩⟩,⟨⟨(R Z270 u38 38),Z4055,(R Z7367 u31 31),(R Z270 u38 38)⟩,⟨(R u84 Z1012 84),(R Z4891 u12 12),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1986 7),(R Z5515 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R (R Z6576 u31 31) u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4338 u109 109),(R Z7655 u31 31),(R u65 Z424 65)⟩,⟨Z1184,Z5000,Z1184,Z1184⟩,⟨Z2259,(R Z5647 u117 117),Z2259,Z2259⟩,⟨Z3390,(R Z6762 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u46 Z659 46),(R Z4631 u109 109),(R Z7843 u108 108),(R u46 Z659 46)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5255,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5853 u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3632,Z6893,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R Z7169 u108 108),(R u65 Z34 65)⟩,⟨Z882,(R Z4807 u12 12),Z882,Z882⟩,⟨Z1790,(R Z5408 u117 117),Z1790,Z1790⟩,⟨(R (R Z2875 u117 117) u127 127),Z6320,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4111,(R Z7458 u31 31),(R u7 Z316 7)⟩,⟨Z1050,Z4934,Z1050,Z1050⟩,⟨Z2036,(R (R Z5560 u93 93) u109 109),Z2036,Z2036⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6652 u99 99),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4400 u93 93),(R Z7715 u99 99),(R u106 Z484 106)⟩,⟨(R u84 Z1221 84),Z5040,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2402,(R Z5689 u117 117),Z2402,Z2402⟩,⟨Z3470,(R Z6802 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R Z701 u110 110),Z4663,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1544 126),(R Z5294 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2634 u52 52),Z5980,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3670,(R Z6952 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3984 u12 12),(R Z7268 u108 108),(R u65 Z67 65)⟩,⟨Z907,(R (R Z4830 u12 12) u109 109),Z907,Z907⟩,⟨(R Z1844 u52 52),(R Z5439 u117 117),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2924,Z6400,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z333 71),Z4232,(R (R Z7532 u31 31) u99 99),(R u71 Z333 71)⟩,⟨Z1105,Z4957,Z1105,Z1105⟩,⟨Z2083,(R Z5579 u93 93),Z2083,Z2083⟩,⟨(R Z3315 u127 127),Z6715,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z543,Z4450,(R (R Z7783 u31 31) u108 108),Z543⟩,⟨(R u121 Z1277 121),Z5202,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2455 46),Z5796,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3528,(R (R Z6849 u31 31) u99 99),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z745 71),(R Z4711 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u92 Z1637 92),Z5321,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2700,Z6052,Z2700,Z2700⟩,⟨Z3747,(R Z7017 u99 99),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4018 u12 12) u109 109),(R Z7298 u31 31),(R Z164 u20 20)⟩,⟨(R u84 Z950 84),(R Z4871 u12 12),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1954 102),(R Z5485 u109 109),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2958 121),Z6472,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4284 u109 109),(R Z7605 u99 99),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R Z4976 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2189,Z5623,Z2189,Z2189⟩,⟨Z3339,(R Z6741 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z605,Z4506,(R Z7808 u108 108),Z605⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5231 u93 93) u117 117),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2504 u110 110),(R (R Z5824 u109 109) u117 117),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3574,(R (R Z6867 u52 52) u99 99),Z3574,Z3574⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4747 u12 12) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1674 1),Z5346,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6176,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3789,Z7071,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,Z7146,(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z4791 u12 12) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5393 u109 109) u117 117),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2837,(R Z6268 u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u102 Z291 102),Z4064,(R (R Z7381 u52 52) u99 99),(R u102 Z291 102)⟩,⟨(R u84 Z1019 84),(R (R Z4898 u12 12) u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1993 7),(R (R Z5524 u93 93) u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),(R Z6592 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4347,(R Z7663 u108 108),(R u65 Z431 65)⟩,⟨Z1198,Z5024,Z1198,Z1198⟩,⟨(R u46 Z2299 46),Z5673,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3417,(R Z6775 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4636 u109 109) u117 117),(R (R Z7849 u52 52) u108 108),(R u46 Z667 46)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5279,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2598,(R Z5858 u117 117),Z2598,Z2598⟩,⟨Z3642,(R Z6913 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3895 u12 12),(R Z7198 u108 108),(R u1 Z38 1)⟩,⟨(R Z888 u20 20),(R (R Z4813 u12 12) u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1820,(R Z5413 u117 117),Z1820,Z1820⟩,⟨Z2888,Z6340,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z320 71),Z4190,(R (R Z7470 u99 99) u108 108),(R u71 Z320 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4939,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2053 u38 38),(R (R Z5564 u93 93) u109 109),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 Z3201 126),(R Z6668 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,(R Z4410 u93 93),(R Z7727 u108 108),Z493⟩,⟨(R u84 Z1227 84),(R Z5047 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u63 Z2413 63),Z5696,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3491,(R Z6814 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z705,Z4681,Z705,Z705⟩,⟨(R Z1600 u93 93),(R Z5299 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2661,Z6000,Z2661,Z2661⟩,⟨Z3696,(R Z6973 u31 31),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3988 u12 12),(R Z7275 u99 99),(R u65 Z71 65)⟩,⟨Z915,(R Z4836 u12 12),Z915,Z915⟩,⟨(R (R Z1865 u99 99) u108 108),Z5447,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2928,Z6420,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z337 7),(R Z4240 u117 117),(R (R Z7548 u99 99) u108 108),(R u7 Z337 7)⟩,⟨Z1114,Z4961,Z1114,Z1114⟩,⟨(R Z2105 u42 42),Z5589,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3320,Z6723,Z3320,Z3320⟩⟩,⟨⟨Z574,Z4459,(R Z7788 u31 31),Z574⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5208 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2461,Z5800,Z2461,Z2461⟩,⟨Z3545,(R (R Z6854 u31 31) u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),Z4723,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u92 Z1644 92),(R Z5327 u93 93),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2704,(R Z6076 u99 99),Z2704,Z2704⟩,⟨Z3757,(R Z7023 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z189,(R Z4024 u12 12),Z7309,Z189⟩,⟨(R u84 Z997 84),(R (R Z4876 u12 12) u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1962 102),Z5494,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u121 Z2962 121),(R Z6488 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4288,(R (R Z7614 u99 99) u108 108),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),(R Z4983 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2202,(R Z5630 u109 109),Z2202,Z2202⟩,⟨Z3353,(R Z6746 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z618,Z4595,(R (R Z7819 u99 99) u108 108),Z618⟩,⟨(R u92 Z1373 92),(R Z5239 u109 109),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u57 Z2512 57),(R Z5829 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,Z6875,Z3591,Z3591⟩⟩,⟨⟨Z797,(R (R Z4770 u12 12) u93 93),Z797,Z797⟩,⟨(R u65 Z1692 65),(R Z5355 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2745 u61 61),Z6192,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3806,Z7095,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R (R Z7154 u99 99) u108 108),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R (R Z4795 u12 12) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1767,Z5398,Z1767,Z1767⟩,⟨(R u63 Z2842 63),Z6284,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z302 7),Z4087,(R Z7416 u99 99),(R u7 Z302 7)⟩,⟨Z1032,(R Z4923 u93 93),Z1032,Z1032⟩,⟨(R u71 Z2007 71),(R (R Z5528 u93 93) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3069 u127 127),Z6612,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4371 u93 93),(R Z7699 u31 31),(R (R Z462 u12 12) u42 42)⟩,⟨(R Z1205 u20 20),(R Z5030 u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2308,Z5677,Z2308,Z2308⟩,⟨Z3427,(R Z6786 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z683,Z4649,Z683,Z683⟩,⟨(R u92 Z1443 92),(R Z5285 u109 109),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R Z2612 u122 122),Z5866,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3651,(R Z6923 u31 31),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3947,(R Z7223 u108 108),(R u1 Z42 1)⟩,⟨Z897,(R (R Z4819 u12 12) u93 93),Z897,Z897⟩,⟨Z1827,(R (R Z5423 u93 93) u109 109),Z1827,Z1827⟩,⟨Z2910,Z6356,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z325 71),Z4206,(R (R Z7484 u52 52) u108 108),(R u71 Z325 71)⟩,⟨Z1079,Z4945,Z1079,Z1079⟩,⟨(R u102 Z2067 102),(R Z5569 u93 93),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6684 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4422,(R (R Z7769 u31 31) u99 99),(R Z517 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5052 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2434,(R Z5703 u117 117),Z2434,Z2434⟩,⟨Z3501,Z6828,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),Z4686,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1604 u127 127),Z5304,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2665 u99 99),(R Z6016 u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3719,(R Z6985 u99 99),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3996 u12 12) u93 93),(R Z7283 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),(R Z4843 u12 12),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5474,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u57 Z2941 57),(R Z6436 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4247,(R (R Z7562 u52 52) u108 108),(R u7 Z341 7)⟩,⟨Z1123,(R Z4966 u93 93),Z1123,Z1123⟩,⟨(R u121 Z2123 121),(R Z5594 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3324,(R Z6727 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z583,Z4478,(R (R (R Z7792 u31 31) u52 52) u108 108),Z583⟩,⟨(R u92 Z1315 92),Z5216,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R Z2479 u64 64),Z5805,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3550,Z6858,Z3550,Z3550⟩⟩,⟨⟨Z762,(R Z4736 u12 12),Z762,Z762⟩,⟨(R u92 Z1651 92),(R Z5333 u93 93),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u84 Z2708 84),(R Z6096 u52 52),(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨Z3775,Z7040,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4030 u12 12),Z7332,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z4880 u12 12) u109 109),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5501,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6508 u99 99),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4299 u117 117),(R Z7619 u108 108),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),Z4988,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5636,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3373,Z6753,Z3373,Z3373⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4603,(R (R Z7825 u52 52) u99 99),(R (R Z649 u93 93) u109 109)⟩,⟨Z1393,Z5244,Z1393,Z1393⟩,⟨(R u121 Z2541 121),(R Z5835 u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R Z6880 u108 108),Z3596,Z3596⟩⟩,⟨⟨Z803,(R (R Z4776 u12 12) u109 109),Z803,Z803⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5359 u117 117),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6212,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3824,Z7101,Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35091 ok35091)
