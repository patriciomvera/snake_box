import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s45096 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260721) (lf 7674755344256643710998) (lf 155653)) (node (lf 14966579355) (lf 7379472334386467536924) (lf 14966579355) (lf 14966579355)) (node (lf 11732417495893935570974) (lf 8486511185782886891584) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1585320401457250336) (lf 7674512142180183867400) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 24740152582149) (lf 3441003) (lf 7305703376888051138596) (lf 24740152582149)) (node (lf 11611185315) (lf 10469851164) (lf 11611185315) (lf 11611185315)) (node (lf 15369543813) (lf 131956428636256) (lf 15369543813) (lf 15369543813)) (node (lf 9076870067985174806694) (lf 7231916385199915925512) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013707411) (lf 11543863340) (lf 1044946177512521798) (lf 12013707411)) (node (lf 26941055082509) (lf 900818886352912436) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027366541) (lf 1130491477466808342) (lf 14027366541) (lf 14027366541)) (node (lf 9445818464106941382832) (lf 7305631306099873546252) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10805780629) (lf 7084252369413516525592) (lf 10805780629) (lf 10805780629)) (node (lf 3959840803) (lf 8412724203990356328502) (lf 3959840803) (lf 3959840803)) (node (lf 14094467220) (lf 1130517867088445482) (lf 14094467220) (lf 14094467220)) (node (lf 3547567) (lf 1044931880505704468) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3277119) (lf 7305703371390492999706) (lf 1204363)) (node (lf 87045020344130017658339344) (lf 7379517370382741323804) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1441187619047604256) (lf 117661166649416) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913024067) (lf 1044917586049024008) (lf 6913024067) (lf 6913024067))) (node (node (lf 148439304486928) (lf 3424633) (lf 7453367402570055188518) (lf 148439304486928)) (node (lf 56628540137507) (lf 100067101294636) (lf 56628540137507) (lf 56628540137507)) (node (lf 127008023044291) (lf 136355548954736) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052579048063176) (lf 8191237149027105013768) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10537312403) (lf 9060433978) (lf 10537312403) (lf 10537312403)) (node (lf 8707709976289488486564) (lf 8486466143189543338036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 1130496975293464602) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 1044943974596919308) (lf 1859763) (lf 1859763))) (node (node (lf 10404369013426501156891) (lf 98966247473176) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12685058197) (lf 900825483422728250) (lf 12685058197) (lf 12685058197)) (node (lf 14967038103) (lf 1130525565012131902) (lf 14967038103) (lf 14967038103)) (node (lf 3293455) (lf 1044946174157078548) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3490121) (lf 7674593220167616217120) (lf 4630683653)) (node (lf 8265006124671624773784) (lf 1080949679992553500) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4765294659) (lf 8486529212276024311894) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 7453205256490795139080) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1187857) (lf 963853892201398296) (lf 1044943976610185258) (lf 1187857)) (node (lf 15637733541) (lf 109962706092076) (lf 15637733541) (lf 15637733541)) (node (lf 114912455614661) (lf 138004279656456) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503521126143666995278) (lf 8781650052977196253192) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 47832447049751) (lf 1008923973335646294) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 900819985864540214) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 1130512368859136032) (lf 62127843434569) (lf 62127843434569)) (node (lf 25233924214) (lf 7305604288900155785236) (lf 25233924214) (lf 25233924214))) (node (node (lf 88521223397525) (lf 8265006119719660945432) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015642742935) (lf 126450683035706) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950537) (lf 1130525566220091472) (lf 16711950537) (lf 16711950537)) (node (lf 3162395) (lf 7305631311597431685142) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1630343) (lf 3293535) (lf 7453367399271520305184) (lf 1630343)) (node (lf 12013854883) (lf 1026906483659063324) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 126450951569498) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 6494001586253917896712) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 11879456905) (lf 1008892087766876188) (lf 7674737351848366751806) (lf 11879456905)) (node (lf 1400875) (lf 8855464070661142249516) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 138004279689228) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507192107241) (lf 6051207673089068548108) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13745439023113) (lf 15033491552) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607919) (lf 900819987072614454) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353737) (lf 1130534359360454692) (lf 132506252353737) (lf 132506252353737)) (node (lf 1157561459784024256) (lf 7305649324896429572116) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 2214846491) (lf 1008889886529028120) (lf 2214846491) (lf 2214846491)) (node (lf 32439015923739) (lf 16107044922) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909938767) (lf 7305541231908302716936) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211559) (lf 7231916392896497319958) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 1071984264730230806) (lf 548883)) (node (lf 8191210140627843104918) (lf 8486276978811053899804) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691372719) (lf 8486529200181396406336) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025113761) (lf 5682272789415183171592) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1206988891270283277) (lf 3309935) (lf 7305793448880598712356) (lf 1206988891270283277)) (node (lf 125906229436579) (lf 7379508371979579588652) (lf 125906229436579) (lf 125906229436579)) (node (lf 47834058006599) (lf 126459138850916) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257893) (lf 8191147077034557440008) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161207443) (lf 1008905281637974068) (lf 1071984267951456326) (lf 14161207443)) (node (lf 97318390292645) (lf 1035926877187293236) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362766885004) (lf 1130500273559961622) (lf 114362766885004) (lf 114362766885004)) (node (lf 811091) (lf 1044923083875680268) (lf 811091) (lf 811091))) (node (node (lf 10805780617) (lf 702645111867277336) (lf 10805780617) (lf 10805780617)) (node (lf 12148170899) (lf 123157516910646) (lf 12148170899) (lf 12148170899)) (node (lf 47834326425623) (lf 1130507971886301232) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227913) (lf 7305793440084505690132) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3440961) (lf 8191246166121964421146) (lf 1597587)) (node (lf 88521357631641) (lf 8412535038512355262492) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575585) (lf 8855464086054305038408) (lf 12953575585) (lf 12953575585)) (node (lf 15369789603) (lf 7231817306008113594376) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433745) (lf 3539321) (lf 8781532975879558823974) (lf 1433745)) (node (lf 1324114369164140578) (lf 1035922479140782124) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8486466154191170060422) (lf 1130488177992351752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1630361895557480490) (lf 7674737322161552801800) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10268876933) (lf 900825487650652224) (lf 10268876933) (lf 10268876933)) (node (lf 8707709976289488437388) (lf 98963160776756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448519) (lf 1130512368456482842) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 6124994653782087483412) (lf 8121147479) (lf 8121147479))) (node (node (lf 86871888846986) (lf 8412535036313332006936) (lf 86871888846986) (lf 86871888846986)) (node (lf 30239992635415) (lf 12885426234) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843415) (lf 1130517868833275972) (lf 1843415) (lf 1843415)) (node (lf 3227925) (lf 8781587009179482718228) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074084997) (lf 3260747) (lf 7305676353091263610912) (lf 11074084997)) (node (lf 1335331) (lf 864776896402423836) (lf 1335331) (lf 1335331)) (node (lf 5570617411) (lf 1035945569153761366) (lf 5570617411) (lf 5570617411)) (node (lf 1044961022799544484) (lf 8781370829800298774536) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 5435957261) (lf 1026904287253135384) (lf 7453367408067613327408) (lf 5435957261)) (node (lf 1368201) (lf 117659287601196) (lf 1368201) (lf 1368201)) (node (lf 128107132035271) (lf 1130488178260787212) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507192058063) (lf 6124985642184786214924) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10256777044238889312274) (lf 14362402902) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 62126769446929) (lf 1035927976698921014) (lf 62126769446929) (lf 62126769446929)) (node (lf 12396644407632502259728) (lf 138004279853088) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040041) (lf 6125039689778361270292) (lf 2040041) (lf 2040041))) (node (node (lf 103914386186389) (lf 8855301930079440338968) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581239) (lf 1026943867054456890) (lf 1581239) (lf 1581239)) (node (lf 6376087627) (lf 1130534363252768862) (lf 6376087627) (lf 6376087627)) (node (lf 3293467) (lf 6493992586751244533782) (lf 3293467) (lf 3293467)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 8781532972581023940640) (lf 40133852274697)) (node (lf 8338730055520019054755) (lf 8486511165991677591580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530236715013) (lf 136347495776346) (lf 55530236715013) (lf 55530236715013)) (node (lf 135805324288199) (lf 7453232278088559411208) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14027202705) (lf 810742499986800684) (lf 1071984267414585406) (lf 14027202705)) (node (lf 1342130966025822242) (lf 11543593004) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1486237360290619458) (lf 1130491477332590612) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 141303419363537) (lf 7305586270103599759372) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1261021641035644936) (lf 1117018060974129252) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106114751766673) (lf 963870381855916086) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 1130511269750145062) (lf 1728595) (lf 1728595)) (node (lf 3219847) (lf 7231871355800711905300) (lf 3219847) (lf 3219847))) (node (node (lf 2080595991) (lf 1026904285038542872) (lf 2080595991) (lf 2080595991)) (node (lf 1414162721943142426) (lf 109964048269376) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913148743045081579550) (lf 1044912088490803208) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326247) (lf 7305766419586253045782) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 7231844337501482516506) (lf 1138821)) (node (lf 53328528793625) (lf 6715425576528734748700) (lf 53328528793625) (lf 53328528793625)) (node (lf 105565935485086) (lf 1035933474525855808) (lf 105565935485086) (lf 105565935485086)) (node (lf 141302345375905) (lf 6272568599774962565128) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 10537279629) (lf 3457393) (lf 1044943976207532068) (lf 10537279629)) (node (lf 12148056197) (lf 819749694074175532) (lf 12148056197) (lf 12148056197)) (node (lf 56630687948871) (lf 136354743648356) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803301) (lf 7305766411889671651336) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 15944596496403) (lf 1080962875676033076) (lf 15944596496403) (lf 15944596496403)) (node (lf 130303739125925) (lf 864790090541957172) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 1130514567211335702) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 7231916387398939181068) (lf 2056439) (lf 2056439))) (node (node (lf 50029859676187) (lf 8264916047727113371672) (lf 50029859676187) (lf 50029859676187)) (node (lf 1482805) (lf 125356540198966) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1130517867491098672) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195149) (lf 1044942875622146068) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3195205) (lf 7010501426313609642016) (lf 872488965)) (node (lf 106113677893785) (lf 100066027552796) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953559201) (lf 8855473093253559795784) (lf 12953559201) (lf 12953559201)) (node (lf 1876069) (lf 1044919785072312328) (lf 1876069) (lf 1876069))) (node (node (lf 1695883) (lf 3383707) (lf 1044943976341749798) (lf 1695883)) (node (lf 15503581351) (lf 864785692495446060) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453701) (lf 1130496974085505032) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941733) (lf 7674755336560062316552) (lf 1941733) (lf 1941733))) (node (node (lf 12147925125) (lf 1035933476472012864) (lf 12147925125) (lf 12147925125)) (node (lf 16040468655) (lf 123157382692916) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 138004279803930) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 7305586274501646270484) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236565) (lf 100065759117336) (lf 18143888236565) (lf 18143888236565)) (node (lf 11437512784544503578646) (lf 13422362682) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101255881) (lf 1130517868967493702) (lf 15101255881) (lf 15101255881)) (node (lf 3227927) (lf 7231817313704694988822) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 7453277327278972731424) (lf 13221601413)) (node (lf 2886000675) (lf 864776897476165660) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 131955757547606) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 7010501413119470108680) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3288604689) (lf 1116976279532273688) (lf 7453376415266868084784) (lf 3288604689)) (node (lf 1351817) (lf 1080958476085837868) (lf 1351817) (lf 1351817)) (node (lf 128106595147913) (lf 1130496974353940492) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957436039342) (lf 7231790286609372577804) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 118209782145171) (lf 9329000538) (lf 118209782145171) (lf 118209782145171)) (node (lf 11216124835161333661712) (lf 7379562420672666271798) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101206735) (lf 1130500274499485732) (lf 15101206735) (lf 15101206735)) (node (lf 2105581) (lf 7231844334202947633172) (lf 2105581) (lf 2105581))) (node (node (lf 103914654638221) (lf 8412679151501408124952) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581237) (lf 125351439925306) (lf 1581237) (lf 1581237)) (node (lf 52232909840411) (lf 5682227753418909384712) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 8191093041535610290198) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1188989885655154697) (lf 3457381) (lf 1044943975939096608) (lf 1188989885655154697)) (node (lf 55528894275619) (lf 8486529180390187106332) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369543875) (lf 8486529217773582450784) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941383) (lf 6494019600652427411464) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3422724115) (lf 1008900883591462956) (lf 8781541999571487998020) (lf 3422724115)) (node (lf 783720904639398026) (lf 7896026217641687826484) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 113263322349706) (lf 1130500273425743892) (lf 113263322349706) (lf 113263322349706)) (node (lf 141303419314385) (lf 8781325796003048243212) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 84122774184073) (lf 1106026) (lf 84122774184073) (lf 84122774184073)) (node (lf 16174686353) (lf 9150548930943806783542) (lf 16174686353) (lf 16174686353)) (node (lf 12470404365078690807826) (lf 1130525563401519142) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3285391) (lf 1044926382947483668) (lf 3285391) (lf 3285391))) (node (node (lf 6375596055) (lf 126454038577176) (lf 6375596055) (lf 6375596055)) (node (lf 12685058221) (lf 8855401031261475225664) (lf 12685058221) (lf 12685058221)) (node (lf 123160269275294) (lf 5903624711100845686792) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260715) (lf 7674728322658879438870) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 7231871359099246788634) (lf 1138823)) (node (lf 53330676293661) (lf 8486313007608072929308) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 131954281152576) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 7305586267904576503816) (lf 7181475939) (lf 7181475939))) (node (node (lf 11611119757) (lf 3391859) (lf 7305703377987562766374) (lf 11611119757)) (node (lf 125906229502117) (lf 8264961094718503436332) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504854519879) (lf 131956831289446) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136905372803273) (lf 1044939576281907208) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 83417800140907063963435012) (lf 1008906381149601846) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915728511117) (lf 8412616116499787612212) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 1130534358420930582) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 1044939576550342668) (lf 2056419) (lf 2056419))) (node (node (lf 50031738740763) (lf 810731499703140376) (lf 50031738740763) (lf 50031738740763)) (node (lf 169328347742228) (lf 126456051843126) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104422856248573974) (lf 1130511271360757822) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3162383) (lf 8191246162823429537812) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 1044925284241145888) (lf 1409392645)) (node (lf 123708011454621) (lf 1008892084880883740) (lf 123708011454621) (lf 123708011454621)) (node (lf 17248559265) (lf 14362034262) (lf 17248559265) (lf 17248559265)) (node (lf 1603336999258325028) (lf 6493974564656153624584) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1433759) (lf 819738704125280280) (lf 8191291208715307974694) (lf 1433759)) (node (lf 8486322024707295297670) (lf 8855301941074556616748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477224663142154308) (lf 1130512367248523272) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 62129856929895) (lf 8191291192222633558024) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 30238650343447) (lf 1008916276754251848) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226791) (lf 12080463924) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 1130496975696117792) (lf 16040845519) (lf 16040845519)) (node (lf 16577650871) (lf 1044917586854330388) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946378253) (lf 1008889885857628184) (lf 1946378253) (lf 1946378253)) (node (lf 12819292311) (lf 117654858416186) (lf 12819292311) (lf 12819292311)) (node (lf 1843353) (lf 1130517869235929162) (lf 1843353) (lf 1843353)) (node (lf 3408153) (lf 6125039690877872898070) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7231862348606289805445) (lf 3178845) (lf 8781442900588476366880) (lf 7231862348606289805445)) (node (lf 11476967587) (lf 8486466129995403804700) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 1117015860944044122) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 7674584199774221926408) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 10805715085) (lf 819740903416971292) (lf 8191291214212866113584) (lf 10805715085)) (node (lf 1908913) (lf 1008900881645305900) (lf 1908913) (lf 1908913)) (node (lf 15638077641) (lf 1130512367516958732) (lf 15638077641) (lf 15638077641)) (node (lf 62129856716849) (lf 8191020978444014092300) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026202252887867526) (lf 1026943869403299936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106114751783085) (lf 8486367065097252634678) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027399313) (lf 1130514568150859812) (lf 14027399313) (lf 14027399313)) (node (lf 17249018097) (lf 8191075026037589147668) (lf 17249018097) (lf 17249018097))) (node (node (lf 846764701413228684) (lf 1080947480969560088) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2040001) (lf 1080990361923141690) (lf 2040001) (lf 2040001)) (node (lf 191321466421276) (lf 6272523563778688778248) (lf 191321466421276) (lf 191321466421276)) (node (lf 3195173) (lf 8191102048734865047574) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1269899) (lf 3457383) (lf 1044957170078826528) (lf 1269899)) (node (lf 55528894275589) (lf 8855473069064303984668) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490495621) (lf 126458870415456) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266394278) (lf 7674611221371986198536) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5570224147) (lf 94567060553772) (lf 1044957172494745668) (lf 5570224147)) (node (lf 1417261) (lf 8486322028001467220020) (lf 1417261) (lf 1417261)) (node (lf 15906463941) (lf 1130517865612050452) (lf 15906463941) (lf 15906463941)) (node (lf 9445818464107210014928) (lf 6125039685380314759180) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10805780631) (lf 16644137080) (lf 10805780631) (lf 10805780631)) (node (lf 3691421747) (lf 1035927976699183158) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 1130507971483648042) (lf 14430134467) (lf 14430134467)) (node (lf 3350935) (lf 7231916391796985692180) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 6641602571436743295004) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244535) (lf 1080969471202115648) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338129) (lf 7010429355525432049672) (lf 6510338129) (lf 6510338129)) (node (lf 3522861) (lf 7453376400973216923670) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 8191291199919214952470) (lf 286725)) (node (lf 12819095703) (lf 7895981168451274506268) (lf 12819095703) (lf 12819095703)) (node (lf 1432179870104240158) (lf 1008911876761583680) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 15101321425) (lf 8191020976244990836744) (lf 15101321425) (lf 15101321425))) (node (node (lf 9887652997286160605188) (lf 3457387) (lf 7674638258362913259556) (lf 9887652997286160605188)) (node (lf 12148056227) (lf 131951865233436) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 136354475212896) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 7305703361494888349704) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14161191059) (lf 900818890580885556) (lf 8191291226307494019142) (lf 14161191059)) (node (lf 1351106279510458404) (lf 98962086772788) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15906513037) (lf 1130493676490096662) (lf 15906513037) (lf 15906513037)) (node (lf 9445818463007429755056) (lf 7453205258689818394636) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10268876937) (lf 8264843990133075312664) (lf 10268876937) (lf 10268876937)) (node (lf 3959840787) (lf 8486511180285328752694) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 1130525563669954602) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 8781442893991406600212) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3350935) (lf 7305793443383040573466) (lf 1335435)) (node (lf 87046200935750735069642768) (lf 7896026204447548293148) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 175926222913568) (lf 13422510152) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181459523) (lf 8781325793804024987656) (lf 7181459523) (lf 7181459523))) (node (node (lf 1187979) (lf 3449251) (lf 7674728331454972461094) (lf 1187979)) (node (lf 161631833481250) (lf 864785690750566444) (lf 161631833481250) (lf 161631833481250)) (node (lf 127008023109831) (lf 1130480481410842632) (lf 127008023109831) (lf 127008023109831)) (node (lf 61030076604459) (lf 1044942874816839688) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12147925139) (lf 9328869434) (lf 12147925139) (lf 12147925139)) (node (lf 8707655931444491223180) (lf 8855401024664405458996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 1130500273828397082) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 1044957168736649228) (lf 1728691) (lf 1728691))) (node (node (lf 10404369013426501148690) (lf 819738698957897752) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12148056213) (lf 105559156588602) (lf 12148056213) (lf 12148056213)) (node (lf 14430036119) (lf 138004280098878) (lf 14430036119) (lf 14430036119)) (node (lf 3326223) (lf 8781559987581718446100) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 8191102054232423186464) (lf 4630814725)) (node (lf 8265006124671624773776) (lf 10469457948) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033730115) (lf 1026938369899003990) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 7674566185375712411656) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1140957193) (lf 83571944144920) (lf 7305766433879904206896) (lf 1140957193)) (node (lf 1450151) (lf 8265105209906579554348) (lf 1450151) (lf 1450151)) (node (lf 13490512069) (lf 1130534357481406472) (lf 13490512069) (lf 13490512069)) (node (lf 1648379043718709326) (lf 1071984263790706696) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 10256632915856673923090) (lf 1026938371845161046) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 35737416605713) (lf 100061598400566) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192777) (lf 1130514567882424352) (lf 62128917192777) (lf 62128917192777)) (node (lf 25233924214) (lf 8191048004439824875540) (lf 25233924214) (lf 25233924214))) (node (node (lf 88521223397517) (lf 8412580072309605793816) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653868811560468630) (lf 7114276922) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950489) (lf 138004280246352) (lf 16711950489) (lf 16711950489)) (node (lf 3195163) (lf 7674566193072293806102) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122313) (lf 3318163) (lf 7674728328156437577760) (lf 1122313)) (node (lf 15235080355) (lf 1116978477548650524) (lf 15235080355) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 1080990361923141722) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726957799) (lf 7010510420318724866056) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14026940553) (lf 1026906486007955484) (lf 1044943977952362558) (lf 14026940553)) (node (lf 58827831877675) (lf 125355869110316) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 1130534357749841932) (lf 1663051) (lf 1663051)) (node (lf 141303419363561) (lf 6124994649384040972300) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 18143619768329) (lf 15033524320) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953460909) (lf 8265042165009354391606) (lf 12953460909) (lf 12953460909)) (node (lf 123709085524113) (lf 1130496976098770982) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162371) (lf 7674584206371291693076) (lf 3162371) (lf 3162371))) (node (node (lf 2214846487) (lf 8855446045267516456984) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629418) (lf 16643981370) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105784551419033653416149022) (lf 7453115184498247565320) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 7305703369191469744150) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548899) (lf 3424565) (lf 6051252716781923729434) (lf 548899)) (node (lf 1318945) (lf 774704904928591900) (lf 1318945) (lf 1318945)) (node (lf 864796144030826654) (lf 1026926275271098432) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17248821457) (lf 5903633718300100444168) (lf 17248821457) (lf 17248821457))) (node (node (lf 1206988891270258692) (lf 3342703) (lf 7674728330355460833316) (lf 1206988891270258692)) (node (lf 12148121765) (lf 8412526040109193527340) (lf 12148121765) (lf 12148121765)) (node (lf 56630151028807) (lf 1080989262411546724) (lf 56630151028807) (lf 56630151028807)) (node (lf 132506789404873) (lf 1044931879700398088) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161240211) (lf 1008905281906409524) (lf 8191291228506517274698) (lf 14161240211)) (node (lf 97318390292621) (lf 1080962874132086836) (lf 97318390292621) (lf 97318390292621)) (node (lf 129756332376204) (lf 1130507970141470742) (lf 129756332376204) (lf 129756332376204)) (node (lf 811059) (lf 7231871351402665394188) (lf 811059) (lf 811059))) (node (node (lf 1319065) (lf 85772107743256) (lf 1319065) (lf 1319065)) (node (lf 12282388643) (lf 8486529194683838267446) (lf 12282388643) (lf 12282388643)) (node (lf 65427317907527) (lf 1130511270421233712) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260681) (lf 7453367392674450538516) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3522881) (lf 1044943975536443418) (lf 1597603)) (node (lf 106113677910173) (lf 8486322014807327686684) (lf 106113677910173) (lf 106113677910173)) (node (lf 17248559295) (lf 9150611991234194735176) (lf 17248559295) (lf 17248559295)) (node (lf 15504007363) (lf 7305604282303086018568) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695889) (lf 3187075) (lf 7453376409769309945894) (lf 1695889)) (node (lf 12282290339) (lf 94565114003500) (lf 12282290339) (lf 12282290339)) (node (lf 8486466157489772093574) (lf 1130491476527284232) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175177957) (lf 8191246156226359771144) (lf 16175177957) (lf 16175177957))) (node (node (lf 12147957909) (lf 963875882433953856) (lf 12147957909) (lf 12147957909)) (node (lf 11879702699) (lf 12080332852) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 1130514567479771162) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 6272568606372032331796) (lf 8121147447) (lf 8121147447))) (node (node (lf 85772310036618) (lf 8486322012608304431128) (lf 85772310036618) (lf 85772310036618)) (node (lf 34638307581975) (lf 109957203165242) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761481) (lf 1130525565414785092) (lf 1761481) (lf 1761481)) (node (lf 3277077) (lf 1044957169273520148) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 1044928582776078368) (lf 13221568645)) (node (lf 2617548835) (lf 8265006121918684200988) (lf 2617548835) (lf 2617548835)) (node (lf 6644359235) (lf 9150621006130030886998) (lf 6644359235) (lf 6644359235)) (node (lf 1062975421309026468) (lf 6125057697579801018376) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 2214731785) (lf 1035911486239457304) (lf 7674728336952530599984) (lf 2214731785)) (node (lf 1908903) (lf 1008900880974168108) (lf 1908903) (lf 1908903)) (node (lf 114912455614601) (lf 1130491476795719692) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192058031) (lf 6272559594774731063308) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777044239291973655) (lf 123154631229530) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1369129474381414416) (lf 100062672142390) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 12396716465226540187664) (lf 1130534359092019232) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2105595) (lf 6272613642368306118676) (lf 2105595) (lf 2105595))) (node (node (lf 103914386186381) (lf 105563317338136) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953510041) (lf 123152416636986) (lf 12953510041) (lf 12953510041)) (node (lf 6376087579) (lf 138004683096174) (lf 6376087579) (lf 6376087579)) (node (lf 3326235) (lf 7231862349700968775702) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1188963496839159812) (lf 3514795) (lf 7453376406470775062560) (lf 1188963496839159812)) (node (lf 1351717) (lf 1008892085552283676) (lf 1351717) (lf 1351717)) (node (lf 1459205866317692932) (lf 868442) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 128108608413863) (lf 7674593206973476683784) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1204243) (lf 94567060160556) (lf 7674737355146901635140) (lf 1204243)) (node (lf 1342130966965354539) (lf 131952938975276) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1486246156383641666) (lf 1130493676355878932) (lf 1486246156383641666) (lf 1486246156383641666)) (node (lf 132507191877809) (lf 7674521151578461880332) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1261025489527685128) (lf 1117019160485757030) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 132504104607917) (lf 8265105215404137693238) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107619411) (lf 1130512369261789222) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 7305658332095684329492) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 8855464059666025971736) (lf 4228112411) (lf 4228112411)) (node (lf 12953559221) (lf 8265105220901695832128) (lf 12953559221) (lf 12953559221)) (node (lf 123160269340878) (lf 8781280757807751200776) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162411) (lf 8191210135125922136086) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 7305631313796454940698) (lf 1204357)) (node (lf 18143888220177) (lf 810733700873879580) (lf 18143888220177) (lf 18143888220177)) (node (lf 864796144030826654) (lf 126456722931776) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564843680) (lf 6493929528659879837704) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 11611021453) (lf 3482023) (lf 8781541981979301953572) (lf 11611021453)) (node (lf 15369412773) (lf 7084369473998944649260) (lf 15369412773) (lf 15369412773)) (node (lf 12027664488512367419458) (lf 1080990361923174502) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16175145189) (lf 7453340364479616499720) (lf 16175145189) (lf 16175145189))) (node (node (lf 29138736029715) (lf 1116991672695062580) (lf 29138736029715) (lf 29138736029715)) (node (lf 103915460059277) (lf 8265006135112823734324) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465227) (lf 1130517865746268182) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 7305703363693911605260) (lf 2023651) (lf 2023651))) (node (node (lf 32437539397651) (lf 8412490000317058220056) (lf 32437539397651) (lf 32437539397651)) (node (lf 29140480991253) (lf 1035927976967716918) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672326) (lf 1130525564072607792) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244301) (lf 8781532965983954173972) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 7231862355198526914592) (lf 1409359877)) (node (lf 123705863938201) (lf 900805692213379100) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557105825) (lf 13422641224) (lf 106115557105825) (lf 106115557105825)) (node (lf 55531981545509) (lf 6051252706886319079432) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1302663) (lf 702645113813434392) (lf 8781541983078813581350) (lf 1302663)) (node (lf 15503646887) (lf 8265006130714777223212) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 1130500272620437512) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 8191264170624869285896) (lf 15906676909) (lf 15906676909))) (node (node (lf 6641530511650192507012) (lf 105562445267008) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 8486529193584326639668) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 1130534358689366042) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 7453160227091591118868) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236557) (lf 864774695634288664) (lf 18143888236557) (lf 18143888236557)) (node (lf 11437512780695877238806) (lf 117653784674362) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101255833) (lf 1130525565549002822) (lf 15101255833) (lf 15101255833)) (node (lf 3277079) (lf 7305604289999667413014) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3342675) (lf 7674638256163890004000) (lf 11074183301)) (node (lf 3422871587) (lf 8855301932278463594524) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 136353804124246) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780391) (lf 7231862342004387381256) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 5436088337) (lf 10201653272) (lf 7674737344151785357360) (lf 5436088337)) (node (lf 1908901) (lf 11543461932) (lf 1908901) (lf 1908901)) (node (lf 15638012101) (lf 1130500272888872972) (lf 15638012101) (lf 15638012101)) (node (lf 1080995317645164718) (lf 7305577262904345001996) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 118209782210711) (lf 136348502523994) (lf 118209782210711) (lf 118209782210711)) (node (lf 1369155863667154960) (lf 7896071254737473241142) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 123709085573321) (lf 1130507971080994852) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105533) (lf 7305631310497920057364) (lf 2105533) (lf 2105533))) (node (node (lf 103914386137229) (lf 8486466127796380549144) (lf 103914386137229) (lf 103914386137229)) (node (lf 1482905) (lf 1080989262411497530) (lf 1482905) (lf 1482905)) (node (lf 794715) (lf 5903588682303826657288) (lf 794715) (lf 794715)) (node (lf 3244321) (lf 7231871356900223533078) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13490004101) (lf 3539301) (lf 8781541979780278698016) (lf 13490004101)) (node (lf 29140078338053) (lf 1026906484061798428) (lf 29140078338053) (lf 29140078338053)) (node (lf 15369543875) (lf 1026943867457142880) (lf 15369543875) (lf 15369543875)) (node (lf 131407143297191) (lf 7231889363602151653384) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5570207763) (lf 1026915282100977708) (lf 1044946177378304068) (lf 5570207763)) (node (lf 95669055742090) (lf 819754094268170292) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027415749) (lf 1130507970007253012) (lf 14027415749) (lf 14027415749)) (node (lf 141303419314353) (lf 7010456379322219577356) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268893333) (lf 1138794) (lf 10268893333) (lf 10268893333)) (node (lf 132504104607889) (lf 117659958689846) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761491) (lf 138004279902246) (lf 1761491) (lf 1761491)) (node (lf 3293443) (lf 8781397857995132813332) (lf 3293443) (lf 3293443))) (node (node (lf 6375858207) (lf 10201415704) (lf 6375858207) (lf 6375858207)) (node (lf 12685058205) (lf 117660629778496) (lf 12685058205) (lf 12685058205)) (node (lf 1008928926440472734) (lf 6051198663690790535176) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309867) (lf 8191237156723686408214) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 7305658335394219212826) (lf 1204359)) (node (lf 35736342700049) (lf 98966515908636) (lf 35736342700049) (lf 35736342700049)) (node (lf 1441187619047604256) (lf 136352327729216) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6778806339) (lf 7453160220494521352200) (lf 6778806339) (lf 6778806339))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 7305766428382346068006) (lf 6346382602072256233604)) (node (lf 125906229436549) (lf 8412535047308448284716) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504854511682) (lf 136354877866086) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712081641) (lf 7305793433487435923464) (lf 16712081641) (lf 16712081641))) (node (node (lf 10182728842672787832836) (lf 1008906381418037302) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 130304007577741) (lf 8486403092794760036404) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 1130491477735243802) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 7674728317161321299980) (lf 2056403) (lf 2056403))) (node (node (lf 50031738707987) (lf 8486313005409049673752) (lf 50031738707987) (lf 50031738707987)) (node (lf 12148170917) (lf 12214681654) (lf 12148170917) (lf 12148170917)) (node (lf 14967038163) (lf 1130512370872401982) (lf 14967038163) (lf 14967038163)) (node (lf 3211535) (lf 1044943975133790228) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 6494001599448057430048) (lf 2483134469)) (node (lf 123708011454609) (lf 1026906483658801180) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197630113) (lf 1008923971389489238) (lf 141300197630113) (lf 141300197630113)) (node (lf 195719848296484) (lf 7010483398720960593928) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1695903) (lf 83571943882776) (lf 7305766430581369323562) (lf 1695903)) (node (lf 11879637157) (lf 105564659515436) (lf 11879637157) (lf 11879637157)) (node (lf 1477220814650114056) (lf 1130514566271811592) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 62129856929871) (lf 1044949471886704648) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 47830836387863) (lf 1117002667811340360) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452263) (lf 131953475846196) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092566125297862) (lf 1130500274231050272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117028512710705334) (lf 8781325800401094754324) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143888187405) (lf 1026904284635545624) (lf 18143888187405) (lf 18143888187405)) (node (lf 16577454263) (lf 14362001466) (lf 16577454263) (lf 16577454263)) (node (lf 2040009) (lf 1130525565817438282) (lf 2040009) (lf 2040009)) (node (lf 3424537) (lf 6493974572352735019030) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122439) (lf 3162463) (lf 7305766425083811184672) (lf 1122439)) (node (lf 12013838499) (lf 963856089278496796) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 15033172058) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238163494748198) (lf 1044925282630533128) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 11879456909) (lf 963856091224653852) (lf 1044949474571059248) (lf 11879456909)) (node (lf 15637815433) (lf 9150593961442522431532) (lf 15637815433) (lf 15637815433)) (node (lf 14027399305) (lf 1130514566540247052) (lf 14027399305) (lf 14027399305)) (node (lf 202317723713616) (lf 1044916486805815308) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7896026205551489900678) (lf 1035951068658057312) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030849709) (lf 864791191127326774) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079633) (lf 1130517866685792292) (lf 16175079633) (lf 16175079633)) (node (lf 17248952545) (lf 1044923084412551188) (lf 17248952545) (lf 17248952545))) (node (node (lf 846763051944411276) (lf 10201284632) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1116998272919437464) (lf 15435874362) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1826911) (lf 6493884492663606050824) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 1044926383081701398) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1400971) (lf 3506535) (lf 7231871364596804927524) (lf 1400971)) (node (lf 10773132750418740527108) (lf 126454307012636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490495621) (lf 1117015860944126048) (lf 13490495621) (lf 13490495621)) (node (lf 8781695141208057757862) (lf 8191120055436793167880) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5570256915) (lf 94567328989228) (lf 1071984267817238596) (lf 5570256915)) (node (lf 26941055131685) (lf 819754095341912116) (lf 26941055131685) (lf 26941055131685)) (node (lf 13624713357) (lf 1130525562193559572) (lf 13624713357) (lf 13624713357)) (node (lf 9445818464107210014896) (lf 6493974566855176880140) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10268893321) (lf 6346382606463792283672) (lf 10268893321) (lf 10268893321)) (node (lf 3959857203) (lf 100062672404534) (lf 3959857203) (lf 3959857203)) (node (lf 1728709) (lf 1130511270018580522) (lf 1728709) (lf 1728709)) (node (lf 3449251) (lf 7305703368091958116372) (lf 3449251) (lf 3449251))) (node (node (lf 14966595743) (lf 6715389547731715719196) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244511) (lf 1116998268757950528) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510338081) (lf 7231790284410349322248) (lf 6510338081) (lf 6510338081)) (node (lf 3178801) (lf 7674737329858134196246) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 548869) (lf 3326257) (lf 1044949472826228758) (lf 548869)) (node (lf 14966579351) (lf 774704903854850076) (lf 14966579351) (lf 14966579351)) (node (lf 1432179870104207390) (lf 9150593972437638709312) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 17248821471) (lf 1044916486537379848) (lf 17248821471) (lf 17248821471))) (node (node (lf 1206980094371930116) (lf 3244399) (lf 7305766427282834440228) (lf 1206980094371930116)) (node (lf 15369281699) (lf 136349911810076) (lf 15369281699) (lf 15369281699)) (node (lf 47833655337027) (lf 1035953265735155812) (lf 47833655337027) (lf 47833655337027)) (node (lf 136904835916005) (lf 7453277314084833198088) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403111059) (lf 963869285364187188) (lf 1044949476047454278) (lf 10403111059)) (node (lf 1351106279510458380) (lf 1008905279020417076) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15906414733) (lf 1130494776001740822) (lf 15906414733) (lf 15906414733)) (node (lf 974947) (lf 7674566187574735667212) (lf 974947) (lf 974947))) (node (node (lf 1253525) (lf 8412417942723020161048) (lf 1253525) (lf 1253525)) (node (lf 12282405043) (lf 1008906379203444790) (lf 12282405043) (lf 12282405043)) (node (lf 52232641470535) (lf 138004279935018) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178761) (lf 7305766418486741418004) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3375425) (lf 7453376403172240179226) (lf 1597579)) (node (lf 87046201075363972919820304) (lf 819740900128636956) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953575613) (lf 123158724870216) (lf 12953575613) (lf 12953575613)) (node (lf 15504023779) (lf 5903651732698609958920) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187975) (lf 3473785) (lf 8191237165519779430438) (lf 1187975)) (node (lf 161635054706722) (lf 94564040261676) (lf 161635054706722) (lf 161635054706722)) (node (lf 7896134315035445444742) (lf 1130484879457419272) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1630363545429098570) (lf 8781532959386884407304) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 99516339658901) (lf 123154631229498) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488486540) (lf 117659824472116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 1130507970409906202) (lf 7449862223) (lf 7449862223)) (node (lf 1126035161941164210) (lf 5903633724897170210836) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 87421711769747) (lf 7084369463003828371480) (lf 87421711769747) (lf 87421711769747)) (node (lf 846776247694688404) (lf 1026926274868150330) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122609976533143) (lf 1130534361105285182) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178773) (lf 8191291198819703324692) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 1044926383752790048) (lf 9463472261)) (node (lf 8265006124671624741008) (lf 7379562406379015110684) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 6644342851) (lf 8855464093750886432854) (lf 6644342851) (lf 6644342851)) (node (lf 1062977070778040516) (lf 8191075019440519381000) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 2214731789) (lf 1008889888475185176) (lf 1044939578966261808) (lf 2214731789)) (node (lf 11879637129) (lf 8412679162496524402732) (lf 11879637129) (lf 11879637129)) (node (lf 110514274869385) (lf 1130484879725854732) (lf 110514274869385) (lf 110514274869385)) (node (lf 1648379043718676558) (lf 5534689831825006821388) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 10256777031044749778962) (lf 1080981567373705302) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 62126769446957) (lf 1008906378532044854) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750363153) (lf 1130517866417356832) (lf 53331750363153) (lf 53331750363153)) (node (lf 3080313) (lf 1044919785877618708) (lf 3080313) (lf 3080313))) (node (node (lf 103914654638235) (lf 8486367048604578218008) (lf 103914654638235) (lf 103914654638235)) (node (lf 1499317) (lf 131948912263226) (lf 1499317) (lf 1499317)) (node (lf 1117015867253129368) (lf 1130534362313244752) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3244315) (lf 8191075027137100775446) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13745036271621) (lf 3342687) (lf 8191237162221244547104) (lf 13745036271621)) (node (lf 12013887651) (lf 10469720092) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 15435874394) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 7231871349203642138632) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879587985) (lf 1035913685262712860) (lf 1044946176975650878) (lf 11879587985)) (node (lf 58827831861283) (lf 1035922479409578028) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979639883) (lf 1130485979774369812) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192074449) (lf 6493929530858903093260) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143619751945) (lf 1080989263955099748) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879686289) (lf 8412616117599299239990) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353681) (lf 1130500274633703462) (lf 132506252353681) (lf 132506252353681)) (node (lf 3187075) (lf 6272640663966070390804) (lf 3187075) (lf 3187075))) (node (node (lf 4228128799) (lf 123155503644696) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814629402) (lf 8412616123096857378880) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913153249393756454942) (lf 7674476113383164837896) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260711) (lf 7674638250666331865110) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1161964990027153412) (lf 3473717) (lf 6125039693076896153626) (lf 1161964990027153412)) (node (lf 18144022470681) (lf 8855211860285916020764) (lf 18144022470681) (lf 18144022470681)) (node (lf 105565935550638) (lf 8855464081656258527296) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101206689) (lf 6051207670890045292552) (lf 15101206689) (lf 15101206689))) (node (node (lf 9731940485) (lf 3408241) (lf 7674737337554715590692) (lf 9731940485)) (node (lf 11611185285) (lf 8855247897879028072492) (lf 11611185285) (lf 11611185285)) (node (lf 56630687899719) (lf 15301689444) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175145191) (lf 8781442887394336833544) (lf 16175145191) (lf 16175145191))) (node (node (lf 7748434236364146507923) (lf 1026919680415924276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915460059301) (lf 12080070708) (lf 103915460059301) (lf 103915460059301)) (node (lf 129755929673868) (lf 1130511268676403222) (lf 129755929673868) (lf 129755929673868)) (node (lf 679987) (lf 7305658327697637818380) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 6641602569237720039448) (lf 1269787) (lf 1269787)) (node (lf 12282388627) (lf 1026920777712959542) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 1130512369932877872) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 7674728321559367811092) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 6125057710773940551712) (lf 7158066364012550996100)) (node (lf 123705863954589) (lf 819740901202378780) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691323553) (lf 125357748158536) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 7674539163777948139528) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302667) (lf 3219847) (lf 7674737338654227218470) (lf 1302667)) (node (lf 15503515811) (lf 1080958476085575724) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 1130493675550572552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974509) (lf 1044943974328483848) (lf 1974509) (lf 1974509))) (node (node (lf 10537312389) (lf 1008911878707740736) (lf 10537312389) (lf 10537312389)) (node (lf 11879702695) (lf 8412724202890844700724) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 1130517866014703642) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 6493929535256949604372) (lf 7986798679) (lf 7986798679))) (node (node (lf 86871821664394) (lf 819738702179123224) (lf 86871821664394) (lf 86871821664394)) (node (lf 65424633159703) (lf 1008916274136809530) (lf 65424633159703) (lf 65424633159703)) (node (lf 2040023) (lf 1130534361507938372) (lf 2040023) (lf 2040023)) (node (lf 3162391) (lf 1071984264596013076) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3178833) (lf 7231916398394055458848) (lf 10000375941)) (node (lf 2885984291) (lf 8412580074508629049372) (lf 2885984291) (lf 2885984291)) (node (lf 5570650179) (lf 126458199326806) (lf 5570650179) (lf 5570650179)) (node (lf 1062977070777794724) (lf 6272631650169745866760) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 3288473609) (lf 83571944275992) (lf 8191237171017337569328) (lf 3288473609)) (node (lf 1450149) (lf 1035922479141044268) (lf 1450149) (lf 1450149)) (node (lf 15638012103) (lf 1130493675819008012) (lf 15638012103) (lf 15638012103)) (node (lf 131957436235982) (lf 6493920523659648335884) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10256777044239291965458) (lf 126453166162010) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1369155863667154988) (lf 1080963973643714614) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 12396716473473078771728) (lf 1130494776941264932) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056429) (lf 6493974571253223391252) (lf 2056429) (lf 2056429))) (node (node (lf 88521223348365) (lf 8486403077401597247512) (lf 88521223348365) (lf 88521223348365)) (node (lf 1499289) (lf 15033172026) (lf 1499289) (lf 1499289)) (node (lf 6107586587) (lf 5460866824533992112136) (lf 6107586587) (lf 6107586587)) (node (lf 3391773) (lf 7305649325995941199894) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205143287027277828) (lf 3375461) (lf 7674737335355692335136) (lf 9740205143287027277828)) (node (lf 29140078338083) (lf 9150593952646429409308) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490495683) (lf 16107044954) (lf 13490495683) (lf 13490495683)) (node (lf 131407143526599) (lf 8191102041038283653128) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1543675923) (lf 94567328596012) (lf 8191246189211708604484) (lf 1543675923)) (node (lf 1342130966965346338) (lf 136350985551916) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1486246157188972619) (lf 1130494775867523092) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 132507057856721) (lf 8191029985643268849676) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1261025489527668744) (lf 15436144742) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 132503030833297) (lf 8412679167994082541622) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839151171) (lf 1130514568285077542) (lf 5839151171) (lf 5839151171)) (node (lf 3252619) (lf 7453232284685629177876) (lf 3252619) (lf 3252619))) (node (node (lf 6375596059) (lf 125354526933016) (lf 6375596059) (lf 6375596059)) (node (lf 12953559213) (lf 8412679173491640680512) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926440472734) (lf 5534689829625983565832) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195179) (lf 1044939577221431318) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 8191075029336124031002) (lf 1335429)) (node (lf 35736342732825) (lf 8264952078723155656732) (lf 35736342732825) (lf 35736342732825)) (node (lf 105015575691422) (lf 1080969471202246720) (lf 105015575691422) (lf 105015575691422)) (node (lf 1859683) (lf 7010438362724686807048) (lf 1859683) (lf 1859683))) (node (node (lf 10537246853) (lf 3539313) (lf 8191291207615796346916) (lf 10537246853)) (node (lf 15369281669) (lf 7896026213243641315372) (lf 15369281669) (lf 15369281669)) (node (lf 12027736546106405347394) (lf 15435907174) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16712016101) (lf 7674701293364533772296) (lf 16712016101) (lf 16712016101))) (node (node (lf 29139004465171) (lf 100064886734902) (lf 29139004465171) (lf 29139004465171)) (node (lf 130303739125901) (lf 864790091615698996) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 1130525562327777302) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 8191147079233580695564) (lf 2023635) (lf 2023635))) (node (node (lf 50029725442067) (lf 774702705905336344) (lf 50029725442067) (lf 50029725442067)) (node (lf 169328347856932) (lf 8855473083357955145782) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104422856248672278) (lf 138004279984176) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260685) (lf 7453376399873705295892) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 7305649331493499338784) (lf 2483101701)) (node (lf 106113677893777) (lf 963856087936090140) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953460897) (lf 136352864600136) (lf 12953460897) (lf 12953460897)) (node (lf 195719848542276) (lf 6125039683181291503624) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1433735) (lf 774702707851493400) (lf 1044946175365038118) (lf 1433735)) (node (lf 127005875298467) (lf 8412580083304722071596) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453641) (lf 1130507969201946632) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941677) (lf 1044946173351772168) (lf 1941677) (lf 1941677))) (node (node (lf 1237015) (lf 1080969472745799744) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 125356405981236) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 1130493677161185312) (lf 14966972615) (lf 14966972615)) (node (lf 16577781975) (lf 7674521155976508391444) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214830107) (lf 900803493190123544) (lf 2214830107) (lf 2214830107)) (node (lf 12282388631) (lf 1008923970718318650) (lf 12282388631) (lf 12282388631)) (node (lf 1843401) (lf 138004280164422) (lf 1843401) (lf 1843401)) (node (lf 3293463) (lf 7674539171474529533974) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 8191147090228696973344) (lf 13221666949)) (node (lf 6644097059) (lf 105563585773596) (lf 6644097059) (lf 6644097059)) (node (lf 14161584323) (lf 1026943867054456922) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 7305649318299359805448) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436219409) (lf 774704906874748956) (lf 8191246178216592326704) (lf 5436219409)) (node (lf 15637717129) (lf 8412724198492798189612) (lf 15637717129) (lf 15637717129)) (node (lf 13490495625) (lf 1130507969470382092) (lf 13490495625) (lf 13490495625)) (node (lf 131407076245678) (lf 7453151215494289850380) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6715326495144419672198) (lf 1106010) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11216124835161333661712) (lf 8265006136212335362102) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101206729) (lf 1130511269615927332) (lf 15101206729) (lf 15101206729)) (node (lf 1941693) (lf 7453205263087864905748) (lf 1941693) (lf 1941693))) (node (node (lf 720662262378037388) (lf 1008889885857890328) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 2039989) (lf 15301640250) (lf 2039989) (lf 2039989)) (node (lf 745501) (lf 6051162634893771505672) (lf 745501) (lf 745501)) (node (lf 3277089) (lf 7305658333195195957270) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7379382255801213173892) (lf 3359079) (lf 7674755349754201849888) (lf 7379382255801213173892)) (node (lf 55528894341157) (lf 125354795368476) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646789) (lf 9150612004428334268512) (lf 1646789) (lf 1646789)) (node (lf 135805189808295) (lf 7305676339897124077576) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812127763) (lf 1026915282369413164) (lf 8191291225207982391364) (lf 1812127763)) (node (lf 94569476931722) (lf 8264961099116549947444) (lf 94569476931722) (lf 94569476931722)) (node (lf 15906513099) (lf 1130512368053829652) (lf 15906513099) (lf 15906513099)) (node (lf 132506789224625) (lf 7305604284502109274124) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88520954929289) (lf 1117024658043895920) (lf 88520954929289) (lf 88520954929289)) (node (lf 8855301943827497320592) (lf 1008906378532306998) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728707) (lf 1130534359494672422) (lf 1728707) (lf 1728707)) (node (lf 3318163) (lf 6494019607249497178132) (lf 3318163) (lf 3318163))) (node (node (lf 10805829787) (lf 131951596797976) (lf 10805829787) (lf 10805829787)) (node (lf 12684992669) (lf 1008911876090445888) (lf 12684992669) (lf 12684992669)) (node (lf 122609909481630) (lf 6124985639985762959368) (lf 122609909481630) (lf 122609909481630)) (node (lf 3391789) (lf 1044942875756363798) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335431) (lf 3211583) (lf 7305676349792728727578) (lf 1335431)) (node (lf 53328528744465) (lf 819740897981153308) (lf 53328528744465) (lf 53328528744465)) (node (lf 175926223028272) (lf 8265105225299742343240) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778806307) (lf 7674521149379438624776) (lf 6778806307) (lf 6778806307))) (node (node (lf 253969) (lf 3375481) (lf 1044939578295173158) (lf 253969)) (node (lf 8412526040113556504708) (lf 8486322023603420708908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520195) (lf 16107044970) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175145161) (lf 7453367386077380771848) (lf 16175145161) (lf 16175145161))) (node (node (lf 10268876947) (lf 1080963975187660854) (lf 10268876947) (lf 10268876947)) (node (lf 103915460010125) (lf 8855337974269622157364) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 1130493676758532122) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 1044942875085275148) (lf 2056371) (lf 2056371))) (node (node (lf 10404224882845128286226) (lf 810731502924365848) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12148170901) (lf 131953610063926) (lf 12148170901) (lf 12148170901)) (node (lf 14967038151) (lf 1130514569895690302) (lf 14967038151) (lf 14967038151)) (node (lf 3244303) (lf 8781541973183208931348) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 7231871362397781671968) (lf 4630618117)) (node (lf 7084274890716363292816) (lf 1035913683047759900) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9445602264933595480224) (lf 8855446079352376918102) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108474425541) (lf 7231844327605877866504) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1695919) (lf 864774700399067160) (lf 1044939578563608618) (lf 1695919)) (node (lf 1368229) (lf 8412616112101741101100) (lf 1368229) (lf 1368229)) (node (lf 1477224663142154248) (lf 1130517864806744072) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 62129856897103) (lf 8781587002582412951560) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 47832447000599) (lf 13422878792) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040583343) (lf 136351522422836) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 1130507970812559392) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 6493947549655459119124) (lf 2039929) (lf 2039929))) (node (node (lf 2214830101) (lf 83569997725720) (lf 2214830101) (lf 2214830101)) (node (lf 12282290327) (lf 123151745499194) (lf 12282290327) (lf 12282290327)) (node (lf 1646745) (lf 138004280197194) (lf 1646745) (lf 1646745)) (node (lf 3490073) (lf 7010483406417541988374) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1237127) (lf 3244383) (lf 1044939577892519968) (lf 1237127)) (node (lf 15235063971) (lf 8855401011470265925660) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 1117018059967332442) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 8781388844198808289288) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14026940557) (lf 85771235835932) (lf 7305793463174249873470) (lf 14026940557)) (node (lf 1908873) (lf 123156845821996) (lf 1908873) (lf 1908873)) (node (lf 128107132035209) (lf 1130517865075179532) (lf 128107132035209) (lf 128107132035209)) (node (lf 202317723713584) (lf 8781316788803793485836) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1253401) (lf 1080987064931844192) (lf 1253401) (lf 1253401)) (node (lf 12953460911) (lf 8855301946572114755638) (lf 12953460911) (lf 12953460911)) (node (lf 15101206673) (lf 1130525563267301412) (lf 15101206673) (lf 15101206673)) (node (lf 17248952513) (lf 8781370836397368541204) (lf 17248952513) (lf 17248952513))) (node (node (lf 846764701413179532) (lf 8412724187497681911832) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 34638576115755) (lf 131948912394298) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034775) (lf 7010393326728413020168) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309861) (lf 7231889371298733047830) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1663115) (lf 3359083) (lf 7305658340891777351716) (lf 1663115)) (node (lf 10773348923200854310916) (lf 1080949679992946716) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1876165) (lf 15033253984) (lf 1876165) (lf 1876165)) (node (lf 9076843046387410583718) (lf 1044928581165465608) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10134659219) (lf 1116987274648551468) (lf 7674755370644922777670) (lf 10134659219)) (node (lf 26941055131661) (lf 8855256909476329340980) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906463885) (lf 1130534358286712852) (lf 15906463885) (lf 15906463885)) (node (lf 8892402629997261095088) (lf 7010483400919983849484) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10268893321) (lf 6715317487938654404632) (lf 10268893321) (lf 10268893321)) (node (lf 3557187603) (lf 1080963973643976758) (lf 3557187603) (lf 3557187603)) (node (lf 1728661) (lf 1130512369530224682) (lf 1728661) (lf 1728661)) (node (lf 3482023) (lf 7453277320681902964756) (lf 3482023) (lf 3482023))) (node (node (lf 10671579287) (lf 774704901707366428) (lf 10671579287) (lf 10671579287)) (node (lf 35738356211743) (lf 12885639232) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332689952801) (lf 7305577260705321746440) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 8191246163922941165590) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286739) (lf 3375413) (lf 1044957169407737878) (lf 286739)) (node (lf 14966841503) (lf 8264916049926136627228) (lf 14966841503) (lf 14966841503)) (node (lf 1432179320012849182) (lf 123158187999296) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 15101321377) (lf 8781316786604770230280) (lf 15101321377) (lf 15101321377))) (node (node (lf 1206988890464952324) (lf 3285391) (lf 1044939578160955428) (lf 1206988890464952324)) (node (lf 125905692565667) (lf 7084360466799689891884) (lf 125905692565667) (lf 125905692565667)) (node (lf 56629748359235) (lf 8855473108646722584676) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608659657) (lf 7674638242969750470664) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12013723795) (lf 98965375369268) (lf 1044957172628963398) (lf 12013723795)) (node (lf 1351106279510409228) (lf 1026919677798334516) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129756332376260) (lf 1130496975025029142) (lf 129756332376260) (lf 129756332376260)) (node (lf 974899) (lf 8191075021639542636556) (lf 974899) (lf 974899))) (node (node (lf 10805780617) (lf 8486204919017992585240) (lf 10805780617) (lf 10805780617)) (node (lf 12148170915) (lf 8855446061760190873654) (lf 12148170915) (lf 12148170915)) (node (lf 52232641470487) (lf 1130534359763107882) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211529) (lf 7674701299961603538964) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3408193) (lf 7674737332057157451802) (lf 1335443)) (node (lf 87046201075363972919787536) (lf 8264961085922410414108) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953575601) (lf 1026930673317609544) (lf 12953575601) (lf 12953575601)) (node (lf 15369789635) (lf 6125012661583527231496) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302673) (lf 3506553) (lf 1044942876830105638) (lf 1302673)) (node (lf 161635054829607) (lf 1026915279751823404) (lf 161635054829607) (lf 161635054829607)) (node (lf 8486430125394151096454) (lf 1130485978969063432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1630363545429098538) (lf 7453376393276635529224) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10537345173) (lf 126452897726522) (lf 10537345173) (lf 10537345173)) (node (lf 8707709974640019669132) (lf 1008905279020679220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 1130511268944838682) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 6051207677487115059220) (lf 8121147495) (lf 8121147495))) (node (node (lf 711654513434574986) (lf 8264961083723387158552) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1499191) (lf 105560230330426) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1130512371275055172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 1044949472692011028) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 6494019613846566944800) (lf 10000343173)) (node (lf 8265006124671490523280) (lf 7896071240443822080028) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 5033746499) (lf 125358687682646) (lf 5033746499) (lf 5033746499)) (node (lf 1062977070778040484) (lf 1044923083607244808) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 3288473613) (lf 1026904286984699928) (lf 7305793455477668479024) (lf 3288473613)) (node (lf 15637815463) (lf 963864885371519020) (lf 15637815463) (lf 15637815463)) (node (lf 14027399367) (lf 1130485979237498892) (lf 14027399367) (lf 14027399367)) (node (lf 1648378493627318350) (lf 5903624713299868942348) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 84023517546408279848181778) (lf 1117010364392734806) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 62125695672337) (lf 1026920777309962294) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843385361) (lf 1130525562998865952) (lf 62127843385361) (lf 62127843385361)) (node (lf 2105593) (lf 6051252713483388846100) (lf 2105593) (lf 2105593))) (node (node (lf 86322065875085) (lf 864774698452910104) (lf 86322065875085) (lf 86322065875085)) (node (lf 12282405017) (lf 737338) (lf 12282405017) (lf 12282405017)) (node (lf 6376087635) (lf 138004280361054) (lf 6376087635) (lf 6376087635)) (node (lf 3277083) (lf 1044923084546768918) (lf 3277083) (lf 3277083)))) (node (node (node (lf 40133852209157) (lf 3440993) (lf 1044942876427452448) (lf 40133852209157)) (node (lf 15235113123) (lf 8412724189696705167388) (lf 15235113123) (lf 15235113123)) (node (lf 55530236715075) (lf 131948912394330) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407277777063) (lf 7305658325498614562824) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14027071633) (lf 1116978478555529244) (lf 1044949475510583358) (lf 14027071633)) (node (lf 1342104577746755618) (lf 126455380754476) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 58829979607107) (lf 1130488178797658132) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192074417) (lf 7231799293808627335180) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1261025489527685140) (lf 1080989264223535204) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16174686381) (lf 109963377180726) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906933904) (lf 1130507971215212582) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3195139) (lf 6494001592850987663380) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 8486529178191163850776) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371814563866) (lf 900825485704495168) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12913153249393488019486) (lf 8190984947447971807240) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309863) (lf 7231979443291280621590) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 7010483408616565243930) (lf 1106053)) (node (lf 35736342749209) (lf 94568469331996) (lf 35736342749209) (lf 35736342749209)) (node (lf 105565935550622) (lf 125357211287616) (lf 105565935550622) (lf 105565935550622)) (node (lf 17248821409) (lf 6124994647185017716744) (lf 17248821409) (lf 17248821409))) (node (node (lf 95118293082253) (lf 3441009) (lf 8191246171619522560036) (lf 95118293082253)) (node (lf 15369347237) (lf 98967589650476) (lf 15369347237) (lf 15369347237)) (node (lf 56630687883331) (lf 131956697071716) (lf 56630687883331) (lf 56630687883331)) (node (lf 15638257865) (lf 7231979435594699227144) (lf 15638257865) (lf 15638257865))) (node (node (lf 1220629) (lf 1035926879402246196) (lf 1220629) (lf 1220629)) (node (lf 95119232770189) (lf 7379562419573154644020) (lf 95119232770189) (lf 95119232770189)) (node (lf 129756332327052) (lf 1130512368188047382) (lf 129756332327052) (lf 129756332327052)) (node (lf 1666396739890462770) (lf 1044926382410612748) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 32437673631771) (lf 6715389545532692463640) (lf 32437673631771) (lf 32437673631771)) (node (lf 819754100241744018) (lf 8855464076158700388406) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 65427317907479) (lf 1130514568956166192) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178765) (lf 8191237155624174780436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3178821) (lf 6493992592248802672672) (lf 1089541)) (node (lf 106113677910169) (lf 8855256896282189807644) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953559217) (lf 1035937872572366920) (lf 12953559217) (lf 12953559217)) (node (lf 1035953273856082082) (lf 8191047997842755108872) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1433739) (lf 3416479) (lf 8191246172719034187814) (lf 1433739)) (node (lf 12282355879) (lf 11543199788) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 1130494775062216712) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 8781541966586139164680) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147990677) (lf 1026926277485690944) (lf 12147990677) (lf 12147990677)) (node (lf 12819243183) (lf 8486511179185817124916) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 1130525562596212762) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 7231799298206673846292) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 8855256894083166552088) (lf 1286173) (lf 1286173)) (node (lf 11437512784544503578662) (lf 1026930672914726970) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761433) (lf 1130514570432561222) (lf 1761433) (lf 1761433)) (node (lf 3211543) (lf 5903651740395191353366) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 7305703374689027883040) (lf 11074117765)) (node (lf 6644080675) (lf 8486367050803601473564) (lf 6644080675) (lf 6644080675)) (node (lf 6644392003) (lf 14362165334) (lf 6644392003) (lf 6644392003)) (node (lf 1892455) (lf 6493992579054663139336) (lf 1892455) (lf 1892455))) (node (node (lf 5435957257) (lf 1080947482513244184) (lf 1044942877501194288) (lf 5435957257)) (node (lf 11879620745) (lf 94565114265644) (lf 11879620745) (lf 11879620745)) (node (lf 13490512009) (lf 1130494775330652172) (lf 13490512009) (lf 13490512009)) (node (lf 131957436235950) (lf 7010429357724455305228) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 118208171548823) (lf 9060565082) (lf 118208171548823) (lf 118208171548823)) (node (lf 1369155862660481040) (lf 12214288438) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 101553901350691461298454544) (lf 1130496975964553252) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056381) (lf 7010483405318030360596) (lf 2056381) (lf 2056381))) (node (node (lf 103914654638229) (lf 109961363914776) (lf 103914654638229) (lf 103914654638229)) (node (lf 2039991) (lf 1035953265466703930) (lf 2039991) (lf 2039991)) (node (lf 6107521051) (lf 5534653800828964536328) (lf 6107521051) (lf 6107521051)) (node (lf 3178785) (lf 7674584207470803320854) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1188989885118226436) (lf 3391845) (lf 8191246169420499304480) (lf 1188989885118226436)) (node (lf 55528357404707) (lf 123155772080156) (lf 55528357404707) (lf 55528357404707)) (node (lf 1614019) (lf 16643981402) (lf 1614019) (lf 1614019)) (node (lf 127008828350631) (lf 1044926382142177288) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812111379) (lf 963864887317676076) (lf 1044943978355015748) (lf 1812111379)) (node (lf 783720904639398026) (lf 7084369478396991160372) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12175328519692063694914) (lf 1130496974890811412) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132507057660081) (lf 1044917586317459468) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88520954929301) (lf 131950455947370) (lf 88520954929301) (lf 88520954929301)) (node (lf 16174817457) (lf 8486466144289054965814) (lf 16174817457) (lf 16174817457)) (node (lf 5839151123) (lf 1130517866820010022) (lf 5839151123) (lf 5839151123)) (node (lf 3260675) (lf 7674593213570546450452) (lf 3260675) (lf 3260675))) (node (node (lf 4228112407) (lf 1035911484293300248) (lf 4228112407) (lf 4228112407)) (node (lf 12953559197) (lf 963875880487796800) (lf 12953559197) (lf 12953559197)) (node (lf 123160269340830) (lf 5682263782215928414216) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244331) (lf 7305793441184017317910) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 7305649328194964455450) (lf 1597573)) (node (lf 53328528777241) (lf 8412526031313100505116) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581121) (lf 12885770304) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 7231799291609604079624) (lf 6913040483) (lf 6913040483))) (node (node (lf 11610988677) (lf 3359091) (lf 1044949473765752868) (lf 11610988677)) (node (lf 99517413499013) (lf 819749696221659180) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504451858498) (lf 9150666050922397696102) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241481) (lf 8191210127429340741640) (lf 15638241481) (lf 15638241481))) (node (node (lf 29139004497941) (lf 900819990092513334) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390243469) (lf 105565196386356) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 138004279771158) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 7305766414088694906892) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 94568200896536) (lf 50031738724379) (lf 50031738724379)) (node (lf 169328347856916) (lf 9150620988537844842550) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104419007622332438) (lf 1130534360165761072) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293453) (lf 7674737328758622568468) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 7674584212968361459744) (lf 4630585349)) (node (lf 123705863938193) (lf 85767947239452) (lf 123705863938193) (lf 123705863938193)) (node (lf 17248559281) (lf 117654858448982) (lf 17248559281) (lf 17248559281)) (node (lf 195719848542244) (lf 6272613635771236352008) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1695879) (lf 810731504870522904) (lf 8781559997477323096102) (lf 1695879)) (node (lf 127005875364007) (lf 864785693569187884) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 1130511267736879112) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 8781559980984648679432) (lf 1957999) (lf 1957999))) (node (node (lf 30238247673875) (lf 963880280480464968) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452267) (lf 126455917625396) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 1130494776672829472) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 8191029990041315360788) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 83568923983896) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292327) (lf 1026938369496236090) (lf 12819292327) (lf 12819292327)) (node (lf 2040033) (lf 1130534361642156102) (lf 2040033) (lf 2040033)) (node (lf 3375385) (lf 6051252714582900473878) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 1044931881311010848) (lf 13221798021)) (node (lf 11208532131) (lf 109961632350236) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 1035951066443415642) (lf 15235326147) (lf 15235326147)) (node (lf 65427854647335) (lf 7453223270889304653832) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 9731940489) (lf 810733703893778460) (lf 1044943977012838448) (lf 9731940489)) (node (lf 1450121) (lf 8486511174787770613804) (lf 1450121) (lf 1450121)) (node (lf 128106595131529) (lf 1130511268005314572) (lf 128106595131529) (lf 128106595131529)) (node (lf 1974385) (lf 7674512144379207122956) (lf 1974385) (lf 1974385))) (node (node (lf 7895918115861830975622) (lf 1138778) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702701) (lf 8412580088802280210486) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 1130512369127571492) (lf 16174948553) (lf 16174948553)) (node (lf 140754267504828) (lf 7674566191972782178324) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 846764701413228692) (lf 83569997987864) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1581209) (lf 126450951569466) (lf 1581209) (lf 1581209)) (node (lf 794653) (lf 6124949611188743929864) (lf 794653) (lf 794653)) (node (lf 3178789) (lf 7674593214670058078230) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155211) (lf 3408231) (lf 1044949473497317408) (lf 1155211)) (node (lf 55528357404677) (lf 1035913683316555804) (lf 55528357404677) (lf 55528357404677)) (node (lf 15369576645) (lf 125359358771296) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394310) (lf 7453250292487068925960) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3422740499) (lf 1035922481355735084) (lf 1044949475913236548) (lf 3422740499)) (node (lf 95668988559498) (lf 8412535051706494795828) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027415693) (lf 1130514567077117972) (lf 14027415693) (lf 14027415693)) (node (lf 141303419117745) (lf 6051252709085342334988) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805780631) (lf 16644104312) (lf 10805780631) (lf 10805780631)) (node (lf 1466419) (lf 1026920777310224438) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 1130500274902138922) (lf 1728659) (lf 1728659)) (node (lf 3326211) (lf 7231889370199221420052) (lf 3326211) (lf 3326211))) (node (node (lf 10805829783) (lf 136349643374616) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 105560230543424) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 6493920521460625080328) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 8781532967083465801750) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597575) (lf 3244351) (lf 7231916395095520575514) (lf 1597575)) (node (lf 53330676293657) (lf 7084369465202851627036) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028256) (lf 8486466154184659615816) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181492323) (lf 8191029983444245594120) (lf 7181492323) (lf 7181492323))) (node (node (lf 647185) (lf 3408249) (lf 7305793449980110340134) (lf 647185)) (node (lf 1368103) (lf 819749697295401004) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 16643981418) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712016073) (lf 7674728314962298044424) (lf 16712016073) (lf 16712016073))) (node (node (lf 99516339626131) (lf 1116992772206690358) (lf 99516339626131) (lf 99516339626131)) (node (lf 6936768500368374268044) (lf 109963242962996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 1130494776270176282) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 7674737324360576057356) (lf 1859795) (lf 1859795))) (node (node (lf 10404368998033204142098) (lf 8855247886883911794712) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12685058213) (lf 136351656640566) (lf 12685058213) (lf 12685058213)) (node (lf 16577716439) (lf 1130517868430622782) (lf 16577716439) (lf 16577716439)) (node (lf 3260687) (lf 7674755343157132083220) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 7305658338692754096160) (lf 2483200005)) (node (lf 8264866511433774596240) (lf 85769020981276) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1597507) (lf 123159664394326) (lf 1597507) (lf 1597507)) (node (lf 130307766132933) (lf 7305631303900850290696) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7600842271574581133446) (lf 900803497418096664) (lf 1044942877098541098) (lf 7600842271574581133446)) (node (lf 11208532105) (lf 900814490588217388) (lf 11208532105) (lf 11208532105)) (node (lf 1477224663142137864) (lf 1130525561388253192) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 61030076833871) (lf 1044957168468213768) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 47832446984211) (lf 117656804606038) (lf 47832446984211) (lf 47832446984211)) (node (lf 8781505959783715651750) (lf 864791188308705334) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412361) (lf 1130511269347491872) (lf 53331750412361) (lf 53331750412361)) (node (lf 25233924214) (lf 7010456383720266088468) (lf 25233924214) (lf 25233924214))) (node (node (lf 10477894764999764770828) (lf 10201022488) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16577388695) (lf 125351037190202) (lf 16577388695) (lf 16577388695)) (node (lf 2039961) (lf 1130534361910591562) (lf 2039961) (lf 2039961)) (node (lf 3522841) (lf 7231844335302459260950) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1368199) (lf 3277151) (lf 7305793446681575456800) (lf 1368199)) (node (lf 11476983971) (lf 117658213859356) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 15301640282) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 6272640657369000624136) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10805715081) (lf 1008892087498440732) (lf 1044942878440718398) (lf 10805715081)) (node (lf 1044931881714614408) (lf 1026915280154820652) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15638012041) (lf 1130525561656688652) (lf 15638012041) (lf 15638012041)) (node (lf 202317723467824) (lf 5903633720499123699724) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 18143619768341) (lf 1117015861950873696) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174686383) (lf 105565330604086) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 138004279885860) (lf 16174948497) (lf 16174948497)) (node (lf 17248821441) (lf 6493992585651732906004) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302559) (lf 8486511163792654336024) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 868410) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 7231754255613330292744) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162407) (lf 7305676347593705472022) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155085) (lf 3391851) (lf 7305676355290286866468) (lf 1155085)) (node (lf 10773348927598900822020) (lf 1116978477548781596) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613957) (lf 9150666047623862812768) (lf 1613957) (lf 1613957)) (node (lf 9076870068535266164902) (lf 7010555456314998652936) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403094675) (lf 11543830572) (lf 8191264204709729747014) (lf 10403094675)) (node (lf 24741897609229) (lf 100067638165556) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906513093) (lf 1130488178931875862) (lf 15906513093) (lf 15906513093)) (node (lf 9445818464107209818288) (lf 7231844329804901122060) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1253527) (lf 702645108646051864) (lf 1253527) (lf 1253527)) (node (lf 3959873587) (lf 12214550582) (lf 3959873587) (lf 3959873587)) (node (lf 1613973) (lf 1130514568553513002) (lf 1613973) (lf 1613973)) (node (lf 3514795) (lf 7674638249566820237332) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 7084324429206577840156) (lf 12819095707) (lf 12819095707)) (node (lf 34638576148511) (lf 8412724209487914467392) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510223393) (lf 7453151213295266594824) (lf 6510223393) (lf 6510223393)) (node (lf 3244337) (lf 1044943975268007958) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p45096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xee41db8d191aea094416682d70546358466187df006a032c0b191db8eca1e1403551c783f210a42084049a356361c02482fb1ac20bf4671804f00ee47046a591a305a2330c8eb81af0136029c3c181a9074e0ee41db8d331a3235d407a8251238d475e06891a323ae081c10181ff1b923464699889102c6476607a80a10f321e6c3ce87650ed21db43e787c30f62088c0cf85dd0289475e20a841107720edc20b8d191aea058c12891cca3ab07fc20751c1809246ac6c380a9015e02e419c832f1aea365c12882fb05fa3584671804f013606bc8e0840d082e10a46a591d123a70b4466151d1a39a05740b2816319fa34648e7c0fd02a9473606891a304421f3c3e987d50eca1db43b887990fbe1e2440080a1054a01c403583530c9e122c2a080371b6e37142f78daca38302a405791ab1b0e01241978d9705f6358417e8ce3009e026c19c8d7504a20e9c1dc8d1905a2330c8e58d4b038607348e051cb85461f7c3b28785019a468c8e381632393000403551c782c6050c8e2c2a323871ecc44387e4a38334cc07a81e919fa0b446618161006603348dfc143237301ac8dbc7ad232722ac3c24901915a1e9a024c04915a51dee022818880931dec48091bf0092105c8dc80a9017a0cbc6cb91930ac710a46a54049881a0ee48d58d87237e10345748aaf0ef601245718d19236e0f3c1e2856b15da2a3c394911906f6158c44e88b1112d46fe38d8711040e080c0ff8dc91a3234cc2e88dbf22aa46fc6db51b9884e105c3bd8d972372081c0fc8dc91a962244068919ca37f169c2c68ac8a35701ec8d551bd877210528ddcdc509ee338a8dbd1b7231703ac07a918aa28f01f48a351b9879210528dbc40d08220e9c19c814d1aea46d63da8251054646ce3ba87e6a36308e4309487f915e21fa8d7c7e7235b02843ba87a0a3570cd417951a9a25a37223bdd1a31a961dec69981e91a32469e1dc91a5885210323bdd1a31a96077c04e8079035207040d781c319fa338c01c80830f221da43fe91a31a96077c04e877b0822105c216834b1b2d468e0ef81e103c634cc68c91a180f2467a8c8c25105451dee0ef80af017a0ce41978335234235d46cb8d871b9209442f8877b081a464469981ad020a34640f186071a9546460f48875877234623bdc1df013a105c8d1834b1a661fec0f087651a961fac11c82e70332063c50240498ef6103420b878310ea464405780b9017a0ce419783351aea365c6c38251009202741a587fb0eca1fac17391a11b9217c48d18d33033207840c78d4b047228128d1c1a9035a08e40828d4b03c634628d0c1f103da3464699919f820a06b2024c4170e9a1c648c98d4b232a37148968dc91122467406380cd19c6330c024809b0462140403a86970c8946761a5919b814246663fd919791561e628cac0d506961fec3b287990142144c28a888ea32703441a587fb10021d943b887990faa02844488dc90be217dc11281af231e06a469951918ef61e0c3a68719082a02b405d81df040e080c0ff81f91b92346469980f5232236fc27884530c8a0b4c32551919a66352c8c788910e9e1744502819f03b21f0c3e387690ee21e6c42484e90142110c0698dad0a0237128c7c1af036206cc67e8ce311ff013404d48918a421474447cdb722aa36fa43ac0b3016a10523c1c0a7015210523bdc3cf0ef51df63be88908ef7463c576877b0e4e23fa024c74d0e320124025864a8ef71dec3498aea8ef71cfc450877b111e22743c1869715821b6c2a18add10ea23fe3448ae690eb14f443e887515822ba447f874d0c3e1964352848d096a12c42718ac9198636b428585b30096035c03a518f8e9a1c648c6c47d0c89462e2078d32902f14f4283440f80f206b2206c40f017210323c0c33d0daa02ec20842638f02205a130c26104c61c928c4c0910a1d461e393873ea2cb459440c518586f6460e3a183972303227c8bfc8af101145f6450877b1052107242ac85522f71e0c44e8742a2f31cb42468592a2ef043c1cb517584b600b28b9c783104945c610f841ea2df1e0c412841ea2db107c1d8916b904a204e4588812a2d3049c0eb516786f20e5a3dec13d07611dfe3bf87bca2cb22c444e480b916221521b9c8a310150d861b98361017d458e01380290c5d4586398813d0b29457e38c9122a2bb0d2410d8422a2b70ccc17851598d6211f428351579142228c433430d866a0bc2177c259061a0bba8aac07d0a5e11642785153869e45463ef914f91561fea8a6c3ed0ead452e44387b284bb197c334872484b7096c12e8724a293018429784a4a28f14c4278418980b6039c0c4914589b601d28a1c0df03ee05d411e51418a7202fa89fc5130a9944f606f81f702ea08fa89dc0df00b6062426a807490b744b489842479156216a120c247014e090289cc6090a56159a89bc4930a9244d641a913391562132308c6110ead44c665d85d1197d44be3af87568bdf14a403084c108a2129a2f5c5ef017617aa896c1fb0c1214ac2f8512b80b614a426584a6a25314a426584a4a24f0fd43ab51258e36448e1f78756a2430cdc179511f8e8218dc88ec89f10df22bc437511b8d6a1d5a2b1c6190e1d154e2a98563017d44663948742a22f1cac3a151158aea15dc01647078e861c1c1ca51138d760282888c3450dbd443e1bf83f907c5443612f83330571) (q (ReplayFast.packedGroup 6 0x34ec1e683c924b5498628f852324bf363c8aa8d8ca4bb039c92dc60d0489493692691a11a4607b40f08d93225a34ea92ccd6523d646ac6bb8251074e0a8c3f1876d0f3a334c06485190142077c92691a11a4607b40f08d931a76495e28c87e30eda1e7406480a103be1f843b4884524aa14c429a8d8f1b1a1a8c22384eaa4ab181c2f8524d83be34241e683c903c607c42088d3b1b2602a419cc6070489064e19c819323db077c8f94193809249340c98339238e0ce415e83b70592103420a8417040e080c8f6925324a2332c6638ccd2422328a929cd3b1aa232cc9088d08a4a30bf4063919ca3db147c292852323da493e8aa8db2a49b064c8f591ab2419492e3d88142a49314642928d81225a360a923c0eb01ea475469052459a524554695524380d600040a1522f81aa1464917435186a20282918d2310a3232f2920c083069648fe3c8923d915a1ff20c9c2bd032548ee91b80a0a46748cc050523991361ec291bc7b1246b226c3ce52338f3e452c0a15231a43e32f4917c0a10db20d463d08351245b1dd4401522b858234c2914d2271a5e07c467f522783d207b468a5225800a1252911c2c1198148863518d10a43f03540668cbca43b11c432241938672064c2b15217a42e486417d921b9a4607a468452199a4207a468352179a0607a468e521580ee073447f51d991561eb20c9c74f0e9a0ce403b92090642012405381df040e080c0ff81f9032635446818d1d1a6a35740688525242647640b182c91959484e03b81af0362026c0268cea832701240fc8203040e077c0c98d3b1a12364c2929211059232ca908c0350196058c907c06b240f02848cbd1970f09064e024833900ee48240c9920d049a07e40ff820703be1d3c3a6832100be1c6438882fb240e0edc20682b9082e0b2c1a586770ff645543b287eb05d21a8c8f6520781a203549038d4509ee350a906c2cb1b09482e44387c6a40f147c3518acf05d21fb43b4879b0142034468d85d11a8d064e01391d5005600543a7874d067201dc904832100920aac2068783082a105c04d80bb03be081c10181f9035e13c416482cb0326481c6848d0319fe344468a82fb0d4617445675207a3da1a8c574851f240e0bec6af52079a76348c6598d9302c6032c8ec41938326341a6aacd55195a12cc6ab51ed9b1e35646a18dbb05f60344292919c832734e46bb8d211b0635fc06880f50a4a17448ee40498e9e1d3402491ed00ee064c8d18339240e0c84904c25f05ed481e8f291a2a40b193c24d51e5884e46a28d1c1931ac235d4125804905f21d3c3a691e5013a077c8d18d4b085a365c1908335082a10441d3841723f148068a8834aa3cb35d48f28d97065e48048f8804923da0c2c6c382071b922244050879d0eda1f8c8c89203874e47fa900d1e51b2e10b46a580cb05ae330a8ffc427081947960c98d611aea092c02482f90e9e1d341a08321066a47948e880d1238e352a8f2c33523da01dc17b801d23ca144444880bf040e37228e8c0a1233a1e7420b876d081a1f8c1d382a2832747b402482f9061e0c5c6c38d970326077c10381f91b92352c44880d101421e743b687e323a235d48ce91d3a322105c1d3840ca3a3064c0ef91ed00920c5c6cb82071b9222440fc8d4b01a202843cc87650ff60be41a591cb882e46a61db840c8327064c19c8563876e10520c9c563035e47940c98d4b0852464e0c5823c832747b402483171b2e0b4466180cd061e361c6ba82510ac606bc8e08d3305f2468c8e5840d082e0d2c8ca87fb1b8a1d9428084f70ec61fac6d68dbf05ce00dc22181930019462e8c987de90eb46548ce8dc5112246a22b1c56302ba47b48e88d4b23f634cc8e983a700920c3c6c388750eca1eb43ef91911aea0f0468c918b23fb07a40a148758ac605748f68049062e365c1688cc3019a47446a5878500d600cc0c08cfc8ac7474c1d391ed00920c5c6cb82d1198603348e88d4b061e361c8f28563082208f419c81cd1aea33f48c880330fbe1d943c2806b02c221d22b1d1d10ac547ee0e191c0a3a747448d28d4aa3a3474c8f68049061e361c8f983391aea094405a83171b2e472c206841723a1472e8f68049062e365c1878d8704a20e9c8e58874a3f30d2c8a882a2a3ef22ac3ef51f3882a0f2420851eda3da02b48fb51ed99c601248f5842d1a9603143a7874d23da0c9c8fb8207040607fc6e48d191a6606cc8fc816323e547e644891a323b147de02491eb23eb0cbc8f851f3859e330a8f8c427082147be45687c2a3db338c02491eb085a352c06291a3065e0be418482f71ac2009c015803b23aa34cc0d980830f1e1d943e091ed082202ec103820309e2372468c8dbf01ea17440cf51ed8092109c8f5c74f0e9a0c94194807b066a479a8f2c0490e9e1d3405180a7015210441b491e5064a47a619491e784b20bda8f2c093009144de8aa84fb09ee36dc6d68dc50a2a110425891e11b9214c42f885f50bee160c89b51e3915620d28f0c51503da02843cc879d0eca1db442688390a92177424951df915a1e6a8eec19f0f861da48ebc79b014110b60fc832f085a1042424c7c7110e21228e0c0790351463e8c781b300ee338a024d1ab1b0e012400c801b00b6029405980b5081e330c20891c71a66109c6a5918f23ae365a024d1ab1b0e47048e38d4b0092365c213840d074e) (ReplayFast.packedGroup 6 0x1024190818f03261c4438c868100921dc43a584df0dfe253436c8bdb1ade36c46e182510a460b5490f91d1033231924a6c09914f1137e3a7874d02fa0b842048321031e064c38887190d0201243b884f724e2137c6b6825124361f843b487ed05ce36f463282d5033232ec06691d089bf1a8c2e78c608813064c38887190d022b9a0c7c17d03261c4438c868104064684024877123d6063c2049299199e3324665921b01a207848d744098a464a6466c418f89be080c3b880490812063c28c85250a4636c48968db28813468406080d5019a031c66e8ca302e2183489e418fa3d605f40c987110e321a0410191a10ee2102405480ab08222b9c11d82fd0be2063a204d1eb02fa137c0c987110e321a0410191a10ee201243a6874b08121bfc93e8ae705fa33646648cdd0db212d453c81711945102610191a1225a4a640c7cccf1992337c949921a82fb064c38887190d02080c8d080490ee205f49468d631a4235f46588523019a063c6688031233e12d42598d811af613cc6bf926301ce44b420492951b0617444a6526399a234848d38d388813080c8d0805d0e9e05e43068245047e10248e781daa34f07840d98c63814202145ecc79911561e3a0c7c17d251a32c46be928f096a12cc6c085011af505f6101928b09be064c38887190d02080c8d080490ee21d3c3a6874b1ac634846be852302fa038c0b8818f14f21bec16a83211a9e092c15287df0eca1fec5668cd1018e0c041a74acd80ee011404d418f8e9e1d346c282d50642353c12582a50fc61db43ce8bdb14f6063c0cb80a1068e2b3253ccc6317b2065c53c417180ba1d3c3ba807502ea05c40eb47758e9e011402381da82fb01246be852309be064c38887190d0201743b8874d0e961bfc6c080d50db2318c5ec8c3124f612c40548d7b02fa498a26fc1930e221c643408203234201243b8874f0e9a1d2c25784df23d646ac3ba8cd11ac634846be80c70a46467c65884db0dfe360436c8c6317b2065c53c91a703b1467e018922500de0a943c2800b0eca20d424a47758406468426f91eb095e064c38887190d0201243b887752502467c94cc2fd15cd467e6678cd91946486c29192248eeb03340638ca300e6467a26fc4af03261c4438c8681040646843b8804909be4a3c3ba921f24f91dd627b92710eea03440668cab195232ec42d86a318c149c628f85231b5d1dd63ba8d6b1a5236bc90d86a30fc62f5c630876d03324a423bad29924361f9c9128775197620ec93852999a3e35b4351844717ae318424a8199252f20f43bcc0a10ef21e8a912c7df0fce1d943ba878510764892947c193251a1c4438c86810406468402487711ac635f46588523019a4a3c27b8d7f088e125441a883b0eca1dd43c287e700de000c152529584064684690805d082a02fc1d3852b054e360c949c7e303da1db4948c79d01414a3e3a6874b0dfe4a22946c20325170cd48de5289a43e34846be8d811962148c36c8c6317b20664943c0a10f321e743b2876d0f0a20e4912d22500dd137e0c987110e321a0402487710e9a1d2c26d86ff09be3262942c89b107149ee10191a10822105420b83a706a61fec3b287990fbe0284153927aa5070c3c17944df8db2137c6e15281895e136c93ec7110e321a043a6874b0dfe49e493e921b0fbe1f8c3b2876d0ff61e7493f86d91b6234b46e0852303da028293fcc9317b20b8c1a7527d9ade347c6b885190db207b46498bd901420b8c3d0922d069d49e693c85190db2324c6318bd905c60d3c3fd87650f321f7c050921b24f7066468f52799ade36c490d85230fce1dd441d84950932111c2c18db90a6217d293bc2a524eb092417b5273a34e351a8cfc0d1233e486c8d38d36a4370944152519f81aa034404f87e70eea20ec8cf91a71a81467e25784950882136c6a2913b1b511dc68cf877124ca486a268c6551b2a13446c65271888e1252935cd8d249b1954223849aa43732cc06591a71a75469635185d109d91dc68cf80c1013a49340c98d651a12486c9358d7704a2499465980cb1a7647ec8d28d23054603d43f287710f66050c0ae816119e210a4937c1cd0479499616e8d94a437467c04e804924c2486a929c4470b1a126a8cfc04924c2467c0ef8203243707e4929519fa49a01dc0c98d65009249ac6bb91f3017a467c90d9264a33f09448d08d23233e0a9432a8d8d22aa363c35185a51b2649b62e88c6aa33f468469192610fc61db43ce80a1233e07b469d92551b2549ae19a91f2a4d3195424a5267804e0bda932d26101421e743b687e324b24694929cd9505a60b749295259854646441248d77066a0bda8d2c3a72349486e03b919f2436495e8fd8d3aa49b012493081931aca47ac66991ab1aee4934206926524ce49640508415015e02f48cf8d3b24ae342490d81f12382364c11c85f0a4af09448d092691a4636340f686551b260a9489692571b21467e0f081e31a46467c6845269a342348c0f68d930b4b16942fa526784a21e6c3ce87690eda1fb43f182a50caa36546c691551b1e1a8c17482ff05a63542932d24d081a334c06284291a75498e0258074a49b064c6b291eb235635dc1288cd3009249841d382a30fc61db43ce924d24b3077c0fc80a1018a34ea926d2591b2235948f591ab1aee09441d382a30fc61db43ce8cd324c2493405080c1018a))) (q (ReplayFast.packedGroup 6 0x78c6de80d10ca645542918db4a4c7455495151d385aa05d4024819323a635b46828d3722aa498c2918d6aa3a71dc416e924705a60b540ba804923a60bec6818d59258245540f18d570a46194a923c0d1019a32aa16ac7712536034406682d508524ae216ad29b05aa491c12880490d461dc420683a723221f843b487ed05d20d0c60b529b8092491c351929b05aa147c3b8865303be078c0f491d305f60bf496092c305a634748fd8ccca58733848fd8d30a58335241698d34a3a7094417487eb0fda1d943b487fb0fc2474c1a552bf87ae0f34206465384a2474405082fb0f3a1db43f1921b2322194c1d383a9081a0f641e88b39193e4af61ca92bba3021d02923d29b0092147c95d91ab248e34e495e8cb105ba361295ec1e324224af2923c0490ee205d428f82d525364aec96092bf2356491c0fc91c7085202a405e840d074e0f3411e81af258647ec668830125794b0e90c8d2101421e6c3ce87690eda1f0c3d8819f029a17442c185f51b054b068d580c101a2035406680c71a7236046588cd103f210a402d8187008a01d42aa8244a57f46ac96081e324324afc69c52c1a3a2092c95ed2bd1a9d4afe8d581ff081e03fc67791c1035e10a48fd840d19a20e9c01c80830f1e1e443b287690fbe1ff4153834f0d722ba295dc74f0e9a4aec19092bd85a6361295dd1eb00ee0be494d82d50092147c3b8833505ee471c013824923aa4ad48e880d1019a4ae665592b785ba352295ac1e303d2346a94dc2d50092147c0ba87712536341c03d833505e60bdc8e382f9004e092468091d501a233fc0f091d0a5371d3c3a682e10d46345c1698d0306424a6a959d23d069d4ac60d7819ea55f0bec66652ad806601aa16ac04903261dc40ba82d51ac61a8c3a7874d1ae60b4c1908d4d25370bec574528b9ae6498e0f182dd05a632bc9088d4c85ab341428f807b066a0bcc17b8027050247546a68d1f03d2471c69b9211195e0b746b9417584064a2c0ba417d9ada19546d7417582fa080c8d080490ee2064c3a6874b02ea4a6c94f82d51ada45546b58523254a0bac35c92630dfe13dc2798ccf1ad20bf401e834f255748fc04352a9915a1e42931cc6d17c20b8c0cc919ba3360d3a175c1930ee24a940248d7324c60baa952c0d5018e35bc27b8cce85d701240c991551ad6148c3b8874d0e964a941a787fb0eca0bac5678c6723d64a9e27b86fea54b0bec1698d4ca4c71b646b784f723d6333c17e8ae885ab01240c98203234205f494d929f02ea1dc416a915524c60d366de82fb05a6356216ac0490caa09443b88daf05aa4a6417487eb0fda1d943b487fb0fc246441d3840d082e0d341a586d9018e4a8e6d884f719b14a6602486550ee21afc35c92a309ee47ac66c8ad3155e031c94c52a38ee21d343a586ff1b6231b45f080d5253306648e842d5809219546da87710e9a1d2c17d82fd1aae336416a84f70dfe36c490f85190db24a641718be0a53309446338bdd253206643b280a10ff61e741a9876d082e1f8c20692a1874e464294fcd1f1a5619548aa8d28a53705d410191a10ee2064c02486a32536347c698929f05f60b4c68e529f84064684698825105d21fac3f687650ed21fec3f09191074e103420b834b019a0b74654529d81a2035469b912d1add0bae3cc87eb05d20bac12681991a9a028416a80cd195d4a6e02481750d46173c63552998f321fac050819905d94a566d8894d1b814a3e66c894d19bd49b6351926c82eb080c8d0817d00921dc40c98d631a4219546be9155129a05d46bf8d830a3e07b42e880a10f321e6c3ce87650ed21db43fd88450fc64a3c15183a7081a105c1a992938d7231aa947c6551afa45546bf851f24f54a3606e818f809e026a0bec203234201243b8819302fa45544a6818f251a358c6c18d211afe14940ba8203129a360c0f6928f014246743ce84170eda10343f183a7054d05d602e80c101a2035406680c71a723604658817519a14a3e101894d1b0617440f691a105f24a3c05080c101aa03340638d811962334456684cb02e14a3e3cd879d0ed21db442287e3054a49ee00584e8831f080c0be894d234201243b88193031e498c35192811a3e49ec6b8528184a2486c93ec2e90fc222b43f6527b8092064c3b8817d0406063c93186a305c21d3c3a687190e2217446308acf0cf20b4c1905263840625348aa91a100ba34ac6b68dbb03da094429291d10182034406a80cd018e350c6dc8cbb19b605d60ba8a79808a132c03a418f929a45548d082fb031e0d1c53c8d2b1ada36ec0f6921b0a4a46ba91ad2350fc529e628f86a314f21db43f1921b1a9a0b4c6b94a79910a1b1a0c7c94d2342063c28f86a30d8222143b687e314f2486c6b84a798e9a1d2c93186fb0d1a29e4630526398ce29e690d85d11a3d063e17e82fb05f225348aa91a119b634ac6b68d591b76486c027852503da1f843f187690eda1f0c3ce888501421b0406a82e3031e36e24a6c5350b49063e03b9155234234ac06e8529013616940d78dbb0a4a07b4050819d01a203bc6a1921519ed05f60c987190e221a040be818f17b60b8c64a44df9a3a10261698d30831f063c0be81930e221c643408203234201243b8874d0e96102468f825124361f7c3f087650ed21fec3f682e90d4634ac27b86ff1a5a035436c927e88131d3c3a6817d05c2) (q (ReplayFast.packedGroup 6 0x58c0a187ad0f6622ac44387850f3e0284290851d0a2e4b0c6954afb87920f4457d52e5a5c24b8e0ff91f2a5c30cf41978174a42b036490a52df82c6058467491fb19894b7619e852d0dca1b4296dc7a7115a1e1a8bdc37b07ca45ec40c52d99a421a8c6955131a26232a296bc0f505a94b5638c87110daa1b44346867ca5a714b405f4a79888e00321aac3410e961d3453c8175067a471c8de91f30176077c10386d50da21b5c34687030a7a4b4c16482b30ce6491c206841706aa1ffc44d8789248e4b546a38d410a42466a96ad19b1b8e148428e8cb9258636ba969c7190e2234dc6b8867d01a245548cd851d1ad94b46290851d05d546f610191bca59b035c56651ed81fe475247fc0a7015a23fa53cd2bf14f147460688cca94f34b3402d91ed25920cf48e3829f23561c6438891f323a20b7405380bb018e035406886d51996351453c867ca59f33ac0af8d02a59b47b4964833d238e46ac92391d0879710541e58410a3a30cf414f87190e2247cc05d82070daa1b4436b868d0cfa120c8e8919b258214746c152cb8d9e1b5436b851106a1474619e825123a2144436a86d10c9e1b5c8a9921aa3db4b2419e91eca5930d040ba52b5a56a33fc0f08d00a55f077c69c81e103c634848d08d0699af335c9578cd0a58745549318d0f0062058c03552c19afe45546be52b980f60cd417982f705f209248e852a5882e0d4a951d263253700c4042529981424a2e91a9190a4ff226c3f152199a0e33bc658921782c2050a8e9c0cd018e328a66bc30105fa353a64bc7d315cf226c3c447719976455465c476d8d4635b234fc51f0a460bae6b691551ad50b560509237029905d60c980490ee205d416a82eb1ada3414952807d22aa35ac291869f081a0e9c5738d3703f2471c05e84f10052475468f81e901ea02843ce876d0f620534649c5830b1a17d46b84ae78a464a2a34fc2eb03260b546b6804902ea45546b585231a0a10a49458d368ca7035405042eb85d60b54024877103261d343a587190e22194c16986fb0cf236f416991550eca1a7c57391eb09ee221464c4c3191622062442c6d91b851a7e8aa87650d3e2f6c1718d848ecb19546da465385d60b543b8819300921d343a587190e22194c37d86791abe1d343a78dbd0d3e0c843b286b91b0a0bec573476595d60bec6c2469f80fa0cd417b802b09e202ec8f94653a57e0bac16a817500921dc416e865322aa34446ac8cbb0496033401a869f110a30c41a7834b0d72105c15287df0eca1e1403581631a8607e492e4c318ff61ffc3b2876d0fbe1e24151806b074e058c20684291a8522160668db90a321b641a787fb0ffe1d943b687990fbe1e24151806b0272028234fc2f905f646ac6bf465385ba0b540ba80490ee2064c3a6874b0e321c443408653110a35646ab8cad1926148c32a8cd70dfe356c36c84b51862489434b869f054a0a9c6438c9704aa0eb488f4cd7995a355c27b84f3199a35548cf488580921dc40ba82d50ca64afc0c9824b110a32ec0be92711b5e033401a82a50fbe48943b284b50f0a36e403581631a8607e4214925c910b092c024877102ea0b543298193257e0bac3a6874b00fa221432a86b91972335c37f853d0a4e498c278830100524a648ea929e99af1d3c3a689f502c635048e38335064235f417d8aea910b1dc4649807d0496064c38887190d024afc3a682a50fbe1d943c28885197200d4035816302c2350467a81f9238e10a405480bd047a091427881cd0c1a114c2874c93819a031c90f84f71945221602485230fbe1d943fd878f0ee2221464984f709e6328c65b8301007a021a649c0490ee21d343a586ff197a1b641a7927f05f246ac65848858fbe1d943c7878500fa00d4912806b096a12cc0b188851a8a36a48e38453017a13c2442c4f709e6335c3b4c301010d194e6888d03194e343c12580cd0a4619541529225096a12cc68984f31a190bae16a817500921dc40c9929b110a0bac6828d111a2e45541698d0f1a06195417d928085d7064c3b8817505aa4a6c442840d074e486403e86531ae6474c8e380bd09e200a417591d51a3d194e0c987110e3201243b882d5253610341d38175110a48648aa868105c209448c887e10ed21fb417482fb05fa324c8e982dd05a607e46668d57195a47ec29180cd242e194a649c74d0e961bec60b83451b6a195464952199ada09448c887e10ed21fb41a682e8910b012495c88851afe35b403d833505e60bdc8e3841105f209246a181df040e03449514885881a0e9c02487190e2201f48aa8681258202f419a84f11ac635f401485230caa475460882a724321f8c3b6879d110a02841a486c0a583455403e871b0e22104405d820709e2169c01582f72582358a95ccd111a0e01f419a82f7082200ac05d84f0a5370b540ba929b25723444683807d25914ae694d82d502ea1dc40c980490e321c4495c807d22aa1a049618d6325930cd417b802b09e20f24963c0bb08294b0e8aa807d257e0f2421492c3017a0cd42788d7d1a7210fc291865501a2078c5c989ef027a4b1694b849aa587455403e871b0e22105405d820709e2169c01582f7258335f46c186550b1a312295ccd7f1ada01ec19a82f305ee471c17c82491a860f2406881e3082a081c951d1d10a4a36ea94dc2d502ea1dc40c980490852474c6b98d171a92) (ReplayFast.packedGroup 6 0x47ec1948bdf16722e6c1bd92f28f6f23ec3a7871d0e221d341e182af24120af41908ae88aa723ec3a7871d0e221d34574840907860abc97643ffa2a634942a983ff0813105c97c8bde87ff0afc57492e31a461d3c3a683ff1a4225cc1908d1f05a2094465482e9019a1fac8a7834a87ff1d2c3a792e322a634942a98971087a082c1eb83d10812348c15f82e106660cdc68f8d3317be2ce44f98b9b06f60ffc1d583e9245e206469688b1225a1edc6978525233a03340b54553881202e405492e31a46454c69282bf074e0abc68f83c9079e0f141e6855305c224cc9728d1a926709144998bdea2331b645ee49339672327c1bd83e9103222c444e91190b52313a2a9cd2104a249f48c84409a2a6349497182bf0e9e1d2c9158d1f0aa6102421e83c9126548ae47d920912e71d3c3a68ae924560c824b8d2f9174d102615f92e311f60a7c2a983c907ae102247dc74f0e9a01ec03b832511f524ce0fb8cff07562e6a204cb9b25c6454c69282bf0e9e1d341d58ae912e233fc0aa802705ee1024190455397be4bec68d930122a64bf402e8d1f25c6348c69282bf25f20f3449980c1019a0354063823d048a32a46968cc902e201dc2a94933a5f20e9c49983fb12e64c0c3f387df10c622ac3d087fb069e1b5c0508511017e1b440738d330a3234b2499c93306961ffc982c89b0fc64c0e8c882a324ea3482980d15325fa4bec0fb8d1aa5fb347c692871d0e2233fc1e183ab25f22d2a97dd2e31a46454c69292e58832305a8a9d2e3057e4b840ba92e51a464bec68f92fd081a10443c083a7017607e432786d11a360a9c36b80d122a54bf697182bf25ca348c97d8175082e4bf297fc7e305454bf697091f3238e02ec0ef82071a364b5469780d122aa34ac28e919ca5f70d548f5807725c21d3c3a692eda4120af419052e3857e4bec97092e325d94bee9768bdf0e3a1c448d082c307864bd497c836315d14be65cd83f9182d4bd616c8da2a2e745cc40c52f18cf219f429b86d0a5db0b6469842bf857e2f7a57dc26b25e120968c0839487bb226c3c4806a8707156c37f43818dae1b3a15fc2bf25c20be48d591f3257e471c8de81ff1a3633fc69092ed1952058c4f942bf87ba0e0c1c088191162209415f8d89059a354c20e8afa857f0f741c18d252342342c17c92eb1af20e0440c88b1100e0bec17e8cd525ce33cc07682bf133b0dec1ca43dd87060e0440c88b1100e0dfc4ce83dca5b70af41618d5305f636224cec3a7133a0be49758d792342342c96d82fb05fe362466a82d7196a4bd40ef820103ea368469e92110a3a148428b92f7a4c6367297ac0db2342342c03c81ad23f6006c0148d3d03c6484428880bf09e20cc4977cd9d0a3e3692975c07925dd4b6e03c82f91aa60e5416882cd196a362496d8cd505fa35e412c82f4a5b7033497491a11a164b9c67980ed02c24ab496d92ea933b4b841f3c1ff08290f761bf83a707060e0440c88b1100e0be469291ab25c2103420a8d21040607e467f8d1b257e0f4421392ed1a4632a417d8163072a26721c1c2f907ba0e0c1d3837f07f225cc4b88c1707ce348417a82f3004e097c05c8d1f07560f5c0aa8cfe87cf25cc17c91a125e60f4459c83e725df0bd41798027162b02e420743e78e321d346838d4f075609d46b18c8d0596191a1c1c3dd07ee0be44b983e72342348458a824905e90e061c183f707ba0fa41c0837f162a46841f34b1585f21d2c3a68d2100f60bd4179802b04b2097c05e832b066e13c468e8d1f1a4634cc69583010546147c66487e710c6212c27584431a4e140469686ff0db232721eec3dd25de4bd257dc7190e9a0b643238b1516b62e3413a8afa962b0f241e28b1504ea302a97ac3f70e321d345cd83e725ea347417d8d2305b20f1459c864704ea323297ac74b0e9a0b4c16683c9079a348c60b82fd068a10646648c9d1a36036438181f70ab60912977c3dd07ee0be43a787190e961d341d383f912e2305c97782bd05a60b341e883d71a3e348c21e83ab05fa33fc66481f702aa013c013918d05394bbe38c874d1a3a0f4417d8b391a4609d464682d90c8d0f761ee83f70e9e1c643a5874d25de0fe460b92f307a22ce497a81f5087a0b643238c8d04ea357a97ac3d713e60f4459c91a100f21d3c38c874b0e9a06b407f92f5087a0b643238c8d04ea4b3c69a52f585c210d48fd8cd719a60bfc6a852f384d60f641e88c9f16724bc61ca8811105a22a488b52efa3420fdc1f352c383ea47ea1f3c71d0e321c443a68b9b07860f3c1e282bd05960acc64f8b390c8e32543938c8d04ea185c88f438387ca0f9c1c1837f06f60afe96182bf25ca32a4976c2d705a2348c17d8d1c857f0be46928cb52342342c9768cd501ae2b3497381c319e634f40af91a11a16035c56681c31a7a078c9738cf302861eb43d988ab110e1e943f292eb232200fc6b382bf1aa54bb617f82fd1aa60b3c6c452c3a586349403c91a11a164bbc69e81f5035a47ec07f8cd519e6030c0b092eca5df468468580cb02c64bb28d0c1fd23414bb697482f900d61e143c388ab115a1f7c3d391911ace4bac66a82ff05fa354c15d8d88a5d701e49738cf3023206bc0d481ab014e004c04d52e780f24b9a974c079006200cc66a8cf325cf03fc0e381aaa5874b849728afb0822077c101820703f233fc6978d1b0196)))) (q (q (ReplayFast.packedGroup 6 0x36cc6e4936f8ce61b5212bc25725854db620c919ca587052c9b592d1268a07d469b816325864d1a9b5c0310066333c9738cec84af02ec05c825726d3149429088910daa19cc97d8db484af095c41c889b0f3a07d40ef80630142032c9239367858634ea9b0c6a3229e352a6aac41906a5095e9a2825726c20af405d80ad00c635648aa84f11aae10fc229858d1aaa124a9b2d319057a353a902c0bb017202cc0568d9d22aa13c46cd802b087e163490282b8a6c34d140fa81df24220b2c6a44257a6324d140c682bf03ea077c12b86a31a720af49088d4e84af0e9c9a2936104ae193c92993630ce60af46ab5363857a358212bc0bb017202cc15c86d504ae35829b0d34503ea077c05d80b926c21b5432792530ce648446a05361a422352a9afc0bb017202cc056915509e2343c015843f08a60ae4686864f26bb12cc24a533b8bfa153a97dc0bb0172199c36a414b83ea08048d081df2676052c6808d1501964d04050879d11361f8c93ac0b9015a464415192751a0d052e0fa806302964bec9adc0cb248e34ea97dd33b03ea08048d081df015a46fc976816319d2351c07f81ab035e4d643f3886325f54d6605c80ad23220a8c9a9d2751a7146fe92188630fce0a8c0038003237d052e99d81f50402077c05c80ad26a6052c6a381632486218c3f3919105464d5e93a8d82a4871e343da9242a6a74cec0fa81df0172032c0618ccb25ce4c946748d3902c203b48c891c30285052e99d81df017602e40a588870f3e1f94153864f01421b5414fc5251121052e99d91a103fe1c74388829f0786063415f81f503be02ec05c935302964d5c1b386d1173a352c35c9113246b48d41535357969e4bac55082e31a714d566a593510da14d4e99d91a103fe1c74388829f07862dfa9a8cd490dce352a9a7cd4322aa35020a5c7d50f66077c05681630286052c07585dd035606bc111534d814210143cf888710414d2669c83091a694cfe0ef80ad02c6050c11080eb267d4cee99d9345a342080468a934103ea340406581df015a02843cc88ab0f1e4d14663803126924bb467280ff035606bc042534b9a26453c68c5349a3424d146638031040234549a081f51a02032c9a3c1df241d476e8ed8798a68b46841008d15268207d468080cb03be02843cc88ab0f0a4b9c672803302ca01aa9a1d325198d4d0628e85211a224554687533b83ea07fc1d592e91a7a032c0b1806b0f0a1e1c45588ad0f321eb43c8933aa67f06bc0d5533b83fe07d469e8163019608046d081df267633cc07681450b1a366c8aa8d9d267b1474050533b83fe07d469e80cb040236840ef80ad01fe06ac0d780a10a3a145c29092a31b394ce66c483ab1a114cde0f191c10e9e01e40d680ff0416077406d80eb035e09440a187ad0f6622ac44387cf0f3e1f9411180a1055217dc03c81ad0036144435f80bf0be20cc44488dc8a66b03d40f483df0756067498792390f89477e00680a123be1d9a999c7a105ce1fce43187f2a66335446bb91e780f6479a1dcc3b923fd4cbe6778d8301fa4cba996d32d1a650c2612c8308a65f017410285a102ad4cb61ef8d86a657096419253298656358a993c82310794c9603b830b05e54c8e288869f1aea0cc4990c6e70da14c7e5ec80a0a26715248998798a63b0cc437c52c38196030c69b92c3199d4c6e6bb83df1b114c6603d8332a62f4b8c211430980f60c2417a52ed82c24bb298acc9704414bc638c871125e14c4e061931299d7032c0618d3b1a6a0c5c6654cc5806200cc6758cc5062e33c2989c08300da4c465738792a61f03d40a1530d83fe4c2e1978410a613454c0505307881e03fc0ee53018e9e1d34194832725fb0cac17b52fb8f421e5c05085170a3a14849518d42a5f314046e0481b915e206a979c0cb03c608840a192390fa506a63a780790352103c07f81dd00fe468496f8ce525db059468052e590c61e5a18bc07701b60c5c0c752e3914220a23bcc77910a10cce12f833305ed4ace2598d26a4fb1fcc006922b90c61dca8cbc4b522df02848cb806ca2a7221c3cf514f8dd61b4240cd16f1031228645188a091f71e8405047eb9a4a4684685455382be0e5a1ffc37b072d0afe15f92e322a623ec1ff91a10aa6362468587eb1a7a078c8a780b9017608046d0922b1af20bdc015825909e2354c6ce851d242225ce4b98cb4a45703449158da50da21b5436b864f23364a042908d670ce6366a915c5252565453e8d085531a161fac69e81e31b1223ec3a781ad0352006c01480ff03ba453c6bc922b24fa369495985110a3e13c46ce52b381a202843cd88ad1b461fb416582e904a2359a93ecd3d1a161c443a5871b245e14b429c85371b3e36843098d9b0b4e17f42c68c3aa45f1d2c3a680bf0da21b5406e868d0e0548ae6c48d7901a202f4915833b1ace4a04128864f05d21b343f686d7256548ae19f92098596368a8a7c09925d525ce16e8da28fd723ec2a991a11a1636240fa81ad035247ec013802901fe06bc66a8cf3018e00e404187910f1e22b4455879b0ffa1fac4b982f7017a0cdc278834f1b4a367436c851f1b3e028489681f11b4125ce6bc82e904a209346b382bd1aa524ce6c4874f0e96105c21e81f5035a06a48fd80ff035e335467980c7007249023dbc2f71af1154e8d0874f0e961d342a987b715d225c421e83d103ea) (q (ReplayFast.packedGroup 6 0x45542d38bba8d3f095c69b81fb1ae202e4968814b1a3e077c05d80ad05ee0bcc01582f909e235b42e88bfd086a3594066919c84af1a7c400920322d21a7c12b82071ae24b440a58d1f02c6032c0ef923b261d23fe3cf80a090031a7c103916904ae02ec05c81750daa1b446b98d71041604d4388874b0e364b74332868b1ade184c6b585a70bfa163425a8c1c84af081c0b180cb04ae4d8447f87d30faa226c44387890f621f8c3cf880100d6058c0ef8001028a160c0b180cb017602e40598071095e47349988d932436163432784ab1b1947360188003005e032c0ef80bb01724c8c1a980a1054a06bc36b86bd0da2473247fc257040e058c06581df044e08840d788ff0f5a1ecc45588870f0a1fec3cf87e500d600bc0018031006e4c8c6c985fd25f14c8e0ef80bb014e02e4056834b06a6028415282f90dae1af404d86d119c54be66698d8b0a02364247fc1df0196058c11081af044e4d8412b820702964dd407a81b311fe05143ff88032646226c4318cdf0f121e840358071014200dc29f92f91b554dd668e8d2f2646051407580ed19ce014c1d1818502654d8612b81630196052c0ef80b9015a4d143c287891156226c3d687d30ffe089c11088ff1a460d2c17c82fb05e6348247fc1af040e077c07a81b1036605149918d9319be33ec1a582f911fd4c8e2ee92bf13b5095e90182568d3f077c34f82b90d3e082c09a814b041245a40b180cb03be02e468f8d6701ea4c3c9b092f30f62333c0d781b1113633b440f88ff26f6358c4d9c3df08011a7e1058135029608248b48163019602e49918d1f1ace4d846679375035e06c467688ff26f6358c1ef937f0d3e06144d9537f8296347c6b38d6307be1d3c3a5843d17514dee17c9325061e35946a68035069601ac9bccae70ffd4dd69b08ccf0296347c8b481630196077c05c80ad04424d6c3ea83df110e358c40082f3264a0be41a58d64a6c3052c68f916902c6032c0ef80b9015a06cc110935b0faa0f7c4438d630f2a0bcc17c803101051a7e0ef80bb01724c9418b8d631a9a0f7c126935b036233b447f82f906d60b9c36887ed1aea22b434f91d6a6b703d49ad819ca647082c0a581630196077c05d80b30e9e1d2c1d58d250f6e03d499181af26c2088421e87d30faa226c443876b0f121ec43cf81450142160c9ba806d001a12bc244843f094a366a9bac035059a354a991c3ab0f6e032c09a81df014e02b49b893751b3e4de40178031006a00dc66a8d531b32026c18b82f909f64ce46ce8513233945a60b180cb03be105c99183a7081a45a41d593710f6e4dd46cf9379006200dc66a8d9909f63674289920700e14de60a58d2501ea058c06581df017602cc056806d0f0a22ac3b187ad001a051421f858309e2367422184471b32366c26184a4a6eb4dc40a58d2501ea082c09a820902c6032c0ef80bb015a4d9c036878511561d8c3d6800d028a10fc2c184f10bd636742fb9374a6cf00c401b936719a94dd60a58d250196077c03687850f1222ac44d87630fa60034111844326f636623dbc0b9015a092412887b6a6e3082c09a814b04124dd46cf93791b3212cc6cd859d26e14dd625a937526fb16746cd53798296349407a820b026a08240b180cb03be4de40a287ad11561e3c9bd8501253633529bdc1b30a0233529bcc58326e3180c2f5536182960e9c20683ab1a4a03d410581350412058c06581df035e4dc411187d311361e243d89361028a160c2f5937526ef180c6cf5375895e02ec05984b5096e366c6cc845109494dc63a7820b029607641d3840d0756349407a81350412058c0ef85f70bd6160c0a287ad11561e149b0859d1b3612cc25a8d990a02367a9b3c5011b314d860b180cb00e14d6e3e287c3113622b43d887d1028a088c9a3c5830bee17aa8b4c41726460e9c20681630416052c3a78d6707f226fc8b4814b1a3e290c0d8818519d94c8e0b180cb026a052c0ef82571a3e4c3c3d988870f3e4c8c0505345806a01aa961c03125854c8e05d80b90e3a1c64388869f25a235d46b886d5040e0f0c6b38b7f083210242728d651ada4c8c8aa867c8573058c15c52ed8c9e1b52961c1b30105492e6c383091ac10ae606591be84af058c06581df237d052e100814b04ae4b0c6b84257817602e415c93692632095c9a281f503be4bb469c80cb02c602843ce9347113600049255347a68a07d498c8d3902c6032c8ed52eda68a07d48d081df015a4d6c9a392ed02c64dcc674803101fe02840d58799035e22ac3c7808305fa4d9a9a3d35b04ae4d140ef9347000248ca9adc1f500c6032c92380c326c234ea9a3c1f500c64dc49ad9346a6e3077c9b89361241d4dce66592e719d14d860c682bf03ea02ec05c80cb019e351466584f726c2350a9b8c1df0186483a99fd31f01050ae612b934503ea08040ff81df1b42351c06582b901421e643ce88ab11361f3c3d8933f08320b0c6c942b9a63208046c1934503ea351c0b180bb017202b49b88dbb22aa13c46d9802908a6145429181ab1b5637046e481af006e12cc27b86d119be1bac98982fd1b25095e9a2814b03ea08040ef80bb017202cc05683a704ae35c46a393190196058c6c182bd1aba00d4126921100d61e1445588350ec64dc46dd915509e236cc015843f08a60ae40068dab0c9e04fc2598496a6e302ec05c851b0a3e) (ReplayFast.packedGroup 6 0x33406193431a1125c605d80b30c9e19546878d17099a129a40fc065031e345405d80b91a0a4d0412b81df103d20be8d782a4880301940c78d152682341412b81df017602e42008d19103f1b54368864f054a1f9c43187a10142177e06680cf1a121bac689440180ca34140c78d152682052c67f840124da344220dc4ef001206d40cf4401817602b48aa84f11a1e10fc22986551a1a00dc2598495106a22ac417846a862f02ec05c9320831f019410282071a1607ec680818f08323424117c2d91a2d063e03282051a0a095c0a58cff040e342c0fd8d0101961c7438883c303be02ec05c818f054a193c18b86d51a12346432a8d0f22aa344428f80a10f321e6c45588ad0f1e1fb41178d0707be1a8c176431784ae34040658d0b03be1d3c3a58341087a25c48a88d190d7e494212bc0b9015a092412882f71a0d063e0328205040e342c0a58cff1a0a07ec68080cb031e1c7438883c303be02ec05c874f0e961f9c3ef886311561e843fd8257267210f41a989710dae444c3688d1884af0814032814b19fe081c68581df0fce218c3f1889b103e1e5c1178d0707be100a117c14b040a33fc0fd8d01019602e405682f3264a0be49618cc6831f077c05d80b9015a49d43f387df0fc6218c455889b0f421fec40f80a108020f7c68382f705e600ac17c84f106963444684851f0a264d2a032c1df01721c74388813504ae08bc20d818f07ee0eac1e192f900ca177c061831703f630749ac8ccb0fc64c9444d8d39103e26ca18bc3f7026a052c10483ab017202b45a783df080a0a8c124824b05ee4cc46a78cd1062e08ac5af440583be10122efc3ab25f20fdc09a814b03be4d5410485df04961014151535583be0eac05d80b903f630749ac87e710c61e84050935510eb147c291934e80cb095c117841b031e0eac09a871d0e220fdc1e192f9068203349a98065183a21d46e44c1d87564be41fb874f0e9607ec21e8bfd183a2d6a43ac8751b064d361ef8b4e90eb077c05d80b9015a0bdc179802b05f213c48ce851f1b7501961d580cd26a64be40a581df017202b40328b4f10ea14949a6487590ea4cb417c82f2a6a702ec05c86d50da2193c36b8ceb99d60a9a97cc14b03be02e40569303080b1f8c44d881f08094b963738d308bbf02e45a783df266210d45af418f8296177c69282571a7a08bc3db81350e3a1c441e180b925fe4b9420d92f9031e4d4c6d29361267203348a85361817602e436886d5015a1c6438886e70cfa45546ce85d117462fdc1b382f315620b8c6bc53538f6e04d40ef852524a24bd499c53238d4635e2928c0cd01421e643ce88ab11361fec3f18353054a1ae460b418f8f6e077c05380b9015a08ac21a9339019a45446d28525233a0be41798d7924a20bec66a818f1aa5454605d80b90daa1b4432786d7054a33ae8a883528bbf02e412b92ff25ca106c117814b238e346c67580bb017202b42138d3b019a177c6a586d50da2193c36b83530ffe226c3f182a524364d4a982c2f71a71177e35b81748837095c0a580b90bbe4bfc20d8d25238e346a97fc1fb040e34f220dc0b9026a095c2ef92e5082e08bc38e871119d60f0c3db81df017602e4059841b1b3e033c28b80a10f321e6c3ce88ab115a226c3c288450fc60a9432786d51b4a19546cd91551b3a1744274843f000a113e25384af00dd106e69e92f9075a0ea43db80f5082e113c15287e710c620ec97f8d9d0a3a106a97fc0bb015a45542788d9b087e1634290849a889f02ec05c871b0c9e1b546d286551b46366c2f7818b0c1a1d2412083db089b04bc2c0441b83be1e843b980a1019a4d9c20d800d104e11342278899915e226438752f98f6e03d40ef82a30fce218c3da814d0b1a366c8aa8d9d0ba22dfa675c22f04ae02e48e3840d074e019607a92f91a86174428e81df017602cc03193590fce218c3d087730f6a1f24050930f029a067c92380cf00ca160c2c681af1a8a350467584c70496129421f800ca5f3077c05d80b9015a45542788d410056163417b814d236a34e2972cda12477471c6a345df845e095c09a814b03be02e4056874f0e3a1c443a683f707560f0c5bf84090bbe178460e82092476364c06691bf02c233ec5a783df032e360c51882f705e6073412c8328a4770b646e352038106473697287e6983b0eac0fd80f503be47346a08c1d1a8a180c2f58583029a1ecc44387e526b130760fd81df019e145460e51cd83f6077c8aa859d1a8617ac27286031a8a033c60ec0a10f3a226c3f193588bc334bc0fd8d1a8bbf10241d58b7f07ee04d40a585db0412177c0a581df017202b48e6858d0bc234a460e80a1260a1e728e6c5db026a052c0ef87110e362dcc2d391551a56147460e80a105aa1e74003916991364bfa60ed155029602ec05380b9019a030c0678d23199234b4992860d098e4b642b386eb1a65177e1fb81350296176c1048b7f03be1c4438d80f50ba22d3c0cb8a31045208b44d88b890bba177c5b982d50b4e033c034915516ce131c6dc422f84ae04d40a580bb017202b438e87110e36347c69b91c703f60f0c6b38d71045e20042e88d6d22aa13c46b585a70056163417b8d6307be2eea400cb7f0d3f0fe45e3422f84ae34dc0fd8d71017204d48e38d670e3a1c441e1814b1a3e1c6c34f8d6307be2d3c5d48bc7045e17444df8d6d027a))) (q (ReplayFast.packedGroup 6 0x36f28e5c20b0e9e1d2c1aa843d1abe46a620c8aba9abf019497d8da28f6f10641ef8aa28803019405d80b926d21b5c032931903be100415e80a123361e6445587fb1aaa35e417d8d52880301940ef91a9082e46640504203a63236120c7c0a10f3222ac3fd8d5506a6472c6d1406583be02ec05c818f00ca080c0fb84010da21b5c3db8d371ace35c496880cb01421e6445587fb1abe35546b24d5f8f6e100418b8d728f6f02ec05c84010daa193c03281f7031e02b43db8d5f1a8e032c9a4934b1b2610648a8824904a24d0a9a5c0bb01721b4436a87190e220c5c375867d1b8245542898dbaa693077c050879d11361f8c05c80ad105e486c9ab534385ee360a6afc0bb0172100436a864f00ca07dc0a581df015a357c68d80cb248a4c849a0c2f7049220ba990cd21260b094441752458a3a14849224d5f817602e420086d50c9e1b4403281f703be357c93a92f9105e1474290934ea5f303340678d3b0dd6351293ac0b9015a092412893049abf032c3db80bb0172100436a864f0da2077c6af824b105e145c97c83170dd6370a6afc0cb0f6e02ec05c84010da21b5c03281f7031e077c6af92f924ea028420c9199a3320d4a97cc0bb01721b54056851d0a424b0c20c91510492094417b92c0a58736543328d8ca4eb052c20092f900ca07dc35b80bb01721b4496181df0ef249d297ccd23062e34c2961d3511a7549d605d80b908021b4436b86d500ca07dc0c78d5f1b2a19943728d8d1b2217f4928c4b50a9d357e05d80b90da21b5438c87110e960c5c375867d1abe184c6e19155061217f46de8d850ba2493e1ef8bbc8f6f02ec05c84010daa193c03281f70406063c0ef8d3d0f6e3684065882f12e314742908d9d0bf745546cd441b86ce0bca200c40100ca07dc101818f0296077c05d80b9015a1d3c3a5841b1aea34cc6a58da51b92224405087990f3a22ac44d87850fae1f8c2fd8d8705ee0bcc015824904b20be42788d611b7e00d42e8882f054601bc13e864f074e12bc31888011b961d245fe86a106de10f22fdc14b1a66077c44880a10f3622b43f687c30176029c05683df04a20b9c17c918f033a068400480010ba236fc8aa84f11b6e114c8d38dad19c612cc27b91e11b89106e20080650406063c0a5841b1ae2368469785fb1b060f7c4b8851f0a4634369278dba92e317ec6c1825103be02ec05680a10f361e74456889b0fda20e417686a31b7645542788db3087e114c32a935d1b5517ee0ef80bb017202cc05682f70056092412c84f11aba36ec01a851f105e028432786550f3236cc455844e8837100403281f70406077c3a7874b0a4a17ec21e841b1a1a02843ce889b107225c49288d371ace35b493a8d64a54710645fe5251a4a21d2c3a7820303ee10f405c80ad0492092c3db82f7266234e46bf9275883217445fe52518a4a077c050879f110e217c3ce889b0fc61d2c3a7820303ee10f441782a30caa0e9c951927524a2350c2e88800a547193c29281df017602e405980ad1b3a366c6bc85d105ee00ac25685830bd149d6928841924da2002928c52517fa4944936c5d11b1d34363a5874f00ca080c0fb843d0a4a052c0ef80b9015a347c6928d1b1a46348420c82f70492494220dc74b0e9e019410181f70bf610f4292814b03be106c68f8d251a36348c128841924a117ee29284010296077c05d80ad0bf60afc68f8d0d1a424b6405086a322aa13c43ce929f1a5210fc229889b1a4e20e49ae4d0d8296077c05d80b9016602b417b9325005609246648031014220bc3cc864f0caa22ac694844f8f0a113a2fdc525080201940fb81df017202cc05680a10f321e743cf88ab1136221c3c288390fc6217c20d89710bf634dc6a18d392692174417b93450bd2009c9ac815d0b060e9c0ac45fb8a4a10040ef80a10f3a226c41c841b12e21e7c443885f0f3222ac3c2878f017202b42fd8d0d0ba235fc179932505f24b0c66d4d0d880201940fb81df0176029c05987190e2217a42f285830bee17f46868d7d1b02131c934c4ab0ace1bd433c4d0d829602e43a7932506120764532821703664d1466645fb8a4a10040ef80a10f3a226c41c841b12e21e7c443885f0e321c4424186811a1a35b42e885fb0bc9343629281df01421e7444d87e3017202b432a9277183b35fc2e88c6492e302ec05c80ad09c613c4015843f08a60bdc6bd8d63183a4b0220dc5250802077c050879d11361f8c41c879b115a21143e1879911561e3c03281f7040602ec05687190e22106c8aa84f10d0210fc4b884530a7a13dc6869269222633640d992a2a4d335a4667803703660212889c6552435343669b8d411a7e307632a935c92e302b405d8065040607dc29281df01421e6c45687c3108a106c278843f22aa1e7444d883912e234dc6a28d41096a49a24b8c18f00ca07dc3a58613040614940ef80a10f3622b43e188450f3e221c410841b22aa1e64455884d0f1e25c41ef840317b62f3410c85fd254619546b749719b3e366c2fe84b50a91106e29281df04ae25c46ce85d10d46106a4b8c3df0b962f1a12bc2571a79207e3518bc2880301940fb8203031e052c05c80cb019a030c0678d1b1a7a351c6a58d3b1996351499284f71a72095e6a183df0d4617445e14065831e01940ef80b9015a341468a82572682100468382f70056207c68c8971105e) (q (ReplayFast.packedGroup 6 0x7dc69f80f50bbe111c2e88dc90d4649f415d8d5ca39736846cf8cd50ba2472a69fd363198e13dc6894bb39b0633446c085d109ee35fa2efc71b04ae07ec38881f70906169c0fc818f019e03340329319017602e436885df1a7e49b497c86eb26362ecc6c952f99b3e37041ef8bb38b1a2eca936c18f019a02ec05c86d104ae07ec06192f90dd6334c6c984f724d94be60c7806525f6033c6e14d3f9aee1bac6c04257831e033406580651a7647940c780cb0186332c0678d4509ee350c12b84430a0234fa12bc18f0196030c66580cf1a8a13dc6a18065263234e497c8d4b0d46033469d8d3d04ae0f7c6a382051a0203d493e82bb1a6949f601a824d24fa0bb297cc18f019602ec05c92f90da14dee6db8d410f1214640d99262a6eb1784924537189d24b029b4d1551b3a4d9e35184eca31f352c6d2918f07be0be40d1800705cd4d963d180a0a6c734542e88d10a6c337242e8888ea6bf226c3b5535d9b3636848aa85d11b394d6e96085d11b054d5e3518d9ca6ab2f1c1ef8d071b0616342f4534f8176029c056874d0136005c02884f10a0d4d2e05093498f3222ac3c2806ea68734e40d88ceea65f12d40b0806ca5ff05840a252f382c605120c7c0650586063a5ddc71b0bb61c4424185a7178e2eec2e8858d1a214b6e032931902964ace15f92d91a65492635184eea40b17445324db5806e12cc0374d5f89e235fa6a4c8ab112321342a54673836628ca2f0c3df0012002c0d184e705d9063e0c78d9505960192160c58d1775063e03281df017602e4056874b0e9a0b0436a86d125f6193c33986d70e0614f42f0818f03ee07ec44880a10f3a226c41c8d491b8e345c929858d1b7a126c21f84f09a93052c032931903be02843cd88ad0f8634a46d98d7d1a1e0f7c07a81a32336174417e92631b5d22466da85211b8d063e160806525f6063c6a445e18582019497d818f1a920b0403292fb03f2368a160c18f0296019498c81df03260b042f080652632064c0c7814b0e9e1d2c44892051abe346c69c843d24270f7c5d452058a3e48126afc14b00ca4c640ef80a10f3e221c41081f70bc2100c6af8d0707be33fa6afc0652632077c050879f110e20842f084030f3222ac3fd87850e9e1d346af9365057a00d4190834b00d6335c0b0921519dd357e0ef83df057e0b8c8ce489180ca4c640ef8d4b1b0e07ec6e4889101421e6445587fb26c60bec1a545e180ca4c640c9818f0296077c05d80ad1abe17846998d4b265a07dc0fd8d191b9203d444880a10f361e74456889b0f8620e40d185d11b7e45542788db7087e114c2c68493096636b22f0c14b00ca063c0c993191abe077c05d80ad24264924351920501421e7444d883925b6346c2f08d2b03ee45542788cff1a5210fc229858d2566124a902c8750a4a481296dc3df178e063c03281df01421e6c3ce879f115a226c44387c31072208420383a725e607dc96d80f525ef17540ce52f3a6321d3c3a682bd1a6a0c8417d8aaea5b701949af8d10a493077c388871b1a72348492481f703f602846838d830f361e743cf80f5115a226c44387c30f62217c9388d7f258245542c685a7029a0fe45dd527181ea17440cf85d70bc9484e0ef82bf08120e9c9098d39249207dc0fd8d071b0603d416a858d18d61744960521387be2f7a902c52303f634328d4d1551b7546962e78bc29abf4c640ef82c1a5fe34f46928da51af236840fb89711a16028407a879b115a21148d281df12e202843ce889b107236749029155074e366c101c58d05a9063e03280bb0172063c3688193040610649044203831e019405d80b90da2064c3a5874f041610f410182c12632052c0ef874d2352357c6998d87265a1edc5d18ba7064a46748ca84e51b8a13dc6df4d5f83be357a8d4c1df1b4a357e8ce86bb182d0b061a28c17068a2ea4032931905c64832101c74b0e9e082c03280bb0172063c3688193087a080c1608c188803058c97942c1a632106496d8d788407019498c80bb0172063c36881930e961d3c105843d02961d3460c84190406349403f81b303b20c9450642038832369410185190a3e148c97b420383be466a0c7c20b00ca4c643a7874b0e9a10040c781930df610f410182c106411e269388db70a3636fa101c06526321e240ae816302ca357c90991a905f6080a909d32f1a0d357e6d082051a151e2636b814b00ca4c643c48d5f24260814018934305fa46a46928d0b26e206cc98953438e9e082c0a5807f03b2019498c8d211af206cc20c8a548f1300d4035878911361ffc1a78d5505f635e2909c0652632052c0ef80a71abe08149a18d031aa6347466692131a9e0f7c9ad5343858201926afc2c11ab90d463cc80a0840701946af8205057a35720c7c35104060bf43a5874d00ca4bec38180bb01721b5433986d703be36d40c78ce10a3613dc6de51cb89ee36726afc163057a340a101c06525f6080a1a8c74b0e9a019497d8703017602e436a86730dae4c640ef874f23960c9427b83511afa4d246bf43518e961d3403292fb0e061d3c98c91cb064a13dc05d80b90daa19cc20086d70296077c9a582071abe4d0c20c8d291a56146c1a8534b80ca02ec05c86d50ce6077c6d98dbb2693146c8cd53438e961d3403292fb0e061d3c98c91cb064a13dc36b820b03be10f46af841907be0d445d18ba709ca) (ReplayFast.packedGroup 6 0x4ea466f53ab8e961d3429e86d90dfe2f826d5d1551b5637246d9852301421e6445587850f3a226c41c87e327560b1c6e353ab9b9236cc29180650e321c446b8868104a219541548927092a12641d383ab000a160c68a806d272b05740ad528784ae172c6e4938722aa36cc291807d1b060ccc6b88655272a4eac6d081eb250d4e562e58d83270e03349ca832b1b254a1e6d59155250e36ca6d5d1551b6612cc25a8dab09e637029d9cd711b921c643888db327631a049d7c65517ad4c961959324a75b35c48f28192a757019403d8333066a46ac6b882f7082a104417c8249074e105c15187e70fbe218c45587a10ff602841a581e11b2610b46a34195832a00329d4c2fd27251b0e36c86c3274f12d49d286b90a954e9625a84990bba15229d1d22f085a35129d0d1f11b354e7e032939da3e2359a9cdc3a7082948be03e922ea733114c9cbc0db0a1d48be29380e9245e13c26d2c2d91b9501260248da49b6b36dc6da8daca72b01f403280c1019a030c0678bb305ee007405f85271b224c9466e53938062021a61bc655250d2eee2c1815a88071e7c44388210a5236bc05581ed07be100c5dd8417186e363c20c8d43272305dc92d4c378a524e3c6df8c3717be1c643888be1058e1ae433b8bdaa71f36fc38c87110d024e360be8bda889f01ec19982f71ada0074015824904b2356405080350f3220bc455864f089e05f29c4c2c71b79095e03282570b964e1c03e91550a664dfc2788db31b0610fc2298dab006e12cc9c48dc109ee337c061938b06620cec6c98d7105fa0944173806f15ce1fba9c5c07d0a6613c400f91cba3961b429c4c0cf0a2a4e2419e8da103d64d2a9c4c515019e1b4436a86d70c9e152c89a9380a70f172c2e78dbaa707144c2239381896a12529a4d1910fbe489499fc8ab0c9e1fec6af86ce82970bdc12c814b1ab948ee06680c319a524962fe892491db019429686d10dd6318c91d88ed017e017c03092d491db363c3a7874d11d9318e03d82f7003a318a476c07719b60c9417e88eca477363c6bf83f70e9e1d2c3a680e701ba350c21e8cdb064a1ede17e87b6a39701f49c24c638e9e1d3403d82f305ee02fc12c938094f3124c03682bb8b0605740ab42578332065c0cd8c6304ae0aec05a833d14f2368215dcd1500ca0aec6d0841508220e9c20b84012475357e36b835285770f7c53c8d83003a006417b4257832e066412b82bb0a7a357c198833d066e472c6bc89711b12030c01882fd267d357e15d852d00ca1b446af92dd80fa13c42af922f803e02fa6afc2bb0a5a1b4437285d11b790aee12b874d1abe01f429984f1087e114c287807f245e0cf48e582bb26b948be3a68d5f00fa14cc27884530a1e007c03280bf01b648ba6afc2570ba2318c0cd819700ca4d8c6ce833d082a10441d384170802471c6a142578ba20f7c12b801d0032007c05a80b705ee357a631c19b033201746318a792692368253cc0650e9e1d341ef8d8300f60ccc19b82f326fe0bdc6b88dbb049209646ae803514f23704296938294f3033c289882f0142193c3cd86d5115a14dc3b38a791b65318e02e825718c64d249ae4c6380ba095c0cb819900ca120c29093870a7a4b7463191caa5bb14b438c8711067a4b7420a86d5078219f29c3c5d100ba095c3a6938700fa14cc278843f08a6143c03f9389067a0aec8e553898ba24e1c03e853309e210fc15d91bd1b3d4e1e9a48d9ca70b157c05f5349867a46f212bc5d1033201943a7874d07be095c9ad807b06660cdc17982f7049209649bf8daf269214a49c1c6d1017e1bac9c0c0dd06514dfe03d833705ee00ac29984f0a69336bc6dc8d6d0a6e033c28b92db8daa4786327882e84af0f7c0cb81990906148412b91e10a7a177c5d98c63818600c463151e18a421744032874d031e01f429984f1087e114c28780d9057602fc19b8d80831f35fc6dc807b066e033c0c742578a42120c12b853d0bbe34e45d9885d819600c48d345df8a5a1c64388807b06660cdc36886d50dca19f212bc5210ba21d3412b807d0a6613c4015843f08a6143c03f82bb17660cdc17b42bb819e12d48f042579a8635fc6dc80cb00f60cdc0c7c2f7096a09646ac814b814200d49a44065817202ec0a5818f019a030c06780651a46332469684f7229e4b6a032c5df178e095c0fc80bb00ca063c06680cf057621741ef8d9f1b364c6498d80a7098e18342b386f51b45217605d8065031e033c15d9319016635f46c0885d098e12ac3358d8490bb01940c780cf05764c6412b81fb1b0607dc68380f51b0235f42ef809f03be160c2f484c710ba308c44d80690f6205129abc6d126de36343758db08bbf0aec12b80bb031e033406180cf24c6177c6dc8daf1b1e029c263860d0ace30de37a8dbc8bbf0aec12b81fb0ba236cc0c780cf03f637040668d930176029c263860d0ace1bd46e342bb84ae07ec0fc81f7031e033c06180652632177c15d927d186e4bee1ef8bc6a5f337242c68d18986f1c6c38884830b4e36846858da51b3e33542c684f726ae30da93ec71b0e22120c2d38d071b0634fe2c68c3885771c6c12b81fb0e2207dc24185a703f2063c06780c3019a019498c8bb31a7e472c1ef927d1776174415d8d92a4fb0b04936ccdf09ee37025ddcbbb1b750aee0329319031e030c067825703f62ecc0fc91cb07be))))) (q (q (q (ReplayFast.packedGroup 6 0x4e5c05f53db869a01f412b853109e2114c8aa80650be210fc2fa858303d602843cc88ab109a1e7444d883927a64f6693685a11a1d4f4e6b484930966180c6d4434d84ae01941a685110bea4bdc9e9859d1b5d4dbe19d936ea7a7095c204834d25ee019428885f107be147c28984e527a64f6419d935706824f6a9e9c0650a2217d41fb871d0e224f7c939878927a635d44a683ab07862d2a9efc59d07ee1d3c3a58db11b1a44b46a0843d27bb10645d353db8e961d3436886d50ab636c43328702a5ef019428885f10a36145497b434d84ae01941a685cf279a36ba9ecc06524a217d42ce8db6a7af4a5468953d39b6e253468c526d83d649b2928c5350a7236da1a6c40903d602843ce889b10721e6c45683df04ae01942e7834d0bea17c42c1938924a2124a9c4c4b525ef180c6dc52518f86002497b434d83d602841a685cf24a21e64455884d04ae14ac6dc84b52712363c9e4c6d90a954e56002806ea60b17dc2a75251869a120c20481eb0b9e35b4476c17d26090d3620483df04ae1d2c3a69251069a4e546df853906761b4447693ad8daa199c3815395881207ac050879d113620e43cd88ad0fda1f0c12b80650bc24f2405e833b0bea17c42c18493096a4d1a1a6d251081207ac050879b115a1fb41ef93951ada363c128834d05cd4e5620481eb01421e7444d88390f3622b43f687c30f3222ac42687fb05c20fdc12b80650bc235a495593950bea17c419f85830936193c36686d70c0636443038d551a89494620481eb01421e64455884d07be095c03293ad065a4f246df85390da223b42f886d71b7217dc92853c9881207ac050879d113620e43cd88ad0fda1f0c3cc88ab109a095c2f08d6927294eb624182570e321c449d68dbf0a724f1619886d10daa1b9c33e53ad881207ac050879d113620e43cd88ad0fda1f0c3cc88ab109a095c03285e11ad24aac9ca85f106624d1a9cac065255617d42f885830936193c36a93478c063712955c52b0a7237126b4c4b509264d1c2a4440983d6095c20484e300fa455429884f10056114c6b48a4526fe0bdc17a832b05f24e544478d8d1b4e146401b926325564f4a9cad1550a4614546d691bb1b6a00dc9888086948b01f429884f108a601942f884e307ee06343a7874b258235ec29185150966361c6c084f7271644b42aa8cd103b20cc469c843d036635dc20c8a449ad3019429885f50b0601f42788453087e007c0159155272a0ccc9bf82f7065602843cc879d1156226c3c288391b6a35a46ab8d6a9ad3124c24d84b30caa35a29cac53100fa13c421f84e325824a5c9d6440984ae01949438409279a1e22204c40903d6095c03280a10f321e74455889b109a20e49ca93191afe4f149e68d7ca78b4c6422393ad0a560b1c6c08d770db212d42a7934709254eb603285f50be2160c24984b527590b1e98c82c71b094e5620481eb04ae01949e4939527aa173c6d7894d0a6a4f1468853d580ca4f346b54d5780f61e7444d87e30f3222ac3fd878500ca36349e982f905ea009c12482590546355c1d383ab268a343c0ae8154a7a70d2c1a784190db235048968db0a72b01ec0f580a10f3a226c3f188390f3222ac3c2806509064f446b6817d054a0a9c124800b00060e9c1d582f7093601ac68880b50b064e529e8c0a10f3a226c41c8065088e33349a080bd0bea17c42c18493096a4f3e3018d6ea68301ec3cd88ad0ece1e64455878505ee092412c8d4d006a003403780ef096633b42bf8d68999b111c03d80a10f3a226c41c80650caa126c2c185f5017a4d020cac07b0142095c032832b06124c9417982f705f209240ca8ccd279b14d49e5c59d0be933363cc88ab0f1e4e4c66c419581421e6c45687670f3222ac3c78ccd006a4ed46b68ccf088e0652666c79b115a1d9c3cc88ab0f1e35646668447006206560ca8082a79307ac050879d113620e40328d7f1ac64f1c6be894d0a6a4f1468353c780ca111c32a849b2706160c6c0852b0be9102612b928707ee019438e87111b0e36fc03d83331aea4f1c3c4851309ca25346e283c31a3244b420480f50756352c5a5819708014f1e6c3807b066635d40f5806501421e643ce88ab11361e1441c92831b6e253429a8d19278b17d407a83ab2787160c16a528380ca111c94184b51b8a14ac9e0c6030be14a0e03d8065092601bc2c18031006a17d46718d61017a4a0a925c79d11361f8c3cc88ab0f0a361c03d83331aea0194925832b04964d1417b82a302ba007401383a70756055468c52878a724a1c98c833b277f1b543338d84a50f019429c85f5250e16749dd53bd875646fa9ddd3b71b5e35f428985df1b614ede241851b0a2a35fc2ef8db8a50f0194943853903d602843ce889b10721f8c9db93bb1afa49dc19b92eca77714e42fa858303d625349dc8d6324da341a9dcc74b0e9a0cdc36886d50cca318c38152779ad635f403d833724ed4ede03285390bea160c2f89387088e126c249864f096a1b5419b93ad8c0636029c3c4831afe177c0c752878a7249ce2fa87190e220cc436886d50dce167433e526d81ea172e1d582d484af095c2e5938722aa36cc943926d1b5636849d6922703c249ca9d6cdc9275a148c12893b58caa20ba6d5d26d03d60f7c6d5526d8186033c9364dab9b9245546d9852301421e64455878f1b56364c9d58dc109ee) (q (ReplayFast.packedGroup 6 0x125e03b850a8323095c03281950be20d340c885eb092e20140c99376900b095c03285f10e961d3419d86d10daa199c3018702892f17ac0c88195069a095c24b80490a4644d441c889b0f3a02840f0817524f1125e2f5825700ca06542f8834d107a146c24b84b327124ddc03e84f1067a114c36892dd1b51125e0ca81910bd620f428d825700ca17d42c185f1069a06343a7874d092e0cf419b8d9f1b1236746bc84f7225a335419281d91a7a15540d982fd1401125e24180650e321c4436886d50dae193c33e86e51b3e364494d8411092e105c402483d8bd60644241825700ca06542fa85830be20d3438c871126ee0cf420886d10daa105c36b864f0cfa1b9494d8d910936201641e83531046201294dc43f088e47946dc52799b3e44b469e45eb8322095c03281950be217dc2fa8583069a145425a85eb033601240c98d890db2153c42888230f4602840cc93aa83370cec0cd45eb896a14540c8825700ca06542f885f70bea160c1a68835009249e40cc85eb014149e638884830e321a049c64835896a14540cd833d066e35e46b38251106a124c21f844723ca367241ac835107622ac431884d0fce153c15286d70c9e1b320c8c2c3032147c60c681e1256a34f4899c3c10829066e28a86d10daa1b5c32791328323120c0ca834d04ae019441880490a46066c89a883911361e7405081e1032247c46a18d3d065e4e8a8f8d12d085a367a0c8c34d0906065441880490a46066c12b91351072226c3ce80a1032206640f0883511561e3c27193c525364eb289ac523090601942fa85830be244d421f844723ca05f49c48498a3cb01f427851358a4601942fa85830be2126c32a93ce83370d34241819510620124291825700ca17c42fb84b50bd6066c32a8d67085a02840f08d368337065412b80650be217dc1a684831062012425a85eb0a461c4438c868103362f6a899c499226a153a2f5c5232265066e0cc80a0832b0d3412b85350a7206546cd817500ca02f41a682570a6a4e840cac34d04ae14e429581951b3e05d403280bd069a095c295819523e2367a0cac34d04ae14e4298819b032a064c2e78d9c832b095c29c852b0e961d340cd86ff069a01240ca84b50a6214d4288818d0e321c4434091e50d4617ac050819917bd47960328d8f02fa49e22f5c79d113620e43cc88ab109a12d42239383092619542c18d650bd61b64982419b869a095c298939b033647946ce419b83360d3412b853900920654200c6a317bd066e9cd82570a6202f41a68065032e066c2e78d9d082a104421683a70782105c6a184011a214e6e1a68257032a14c405e806527364e748f88d9ca73b095c29c87110a6a1c64340834d009202f403286a317ae19549ce539b869a095c29c8049032a14c428880bd00ca0664050879d113620e43f1939f04a219549c182a9273636720cac2570a720d340ca93c72632064c6bc53c784ae14e4295874b0e9a065437f84b5069a012429885350a2202f4058818d0e321c44340926305e60be49578199271b2f6c32a93ab1ac94abe9e88d8f25131b648cd526380c635dc6b18655251106561a68195263247946bc4195869a095c29c80490a6214d429585110e321c443409263271a4f4c0ca93251af2358c21693c7255e4a5a0cac34d19aa065421681e119954f4e3a6807f0a15498e1a682570a2202f40328199032e498c3398195264a47c46bc4195869a095c29c80490a6214440ca8cd0a4c70d3412b8539009214c428881951afd19ce0188447010a1e4c3c8889b115a20e44278d68869b095c032871d0e220fdc1a680c10196033406180cf27624eb41ef93d300ee19cc9ef93db24c64f848968d431a8234dc4a69273078634046a593e587564f8e3518b4aa7c34f7c1fb85db0e3a1c446dc929527ae35bc1e183ab24e62d2c3518dc4a7bf14ac29a8db08ce7095c1a680cb0186033c9e98077019a4ec49d683df0182019433985f127b64f1427b86071a894f6e02f832d017d19ce12b85310ce54f4e66e912d19954f1624187190e2220c43408409225a350c6a58d370d464eba204cdb91b8a1a8c20453b19a7644b46c853ada72e44b469c932519954e5e66e93251b014dee6c3932519c520c638c8711278919ce1a680cf04ae14ac2e78db88813120c38c8711276235ba1a6c25700ca1d3c3a6840905c20f7c1a684e322aa14c49e9867310624e5c6c691bb24c601fc17e8325155d46ee3a5874d0a7a146444789fd867646ea418c07d04ae14c4278845322aa369c032843f05c206343a7874d26f649cc6c6883124c636c403f82fd225a0c946a081d9036627f2418c037096e01bc3c388ad106211aa9bdd15509c606343a7888f0a32498c6d8807f225a4dec0ec8a428ce74f4c12b8065069a14c420483df0e961d3429185150ce644dc19d9397271646ee9d686d0a26f01f429884f108a610fc014801f00ca17c430180651ade36a41288037096601bc3c288ab0ec61f7c006919101de03d41d38cf91a2605cc0aa467380fa095c29884f108a601942f8818d0e9e36b489b91bb1b8a12cc89685551a96076433953d384ae01941a685310be217dc2fa858300fa13c4229843f22aa10240f580a10f321e74455889b0f1e213441c93d31b4e00dc9ed93d5272e36349ef926305fa021a9efc4b70a914e5e03e84f108a6007c3a6832d245e) (ReplayFast.packedGroup 6 0x52c6b3800b032201941e085f50bd601249be8c578e321c4424193428783064429a85390a62366c0248d9d0caa111c1e093828297002c032814b0a22145428c851324e6223a0a5c00b00ca052c2fa859d18ad331603d832b017d315e03285f50b0649cc0f580a10f3a226c41c849927b235aa24cc4b5093130de1ef8922829707ac00585350a6202843cc879d1156226c4268839029635ac6b684471ad1052e0f580a10f3622b4422879911561e3c2988535017a02c40c8814b096a49446d784ed09d21a8c0028cc4829707ac050879b115a21143cc88ab0f0a1c4429c87190a6a1a0429880b70322052c6d7849fa72a13a20a5c1eb01421e7444d88390f3622b43e1879911561e140c8806502960f7c0d18bc101d6002400080f50caa124c03682bb1a31052e0f580a1186e492a005c1910296127c6d48c571b42359c6cd81ed00c245546ce80a10f321e6c45588ad0f0a2114274843f00164e54257933a9b53145c2898d0c98af07ac24f814b0322019462b80a10f3e221c42f930500c236a46b88bc712ae17941ef85fd1ac634dc19580e5017d36a68aa81eb0142064494d936725f636a29b8c5a302ad36a63cd88ad108a06446d45367895e01840f5843f00164cee8f084a6a537064494d92fb22aa1e6c456884503d606449259371065613a422753058e321c446db868118ca2f1c63589550d720f7c6368d7d06560db262bc83106621b4436a91550dce193c62b81eb032202843cd88ad108a13a46de52dd81421e64455878500de000c4174c5798ae35ca1b6c07b05e60db405f4c57801607ac417449f8296064405880bd0a22127c6d08d9b03da455429b8d9d009202843cc879b115622b43c7884509d2001462b8cd9a6ce35e262bd32505e6315c66a449f8a22052c0c881eb19b202843cd88ad108a493c8aa849f25f636a629e874d09d236a4960449f8296064466c851103d6028492780650f3622b43e1879f110e217c8aa92dd093e12bc3ce889b0fc602dc21f80090016068c1ef93050b0612a432782a4a60b07ac28880bd016e02c493685e91a2a360c17b85a3260a05fa96ec1eb0a2235c46b685e50bee17f49388d3725ba341224fc53d03221d2c3a6929b267631ac611849f18ca1ae4636869d0df14cee3cd88ad108a14440c884e9111d4a6e3cc88ab0f0a4e52927c0bd0162064438c87111b6e1a045e38c6b18ca0f7c35c8d7d083631b266cc1eb0a2202f405885330a6e36bc05087990f3622ac456878f0f861fb442284e9000a1784662cd7d264a0bcc66c8c5785f2021a0a5c1910e321c44241814b10621a0462b8d6725ae012262bc483029620c425a8515032201940f580a10f3a1e7c44d88871072217c24c858318ae0394662807d09e2007c01480bf06564a6c9aa4cc58f3a226c41c879b115a211438884830e321a0428a8191198a4e0492784e902f94a4e6b19325199d493e28a81910e22120c38c8681198a1e6c456884509d236fa662c48f18c9315e28a84b5090620c43ce889b107212643cd88ad108a1f0c3cc88ab109a1e140f587110e321a040c88cc518ae01f4278843f0a964a4c9c04c578a7a1d2c30984b50a2a120c0c88c57270205f432a84ef1ae234dc35c933a998b14f43a58613032237246a5924b0bfa493a62bc191000a0024223848f00da067c6a1821718ad12662418493093210fc22391e502fa36fa0a5c48303221c64388814b1ace33149bbc04926871a0496bc65518c9331605e8515032214cc6ce844707824e0c32786cf0dce368a1e0c83704af22b442284e882e733549928d78829712d428a834100ca07ac1e080a10f321e6c3ce88ab115a226c3c2884d0f8620e49a18583029605cc12b815d02de01b40028033270233f432a8cec84af4b5c2fb854882e702dc0c8818d00ca1d3c12b815702ba05cc03681d7006a33120a5c1eb01421e7c443885f017a02c40c8935525f2052c17b858d04924ed468253438f3a226c41c879b115a1f0c3cc88ab109a1e140f580ab096a14540c8806509261264002800900da068c0cf815d07be06bc2a4924b0bee085c32a823f1a6d0f060f5851507820282982c027253705e40ab43c1a5360f0429980bd096a145403287990f361e7445588ad113621343e18839032a4e0432786cf0dae1b9c2a7834d0bee4b760bc92d781564b0e21a8244a53714cc0f584b50a2a02848f8c79b0f3a22b444d87c31072065424943c183d614541e080a09b534c9428543c18a6602f425a8515032201943cd879d115a226c3e18839032a124c9c085830c9e1b3c373817f069b371c2c68d1682ff02dc12b817f02ad095e0f580bd0162009c07580fd05ee068c0cf83df268506560f581910012111c0d183df270d06460328257069a064406580cd019e49e48fa93b083230f040c8825700ca06542f885f50c0616746d84a0181ea4bca402c33d00ca47ca1e0c191032a0d345008da90782064c40243c1869a065412b80650bea06445008da9009214642c1832d100a105421683a7078247c42ce92d71a1d36a629e80650e961d3419d936f0da21b546cd86670822109c3814a0180ca280440291f502e933ae05092370289280612b81950bd614f40c88805107b01943a5874d067a104420a86d10daa105c1d386d70e06193c33292c319d635aa402c19104ae01940ca85f5069a4df22f5c06524e5))) (q (ReplayFast.packedGroup 6 0x1d340c7833d0da21b54381868b1845063e005853d09de17ec032818f03d61f5c2fa85f10b0617dc41a45fb8e961d344fe418f89de12d4032818f01421e643cd879d115622b444d87850f8620e43f18a0107be359c96e919100de01c432783a7000a057436a8493016a160c09e815b1a150aee00580a10f3a226c41c879b115a1f0c3cc88ab0f0a0b840c88065263624840d180eb0012000407a849300da0aec684418f831e13bc25a80a10ac64dfc19b92ed0bf5158e050879d11361f8c3cd88ad0f861e6445587fb0f0a06446b18d7925ba01bc327800100061b340d182a30dae0fe41a9418f801636246bb937f066e4a1c0c78d9289df14f400581910e961d3427793190ac6064c37f91f123f207ac3eb80491af214c436c92279b3a1a8c63351f98322002c27793190ac6064c8ded1f1096a02843cc879b115622b43c2884d0f8646f450083df27920122500c191140147c698d8bc6a37b14f43a5874d0dfe35dc6c391338db231b22b1c4ef017a019429c85630fae44cc913456389de02f40328563253514ee6c9858d1a1113be25a853d001606443a5874d09de1bfc29d81eb009231b436c8d891aca47c432a92248a77002c277817509de14ec25a82e1032246f497d8d66a37b02843cd88ad0f861e6445587850322063496e806f0caa0004024932d034521f697d8d888a771d343a7800b017a02c40c6853d096a13bc8de82f305ee096419482f9090602843cc879d1156226c3c2884d107221f48fc853b255e4a0c6df51f9896a120c27d854b0db236d28dec4830e221c64340874b0e9a1bfc9318d8690fb35949988d9704964ed2277c0bd096a002c032853909de07b43eb8d711b26104420a8417074e21f49a48d8290fb02f405882f705e6092417c91f889df14e405e800b00ca4a6c20a83a709de35c4050928b10f913be92c8065017a4a6c20a83a70822105c29984b5001602843ce889b10721f8c8de84ef232235b2277c0a10f3a226c41c879b115a21140c88447270613bc32792cb05c62f1a8dec0bd1b1e111c249858d237a342292cd29b001621f21c0c64f070121f605e80b1096a0194208841710fa0bcc17c80a10f3a226c3f1919d23e3019405e8415074e02c492c8d6490fb35dc6b180a125ba4cfc3cc46998d3a2eaa0c7c6b7096a14f400581910e961d340c780a1088e1e6c2fd91f1115a193c2c588450d9e13bc381861f0d4e21f461188b10d32227439f8c6ea53714cc05e84b501421e642fd88ab0c9e213436786d70a9549c692592fb1b3e14a46cd5269a46a37142948db6a49736042948d7ca46b14b429b8db0a40b14e42968dc0a3eb33146bf42578142095c3cd51a98b3a35f240fcdb31b0637248aa83df103e36ea6d5c1911b92360c6d5914f1b75066e25a80650bea17c42c185f70335463e03b807d0a15453e223924899b3366c9b4804882f34c6402f85e9178e17942c183df0bee17f496092711a72341c0bc8157047e03ac9584cc5888e13a2500c1a3000201ba2fcc5f90bc92546050879b115a1f0c3f688450bc11f5e0f581ed1b41002e161800a8bf71e7444d88390f3622b43e19383270206546ce400b80ca47d400543c180ca47d20dcd2350141002e0c8800b0372367c1e0851108064bbc3eb85fa8783002c0dc8d9f032201941e08da124f214ac0f084030bea1f5c2c180a11b361e744a6889b1a161ec450043c1801606e46cf80e9032201940f683c108060124050879b115a21143eb8d9b00c245546ce8951017e0cac66c495180f64c8c4a847d78092315c6b344038662453a1e0c00b0372367c6b381910e321c44294852d26ee366a0dcc00b032201940dc8511078217d493984030b3a113e28880650be2180c6d844038a2201942f88523268d0f0628883c1053e3724291851f23524c121e0c51110620cc436891550dd6370428e8db8837307ac005806503720f0493980a10f3a226c41c8403226a4f540dc800b078207ac032927301421e7444d8839080644d42f885f50b06176c936860327ad100e03293470be10f060c887190e2214ac29a853925564f7c9a18d6e8373002c0c88065078206e46b780e9178e25544ab80bf07be4ca20dcc1eb00160f0420180a10f3e221c42f879b115a21143cc88ab0f0a06440dc84830fae4bec8aa848300c207ac0328cc5231e4b04195844e998b37046c180e91989463e03081eb0806064403287190e2217a44ab85e50b0617dc8c780bf0656360490284af24d148160c8849ea31f06343a780e901b603949cb8d4503b235a60d992048faf07ac050879b115a21143f687c30322492c2f0888e8373002c0c880650e321c44340930525ae1e6c45687ed0f8607ac0c88dc5249603a41ef82510342068c173918f01de0be467e81b9242a338a201c06510620cc436880610dd60db46b78d8104a24b6a1e0c1eb0016064405880bd078202843cc88ab0f1e1e143eb8403249e14a45e383df1b024e5c18482f705e600c46ad8015004e092417c934504f6020c0ae8391022e06bc0998cf8880707ac050879f110e217c0c887190e22120c34084031ae235bc2f5c5e918ca123461184d91ae5100e0c892d703d602843cd88ad108a1fb43e1819100ca37246e2924b0a4e100c2f0c5e109d10f06005852d05b2370a0a5c64f0d9e1b9c6e1400b8016052c28885150a32144c2f5888e8297) (q (ReplayFast.packedGroup 6 0xbdc15d82f289db1c4438c84830d0235bc96b8dc4832b01c42b18195246a13b427786991ace09448f086cd0dca368a34cc19125f513be038856309da02843ce889b0fc61e6445587fb032a48d40bc81911ade367c128919123c20e9c36688011abd13b60388563032a48d4005806509da366c9dc8d7889db13b40388563032a48d40bc800b0322019438e871101421e643ce88ab11361fec3f184ef2582358c34c86d706a6355420b88011a720f0c07393908d3302843cd88ad108a01c491a81910d9a169693d91e08ac707ac0f092790fad06560ca856302f20644050879b115a1f0c3f685a51ace0f7c49181a30342001c0d782e705f20bf417d8ccf251a35322d2c79d11361f8c3cc88ab0ff614b48c8921b074e193c36686d70dca0d4c4008da28ac705e40388d6f1b3e09440f5869f05f6356c1698dc2832b120c0bc819109da14b42ef8d7903d602842b1879b096622b46bd87c3108a13cc0ca84e9270d13b60bc80711ade36046cf807b066e0bdc17981eb0577092417c869e82f3002c0bc8175100a05e6038800b1b2206446c481eb02f2365c050879b0f3e1e84456888710c61f0c3f6884510be222415d8d8d24be13b498c93751aed13b629480611b12365c0f5819100ca1d2c3a685a51b2621f42f48d770b06179463185f70152127e24f86d70df61b14264864f0955127e63585290e321c4463685670d721324175c67918c90aee005817903221a2c98c91f082f301c40058d910a5a36240f5819100ca02843cd88ad0f861fb442281791b1a497c9dc85e11aed05e60058d8903d601c46c881910906177c6bb931b0576068c25980ef1b1615fc678407180160644032871d0e221d2c3a6853d00e2144428a85190a2636a444791bb107a05e4381849f22aa25346ce8d6d05d64a1a24fc1790a321454289888f1b5214440c88d9b1b5e01f4278937f148a114c1ef8da7096e1a620bcc5190a2a144c4478da90a220644032871d0e221b4419b92c102f245544a68d9d1ada0bae1e18d11031f0f7c1d58b4282f3144c28a8519111e1444368833725821b340c887190e22366c33e83df178a15043478baa80e3002c0c781750a7a002c3a5874d031e1bfc0c882eb2266063c0bc9319032201c429e800b0e961d3437f82eb140207ac050879b115a21143f687c312a105e60bc82eb0a7a002c3a5874d031e1bfc038819100ca127c41a81eb03d213b43eb4835831e0bac29e800b0e961d3437f8191106a063c175853d00161d2c3a686ff032244cc0c780a10f3222ac3c2819100e214f4005874b0e9a1bfc175849f00c205e44478d75000a01bc25784b71b5a114425289fd8b06168c9368d18800b02843cd88ad108a064400284e882f30bac29e800b0e961d340c786ff00e206444fe9319140207ac0bc4a018092366c6bc86d922aa489a0bcc0a10f3e221c42f879b115a1f0c98c80ab0a7a002c3a5874d031e1bfc038819100ca280429a8179103d28066db8d7d0db20f7c5e249fd85d614f4005874b0e9a063c37f80710322127c29a87d7032201c40c7853d00161d2c3a686ff05d6127c8aa80bd016227f40248d9d0db2319c8cd86a305f20bcc6bc49fd8322063c29e800b0e961d3437f80bd016227f417b82f304920be434f91331ae91a7e050879d11361f8c0c8919d0d3e0a8a4fec0a10f3622b442287ed0f8614f4005874b0e9a063c37f8071032244cc4a8c88f0bc2361a24fd1331b6d0bae29e800b0e961d340c786ff00e206446c48d8d1b2e47c48aa8d8f05d616946c98193093d169603293ca893f07ac05087a110c622243cf888710be1e6c45688450f3222ac3c281910bca1b142a1849e85d7002c03d83331aca07ac0c880bd05ee0924417819398d61ae4636418f80e214f4032818f067a10541db800b032620f4032833d082a0e9c29c85371ad636cc0f692b901424a2c6be41939b1a14dc9b7883c831f01c429e800b0322063c98c85fb0a7214cc29b87d71b5e366c4a88d7c831f01c40c7806503260bac0f581e90fae366c276c5a51a150bae038818f0326002c0c8806505d6366c6b39155277236746bc80a104a21e6c8f088ad0daa1b343e18845015e02a436b919b05f20bf417d8cd51aa6013c04d81af09da0b8c0d042eb83224bec005874b0a7a1d34175870300e2063c050879d11361f8c0c984ef1afa158c0308665095e12dc25384511af513be032833727721b54327927685d701c40c780a10f3622b442287c30326064436684ef07be068c004800723c213a417544ef80e2063c0c986cd0c9e1b4419b80a10f3a226c3f192770cca36120c9c191016202f429c85370fae35ac6cd80a10f321e74455889b0ff61f8c0c9864f0d9e1b5c8cd835305f2200417983a7232235f20c9cd6b243649da0c7c00b032201946c68537277247c2038c53d0016064438c87110e961d34241818f0dfe01c40c991a30d0244cc96b8d6480e314f4005874b0e9a063c37f819100e24c648f884ef03d620d6899804889df063c03893190322002c8de40718a7a002c3a5874d031e1bfc277819100e202840f5804922663622038c53d0e961d3437f84b500ca1e643ce88ab11361e1441c87e30932160c2fa868b22664be402e858300ca35d497c806f00e2000c0ae82a3074e056a345c4830e221c643408d6525ae365a0c7c4ef096a14f400581910e96) (ReplayFast.packedGroup 6 0x499c0d640c183de07cc68a91a11a5d027e25a800b0142193c3cc86cf11561b5c448400ba52e4e0a002c00501960334005809f1a7605d419e91c6813f0f04005c005019a06440a5887d0586052c0328191000a033406180cf0016027c06580c102e63354024807709ee3674351894f02f214a405f835706be0d745678c6717ee1084415882d112a44420bccd6700921c6438886811b361954630417383224bec0a5c191000a033406180cf0016027c0a5923b1aee01dc199868b12aa363429481731b2a13242558c2300d216bc4ed4173800a03340a5800b019e032c0c880c3013e48ec03b8d7706661a2c6c685291a76030438c87110cf21324346860d0acd052e00280c302e60b1c00280c32526002c9bd80650322030438c87110296315c982806118d6255c05f835f18da1ae463282d90cf1052e0c88005019a030c067800b013e1c6438885290d024b5c927409f9b22367c97d93968017001406780cd01820644032800b0a5a100c0bc923b1b1201dc1ef8921017e0cec6b2809f1b1a052c2d28b430d8a4ce204fc00b0a5a100c00280cd00ca030491d80770322033c0bc8d8907be248405f833b1aca13dc6c7809f013a111c0a585a516864ce41eb815b136e05542c1806901d6124c0d191ef106d052e032800b0a5a100c00280cf019a05e46c483df0322030491d8077124202fc19d8d65019634ec04e871d0e220e9c1e19191079205dc33587e68017001406780c3019a03040c880651b22367c66e939706620f7c03b8921017e0b0c29b83310e321c440a58bc105b219f2002c00b000a05d4402800583220ef497d800480e310645d14005800a13b414f807125de01246d091550a46113a276c3bd000a144403285e909da017c9b7833b27161a646cd851b1b391a6628886d100ca06441ef8923270913b6002851100ca13b434c89711b424f2c6cd46c587ae1a7e2d1815a8d331a641de466b90c608f43e481af034113b62f484ed077a001428880650a4219ac9e08da08cd70014290851b00e2002c0c883df0cd644dc97b466b85c21d3c3a68dbb09ee0c9466f85ef85fa2a922f4c3bd000a1444038800b0322019438e87111b3e17ec1ef8d6f0bd236c48aa8db90a3a4f5c94a83ab07862d0a2f4c00b000a14442fd80710a3614846dc91371b8113b6002851100e2002c0328d9109da0cec9ab938b0a36363a276c00b1b1201c46c883bd000a0644032874f0e3a1c443a584ed1b1a497c28e8d93225a253421e83c30b4b20045fe44ed800a01c4005851b0a42363c89b8d92877b00142888071001606443a7874b077a0a7c24f84ed0ac6148c28f8d0d225a113c21e887522aa4a8c6ce456380ca4f046e444ed800a0a7c0388dc51b82148c28f844f22aa36e224fd2611b2d0ef6002800b00ca0aec6bc83bd2582138c28e92871b050ef629093b7148a360a15dc51126fe4ee49dd41799b2235dc19b8c62800b002c002817902e906568aa868082f32014002c0710322158c050879b115a21140ca800502f24bec66c4179800a0654038856302f202843cd88ad108a1e64455878f03220aec6cf8049229e367427b93a919a90aee34c8005832a01c42b18005263202843cf888710be06446bc8d81057649c46be83bd1b0a017c264866b09550ef60c88583235217a440f42bb8576001498c80711b0235e40ca8563001602843cf888710be1e6c456884500be0644032874f0e960ef44008bfd087a44b49aa8dab02ee2eec2f443bda6320e9c1de927d1a0e17d407a93c28577001498c80711b02158c050879b115a21140c8852723e90656038856302f20014050879b115a1fb43e1833b032a0aec6cf852d0daa199c6d142bb8676017c038800b032201941ef89230346068400380ef035e0b9c17c82fd05f60aec29686d5017e199c06e8ce0857733e466e8d5b0bf6014c055809a832b0cec98c8d810a5a4efa002c0710ac606440ca80a10f361e74456889b108a1f8c27680050d32367c6cd8d67009245546ce921b2492193c22185ef1b31064e3b68d74800b13b4038856301421e6c4568845032200146cf8d9b1ace45546ce81930bde366422184e8832702843cd88ad108a1692002c4ed00e2158c0ca80a10f42218c444879f110e217c005819100ca1d2c3a680051aea35ac6b193d51ade01842948d7118c617a42f280a90b0617dc24f400589da01c42b18195014205e400581910e961d340c9869f00f60aec2f580b5015202f432780050d8a31ac35c8c6d23361bec34e82f9094e00ac17a46c58f3e221c42f879911561fec032871d0e22355c6d98c6b0bca1ae42fb83531aaa105c4008d41078605dc122400581421e644558785111e36dc002806f095e27f4255469f89da06540bc807100160644032874f0e960cfc6be927100c2255c05f80e7087a4a8c69c41938e961d346c086ff1b8a064c2f5c07b01421e6445587fb037220bc1d3824910020bd417c834a857701ec15d817889db01c42b1819501421e7444d87e309da17ac1ef8d67222601222f5c191178d13be17a82f9233513b60c88071032a13b4388871909061a042b180a10f3e221c42f879d113620e42778d751ac61a7c89a85eb1ae11a7e05e85272682111c6b644ef80e206542b187110e32120c340819125ae064403884ed090602843cd88ad108a1e6445587851b6a13cc6628dbe8577)))) (q (q (ReplayFast.packedGroup 6 0xd74335832b0c0616cc2d886070bd206a41b889cf096a4e243518d8086e301940d491a1000a0afc68c8d871aea352c1d5933686bb120c3c480051a66347c69586c50caa111c184849b1a3a20ec12588630fce0a92005c19b02e6001403280c10016138c03e84f1005210fc229840f1a4e34cc94f84b30a46125441c889b0f3a028406185e909ee3322005c71103361c64241868102e6001415f80650e3a1c6c3c4800b06e2468433583c30b4e0cac163876d0d4605f46dd835d1a211db603c8065035a03ac8d080050182346497c8d7507560b5424cc0cb0186100a1b8c7110e32120c340800500ca34b46998d1f0d8a03a432a807b065625b405f400b8336120c3c48005018205cc15f80650e3a1c44067800b00f246840d6866b078603ac07f832b058e0dc4050879d113620e43d884990d161634910400b819e120c3c480051a66347c6958655001519ae3a7866a8d8b00149594173858605ca0c9c005057e01946968d33245e4b620b9c00502e61a6406080bd0162066c15f8065032649a436291a1035a009c07580ff05ee492c351876d22aa48bc6d8476d8bf217a42948dae8d8b34b42948d288d3302f40588005057e019429592ab0a6234b46dc81ad0d46009c17b8d8083271c440cd871909061a040b980bd000a019438d8193245e37146968d6f1b8219548d08d130b4e0d762c68c4c83270014060819b017a02c415f80650e3a1c440c991a1035a0f0c01380eb01fe0bdc2fc80cb01860b1c20186a31a8647ec66d42c78e221c64241868106c20d720c9c511017a02c400282bf1a66347c96c932505ee332412480c3276905ce1618005032605cc060819b058d05ce05e80b1000a0afc0329251279a14c40b986a31b5d0b1e0678511017a02c403282c7234206b401380eb01fe0bdc2fc91551ad6343c67a83ab02c248ca2fcc511000a0afc2fc80a10f3a226c3d8868b0d4635b468884c919ed1a2e68c8cfd099235d22fcc51100c6358c68383ab014248dc90c42c7819e144405e80b1000a0afc6948d3322aa4b64184932505e6347466482f9014200d45ec80868327066c16382c3011302f40588065035a009c17b80ff01d6468400282bf0e3a1c441e180890a62064c2e5c1ef1a3234441b6c6a31a0d064e0678511000a0afc1b6836101421e7444d87b10326195468c8cfd09930eac90b436d89061c4438c8681019e14440058d6d06670ccc6884089a3421c7438883c309061c6434080bd016201940d6802705ee03ac8e081af096a033c2888005057e03041b8836d24fa02843cc88ab0f1e21342a585490bfa2f1c171808918ca1ae4201cd4b23f6338a1b8c4830e221c643408dc91ae2345432a833286db12d40678005057e02843cc879d1156226c42688390a924e9c2ee8d190b9635d21b0cd870caa358a1aecd631a0e0cce1d58b98858f033c2888005057e34cc163931925b214c40608d2f01421e643ce879f1156226c443884d1072217c9d385f8858f001469984b50906033c28882bf0e321c443408d1f0caa0ccc96c8531058e3192199c005264a467c66442c7800a34cc68f8655019e14440608d2f01421e643ce88ab1136213441c93a483370014032874f066206442f4819b1a4a367c03c91c1035a006c07f835d000a1fac692807900ca06b407f8cf302c24ba428885330a7214dc6ce8da11b36111c163419b83220cc400280650e9e0ccc3458333032201941de840306c220c40cd93cd1b510d8619883710da1066e19883330da21b54327819b032217a400280650e3a1c444188061279a0db41b080c10b4a0f0c8d093211a3d100e19886d109060dc441843bd8e9a463a1b8c06506e24f6a199c19b03220014388871b0a7214dc1de83331a5a48148d08d130b4e34fa1dec0050a72030429b8511016206442f480a10f3222ac3c284c886670b0c199434d8b1a4bfa199c0050a7203042998511016206442f48065066635b469583bd1b750cce00285390182144419991a1088e12d40c885e90662002c050864f0f3a1b3c44d86e710720d342494333800a14e40608511032217a4198800b0c9e4b94367419b832217a4198800500ca1d3c0cd8d251b3e01e48e081ad003603fc1ae80050fd6349403c8065035a03fc679816125d20afc28885330a7214dc6ce8da10666366a0cdc1910bd20cc400280650e9e100c0cd868b9a5a19ae03c91c1035a006c07f835d86ba02fa0cdc1910bd2100c00280650e9e066c335936f1a5201e48e081ad27b603fc1ae466b832217a4201874d1062455424b81910bd2100c418915500c2066c19886d10dce00140329273017e03046d480e501421e64455884d1b7a1b9c36b81910bd21adc89f8dc70bfa4d420cdc331032217a420186d10dae00142418515096a20c40cd80c1014235243cc45e9800a019406580c3019e351466e91fb1a59100e0028539018214dc299851101620644198806501421e643ce88ab11361e143d884c9080634b490291a1035a344c07580ff09db163497f8cf8899300140328d29234206b468780ff19ea113e019842182c201aa201c00500ca027c6958dbb234206b468880eb01fe163497f8cf6877b46840d68d1101d6080e1d5820286bb036c07281dc8667139c163c4b50b1a01b424991e30f0906462968402829700140328d251af201e40a54173800a01946948d7d0297) (q (ReplayFast.packedGroup 6 0x4ab41a7834b02ba059436c84171a36496c696414b80c201ec002814b268a01ac68e802f006e096401684511a4d052e032806102ba4dc2036c09f0016001415f814b26321b148d0835d0336172c362807900ca06b407f91a109061e241a681731a2233dc019816101421e64455878500da12d49c486990be105ce03c8065035a03ac8d08005057e0db4050879d11361ec40b985f50be2160c30381a9028905ce050879911561f3c3c28005057e46841b6807900ca06b407f91c1035e14ac34c81730ce61a8c96f8403083208821a6c6c500f201940d680ff01d646842418789000a0afc1b880a10f3a226c3d8836d069a1a8c97c92ff19f90d36677834d1b050db61b68d1886e3344467b8dbb02c20b1e2c68cea8337363c6bb86a31b2d052e04f800b000a052c8d0819b0182152c04486988337002c04f814b00f201940d680ff01d6009c8d0835d09061e240c9819b0bea17c430385b10c0616cc0d489cf096a4e246e28d6f199a12520cdc09f0016052c03c91a106ba01940d6802701d603fc0c984830f1202843ce889b0f62126404f800b0296468403c8065035a03ac38e871107860d74241878903360b1c97582f909061c4438c86810eda467432a8bdb07f206e2163d3391a1214ec16a419b829601e48d0835d00ca06b401380eb01fe064c241878903360b1c4768370832702f417b85f88297120c38887190d021e24002874b0e9a34cc6918d1f0caa052c0f280c11a3644b437f8d2d0db232620a5c655000a348c066882f0496137a0a4c07b000a02f417b8249105e0a940609225096a1a6204fc00b000a019404f81490296017c2fd833b26de34a403c91c1035a02fc07f88348297052404f800b032646842a5800b013e05240c98079234201941ae81ad01fe03ac26685f50b0615846828ced1ada05840a287ad0f6622ac44387850f3e052c0504561813e019426685f1001605240c9807923420d740d6801b01fe00a43a5874d0cce1b342f484a70ac21a743814667813e019426685f50b06002c0a4819300f246848e0835d035a006c07f883d066e03ac327883b243609443f391e110c61e343da814b1a220eac0a6414b8e3a1c441e1800b000a0afc3a7874b0a2613940a585a5225a10f2266c00b013e05240c98079234201941ae81ad01fe13349b58d0519da35c40b092d1241d1336005809f0292064c03c91a100ca47041ae81ad003603fc41e8337005220ec2f484cd10fa199a266c6cd0e961d3425384cd098e1c0a43ec2510c9e478490d851d0fce345467d886307560584921483d80ca1d2c3a686d50da202fc41a87030cca35ac2a585e99a1e17a467a48358e9e20d241dccef0bd2341a0c9c00500ca34ac6948d1f279600140328d292772348412882bf1a4603340608d2f248a478436686d723360b8c2e48bc68293027c00580650e9e064c03c91c1035a006c07f81490bf60cec05f883581ce03740ee4149813e064c8d0854b00160d7403c8065035a03fc0a48337033619ae6b686679a2233dc2f4c3ab02c246fa2a5c00500ca07bc0f280c124aa34021aec0650196033492b923a8337111c28d807900ca06b407f80eb234202843cc879b0f3a22ac456889b0f0a1d9c3d887e303360d7424ccd0519da324c97f435d80f201940d680ff01d64684128800d006633941d59190833701e403281ad01fe4684677844f1a0d064e04f80051a56064c19d86d50cce34c20c9c00b000a348c032874f0e3a1c443a58d1f032617d42f885a10c0616c43038cff078634b421e8d1b075612d420c8b508327001468f8149066e3484128851b019a0304050882f0f3234c432788ab0d9a213436b86e51a5a12d42a5414989064b5204fc00500ca02c4288852d0a7214dc2f480c1029246840d680ff013e343c67a803302c2483a0b9c5e919de341c6c08033265d027e0588065029206b407f91a1000a14e4060852d0bd21444050879911561e140a5809f1a22113c67b414b8bd2344c2278cf8813f14440028539018214b42f480bd013d05260028539018214b42f485370a2202f46958d2d013e34a2005c005057e01940cd800b1a4a1fac0248079035a4ba401480ff19e605840a486a31b3a45542788d9b0a22149c29885e91b3e368425a81f122dd0526005814b065635e2005c19b00ca1d340b9800b26320cb433581930d8a14f403e84f127324f6a005c173000a0194005814900fa45542788d29005206b20a4c00b033605cc00282bf00ca1c74388835d00f246848e081ad0cd60f0c0d780eb01fe0cac24c85f50b06207c41a86a31ada344467b83ab006605840a488378f5a22ac3d2811a906b46846bf8d0703de125240fcd191b0e35d40f783ab236a1a2a24cc32b00f201940d680ff01d6468400282bf01820dc424a92c11ada344467b8251075605845a7814305c61ecc550888706b61f945ce86b90551125603c8065035a03fc07591a1000a0afc28f86a31ac633bc68381610756050c3d988870f3e028406580c31a7247ec6684371800a030403c8065035a03fc07591a11b921a2c14f87b3110e1e7c24c80a086bb00140328d290d8a018403d832b05e60d9405f400b833605cc0028065001617d42c1835d09c601f4278802b005210fc2078d331a3e4a7c291849b1076218c3f392fd000a486c690435d82e6019400585f50b0617c40cd8005057e) (ReplayFast.packedGroup 6 0x184c5e39363092e03d46b68daf1b760f0410144978a2217449b18d711a8e481407a83ab01a62d14050879b0f3a22b444d87c30f62067410b8142831f1c7438883c3000a32bc6538cb52262063a0bfc19106621c7438883c3000a1d346588d791afe358c683805b01c20eac0bf8537092b125c05f417f9a0e1c4438d806d1afa169c6c1858d0ba22da2044c08902fe4aca249c3df08020dc46e4417f811205fc16b82c08807100c6d08dc907be1a8c9d944038ba24bec0bc86a300910b0600287190e2232bc65a8cbb19860f7c3518bc32262253434093af197102260bf805d000a0cc404480e5058220c405f894d05ae32a40029131186e32d2160c005058214e4002844f08060b5c65f444f800a0b5c65d440382fe0b5c20144218cfa1b3a201c5d1000a4bec65a435d908a1fb43e185d1000a178465a408983220cc402e800506ba32a46968d1b01c2034c04483bd877a02fa1aec191066205fc1ae88310daa253432784031ae236ec6a38dc104a2144c069882e880706443a5894d0c26120c198805d000a100c898935d0ba203841ef8db91a86249405f440383221d2c4a68613066201740028bc707be32d46cf8d3d01c217f44a580be86bb06440bf853901120d741e083711a8e034c90243c19b72034c6a1437187be17445e3435d9b3e034c69e434d800a32ac0698cbc829335fc6c3851f0f3a1e7c44d88871072217c1a681491b050d360028cb11afe361c28f8d210ba205cc2f285f7227a133c0b8417f800a0b5c65841738e321c446be868106c230720a4c94d0bea35f42c1844706c2126a044c5390a2206440508089029205fc0b942c185ae32a20bfc539000a05fc0d4ccb503270b6c6d1417f874e00142d282d7226105ce28880a10f3a226c3f180b1066205cc9818d1e8297052c17341738a2202843ce889b0fc61e6c45687c30a72001497a83df02960b5c1518cae8297001c12881a31ada17446b8414986620dbc16c92f10d9d02263cf888710be1e6c45687c30a2235e46bf8d211b02360c69c85d10bfa178c2c1817e801714e42fd4005801600140448174813f221c3d54089900a0012036c53910610196213930c80170f04002c00500ca002c0368d251b121fac03c91a1035a0d7401480eb01fe02246ce915509e2366c28885330a4e14c40248da103e20b02044c00500da1fac692807900ca06b407f8cf302c247040d7800b06ba4ba49568787115a1e4404481e31a7a47ec0428cd48113002c03680050fd6349403c8065035a03fc679816106ba4ab43c288ab0f5a1e6407580a1028a144428e85830bea3682036c00b000a0194036808900be4c640a4809f22aa01f4271800500ca1c443a5874d0e36052c447925f1a5203348d081ad005213c428885270a6202846d886ff1a1a169c3cc86d9226622ac628884d0bba15320a5d15500fa0194388871b02e6052c8e081ad06ba00a407580ff09e2144429385310b4e064c0d482c181421e643ce88ab113621343d882c11a2613b46e042c1896a4f220d4cd1919fa37140198161232d064e0d78005057e364c684853b19e235dc6c882c10066058425a82e326262b2404c8cd2829700140328d2319fe34cc066852301421e643ce87a11156226c431884d107222240a591e5087e114c69384b30926160c2c685f51a5d05ce00280652342348c69980cd0a4602843cc879d0f4222ac44d88630f0a213441c888902964794014843f08a6349c01b84b314f1052e0028d330a46348c066874b0e9a149c2988d2d0dfe34bc36191328293017c299833b239617ea044c06d000a0194044809f818214c42fa85a10a950226005806d22aa01f4271800500ca022492f8d291ad603348d081ad01fe17a2044c00b00da027c8aa807d00ca1c74388871b029246840d683c3005213c404485270a62344c6b78dc10b4e0eac2c68b728293027c27180051a66348c68f929f0a460334990814923ca114c69384b325b905260028d330a46138c94f81491a3d027e8aa800500ca14cc9bf91e50052114c2078d271a4634a468f8d21006e12cc066806f0f0a22ac3cc87df0142486c28a864f1a5a1b343728d3080db001415f809f02964c6436291a10b96027c0a593190d8a01e403281ad01fe002c1ae91a100da05cc6d78d1119ee00cc0b091db0142144414f93cb1b7505ce04f814b26321b1403c8065035a03fc005835d234205cc05085110f12147428f93cb1b9105ce00282bf26320db43cc88ab0f0a05cc351844f19dd05ce3cc88ab0f0a113c67e414b80da027c005800500ca1d340a591a102e607bc0f280c11a0244b48fd850a82e7002c04f806d029601e403281ad01fe0d748d0866b013e002c036814b00f246841ae8065035a009c07580ff032605cc0d4851d0a3e144c2b18dc483534bac03c8065035a03fc075835d234202843cc879d1156226c3c287b10d1606a41a6936b1a0a1084676434d81421e7444d87e30f3222ac3fd878f05f2001415f834f0d7220bc153800304960eac0438d03061e331a0d4cd0919e213246b2417380f201940d680ff01d6468424a881e829700140328d330d8a348c6958d291a3e147c0a581ef0182253467f414b819a01ec00282bf01421e643ce88ab11361e143fd87e3029633fc1d581b905461ae412484ee8297033403d800500ca052c01380fd05ea0bdc67382f90152))) (q (ReplayFast.packedGroup 6 0x5c40efc5390be217d40d0c5b30b6201d20b8c0d703d605f41ef825103261e6c45687c30fda0b9c17c8acd02e206bc0d0819d01ea4d8a0c9c1931b2235146e080d12679064e28980a101aa034c69d417181ae1d34566817109aa141a0bec74b0c2635dc69c8d831b0205ce20c85d10bfa2fd2040c1eb000a32bc65e8cb11966035428983df04a202843cd879f115a221c3e187ed10420b9c17c82fd05f6328c6568077009e020490a80d9194a026c07781af033902061ef81eb000a32ac0be84190a7217d44d983ab0b42329a017c005005e02b405c81df010234ac6548173256634cc184932505e60bdc28f8d1d19920be400a803b009203240628d2d0312346a0b9cd1f1a56077c05d80b9015a064436a8d2d0c9e144c0c9932505ee33241248172832734ac0c88d2d0a2602e405d86d50c9e20c468f80051952077c05380b3015a1c7438c871b264203240698cc91a3601140c981f70405020604092f4840708a40e68075059e043424e82690059064e05d80b90da206441e04173819220ba040c44f0326020401780b9015a1c64388820303f605cc184932505ee00ac18b841b000a330c6558cad1946147c249c03b080303148d3431782e64c9403641738e3a1c4418b83c3032605ca16dc1b3143905ce0b982db1b0a0f7c2008dca84071c7438883170786064c0408483005e02e405687190412080c99282f7005601b41de841b85b619e489543bd800a32bc653913107562dfa101c20307be133420d42039ac6341c1d58202862f064c0408483005e029c05c80ad03ee081418b836d099605c42498015008a0bdc1de44938176029c05987190e2201d40a782db0cf212aa1dec3bd07be4bec2e893611a8e337c35181b3147d106e5a58b430d464d821deccd11a7235a46c1436d800a1d3c8988cbf19564bec658932503b235a46514317805e08140fb82d70e96184c0029131197e32f40bf8caa832700bc18b81931b790cce1d5934c832700bc05d80b90da202b420d871d0e22064c1e1802f017202ec36a864f0da2064404081df066607ec036836d07be0ef46828d6f1a6e03d428980d301421e6c45687c3033a06bc1e0c367269d0ef60fd8005077a0eac16b8ca6877b094405c80bb0daa193c0c881df014e02cc3a68b4b16860aa428384e50fce114402888630f4202841a684c500ea16bc252436d83f6077c6c08d391ac6341c28980d3075606e2199c71d0e22064c1e18191005e00143a6820900da0ccc2d283c122610cce05d80b90da20644115836b269d064e01780bb01721b44056841b005e08140c881f70102120c0c983df05ae05f20c9c74b0c26360469c935b1b0605fe2fe8c5a82fb1d2c3098005226232fc65e8cab0bfa2ef2044c00522624bec6584081a5ea1c4401780bb10621c64340871d010235b46df817d066602ec4188dbf02fa1c4438c86810e9e07dc9c78c6507be065c6bf8a7b264a0762040c02f017620c438887190d021e240ef80b9015a1d3c38e836d078602040fd8da502fe0b84184932505e60bdc0ec82f90492064c1de8d6b1a0a34dc9498d4d088e03d40d9803b018a00340448082877b0eac6878d01198e1954062882e832700140c98caf05b635ca0c9c3bd03260b6c3b243bd96922de40cb8a2a8327001465c8ca3195619540d98a2a82ff1c4438c868102e605fc16d81931ae5020638e871106da0f0c01780bb106202e405684930332030416d808105e50db601780bb106208141b6433387860cca0c9c3ab09320f7c683417f83260f7c9f14173800a32c41ef8494818305cc6c1402f805e01ec19582f7003a4c940bf806d01d214a405f4081877a020406043bd8e221c643408d730e361c442d385cf16f22da43b292f91b6d05fe017807b06560bdc00e93250e9a05fc28580e90a5602fa0bfc17f06db0b5c0ccc7110e321a040028caf198632e489892d682ff00bc992874d02f3064428540c186c61692044d35f0f2501b63a6850a80934c7c043402f8e321c44017806d256607ac0f487d71b3a359c6bc80491a16253435186811b3605e432a819917ad01b60448d2503de03040368cfe811307ac0f487d71a1601b64a6806c805f0014044817f25660ef426481a90e3a1c441e183df005e35b468883ab169d00be1ef84830e3a1c441e1849501c200bc2e78bc306da1a8c1d58d74899b020421a85a4810317449b183ab1ae100be1ef891516862d2c27285d106da1a8c27380f51aea372492882510bea160c936814d0f661ec4443889b0ede1fc43e2800d05ce0674017808105f206bc04d8ce2899300140d4871102fe1c6434083bd25661c7404483c307be13246b68d111b7e05f41d58b4889930ef40bf92b307be1c74388808907860b5c24a44998756343c68c836d275d12560028caf194e4f9466143bd82fe4acc38e871101120f0c0028cb11af235fc6b18d0701ea0eac0c98483040614d42fa8583029a1ecc44387e5059e353c1b0c24b0545080e9ad8b7e83271c643888d7d0d020d842e78b7882ff1c74388808907860014198819102fe34946958ca900b603840c985370779064e68f8cff07561c4438d806d1a52169c697858d0b922da20bfc08902fe064c0308537279a0644198874d031e038424a41938e3a1c441e1806d031e064c036883103220f7c10184978e9a142c1e0c507008a44ea101c5110e96) (q (ReplayFast.packedGroup 6 0xbca0a5c1eb0e3a1c442e885a517fa0f0c0bd89db043e086c2f280a122a6217a0a3c74b0e9e00bc21e800103d61d3419f81470296053c02d817100ee035c05f852b0a6a1bfc0bf83df02e6106c3cd88ad0f861fb40c480070b9e068a0c4c2e705da0bec35182d11ac105fe6c38d391b0210640bec6d9183105c601780010e961d3c21e814703b205c41ef874d064a173c2274173881236c20b8cd3919a210640d984990ba629220a7c005198632c465586a307be4f720a5c02f0e961d3c21e814b0406077c038817106e235c20a3c19b26364692000c14f0e9a00bc000807b066e0bdc0a38249002a1c74388874b017607dc36a86d10786193c0c481fb03ee00146579131194e200415283ab0809053e3a6874f005e000403d833705e60bdc12c8329028e036400e82e103d60aec05f852d0a72053c0b982dd066e01ec17982f9000a32bc898921f0bd60e048cd4173800a0b74659414f8a6e14b438c87110e961d343818420828f000419b807b05ee092417982f905c200bc0f581471ada363c6a1841901a246748a882ba828f1d2c017874d000201ec19b82f305ee0924015801d05f21c643888173014e02ec36a86d1029e08140a3817d0d1a1c0c33e859d225105f60028caf1956491c20c9150828f193c124802b003a00540f580050e321c443a5874d1966359468493390d1a03d415487030cfa1f9c265912910c601d42c187b502ba051a0a7c0a70e961d3c21e802b003a00540f587190e221d34104817d02fe1a34381867d099644a40a7807482ff001465f851d02fd05f6015801d000a1c64388874b0e9a32cc6c9868d0ba21c0c33e85a502a644a20b9c74d0e9e01ec19b82f305ee09641948249003a0be417081eb000a0aec0b98539017e035c0bf8cb282e71d2c3a7843d03d605f40bf80d7017e14b4309818f1ade34dc0b98d70831f07ac0c9879d11361f8c3a5874d054a193c36782dd0e0505fe0028cab248e4db20bec0050e9632cc69d8d9301ae174405f852d0c2605fc6c84001805e1c74388800102fa35b46bf818f03ee0f0c1998d10831f35fc1288d8f1a861064068915082fb000405d80b90da21b54017871d0e221d2c3a6817d03ee07ec1e1822905b6063c02281898d1a062438142db83f607dc3278d631b06341c2e883ab100210141534229805e08a416784c900d908a63a7874d064a1c7438883c3000a32c46bb8d631b06341c2e883ab04522a5a0bec001017602e436886d70daa193c05380b3005e07ac3a7871d0e321c443a5874d087a05f410283c30b4a0b6c18b83df06ba011434687030cfa132c03a815d0782131469b929d083235545d3880309ca46b2262c3df03d6094490d87e70fc6218c44d87a10fde0bb417384e505f2028456680d1035e4cd468043c183d6359468493392436470c987435d800a32bc6598cab194e10641d58b3e862f081418b42db8e961d3c017843d0e3a1c4400080bb01721b54368817d040a0f0c2d2864f03d61d3419281d9062e0f7c16d835d1a6e1edc667435da43609443f387e310c6226c3d087ef05da0b9c27282fd23a2028216dc71d0e220f0c6b28d3b26720b6c66943179aee358c69c8d07083203441d5935282fb1d2c017874d0d1a080c381414b8e961d3c017843d040605f2000c02f000a1d3c3a68001197635fc1ef81a106ba052c29c85f1225a0f0416883208297001465d804507be363c0f58dbb029622b43cd83171b7200140c48cba862f035428b80a08297001465d80df0f861fb40a582f9159a48540d7831719ed0d766bf8d8f0e9e1d341928cdb05fa2aba0d0cd7f07be363c3a7874b087a350c20c8ba8810317c42fa805b034100060178081098a44b400084c9059e1dec89681eb000a32bc0c79131197e094428e835d02ee22b43f0881d099a4a842d244cd80ba0f7c0f580050e321d3420b89b3074e0554013801301d6068c3e388870fe20b9c17c82fb195a140416983d10c8a0a72167c3df005e07ac3a7874d064a133416782fd018e2a9455585d109ca35c405082512665133600291310bde328a264c3df225a00143a7874d1966364c2e882d10642354455282ff0ef6334a000c0e7225a14b40f580050e321c446588d771b06016c28e85d1030e000402280750996137433e85570d9900060028cb1030e039c66880c701421e643cd88ab115a1e3c3e180010c1a08fa000c0c7035e067c168800119ae020a262c0810a5a4f04101449983d635dc6688d390366031c20c8495844a294452487d509ca4c22101c74b0e9e00bc21e81eb00e2077c10183df24ca12542e88d47083203445d384e501421e6c45687c30fda052c17d82d11ab912563a5874f087a2e8c20c92b6840701fc3a5874f087a14f46bb8d3917664a8a0efc74f0e9a0c940ec81df07be080c22785d11a8e1edc66f444f97462a9420c82fd1995080e69d8cd31b2606cc2e88a3683bf35dc6688d391b0606cc20c85d1149101c60028cb1196632ac89883df00e102060178081092e080c6b183df005e3594040805b0e9e1d2c21e806d1a6e035c0228419174617440ef8d70840700bc04084970405106e28986528783011406f805b0e321c443a5874d159a08cc283807509ae1314381867d0d990c5e077819c859f1d3c3a6832519a6337c2e88aa504530b4466b4203805e020402d874f0e9610f403680d7008a) (ReplayFast.packedGroup 6 0x1d3497380ff19460c9420782fd156208042e48cbe818303b40af814280e30b0c0384089807e0032038c00100e201e40fa81ad004e4bf48fd818d057e0b5c002874d197632c43518179198501c600281a900020b5c0c682bf234201e40028caf197632ac65381e50756002c661851f0d4632c49758309264a0be46568ca3018a01b601d8048801700141988191197a0d3428980a10f3a226c3f1800b0552092412882f71961002e19880050c9e1b3c3738cc080030014000800b059232a2005c001000a01c400082c9029e0f7c060806d00024c6400280890016488c0028cb30e9e1d3465683210295002e002913110b6002a044c005196632ec3a5874d1986022489686ff0291053e000931924190306161800080db01b4904800080e30b2465a406d8e961d3c036843d00024c640388d8f1a8635fc20c9212810303440628cd280e30004036874b0e9e10f41649319000a32cc038814f067614e42fd86d10dca3302036c001000a03040008005010201b400082c5263200146618cb10d460f7c8d2406d80020cb403685390da21b9c1628147800a3302036c001000a01b4060c2c5196901b6000800500da02061628cba80db0004162836c805f01ec89040018002001465482dd1a610006000800512e50006017800503d6000404080c103f644b40368cbb1b1e36fc6dc851901aa1b64050879911561fec4268147030e037c02d823d048a1dd42fb817a828f4a946c7406d805e000404080c103f644b40a3817d02e6147c0f5800500da32bc94e8d6f00b6037c0c386d9047a09143ba85f700ea12bc2a7885110461e8c20d406d805e000404080c1225a1d2c3a686ff028e07ec0be817300da037c0c3833880db44b4002871d0e2232f436c806d01b205dc1e18ca707562e720bbc1fb02ee0ce20bdc075095e153a0a3c74b0e9a44b437f81eb0e321c4420b81470a3e05cc0bd82dd0cf222140bf929d1ade0d4c40188630f42106a0bfc2dd03f60f2464c8b9d0eca0eac4a68d1682f7001490f8cbd01421b648cc4173800a49946594149800a32c465e83df0d4644620a3c417225a07ec0028cc31b2e371406f82d10a2603546b0817b233a338c17c82fb159a361c11c81890be103060028193031e0204000802f000a06640a380c1029232fc16e8dc68293147c0f5871d0e321c443a5874d0ba216941e181f702ee05fc002814901b208f412281af039a17dc65285e501de21940cf88230f9505260b891d301520284122879f0bee221c42f85e4818300bc0008081028e022406081491b050306040818f0e3a1c442e885a5018207dc1e1414782e6051a0ccc1eb000a1c743888cc31aea372402d80df053e17442d2818705a20e9c1e18d6103ee450c1258245035e0a8c2fb87e710c61f24430819f0bc603ac2c18156831f00140c7819399760b746de418f805e0204000818e82ff0b7437d867902fd063e0be87190e221d2c3a6818f05ba1bec33c817f1b8d063e0cc83c9077a05dc0fb80610d3d05fe2e88c6d18d61ae4632417d800a330c16e8dca82f735840638301233905ce03d80051966364c06f818705a217440b98015008a4c0417a4173800a32cc02d8d971aca1c64388807505ba13441754149892e1dec16740c1805e0004040814702e6147c19f871d0e22052403b80d902f60f0c1de805b092e02fc2948403018105ee040851f0292036403b8001005e0cfc02e80bf01820b043bd84968183001465880c10a52125a0a4c02f0102051c00081eb000a08a41678cd11962030406380df092e14a40a480a082e700143a7874d1986361c9968dc905a217441908d6102970bec5524147800a32cc6bb84c9092d0206000802f0e9e1c74388874b087a02040a38d6d1b1e350c20c80d102e636ec10283c31a220eac5af4147810200bc0a382050e3a1c441e1874b0e9e10f40c741478e961d3c017843d000200140bd8cb31a76127c0a58d9281031d2c3a7802f087a00040f58005028e32ec6c78d43083203440d081731b7605f402280d7010214440cd417d9a861d3c66d81d9036629520b9c0051976016c6a181eb0e9e0a7c0508bfd17521e640cb88ab14aa1f3c3ba81d9044a088406b85fd02ba45146dc41478e961d3c017843d000207ac002814702e605ec0bf817d1956352c02280d7010221d403d80bd0a560bcc6a282f901aa4a220c7c5cf0b4905f60028419031e32bc02280d7010235d43a5874d0a561bfc0be8d6e831f034420c81eb031e147c0c9804501ae02040cdc07b017a0bcc17c919c832707ac068851f01421e7444d8839083200140c985f50b0649b4653894d249a32e20c9c07b000a02f429582f305f248c20c7c41903d60014661804501ae02040c4c07b017a4aac17982f9232905fe2ed81eb0e9e07640b880bd0be217d42fb858302fe34dc6a588751996031c050926d0f3a340444d894d107249346a0417f83d61064068817f199e06cc24a417f83d612540d98ce30a3e49b40508cc70f3a4a3c44d84470caa20e424d417b8e961d3c017843d02f64adc3a5874f087a173c951417b800a32ac89892a282e71d2c3a7843d03d600146598d651a76127c6cb814b1b2605cc02280d7010234ec03d80bd0a5614d417b8d911b1a092406993b482e707ac66980c501421e7444d883902e202f42fa858324da34244a6926a82e301ec3a7874d23d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc6c937460981320762081c1030a2e148487e4103a216145487f41018052040408180650bf719b433887248bf318bc392431ba42a0c6c21945ef86361ab41ba445d88ba116c392443b83160912219c43b08661d5a2f5c5290659158e0fc85628bd3092c9a2918b0545178e3c2851706a117863048244885f10bc3ab44ef806213ba1efc6f70dde1d5a0cec3df03d606722e7c2070b9d1766111808525521f422e7c33d2281172e64b82228b9301c40cf44ef89de01aa1f1c37b07c5170629482ec82331e943e7811904420e548bf8827083916c637886ed0ead16963c28176885710ac3ab45a18446115c3e945718236027c1b64563839a060411e4561874e0b522a9c1f90821153e1d3840a8647183c3ab431f86461d5418f454b8aae1c0a29dc1d10135131620b840a88af131408d445588ae1154392433b80d646dc19d452b867a104a288c813100d13c6063803b06024902277c787255202120a5c04d039a052a276c72b22f5139e0f1921089cb147492940c183c6030226fc1e325e50ae60f182b889bb001489844d791461eea268c8af0fe9133645787cc86bb226c1ae44c991361f6a262c89b0f510d464558350867f22ac19f44ad9156210a255c82d105512a64168810894f20b43fc44a5905a1efa24fc86b10d112664358856892f21ac42044959126220a227c89310f110b6449883e884f224c43843bd91620ef21c0c82307011086411888a8837208c432440990462142202c8631111100e43187dc87c3221c3ea434d915a0d321e0c8ad0fb10ef644b870e877321642ec438190a615c2006c77700190dc63b9800c86db1dbc006435d8ed600321a6c76700190cfe3b1800c8313032c0c4433b81ea47f219cd2e123e50cce03d915a861b01ec18642ef80f60bba197c0e722710bde03d82f685e301ec17842f380f60bca17ac07b05e90cb603084a682ab01740aa415b80ba056a03ac05b00e9026e03b809a82b301740ac415780ba055a0d3c079034d06ae03c81aa862f0184254430980c212aa176c0610949002e271800a85d700143b842db88b24522167c04b22750b1602f910c8583001465f42bb800a32f214fc005197509260028cb8845f001465b4229800a32ca112c0051961086e0028cae8407001465641df800a32aa0d6c005194d06a60028ca483430014651419b800a32a20ccc0051969064e2818756832303440778165036205f6019817c831f1ac43ab4189a62a01aa0b7c1f700ba05bc8e74187806605fe066817da55a1e1c0bdc8ad0f4e046a0bbc0cd255905ce21c87570d620f4414e414b81b201dc04d823d02961ad41f68320829f1d7c8a6414b81b201dc04d823f047a1ad418e912e82930fc435a832081bf48f43f640a18ebe0fb488d408b8d6a141a040c5d3044501b60fd8607047d019603084ac80170004032800123fe0004216832f084e0ee420892b5040e01b404082d7001502262ab850680170e9c00582bf00da000419784270822081c216834107ee0014655913119622fdc5e183e1083a209c4578809257e0f144eb85531651002e0368001065e109c2088207085a0ee495a800b01030c2499291ab05f20b5c0028ca9195644c46568ca301ea00ec0d980c50106067c3c7807191561f02005c001065e109c20880ad085a0ee495a82d7000a32bc65886a30016330a036c001077208ba009c0c723220bf4901400180e200048d08005002632ec6ce8d8f1a220b241688d6d1ab20eac12582a30fce218c3cb806d03ea47ec8e08cdb035e031c180803b010501b600080710026001465d82c91ada0b446ac824b1b3a468468883ab05461f7c45587fb0e3a1c441e18d8f031a0afc3a7874b087a350c0688419167e0d2c17182f925d635fa009c18d057e468403c874f0e3a1c443a6814900b60b2416e82d1078601b40fa91fb01be061c8e081ad065206bc0e0801325d60e9403a8d170102335c0448417047224cc0f7808b233a144428e84e50be235c41d58a968117031c6704089848a17041ed40819aca33c46698d511aee4ce401f82ff04960a8c3f388630f2e022a036cda30e961d3c21e91a10e3a1c441e18149031a0afc2d284e509ce052c0f781770172029c0368d3b1a6e34d41d5927526b21f9c43187a10ee60284063937301da0222036c1ef234201b4973814f01a21064050919d0f320be445592eb159a1f3c0d7817280db02040b8806d0832335c8ce406d99a635446bb82ff00d905de0a58079035a03ac07f81771a6e34d467483ab049600fc1518179801a48ac3f3417780f206b407f91c1035e07bc8d0814f01a21064050919d0f320be445592eb0f9e05ce110815f259e0bec677414f9aca33c46a8933904964714060414ba34234046848d0303ca034420c919d05f20bec9758d068293063415f91a1000a1d3c3a58cb51966329c0a581ef087a491c655814908324bac17c919d09ca4a8a0a5c1f5238207040d791fb234200146598ca723a6328c65281ef0072052c0418791115a1e6c20d80a1197a14748968cbe8297001417c82fd25d632c20a4d1a1000a32cc9238ca7195607bc20c8149194a03b40af814b040232fc28e80a10f321e74455889b0f9e1ec41138143028a0e9c2ee85a4829700148d08ca7238206bc11087d30faa226c44387b10f3e051405085830a2214742fa8cbe829300146588cb30e9e) (q (ReplayFast.packedGroup 6 0xe5c1ca803f04e215c2127c88f0a861b8c25884b50a7e1514257824f110d24ce2148244849f216c4ba8745114e1dfc499824f0b8924ce02f805d00b6383c70b816b08fa084435082d30c9e2494706424f90b625d43a288a70efe227c437824f0bfe05b2494c6a105a6193c7298925849620ba127c5730b06043c076858108fa1a844b2863b0c6a193c127488f90b6150c37189750e8a227c43784b1096a23a405980a500b6223c4558ea30afe381423e8965124a221c0af88a3048a10e431a88bf0c32226a492c0b70166238e2d785f28dc71b8c44786f3816e02cc2f846e3896a14fc47186e30de602dc05a80b300be017402d801f003a17c47368e1f1d823a2432a89211c5e07a48f28eb30fd20bdc73d48e3896212d405b80b300b6238c2f88ea09247109420849218166006c2074915816a02cc47b48e391d2238a489c2d90dfd23de212841291e70e841f7812707b523a605b80b300b617c416048e38d5a12c425a885b016a016c00e875711c60fd41f982f105b20b4c346869311d223ac3a2889f10de23cc4898e7105fe376c2ff81d11c7123ce47b88ed11e5244e18082fb1bb207442ff8e3691d723f4489827512d123a602d8e4f11d2227c3a2897691d3016c00e83f5016a0bc472683f322fe2454474899d11d5245617e8dd503a217fc71948e7a2fe0e52471c85b0bae239c3a2847d113e238c437868d11ca23b630b8634901b20343a248d7875648ca45fc7570166029402d801b001e0fac21883ed07de026c0d388bf11aa37c46e681b31bdd235646a8dd3036e389246ac1bb0362374245fc8e711ae23543a2847d113e238c43788b184ea18ea127c24f089600fc0069327093522be05b80b30be5115e22b808490b71d2442d489191222462434c92d0a8624d242dc5ad10b5219602d8e0490b721a4432885b115e04f42dd83cf122d22be43288ae90b7219405983d9014a21a40ae824510b602dc059805d0be63f12457c5bb126d22b62f98e4490b716ec42d48658166219405b85f3111d22ae02e805b1c41228e02d8e4691371ab44b74897896e3fba44ac6ad110d224e0308893096a12dc7c4489380c2016c6fe84b11bf522462a1891c826f04e409b91de911f018402d9107111712d475f48898d661d5a443c8c50a86233a441d207268921e69bc834e90cb02dc059886510d2057405980a510e221a42dd88830e8e1d2402d82c110f23ae4442c87d0ead220e3a4815d00b6220475f887990f2058c83c48818166029412283ef047d21f605b80a50d5a159a43cc05d200d21d60b081631eb121ae02e805b1c3e21ac722487187b20912435c15f1c0521a62df88d290cb16b42f948638eae003c00e86b10d6a0a723cbc3f50f2d218602e885f82c6059479c485b927222fc10f892890b3058c0b28f3490af232c45f848d1181214e030805f10a3189433e481f816e029440f484b83d207ac8b64845a2d6107a06bc24b0549011602280d700e90cb629b832c8d83031c94844eb89d61b04202884a908707a407a814c908307c447d483f81b2070c04d483d8af21c0623087248dfb1bf43a887008fd31a8c128882f054a4a043f4834708421b0241dc21f046f08dc3a2423b84761574309483989c61a9241ac89f10de18d2418c5730e721c92416c6190c691a1e31286868ef71dec1cb482b8712048c1d248298d72187c352482387ea1ad404c83248953186431b84a910e5208603b807b0d660a6419346878d0e191240fc6e50acd20461498646901b227c8bf83fe8ff31ab43fc48098c6e2016213880c90070de408b8396900301dc03c81da8fe30fbc03b80790fe10dce1b9899c8ff7227c8bf899c8ff301f403b855b0a151fd630c86368fe308e40ec47bd8e621ef232ec65d0e491f8e1f887e28fdb1abc19247e385160c9a384c7090fc5098e39582628e131c247a781b71df91f8e3f1900e84c70ec43a1826311511fae2b3850a8a231cac1bf83970a220ec23f3c07700f207623f1cf3f03763bca384c1b103663b3a382c7050e12164a132c26504ce1c923efc24b067d1f7628f924c8fb703d467547d983e64a423ebc0c701a2374a3eac24b04f51f460ff81a68f9b10d421490c2891f03d40f491d725220b541a6927f091e0aa2383c41f104e20a48bf88a10e0d1f2e30c911e8f9318ec3e3d11d0e811f160fc85a904891f0e3be88a48f8308dc88b47bf8d621a823ddc6170c3e2e3222bc4570f251ede1ee87928f671ac432247b1a37205123d6c2d31d751eae1a687868f5301ac3c392a927251e9e02b802c8f47110c22090d081bf0d2c06f82e68f431ac4325479f849a0bec174479da47e0d3a36cc6d906a51e2629787888f373cdc2ce8f308f330dcc4144797813207723c8c6170c6d1e2622c832c895312a41ca477b8e1618d23bbc47d0b011dd639c85a68ee71d6c3ab43eb87d61d5a3b8c47d0c951dbe19a84108edb227c3a1476b8eba1d5a3b3c12d0b011d96314862700591d8e1168612846f4b8c20f422d846e08b405f470f825e0e92182c34506091bbe1bd83e88dcf1cfc362c8a111011b0e30c86a887cf0cd41f3469f8a3e0d42261c45109860bb234cc6991c2a07cc70f469983de07c474b468b8376020a339c6731c82030c7814673819603146f1466d8d6a1432335c0ab01521b42333c1ef0756050a329c0c70f5e4aa4043431b81ca) (ReplayFast.packedGroup 6 0x125e3a284bf0677125c453421180b6027c3798eb881ef475c47d882f069a46cc32b865101ee03e415183bd026e227439f88d08313027c257805f00ba062449b857f030a25b419d84b3119e032c10890a31fe2092c0b193450f0a47dc273848b0549084601a88e910b602dc052805f0036003c2b3881f0b620e8409981d311e607241d382112152406478585230801084612580cb00ba0ae415185e91fee46cc108852311f5233e01a885b030a15fc474805f00ba006c00788cf0ca621f440f86f50b621dac1d09069207a41347df81330a46092c06688f303920e9c24790108ca7061405980a520c610ec11f84350ca5233e0c280b7016602942b3906305b210ec11f8653839a432c20b81af09e23c6a19dc85b030a17142c180b701660294030833b0ca6159c83682d9087608fc0e690d3082e06bc2788f1e8ca7061447480610ca641b4356876a8ca700d442d81850b8a160c474806100ba006c007887d0dea16c43b583a11f82413c09981d311e6072478083a720260c043298842867700d4474885b016a018402f805d0036003c00e80cb119e25bc37a85b1074204cc0d781d311e60fd40e483a705e225c47ea901b02c60cea4b8c06100ba0ae47748fe300263f7a4b7c0cb00c201747fd816311a24d143a287850d261a3444e91d9118e232c26f86170e4e03dc07c83bc919f032c42d80b7014a018402f805d0ace42b47fd824b02c623449a288cf0e8a1e1445291f70efa139c15286bd0db525b60c484af126e027c4b784b305a6216c0c288e9016e0294030805f00ba006c0078fcd211a41f42b3887d0b621dac1d0896d206925be0c484af030a15fc49b809f11d202dc0528971211625bc2b3887d0ed640ca4b8c2d3126d25be474885b016e029402f805d0036003c7e5908b20f6159c2d883a112db0ae409983a711e5255e3468566926f062404f8937095e0184882887d016e02942b3805d1ffe23a40c2876b12ca41c249bc189013e12bc47480b7014a0174259893712ae43dc0c2856710fa1dac833896582c6234a3b5c43b11021daa4abc57f0311253646581270bae239249bc57f1fe906260c486f31f55218643081e3241d19fe8bf83988cf701847cd449f8cfe1c4c33d4189813e12bc42d80b7014a01840c48f970ace207c7ce893700c23e5c37a8f7b019a127c2e98952893f00d4030805d1e623e5c3a288a7093e18040b181e30bae4d143c287870d3e4aa47ca808509ee3b4a49bc061126d062604f84af11d212cc3398f8d08fa062447cc2d31ec506263cd803500ba3cd4474885b0ffa105c47c818907a223aa0c4c745114e127c300885903c6175c0c448f9882e033417c86b507da0d2c3ab87ff08722b9c7ab885900d51ff602f8f6f019a092c02e8f35016610ec7ab885903c60ae49a293bd074e1e147c391f70a560a9432a8fa8887702cc052843a8f370b647bf4673816e02942b3881f0ce6017c7b48f930caa148c36b80b5003a1e6c7c5844709d61a8c17b8f768f37017c7b486f51ef2033436b80b5003a13dc2d88ed10ffa0bc47bb82fd243647349c946738dea1b5c27985010b621e6c47c8fa30a4619ca47cc51b0ce71ff4339885d831622023fec0b3014a006c17c83f507da069c12187fd1e9a3b3442e8f3c8ffb0174066919b069e1ff495493931d8e078c762479b8166029402f805d00363d9c7948f6d1d92033428d80310f360be41fa83ed0092069c12181e903c640323cdc05f1ee63db405a801d05e23d9417e86a311f119ce02e86731e763e0c7ae8fa31dba03340b181e30a3600c4907467380ba016c291894d0ce63d547998f7d1daa058c0f180310f35253632a8523016a017400e844709d61a8c1788f2b1d963dd47a580310186058c0f1879b80d62b9c360424f83a6026a04fc24f00c2017404f89571ff9027e3cd824f129a02dc0598061013e17cc7cc493785a63d8204fc545049e21a449b818b02ba02cc030801b01da255c837809f035e06c40d39028813f0184019811b013e1e2c9a28177211e0b3486a44578376115a4abc79b115d25464a89013036e3c024a8c1bb03623bd24a7c619106925360c289378f3612bc447c85b0b891e6e43484b7049e150c030805d111e05743cd89370afe3fbc49cc16320bd24de474885b01660294488c881048a10e40c78910923b437493690228f37223c0ae8869096e093c2a188e901660294030805d0f3624d44408245087224dc0b08fff123a3fba49bc24f10d2223c02e879b126a02cc0ae80a5048a10e444084b70a8623a403088931f36247648e863f0ead1e6e0b281630f3524d6030805d1f8205847a9491d91d2216c05980a51102091421c89118eae226e356889b12ea259430c88cd906a1d12447c869111e16bc25b885b11a21d1444f886f11991dde2b98776919b15cc2c0847d118e18d430c88cc911f216c087818511a21d1444f917f0bae22cc09788b707fe22ea434c24f00b601843798eaa8dc7160c2f945718d6a0264287424f8a861b8c447885b12ea12c425a805d00b6093c2d7818b128a24d423e83d707a60b641e68869122224742b88e1306f2098c20c8e0a8ae31b8c2a1885b079a24741eb8869090a25d43a288a90956227c8bf84b500be016c2b88e350756107a49ac0b70166016c2f68ea08ae305742a1896507ae0f4c1e688691222247410c8379027e))) (q (ReplayFast.packedGroup 6 0x78c3a4818500be39ac05a801d0d6a0bc416c82d31cf23a1c72c825105f6034402180f7091223ba33dc3ad00b601840c48eab016e02cc2d485f48a57104474843ad8312018402e83ad096e12cc2d485b90b6e14ac8818ffb0c0e16264b2906c8a57018402e86030c1a3ff4837816311a22304394873f113a202c2c9856b11850eb60c485b9001206242c486030c0e181433d852b000a16a42db857f1182234439483ad0eae0e8445b918511750eb646887290196018402f805d0de643ac7f890a3091a12241d646f38e5212d439f889f113a21bc40587050c6a1ac4463467b80c215fc2cfd05f096a418a2c4c5890b3e12d42bf8657a1ea1834832459f80c2167a2c4c0610b12167e2bf90ec8b13032c295805f00ba16a42dc85b70afe23044688ff3214a12342448729075b162439f889d04a60eb22cdc2d9219914ae2bf806100ba14ac25a90ed1fde181c49c452b8a5643d47f8860702c6418a295c6030c1a3fcc0b1906489df1dac83344d787421d5a225c0b7014a255a0c4c18912c111261fa88f08013135c004806100b637f42248f971f36224c02e8f310352062405980a5089623140b18f5305a60b6411f8881048a3d847bd81af082e10e427887570a0a3b4a225c1890012018402d8dfd08923e5c7cd874909ae257c25b80cf1126017c7b5815d0b5e11f44a0844b12b1135e004806100b637f42248f97096e033c44985b900b601846fe805d1e623e643038f5302c63e6c3a4805f1ed623442d4847d1182231c225c7290e7e227c44e886f10161c142c986390ada15bc01a824b0f564d12224c06100123e643018448842301847a08f5303aa084476944498312002433d853d095e02dc05285670d1a256c42d895f0e4e1cfc452889d085a202c25c84650b0215a42b991791281002600484b508923e9c7d586030de5112600484b3031212bc224844b00b606a4339444b896a02cc052805f00ba3cd47b7844b118a058c7ab824508520f247c383ab1231112e47c83d705b21ff47bf4449801212cc25a805d0892180c3038f5710b216e4469444980ba3e9479b8f8f0c1a3d6443a844912423d0a224c0cb0a023b6412ac1b309dd08460d988b28013084400485a910b500260c4805b1c0608442d785830b36167c2d4805b00be37d402e8ded035202cc462895f09ae3804432851504aa112445788fb1c0e48b48d980090cae121c39f88a70efe05b416c8df705a637cc225824b125a0a8c20c83a70a5637e2225c41707920f441a58919121209b41398136801300244ad44498166029402d80d301aa37c49618df684ab017402d8ded016602940f781e31bf224cc6f8400980b6017c6fa805d1bda06a445780091c0e0ddc32e421180b6380c2578211111e016c02f8df500ba37b43038df10c06380444988650a2a12c40698949091a16242c883ad00b61d2402f8df5049609541298df310da227432086390e7e25a21d6c1e3105d094e12a825307790026948928509360024225844905aa0eb445048af8caa4a44942849b0012112c22482d5075a0ea4450c73f077a2272108c5b900b622bc7014189816e02cc02d85f7013e062442d88e90422380470188e309ad214e02e805b1bda078c05b80a50ace017c6fa80611bfa1bd440f8df71c0e03442918655252e126c0048cea89af12bc05b80a510fa159c02d805f1bea01746f680611bfa17142c185730ed616046f884f30a02078c6ff8dcd0a360314432881f1c0e4a5c3ee42118bee23a442d8189013e12bc05b80a500c2017c02d821109ae3aa42b3887d030a17142c187ad114223ac2d88853093e232c10f893091d7017c030805b1cce017470c80b50036003c00e83a102660f6c1fa81c9074e0bc47158e75236a210a450c05b00c202dc2fb80a5095e3aa42b381850036003c4508133119e0b4c2d88693097a39541fa842d11d622948c348cf80c2016c75648a1816e17dc05284af0ace016c03083a10b623ab23d6c01b001e1d741f5c75707d60fbc09942118422062404f81850f5a253432a88a08f5b12bc05b80a500b6233c2b387ad1cb1233e257885b00b6233c2e28ec31d7623a442d887d10a702dc05a805f00b6006c007801d0dd61ba43ab83a102660fd4479873905be0a7442986d4919f016c467805b103e0b4c72e494d80be016c73782d31c952286291818510b6027c0c484d7042212bc05b80a500b625344508567119d253629186b7030a216c04f818909ae12bc030805f00ba016c710849f03c615fc2e2894d1d46160c10e84412589228602d88a1119f0b4c72c48a191d2216c02e805b0036003c37a85b1074204cc0e988f3074e0b4c1538e0d1c9e375493f81e30d81219e3a288d08423062442d809f0422135e300886709ae05b44508745030a2342249c1810ed508461358189095e02dc052805f00b608442b388cf09261bac16f49378c4a191a487c05f00b615fc7324493895e084443e80b7014a159c48786f711d2016c00d800f030a1d5c1d081330392074c7618e311bd2148c249490f80be09ac02d82de919f12bc05b80a5031208442b3809f11d2216c40f86f5030a16c41d0805f00b6006c007813307ea07240e986930d1a233c47580430e8a227c8bf890f091624dc6eb84011c4d24de02e805b0caa388c7468deb03c6249e06883010091243e48783ff124d233e09783f511d6) (q (ReplayFast.packedGroup 6 0x169c38285b10e720e841ed4585800a3e343398f9084ab000c2578031096612d4225858d016e02942c585671f1a00c425984b5016e02942578003089616342c5856721ee176c46087470b0a09522c5c5a911811616030805d0e6a15f42d3444b8a4202dc052805f00ba3fc47978fd31fea1d240c288d10896159c3a2860d113a3efc06581e70bce193c2d488c10b161614129882e8bcf16a442b444b830a017402f8fd30ab61b947fb86550896232a108d08b2196092c10842558e9212bc35082d30f4108463cd8487105d00c62bf8030806b017402d81e703e2382a018c003006a148405a80b3014a016c0d482110bce19040f8858d006221947d384ff0a02156c3068edb1eb6058c12a89591e8a3e0421783750f2e4702018c003006a08442f386410b1a11943a48031097e10b445286c18e8a16a44a340318e92000c01a82110bce19042c681f10a42017c16c80310d82140427d8f6f1efe3e7c223879a8d833b5c766860d0fba3b1a018c5210c8207c416c858d01861b0430682d300623d347af8163110500c606180310ef21f760b189588ef3017c7a488e91e8d1b063608f7e8c83017479a85010c1a3ce47628f2503ce190416c8f2c8c83017402d8ded018600c479c805f1e5223a41698f268bcf084402d81a9006a12bc232800300ba179c2c68ded1e6a19cc79c45e78422016c0d48003006a1484257846500be01742f386410e9219cc79a8f6f03e21de476b84fb1f3e111c16c8f7f0f3703344ac929102ba019c94280f70543126c00382a105a91de602d81a9095e119433986c10f3510be21b842e8d83030c018805f1ede23a447c46418bce016c0d48521016e029402f805d1f4e3dc479c84ff09e614042b381f11f423b6c01880c30c821f747d686eb1f022564430815d0ed63d6a320c0c3252d179e02d852100ba38046f684f30a0207c46ff8dcd1c0a02dc052856700b6017c6fa881f0dea381c6fb87dd250a1b02108c47d0421129602d805d1bda07c49b2841b0bcd084601a84b500b638143a4800300ba37b42c681f100be37d429084af0422129436b85470d42193c16989251be5129602d8e050e9201746f681f10352139c35684a51be2034c3bc854c894b082c0c5876b0b5223044a3816d094a22a43a244e792ba16a44a24211806a016c25a8e050e9206a42328003016602942fb85fd0a86226c6f8818b048a10e445f403588ca000c05980a500c2016c12482110afe3e5c7cd8749006a17dc2fe85431ea6062c488403580c2016c6fe8f9b0e92017479881f10a2e033c02f8f6b095e4a449b28ae7099249fc20480350a9a1b5c350864f05a60a941258f60806b18c43208f61006a092c9a2827f09ce0a8c0ae83911ea60e9c1d583db08523e124b6c4e71ec1254e171910e8e8f018402e871f0e26169a108c003042215fc030860d1ea6016c0308dfd00ba3cc40b180cb03e217dc05985011da600c412a8f41238206bc2ec425582c60952108c961095e000c05b80a50afe13fc2b3850104221d1c2d7853d08ca25b44a98745067612e24b6c5dd12911d1e030805d1e62016c6fe82490ed625947a9421180c20174798805b1bfa09243a385bf0eae2484440821102c63d4a12ac0cb04a925a629081f10b1a2566066835119d61e148e44957816e02d400f91e5238e00024a6c6b506e924e600d800f07e20fd409949338caa035a498c8050c7524b6066806100be41f478680350f530c043d4492983de4ef2487c049116a04ec47741cf83c60eac8d782a28303060400d800f0742073c09949098caa232a478c1a71c5523ae357875691d3092c18088e8849f0294007824e91d30124043848b0f2649fc15248e388163a4243ac05b0ffa08a2379c0b500b6007417c82f1075a375417d8dd88cf71cac1f5d2bb22cd0eb617e83011c9906264a2892b068a23ba004c2ff1ce1000e0c4800900b60eb400186030c1a182c7228ebf00b60fac16c8e8887d7017402d8e1f03c60614160801b001e0344379857f1d4219ec1f547058dda1eb2379c749030a016c02f8e6d058202d400d800f003a15fc750867b0eae0e8409983db035e0fd40e983a71bce0bc401e80131cf519ee02d80611d5602d400e84f50d6a140c75982f11bce146c73d803d05fa0122001c3ad0012016c33d80031d7212c42bf8ea0800700240c483ad0cf612bc30386050de612c42dc890f0a2a1c1400188750afe017402d801b001e08bc7518e171c7a1d5c3a481e301a60e8409988f325220e9c8b448758a2a017402d857f1d46385c71e874903c6034c43a470580ba016c382857f1d46385c71e81e301a61d2445dc51500b621d635886ad12511c1605a805b003a21d40a382f70e921c14112487590ea1d5c3a48705111f02d402d801b001e00741d081330afe0fd41788e7290eb016c2bf8ea28e0b21d416c870490eb094428a80b70166017402d801f0036035426b81ad23ca0a7c20792b5088e03da26bc4d704a2017402d801b001e04cc2bf87571c2e07244798e2910db0e9c24747fd816e017c02d801f23ca002e005829e8e0b016c2bf8e808de706243028009075a02d402f805b0036003c00e82bb1cd63aec0c287490afe3a7c3798757074204cc0d783f511e6074c17883a71bca39e401e82d900263a1a379c67b075a016c00481891d7615fc74f84410b52017470e86071c86) (ReplayFast.packedGroup 6 0xbc46e783a70086384c0098e108013163405a805b003a00240c482d31c0a37a40c282cd127216a474582f111de0bf473e418980b60c7412782d31c0900262c6852103ce17dc0c4800905b20c8c1d081d30ca50c8e02d8df701a212920c4c75500b6381472d864d030a0e8449c85a902c6241413a894280131d240c482d9016a016c00e8df71c9e376c0c2893902c60bc400441898e9e1d4c3aa805b01a21bcc09b8dfb1bbe394c0c2888f0076135a09bc0b300b6006c220816307ea0fc432981a71be637bc1258043091e04dc3ed41638b5223ba081c0370062000c030805f00ba016c7338e0f1bea399429081f10b1a06142588e6b1cde18343058e3500ce24e416985a9049e0b6447786f31cc1019e02d805f04361d5c16982d90a06392c7308dd70086249a01bc0030bb612bc030805f00ba00140338189096e00dc7b58fd5215a42c40c2844b0c1a182c81f816302061d5c16982d90a0624b484c4103830a017c030893905a6093c16c88b520fa3c341809098806f062401b80670006040c19185890c1a182c32081e70b09194e00d800f0b7204ca2c2c0cb0c1617dc002806100ba006c00785851f363ffc3ab8185074204cc0d784ee8b0b032c3058005016a02cc030805d0ca63cc43ab81630ce610942c28f848ce70ae49de83a708163e12329c749000a02d400d800f003a06143ab83a1127204cc12782d9035e23cc17883a712e1190600280b500c2006c007801d1ea641c40c287490eae0e8449c8133049e0b640d788f31e02413c17883a7002641222c4c3230206019c00280310006176c25780b7014a01842b385890c823e6c24990708c8301842e58f530bcf061422545cb816e02942b386f10166062c122823f089644942c04589864612bc0818189006e019c00181e70196018402e85891e623e6c0b1881f1f3a14949074589816e02942b380050bb6018402e818508963ffc0b188c50b1216b4460858b8bba230a2c4c185118a018402e85c50f5a15f445e85a704321ce4459812f07b50c8e0818189096e019c00280310006176c25780b50166018402e8f971ff644140c281f10e920b4c16c90d3064617142be87470b4e192c39a87390d421eb43b5841320da43842c2c3ab05710c8e066805d00c23fec00280b501660604836861302c60ae43af93bd074e104c870418183020c8a277c1630623172c035413f8ee61daa081c189096e019c00184af027e040c128824b09de02d4030801d2182424418882f089df02d4030801d05a61ad4178907e827f018402e8f311f2e3e6c27a84e71f2a3d4c28e82d312d9040e0c48037096e019c00184af00c2017400d800f030a040c7ff910503e221f427385f720e2032c0b1806b0f0e1e2c1e083e1044606bc09985a907220e8c1e288c1212222e409f827f08ce0d32081c749030a062401b84b700ce000c257806100ba0b4c16c810309de1bb427a86b10a061a8432785851fc6413c86881f101961474417458580c2017406682a50fc247dc8d992a90f0a01ac2c28fcd0ed23ba22c2c84102c6147483544ef80c201742c48ffa8207062425b8067095e0184273908d21a6062425b805d00ce018425784e71ff600dc00185db019a1ab43df864f054a1f848d992a91082147408184fd0ed23c7a273c60d10f9062603380050062000c25780a500c2017c02e8f891fde427c0c281f109ce43ac067851721de1d24277858520be060430787570b16179c16c86ad218e46bc15182a50756193c86e86a108521acc3e281888bcf018402f85e7213d162e001803100ce018427390eb21de145c067805d1fde07c402f909f0b1604f48d782a30bcf092c16990888b1700c4033806100ba3fbc00185870b1e3e2427384ef21d6161482f80050c1e06043ab90ef0e92145c0f8818500be427c468873f113a094c356806121de033c02f909f095e20bc358864f0d4116160308f89030a01744b28fee89df018487590ef0e92145c067818500ba3fbc25785c50b0613bc2cf85fd02c62312277c06100be427c02e8fef01660294122823f0852070448e44e780c200c40338f89030a001400185db095e139c225806121dd139e018806700c201747f7860d20be058c29e8f89030a43bc25c874904ab10b44688211914a1d12033c25500d212d425980030a4200c402f805d00ce3fc485190f703e216343a482d305b20842033c4ef04aa12cc018805d0c1a019c79781631ea1019e277860b0c1a156c2fb825500d2019c0ae84b3000a00c4001801b001e16142c6816320ce162c3ab83a1127216a4273813305b223bc1f7904d068a24aa2c5c4b3006213bc306825502c6419c3a4805f207a000c2c681f10a4213d4830844705b21e6c82645858a42017c02e8fd31fea3efc0f385850a063b9c16982d91f9623a47f0458580ba006c0078757074224e4099824f03923b9c2008fb089df09540ae84b50966001401880030bb612bc02e858509de058c7f8844b1fe913be05980a509de194c831908b0302091421c83a310c513be05b80a50ace21f4277844b816e02942b387490b16171212ac003095e00c425984b5089609540c28f9105b225a47bc4255800612bc01884b3096a112c2c681f10a42176c46082550b5216142f390f712b20b6486545e791820014030805f0b16429c4ac90cf0dd6127c48490fa8b17018402e87490afa)))) (q (q (ReplayFast.packedGroup 6 0x57409e815f027638fc30786071d56145c12987570d6a145c209805f00c2016c73380b5003a4a4493f91910295104e05a80a500c2016c06a8e830d5a10d41ba425380be018402d8e67016a02cc052801d086208f40e883f51bc20bc406492991ce9004e02d806100623aa4004805d1c32115c20986071d5607c42c785870a2e16dc468801300b60184754800300ba3864076805f1cce119402081810e7e0b6444e8e8304a60354948923306ba0ea422283bc8827115c00485b700b6018471f88d10e52000c00981bd0825115e2dc80088827000c020805b00c200c475480d300ba38640f180090bee03b42d041c980b6018402e8e1903c603b402f8e67016a02cc20982230fa648e40608667074e0722209c0b300c2016c00d833b835e0a860d888f0849f06ec2ec4031919e016c03080090c1a00c471f421d818a115a018c00300b6018402e8e1902be14f43a484bd085a22943a288d1079a016c03086031d561d24305805d1c32078c02f8e670492247c1d58e9105b23a0c068891503261d5c6f0803905410026001805b00c2092425780b7014a0024018853d0ace233c3a484bd085a22942d88745079a017c030805b1cce017470c80b50166247c1d581c991ee3a420c2c47d0c8a00de38f85808063016c0308ea9000600240c58e3f006217f402f806100b6399c02e8e19016a02cc1e683d7082624641d58e908063018402d8583016e02cc2f98eaa80271cfc19d84ba8013160c02d806100ba386425780b3014a171442d80091d52004c4388e3e8027057c2fe88c48013160c030805b0b8a216c02e8e19049202dc052856710fa1dac71f815f0b162312001c4af00c2016c00185db006200dc0048013030a09246fe85e7119d0616257805b0a563a8c257852b0896148405b80a510fa159c02f805d00b6006c00784411c0a38840c2858d092607c47238e6f043a1ba43ab83a1049e04cc6f481c9007a1004718421d80c2017c02d849f1d8619544ad88cb09364a1410e92908a57112c43e85db00ba016c3a485cb0bce37b46f8858d10a60574272c5c5091f15cc2c04013806200dc0c080090006018402d80130646123c75485fd12c1123e0188037091e06040c28749095e000c2ed806100ba00242e2857d0b4e1cd427280130646160c01a805f00b6148426b852b096217f47328ea50caa256a295c05f00b639ac75e865512b6232c4b5821d115d139605b80b50da90c8e030805b1c7a390c2588e3e8303018402d8ead02073a8c2588eba8027000c2ed805d006e016c018848f030a02cc00480a5048a10a434c823f039a06bc21a841705a6004c29081370206060218dc4b11cd506066f284b11bbd04de74084b11d0d040e06386f32339004e030805b1d0637842788e54801300dc0188003016a02cc030805d00b600740818009026e092474d8e3f1c3237f40c5860d030207c475480130a2e3784756803d01920b64741804905f20bf40a5c2f11ce904de25780b300ba016c22581371bf6385c71e818503e218340c08e9f002616dc7518ddf019222ea09bc05b02961834723813705b238e209bc05b00ba052c3068e0b0b1a37c40c28e470e9200d4305844b0a4212bc0e7875705a6093c37987d7026d073e02d805d1c1600d429085db0eaa140c19184f50fae193c720929709c9052e22084b10896148405b80b50166016c24784d71c863aec0c281f10b1a06040098de505b23a1c0a593270936193c32a8ebd0dc21b4a0a5c0c726c9004e18d9215062a052a004c103006e00c400180b500c2016c00e80091d3637f40c28ead0e92073c6f0803d0a560e8449c865305b206bc4798e8305e20e9c0098e748a57018402d8e9b039e378401e80c50492079c10585db0a56182c15087568a57184c3a8850e839f061402d806100ba3864124820b0bb602d4059824f0326184c754875f0a2e034c1698e550496073c29541938c16064a127c939049d0a8605a806100b6007435a84f505e23a9c73a851d00920bf417f8e83059a3952004c0030012176c10587510c26140c2c2803700b60a846f445858b52000c2ed820b006200dc00487510c26040c0f380b500b6007416982d90d6a140c1788189054216346ed8dd91baa0bec47744dd8416016c9b287d7018a376a252c5210416176c05b80b500b64c9c24d864f0caa0c8c3698ec28013000c2258031006e040c00487570c16135c2c684a489af017402d8e1709623872252c5a91291123e02d88931c01112e2ed80b70166018402e805b003e006c38d8711035a479420785a70b1a137449f42a18b6e031401880370206000c0f381890a42016c1508dfb1d4606141698e53049600ec417848701ed0a860628003006200dc08181e703121634290805b088200f422582d31c0a06149b280f7264e0a82225c03d09620314004852103ce02d402d801d08963aec0a38e5b0c161d5c35a82f11cfa0bfc024444b896203140f3800903121634290820b0bb612bc02d82d9089621d47438e4f0c16092c3ab91e10645112e22084b1018a14840f3820b0bb612bc05b80b500b64d94993849b0c9e1954191832902c60c0472c8e5d0dca1b4a191c74d0ea2184c2d887be8313017402d8e171b9e00f40628e2105a60b6470688e91c25002605a805d00b600740048e171bda38840c283a10ca61d241698939035e074c4798e0d05b2) (q (ReplayFast.packedGroup 6 0x1c1a25cc0030012004c257806100b60924209825308ae1d240c588d108ca061c02f90ad21a612e4066842d114a0b4c39f908d0e5617a222bc18708ae058426284290876181c0b08061220a435c88380cf02ee07c42f144c588ae018402f90b1220a438c067892888af018402e8ffe8827004c004806100b60924257841304a60d4a209c0130006043c25787490316139403080130826016c124860f08ae12f63ab843102fe143a22bc0090006004c209818b08ae058425e82391166175446144bd8eaa004c004800308261d240c5845702c223440768033021e02cc052823d035e1d1444e880b023616042d487a50ad21c8c46091d90e52164c0f88143074e0f6c16983a489270d14211445780c2017444b8ffa8827018402d8249095e094e05b80a50316139c306876b0acd061e0c3843504a50d4e87784b72209094e05a80a50d5a25320c3c2d9030e10d4030805b049202d405980a5003a062c21d823d0c1e1d5c1fa82f1059a018402e8fff21224304790816105fe22d20c3c43500c2016c124817f016a02942f7417f816602940c5843b047a183c0bec1d10ead004e030801302fa413c03082d920e105f6001806100260024059801b02fa06bc12980030012004c030817d035e01747e080ed021e24d402f903f02ee1e148ec866720b61e3491680cd014a003c04d82f90696105c838805f00c240fc49a817f05a640d20bfc0b50166153c2f4417d80c201747e080ed021e24d40c3401380060024019806100be01740b28013082605f40bf81e303ca3f547fd8fe3054205dc7ff87850f0e1d248fb89010236001c07882a304c6257c2dc88d082ff002400181650066018402e83531ff6434c076817e86a700240018165019600cc150831082fb05f415080090826000c065803306a6115a150c5f70541115e030805d05b23ffa0bec41300260024001805d00c23fec0768165019605f2209c013000602cc030801b035e06c420981a7204d104e00d81af0166000c00484b7034e104a222c0cb0066483a209c1b102ca032c030805d12a23ecc811902b03c613ec81282d90a2640841eed20702ed0d4e0f184ee86771ca40e5c8550b25052e15088de818302cc00d81cb034d004e05a80b300c2017400981e303ca3fa4491801303c6017403081e71ffa180c02e806100b6092425780b7014a159c2d88ffe8027002400184af016e02940a5856700260304030805b049216c41ef816500663c8486b831d80620c2e9888176818302dc05284af0ace21f427b806100b609243ab85b107be1ba488481650196018488090d70d3e1692009c4af016e02940a585670012000c009830b0dea1b5c0b280cb006602d4059806100ba01ac3c287870f1a4764954922d00623ba478980c11aaa0d4c1d384c51e2d0c2e009800900060594065803300c23c840c8c7b70061004e05b80a5095e052c2b3800900060594065803300c202d402e800f003a140427b801300d61e143c3878b0f1a24041f0922d0442064418e809b07e60bc414e869306163fbc076811a861700cc030805f00ba42c47ff9101218203b41854191819601840c886eb0dea442434f910083231b5c065803300c2017c02d82df0dca0cec0c890ab0d3e42ca0c8c0cb016a0294007801d069e0be404d81cb05e2105c0b280cb00c210641a783dd0322405a1eec0b50166018417d85e90a9e42ea19dc06100be017484c8fe3218e420407687a30fbd052e004800302ca032c019814b07ba1f4a0a5c5f70012000c0b280cb0166018400d8223035e052c129c1a712a1072630587568297140427b801300c2016c1248192802702940d7800f013606c40b280cb006602cc030805f00ba006c189831d034e409480b901d2046406c7d98443268a03b409f87868013018402d8249000602d4052805d1c3203b400480131c7e057c0f1814524721f4c0a582531d52072406280d11bc23a0c0c98503085e0c642ad8374839317dc02d806100ba38640f1815f0492088c0e481bb03263782129c5f700b6018402e8e1903c603b40af814524721f4c059801b01a60cec111414b80b6018402e8e19000600240098e3f03c603b40af814524721f4c3da922d0f5e12bc0a58ea901a60a8411181af04a50a862fe809e84a7034c02d806100ba38640f180ed02be051491c87d30166006c675853f0542088a0a5c05b00c238fc05b80a50ace1b5c0a58253007201046f085011d35094e954805b00c2017470c80ed00be399c0188de10a023a6c27b82531d4e39d4185c443027d094e052800f01360be4030805b06163a0c068834e806306ec018414ba552016c030805d1c3238fc076805f1cce043c05a801d035e1e5c09d8de10a0213dc74d8ea70082110c0a5813f84a20d3209dc03900630314042401380c2016c02e8e1901da0924257818b002610ec44084390062221475440318876016c030805d1c3210a474881ef00be399c21a8e830756035416a818b1102016c03082490a7e15044ae86ad027d004e02d806100ba38640768013047218343038ea91d5600c474182d91d5900c602d806100ba38640f8851700be399c05a80b301aa0b541d383ab11c5004e0c5805f00c2016c733805d1c3202cc052801b00da08f411f8eab086a10a43068e831d223aa406a851724da23c2004c05b00c200c475480090006017470c82490026) (ReplayFast.packedGroup 6 0xc560768193095e02dc052805b0ace0c640f1831501a216c4745431980b616c47234315895e02dc05285670a3602cc02d8ceb0b0616342f685b11d7d088605a80b3079600020c3c7af030e475a0bdc0070026016c08c813703160c8c06881e302ba000c076831502f60a840db822682f705ec0c5832301a2078c0ae80ed0166016c00d83190cce48e43e98221035e06c40d38e2c8633016c0c5832302ba3a540f180ed036e0c64110431b827e475a18ac05b00260464003813703160c8c06881e302ba000c059801b062a12c4150831b044606bc0d881a71c510c6e0f180ed036d0c560c583230832016c18a8e948633016c00d81af03621f447164315882e02d4059830d879a102a0dbc7d30f9e48e41a881878912051208cc013000e000c08c82d9030105ee02f805b0636399208cc05b05b204643758ec300b603b402f82cd1cde3a8c72d8655088201040bcc24b02f2035a08cc4af05b2062c05b80a50ace05ec301860b0b661ad408c417b816a02941eb837482331ff405a80b3014a016c00d842f0eae0dd41fa8319034e235446d858d1d7d020602d82d91c8d004e0c5815d000e000c25784b3062a020408c850120ce004c16c904c8027001428080ed016e029406681770f0a476400990650c06159c40f84f70b6241a483080c10d3e07a480841198102000c019818b02ba017c08c90451df20b4c061902d05b21ea481d41198102001c001803301da04640c5815d05b23c240c382cd2071046604083150316001c001811902f6030c0668efa82f712bc279818b02ba03b405b80a5061a05dc3c291d90026021c0db8f070dae180c2b3408782ee1e1c954803302f6021a186c03301da3bec82b818705a640ba0dbc03301da05dc3c2878d245a0d3c0bd8f091e060b4c22387df1ded05ee17c80ed02ee1e148ec86670f0e4aa4019801b003a061c04282fd035e06dc0bd82d320ba0c34825417ba0621f4480541198102001c25980030066062c0ae80ed20ce3bfc0c382d3206502060658315000e12cc0018033000a057425780b7016a029400e808104fa05ec43e85670dae111428084f702321bd437586f721e643ec3ab851b088e195427583190d460bc485f4119895e02dc05284f70a02159c0f1800301da001c86790c90b62146c22380c1203e48cc8eb835103620eac1d4834d04960462222c0cb006646e425780b7014a159c13e80ed0166004c26f8583091201b42f98f230dea3c520bdc1e3019600cc0ae80ed0bee180c209824f02f6004c79182d91e290f860f180ed07c248e43e9822303763c7416c8f108827032c28091b907c3004c2cd90f881030c5400384b30006057425785b9010105ee06591b88103078c065803300be05ec20984f3088a3c3c85a81bb0062146c223878f0f2a12b41f0808109d1111627981e300be207c22285230a3642da209c05f214e3c2c40f803121521e3c291835082f702dc052856703c6032c019800501da017c28084f7214e42842d8851b018240648eb81b102f50c5600380030066062c0ae85b90386032c18a806b096a017c07680b701661e148ec801309be1b8c85c4315819600cc18a806b082609f425a803301da1e148ec84df090a0b643ef90828827032c25a803301da425c035824b0f0a1e1c8ec84df090a0d3218ac27d096a0b4c16690da84fb078c06580ed02ee1e1457391d909be122494841c3896612d401980ed00c2017c2cf904120ee070c78282d3030e40da0e1c1c305a640da0e1c05f208200cc12584fb05b241d482984470f5605da0c3c24b01864d143c291f70fbe121c15241438c02004c2eb8836819f16a42dc88c080db00e40f18031018a4c7a034c58d1181004e0f8858d028900269718744800f12bc20980030012004c0c3803300c2016c124805d0316094c22b874905a6001c0b080691ff63f8c7e680cf1fd201b4774819d0286070c0778fb280db0174030805f02c23f540c58033014a0c040f581af022e01b43ea8ffd0992145c3ec41eb8602092c2788083082e1e4c264927f0faa0a8c1c883a707b5050e02e8061095e016c12482531ff6062c0ce81c302863ecc90581eb11fe144c27d8ff8833b02cc052800f047a08fc04d8505029d050e02e806100b6092405a801d035e070c7d981eb033a3f7c27d82f11ff20be418a8513233a105c0bf40cf80ba018402f8fd500b609241698fcd0496062c05980a50852131411e83a7035e0a8c3f092a901063ba4282817e81070c0404140078012000c0098187095e018402d82490826094c22b8749031600cc02e84b9019e01ac3c291d904fa001c7f180ed0cce1f34861843b098a181c1d390d503e2050a13ec4af00c2016c124825308ae0b4c0c3803300be01747ea909901da0174030805f1faa033c035878523b209f484d81ef06a2144c49684fb215509f602e806100be3f5421484c508760e9c303814303e242ba003c0cf11a2082c019806100ba05dc3c287870f1a47648fb83c1245a0b4c00383a70e561cfc45288a9089e12ac26284e704960a9413e8fe901da1f7c3108659083e1b6213ed1f704960a94030805d075613bc32c86210c2e1f7c13e827f01de0c0408a8fb31dd2070c45944ef8db214641fe835089cf018402e8fcd210a03b433344c5816a02cc214840a800f018402e88b90bd20a8c1e483c51f9a001c45e88b70cce))) (q (ReplayFast.packedGroup 6 0x21c0658003006604fc3a4801302be234423280ed000e12bc2d480cf10ae12142c8873f113e21bc03586890f0a231c19f861d0c69027e2c187b0810f04fc3a480130006001c00e8173013e11940438255097d021e0018007003a04fc0b9809f00be00cc0e1850105b2050c06786030b1a410c82a8f07019a021a0a1c003000e004c00e813f02e6027c3a4814282e7046409f8749003a12bc00980070006094c1698173006605840bc81438286455c433417982c200cc076805f0c0e033c242858d217242543ef878502ee0b6486c4173895e046409f82530e9200742328013000e016c25f842d114a05cc3038eb90b1a1b020b9c25305a6016c72c80b3014a01b4440843b047e1d5c16c8417035e3a1c27885051bc9050e07681431189027e02f805b02c238d4721850105b2374c71c80390fae027a07bc05b00be38d408c81c90c0621ac0f885210b1a0b541d380f6827f0074257800300ce01240b0811900fd04e68f2850a8233016c4ab81de81ef24541d58e3a80ff016c75d82531c8d01a6034885a80cf000c0af80498026234a00ec003003a0a84003815f009100760038515096a12bc0098003021e016c00e807f0232228c6e9874905b2171471c84fb0eee39042238251000e12d402d805f1c6a035445187490a2a004c00180ed095e00fc12587df00ce03dc42686d703e221a42a64119887622040368429086a255c02f805b0eae1ab428286b11bae37a46ed8ddd0e921a8406a81ef0756193c0dc407f803a001c25a84af0026000c02d807f12ae183c30381191bd20674282823902fd046628a805f00b61d2416981190d5a141431f82d90d42375c6f38dd51bb6193c0f8824b01aa20ba08cc74912ae145405980a500be016c3ab82d9086208f40bf83f3038a375c6ea8ddb07b6374401f824b01aa21b203fc4b500b6228c03f803f04a101fe02d84b51ba613ec72084470a0a12bc45187490a2a14f4076915900b6077c16c8e3901aa17dc03386d70eb615343ab884f05a60882033c05b00be38d4350864f05a605e4719401d800e145425a853d0026000c07680b500b6007403f80390192046403385a9027e228c28586b505e20b6471c82d3027104fe30380c900fe145425a853d016a017c02d801d0a161ad417881731cde3ad473e813f111505ce02f805b05a60b6409c8e611d123a14738813f83e2111c18d413980b60eb448740678192145425a84af0166029402f805b001e007409f8957087608fc440806d086a06bc3ab86ad112a05ec35a808502e61e4c94280670e921a842e2864f0b060f2424d8891088e04e47348e8511d2395a033c0c9096a017c02d806682f7032425a805f00b618fc32180679cde3a2c0338e5a827f016c25a88a300fe14f428586ad05b238e425a88a300b6017c71a80c9110e027e033825080db10e421d406784961da44748793027245a2009c5b90025012606981e301da06dc0de8222802716bc00380030026019c024806d0a2a0574076813f02f6027c2a281f1058d05ee0c58013000e016c05b80b312821634456413f800e000c0098067009201b409dc2a112c101b60c5815d00b616e42d7813b1d62390c076805b00da3a1c16c8eba80db146c05b80b300b601b42c685ed1d7104ee0ae818b0b7216bc09f80ed016e02cc02d85011bc6374c28d813b1bb601b42c685ed1bcd04fe076805f00b600e409f821d1c6904fe03f80b70166016c09f8e410a36020471c87d702f607c4456417b827e00e403f80ed00b6006c919818707564aa471d8085035e1f4446a413f807203b40f180c5027e00c209dc05b0a0205ea024c06709e6004c0c5815d000603b4003805b09f60124113830d1c86078c09d430d800600e4009818b02ba032416c88a303c60a8412742278026016c0bdc2d91bd1012603384fb09e6004c0c580070006016c0bd8e431c72374c28a88a301aa01240f489211c49012601c805b00920c04128417b80ce13ec27980130316057400180ed000e02cc02d801b03c605ec6f280d3054206dc11181af034e23520bdc1e302ba000c0768007027706ec062813b027f4aa40c3406780ce046600f80b723c9019e003801302f604640c5815d000603b402f805b00ce04fc28d8447044e399471e8e811d1e078c06888d6844f03b402f805b0082089c71a8e471c76199c3d7834d049609461698e32844f0104076805f00b6089c73f8e611d16199c3d7834d04960b4c727422783c6010407680b70166017c02d80d104a2398c20c806d036e160c2c682271cda17dc2f6425181a2078c076805b252248cc1ae83ab04963a641698e50827f12bc02f805b1c8239a47428e9303c6034420c83ab1d6a06dc11392330bee148c40f8eb680cf001c00981190316057400180ed016a017c02d801d00ce39047348e9d1d0a078c220804101a2061c954834d027e092c73b8e5705e20be4187868b1bc5019e05a80b300ce1094186422180be016c1a68221062a09441268e4a862b017c02d8e5f04963932110c0b5003a0c4c178406d83c603446754067800e0884009817b0232062c0ae8003095e0c54033887d0a19019e110818b00b6180c30585c300ce078c0f88e4480cf1d5c28d84af00b6156c18c80671c72391c0e78e4480cf146c02f805b00da019c737406d888e146c02d806d09ba379c2c684a48633016c71e806d1bbd) (q (ReplayFast.packedGroup 6 0xcc02e805b035a004c7e1850500da1d5a019c4af00ba016c0d680b7014a00cc01ac56704a616c47e34033896a017405980a51f864014775818b05a610ec11f82d91f9e105c0d784f11fc9000e007801d00ba00140038003021e12bc1058035006612d40b2804103ba01248028eeb05b200c41858fe48093017402d81ad016e0294030805f10fa159c3ab85b10dd23bbc7ed9009093e06ec32a88e4808312bc259805d00b606b405b80a50082159c28085b11fe901060b280cb096a017405b80b30026401427d82d920023f9428d81770f0a0d440f385f1200500d602d800500ba007400780350276387201ac05b00ba06b425780b7014a159c2d88e20801f00740028007000612bc05b80b300ba016c42e800f08ca12cc02084d71c16388416c881f1c26388c0688523006a030427b8e091c3603bc0d881e123ba17442f88e1e806b016c02e8e0b0092373a007c01d10ba017402d8005000e000c01a8e0b1c2e003c70e850109e6373c70d80390a36012649084011c11003e02d800500ba017c70780070006145445582a101a60b4c706803f04960b6470980491b9e03040078e0907ea06c446f40498542000c0dd83010892052a01ac85d00ba043c01984b5006a40141698fcf1f86216406593450f0a1e1c954806723ee017402f8fd704960a9424380491dd603047da80ef0fbd01260dd8082806b00cc02e805b035a12bc05b80a50ace094c36b80350a0201247e38edf05b20b4c0618fbb1f6e0c043ce8768809312bc02e85010066032c0b2804903223bba024c50105b20b4c40f804902ca032c019805f00ba01ac3c2878723ee4aa40188ee312663bc2024c16500660174770831d1f9100d602e805b035a094c05a805f1f7e3f4c7fa816505b2207c7f08ff702ee19543c291f72436035c7ee82ef1f95007600280070006007401a84b3009200cc301860b0c1a17dc02e805b035a1d5c0c984ff1f7e3fcc77380cb02ca079c1274049896600cc301860d016a02cc02f805d00920274034816503ca079c8038feb1fb20b4c212840b1fa20e9c2f44069813a017405a80b300be006c7df8fb91f8e3f14280874905b20b4c0f681f31dbe3eec7db8faf1f7a109420581a7074e06bc2f4815d03d5012625980330c06183402e805f00923efc7dc8fc71f8a140416c85211dbe3eec06191d706a24aa41e0878500d60b4c7db824b0602020c08b827a809312cc301805d0196059402480691fe63fd429082d907ba3f82034c05d0a023bbc77682d90a420f74772404982ca032c01985f703760c4201ac01d0c06183402e805b000a06b400380031c16387c01a8049039201fc0348dce80ff148402e805b0a02030470b84f71c12110470d80ef036217442748849033d01a602e805b000a0074003860d0c06387c01a85211c16000c01c80c50376388402d805d05b2384c8eb92a901060b4c70640498c1a180c02e805b1c3e00d4705805f1c1e13fc2818188803b017402d8005000e000c02f8013003a3874707851511561d242dc82d91c26035403485a90a0a1ad41698dcf1c1a00e4180824b11fa22d402488ee80d30174002805b003a38740d6800711561d2400185b905b2384c06a805f1c1e145405980a500360b4c706824b00d21d5c03f814f07ea0fc411e81a707b6382c70485a9074e06c40f081b9091a236a03fc005003a001c009805d00b606b470e88ab0e92000c2dc82d91c26017c70782d31c1a092c0348757007e035428a800f1b9e0c0447e88b50092058a007c0a500ba016c00780c10136382427d81d101de386c705844703c2477a034c0d50a2a016c02e805f1c1e183c3ad86051c3e00d48f0805b00ba017c70780b7016a1b4c9da8e22809312342428729105e0a9439f87e1113a229c1a6880b0efe03cc0b581e70b2900762578007000a004c02e8003021e00cc25a90050e9200747e18859019616e4002800700ba12d480288d10092019e16c8fe48093001402e8007096a017c7eb9005000600cc0bb878505a647dc7e7824b0bd20a9439584870ca21cfc19f889f01e603c444c401d8e92017402f8fd705a6183c7e7824b05b23f94066801d0d5a18fc35085050c9e3bac15291cd0ed10076066805d00be3f5c0c5805b035a02cc0528757086208f40bf81af03d63baa009c05d09ae12cc25a8ff0800b001c030801d009212cc25a80050026019c2cf86070102195a009c0070092007400181610026043c2578068800b012400284af04a6004c001804902c2001c00e810f095e01fc034c48f00d101fe001804902c2001c2598033003a03b42fb860300fe032c13e841307c10206001804902c2001c2c680ce80ff419483381f10a42163416c895920990126001800700260074024810f01da057c04385a9013e046405b805b003e01fc191860701ee12c428a8ea103e21634040844723ca3a7207bc60700b63ae474f81f10a4216342208081830212bc02d80810d5a0b6435886b5128a04dc35088ef0c9e0d1c96240818c1e12f203fc09f023212bc02d853d0c1a180c72280810b1a38e449f807f039e248471285d11c8213dc3eb80f6810f027c25780870b89027e08c84af00b61d24081853d00fd021e087848e80d301a42e2401d8026000c232801d027e1d24043815f11a2125c09f87490026000c043815f03c603b425780330196050c04f85c48287) (ReplayFast.packedGroup 6 0x1a4c178869908fa1a1c326864504d61c7c39087130b020484353802d00ba02cc05a84110d3e03c2353c07700fa14322f5c7890bd6141a34fc2bd0785075603c8077014602b40ea435f86be1b2c37e46998d261aac3ae915f23191a2e39b82b307c11a1e313921c8d071aac24084968ce70aac134466787de08e40ee4657840e10420c0c7370cf903c60788181000606e448b45c38902170a224c801024e112232ac629050e191a329c6cb05ed042e054810a8ca307d420746218a721b522f8c5f11835166e2bc846280ff01fc2cd435b864e0ca41ad82f6823f0fcc0ee81d9023e1882181c2e30605021611480850341190e2468c528c830bec20e463f88e615d42c0462180f200b2303c07d0c0d18765868b3716722a3c30f82e30d51182e24f859105b50d5619582f283fb4c1c0ec4085a3560d5417e8224807b00f4042415584b20bd2082c1fd020a055200dc01b03b2077403c85fd01fe47b402a80010c0f114c016414581da0512302c36b0651180619a82f68bfb00ac013840f23aa02ec2f9d1e5000115660538558834b06940eb81f70219178e2f18aec8be32f8c1fc8b9e8bdf17ac19686fc8bdb1cdc2e887248bd30fe45ef45e788a21762084c1090e49178e64f82e317c517661c383890059170e1f984730b8517461c5838d0059172e3c080008b8704bc2d9c82b074a0e1c01645a58132142a2d0c3f9137d167e0a9877483ab09140ea408f811e07622cdc72718990a7e13a829e8b2b2c942d789a08b2721bc41645918e6a19e22c7c931072916365ad89c7027a2fba2c5c72b1739162617084e30d51161e22883168b0b18643524563827e1c2c10844a788ca0012081c6b902050c1e25383068ac309d459d4559815617d22a7c55d0aa202fa2a6c7350e4a019e315806681131ab423a80888a9715d429f4211842218da2a2d1150a7f11bc2c0453b85060a44016452b8e6e0acc315849d0cf91486356850e8423109c108451785f613ba28ac5150e89097e395825e8a2b44743fa44f7812a077225cc4b9190113c60c681d689df186435344a7894e21ca275c2750951139e2e98b1089bf45fc3dc44dd8a66073c8f2441b8836003226bc10902b113262718816898b138c2328506897f15ac2ee9160897b0d1436e44b98d7231e2173c24d06ba1fbc17344ad8c4a1922252c6ab0c99126e10f8422892f1a4c14a864c891301dc03e80a301621faa243c72b0e4e2e6223cc629050a192a230c61f0d721a9a22fc72b0e522bc21a8c3510b010ac633e867705621b4222bcb2b0bba2c92225c2cd0879112605180ad048a1f9a223c543222111160eb81db01b209120c8c1910a1910ee1a2841c88631ca43958b6a8833118c0164413846a10f21eec5690e1a0f72205c37915f50f8633e86790a6e0bb20a5c6b102950f768bb858087974b3427043c1800a2b921d6c72b1735064e0c983988757175c51643a995020d4e2eb8c7c86a3049c2e243478e6e18b4392433f98ba174c63a4333809a0c8e06d809a863b0c7462c85d514d90c762e985d714c50c6e59585d316610c6604a847f0a1d0c5618a8a150baa2c9a18ac5d30bae284a188cb810ba62dda187c5d314c90c3652485d314950c2e232858085e318a4142864685df1aac31286830c890b1e30f825485471cd439242a1855a18b4134429f90120e62068c0d1124909fe8be874084fb1f1c41642218682088212fc379114109562468743114a113c32c42538c2e1c9c88f425186f21cbc1de41738d6e05cc37f424fa63a1c0a11fc6930e05089e13a81b98372445a024c36f0091088e2ad86128443082c211421d8ab61be20f5c27503cf0de41ca41cf88be1c020e2c6b70ced070e1bc826b072906f629385330dfd06ee29986d483730de441241b78a4e159a0d3c3ff072e0de45a3419d843208544ee410187da040209bc1370e85064e8c0874483234794293850e8197032c526418b843226220c4c47f0ecd061e1fc87c08303000c49d417f88ea16042de813282f7009c01482f7017a47920bcc1ff082105de0c686ee82e70d04211416ba62e1d0a0b1c46123c9058639386e71051052e23b86868287039c2b3413f904a1d1209dc83d23c900260048422826f19fc44f41198f32108a085c0b90489040e246865882030d8c19440f78d12191a079c55908f2143a078c0031205035e147864c819f479c19440cb842e270a064c365065102de29b810080d714f4035403b80761da2042c0c90109016e356854a807303642b14031807200c200fc1ab0052470405d91e503fe000200dc0b5003602cc207805d00b606b40cd80f500c2092400f80b723ca0a7c28d887508960b042fa858303d200048e392470ac21052062c3f11041030e16b82dd0df9030634e84e0814b14d42ce84c2813f036429d409d8e4219f2043c6df0f861d12041c5390103081c2f8407f8e5a1ca464d406d8e721cdc18b406b896a0d4a034c72508aa019e316802c80bf11442e040498eba1bfa020c25f066500d6085840e806714c42f8401d87ea1d6c47540138d9a02f4367400f84960a8c13f83c10fc1001e028809a800b1c9c30b88350e81000e02e805b000a06b400384af0166029400e800f000600cc705818b04a601b421d823f0026105c21a81af1156384c1698e0d0eae13c42828dce806712bc02e805b035a02dc0528035096a))))) (q (q (q (ReplayFast.packedGroup 6 0xa34016488b9116295244dc5d51655225e2eb8a1e912b045c4064893821a019a448d09d250242f2447c3f90ed1222e1fc8a308317062c6018a6b042a2782443c693051e12922eec7210e2e1c74391826526321dd433c41cb8e5215ac2ee81ca910b1cac5b947dd8e5230e22f0c11d025200b211fc6ab047d104e1f7841283f707ec2f0451b8a36331234cc0e90fb9035e35a80d6852f0fc414b433181d20cc2042d1eb0109136e356869880ff1cf403f43478d5e0d1a0c1c4db03051b463888719002619f429b91550da200021adc6af06b51816394825480371d3c00d434787da181211dc38b068d03ce3af823a811b0234079445b88a2116a42bc05322e91c4e38987210e32215a441c12d0242019a0c5c18b042e087c528418b8316271a440c3410a7a1b7a43ec6af224d21e61fc8872905304f441448758ae6169a428c733126e0af442842b5856a09a2439c37f0f7913c608784f090d70b6c04546258c4a031a23bc4b110d5035e23b869701ad21c615e83e083630fe43b481b10f8121b62ba80290a7d088e3ad822290d7185c32c48698e4e00142329187113e1b9c44e48679936328435c8c9e8fbb14b43ee48658c5a0bda18fc775063d0396072824490c70dfc44c438184ea21bc8bf83810c6d195e19e820710c6195c1f791ed03b91066096857f0831195e19e865690c713042084861805218bc8b180150265163e1bd858e902f11dc3c045e78e4e4af2298c531102d018603085e688bb1174176485d87f22fa2121c0a3015a090a42dc2e308c10a663b282990fd521661f882990b65137e08b816709be459a42bc45d062d21561e78b8890a717642f98724909f174c59547cd80560bd20c1c1830f990c1e1838636909b1ab43b9484b87f208543e048498ae615d434548418eba1abc1b58702907b0fc42d9483788fe160211bc215046d20d61fa81d690531d140b3877f114d209640f8c5a9043156c381481f8e5216a461c481788a64792014c029002e04ca408c6f70b890806100840e901311d4287405988f601620ddc37903751ff635c86da8fdb4b8420847eb8d66192a387c3f30e1d0bbe23282ee852f0a5c09883a48fd308541a2905120b21a8c82345458a8a00b23f1c5070a1a1bae06e809a8b4b1ad42d240f78d660a3c07b467587de10f2198c3310dd60dd2050c0a10acd19be33786750e491f7e28c92908fbb1bac2b342a98552470c42147a78a3e1fa2084c1070211198e22a87a6840b08140ab465d8cc619723edca750baa317a196c57306591f66357836706f91f5e6098bdb07f22e623eacb91181e0fe45ea47d395762a841fc8aae8b4326c42d089ca8fa3445c5c8445b88b616023e7caf5153209d45c047cd81c6011a326c4b509623a8a151c573054500460088023053a1ee432640f18d6203c23e1c6b10f851f1e88b9165221d047e03b807b0fc5006600c8077004a004401187c70f9e047c46e85d30f991f3e48385d30ff2242a3e6c7f911c11f1e2eb85d50ff2252a3e2c07700f213023e1c47d0d4d1ee600880230f7119361fa864c8f7f0fcc09788008f730d9c14e47b78e2e1c8433b464d80ee01ec3f6430188fa193217fc30105fe375417d8dda85ff0bf417f8e4e8f6b0b2433e409d8e2e02723d8c07d00ee1422180cdd91c9a0c0473847ad805600a41c7465385660d9c357868d05be0f340228329063e1d4c38186fb01c6194c00a8074806f11f401b80c68f571eac5de85d7146d1eae2ea85d314711ea653285d718b50c3618685d70baa2fd23d1c231024e1e5a143c629050e031a3d0c28f018d0df61f8828b064104561be8115072d1e7627185848f3721bc473870b0c710e06385839480b71a741b3805a801b0e04006432d8b4e16ac196479986f60b8c1f447958c321d0444f889d04fa11943734793821e20323c7c2750ac51e36344878b8c4a191e358918c83db0a3c359864683d307a40f081ed1f891e263aa81d88f0f17cc22980008f0b1f84954803a8f031ac432646998ab6141a19bc07b066e1a623bcc1e501a64d923bac33705ed1dc629483088e1b1c342cb46f18de21b7a368c33d0da11dae013813289830fbc0ec401f803e066a02fc4c100bd1da61bf83e48e932a341ff8aac81bf093417d80de888b29a44c3821f149d07de22281f703ad0196297845900c91b963728c071396085c52a46e58dca29bc10a89e48dcb087c10c898a81ef189407b4145a4720d742b68144892b03f40ac406f819a21e4037405780ae0a72139c2731339109e30c8427092a1b9431b474787da0dac3ae843c8e0f063437c47058e7a0f6a380c9610ba6255237cc37b07c91bde23a85808deb12cc87b46f38dba1bc63e187408ddb0dec1de46e7a2fe0dec1ee83bc875f0dfc1fc83ae8dcb13bc13582e106411b8e357875d06d61bea370c7250afa0e9236cc6b3006e192a369c26505ed0d7e346835e8cdb0264336452b8d1e14aa24bc6ab092d1b3e3af91b0818f1ac43b8403b818e00ea01cc4290071195635986548d9b4554000436983c2212a08cc11907fd0d661b48359017d011e02380748d830fc488d469f87e21d5a34cc0e725a51a1e1fa911a85df09ac31d424f86f606ee08b918281e3189440840b5817202ec368405d8d561a4c02e83f30526191c390870e816711f4355875b0ab6093c37c82ef0376141a02ec6830d56) (q (ReplayFast.packedGroup 6 0x24045c8446d88f611b42ec492783722c4a492c585182d248e10a89a692432a4c13a8b56923f11f43c0491d87e21abc3ec828b06ce0b1419482df07a6011248cc7290e562dba0e1c1c3116d245e51585d7170508fe357823e85130a2446a49158e7a07da488cc8b171e2b845e988ff1819243e2ac86128e031c043ec890ba6fe0002484c04505bd241e55a8c0b05c62e92482c5d717fd240e51485d71701105605a84149203303c6468ae317aa23fe17187c691f319ec5c846c98d92128c24f48f38d660a3c18044718c4e11c43d948ef8bae277a142c5770509238e2dc8350852b1d7c8914285852a0a14016442b8c4e18a43b44425884a10aa365c23d0c2514e61f98772888b02ec29c91930c2502160428000856f1cdc36582b70cf1086622282150432277a41cc21d0d5a209435b883891a7175c50b485d8d92128c33b40858016021241ac4750005208618783268ed304c43b4421d8eb61ab410e481597fe175c52647c181fe06aa3b6c7ed0be51d9e39185d108f61d9a3b4c1230059198e090802c8a23048400144ed83ee30d2113c6ad104107de288822703ee295c2768a570e5616e44e7876d22fe200c1e88b1e8a2307dc331422783ee21745b38227176113b62eb8c24844f2fa452b91170f82227c40d81b50ed107de0fb8c250ba6308a0fbc22703ee2d9c2dc8bb1106a0fdc1f789cf04720f4458f88f306fe04f43de8511102a043c276483586de19d2113c85d044e2d9a131c7bf0a75089e5d88c2d17d2098c6129117030e227c105821f1036273c3b48127031a075c41a83f31582089c58f4263976216e44e7837f04c604f447944a587ea18220fbcc3503ee23e42528b6706fe1cac52b8b1f2306175c08b8c250b72273a252cb4116021cac1bc918311c616e425241f791f207dc6168b1f0f1e158c4698ac083ef23e442e81f711de227c40d8bb116ce0dfc3b4818d0e562c7c5f491830f1e1f040878ac111fb082c41a48f991e223de52b85d5184523ce2d48c2091e30f4447842ef8b020bbc2d948f196ce2ec409783f310ba1cac39f889f10361da40c681d70416061c5f446758ebe08e433a48ef8e821cac5b3485d91de2d44477885d174123be5d883f916cd23ae13282f489bf085426f48698c2e21a2474c5730a99239e10a849291cb28842eb8b6291c728cc2eb8bac91c3138c17186c2821b043441b802c8cc728842ea8b6086cb0e6c148828311aa000c0868662817f0d5c1b280be90a71c8c390853f106e214a11ec0ab017608f2275c37b09d5194632881da91bf103c26048dd88de00b2440c8810ae1236e0f3916704d6043c11048d788ca097e1ee825e919722a4135810f09560882422c3f9043e2114439484983121512110c797044222da3c4c515167109fe1fa88ca83ef2ebc6158c2917ca2d9413f8b18820b04140fb44618e3e212222ec71f0e461172167c2cf008a07720fcc0ad017202ec0ff81f90ec6140c3c44003800611820f1c00303c5215e00188568a77000c29d48a1800622822f0c0030bc1220e00188828833000c20c48598006216241ec00310790a6600182988ec7000c3b140678006019a2a6c0030a99214e00188528cc7000c3314545800615122f6c0030bd91d960018764866f000c19b435980060d62303c0030c0d176600185d88b87000c2e1454f8006153a2d9c0030b65174600185d080d3000c034422d800608b22e7c0030b9d02fe00180be805b000c01648d580064452469c26b11a11e7635b858480e30dfc44783f904c60da420f80f5036a067c03883b88e0f1adc3ce44ed90361c1c0eb427f87f21cac1bd918309da09fc3e0810f031a0d141058835157904960928796820309ac08048d186c622da028c051013d233e119879691971ad404c8326918f02640ed48c58e6a1712461c88d0979194632881dc86b702643cb81db06b6009c32840fd81fa055a084c10902ad040e30f81028883110423545e786f6179a460c26b116d1bd637a83a4917b04bc45e48bf8d7212f245ec70f0deb1c8c2c040fb85161c3a001c0030dea24f2006c0fb0b9a0032320c3f90c82443a379c7270d721bca45dc10f006d22e61a088b787ea026435a83288e031abc34f46f58b6a1c02047c235011d18ee185863a80d701ac75d86f52209193643390e880d701ac3268eac830b1ac40c248b58d76150436d4893a1d2439435190bc91174c64190445788ae2cc2442c7291109118688a858083c71c7c4494135826a078c0f481f12029037e39386b9230e118412986f3114a037c3be80d50db515962b286fe814f029c05d85668ff7222c52146c58ff61cfa230d1870d8a1182459d0fb217e1a8c87940e981d2159a412c75b0ab61c0c28580db000d14ee39185750aee14ec38740078a16001c283465581321ad40c8445d88ba1a02187c30f0b520fd42d6831c863f0fe48b8430f861e195418f88b30bae46142ea8824916716a41fa8a6f0b520fd42e987a8915f175462a46558b520fd41f88314861f16a41f883f5062a16bc1fa8655061e175c32ac5a907ea19544ea85d5130519562d483f5021e045c2b985810caa11f4533465587ea16a408781170ae616042328745113e21bc4168a6a894b28cc08b89b4863f0fd42d487aa847f0a3c1b384a50df6195411f8501063d22b644d8a1a91572f1c2ea8a429147175451848a18502) (ReplayFast.packedGroup 6 0x170e2bb85808b4319045e844e18e8a2274409878f09c22ada2c5c98d12a626622c4c89f10fe21bc30c882d0fea1536232826b0a1d14fe110826b120114ee01f83790c45143e13f85890cd913864ca8a9f158e21e4555446788ce186c31a44cb949a261410f8a66895b0e244d28a1f042e2d521c4c3890bae248a1c4ca27043e25f21b2c745113e45fc437861911ae20b21aac0190e090a5e34484ac81931efc2e140938e2a117200cc3d30031015635a80930191005e00b809700aa064213dd0e31d3212cc86f401987a20062031c32900c60c9a08fc27f116e018e1ab82f680330064031827b078a10342b9873507e20a2c41586b5023e0d5416c837f02920a5c03388e90d9a0d9213dc06300320f1435a811f01ee1a3c145835505b20dfc1f8882b0d6a0ca404b8067029222dc1f883a5110a1cf43a0889f10fe0b8420686b50b8a15fc1c487110392141c27184cb0d861f5413d44cb93e62a045cd8c1710962f7a1c4c3a50afa0d9437082db00010dfe391838886cb1c944858680844f479428341f78ea20df2056c775093d018e1e8801900c602b2082c5a90392141c078c2db00d502b61aa86b5023e0fc414580ad078a03dc39e81f71056103408286f502620e7403382270ae603c42a642278afa1714113860b00020724283435585164c641618148844f19ac03a8147039217ec03541058d6a047c145846f08fe15fc41e40f18da21642056c6af06ce023644580450651018e1e88019078a0fc414585ab01ee1cf4206888508ea1bd445e810f0b6a090404687610fb20d9c265808926320b7c37e84e300c61adc39f889f114e21fc3bf869f0dca4172046c3f1051620ac35a811f08ea1bd409880670d821c44000814722aa060c1aa401980321a240784019878a0f4c1e88019011a1a342d485b5015a0fcc3df812f0a7616041678147109902b634688850e7e22a4255889f10fe1d6c356821d104a089c35b84e3068202b4492847a815b108c1bf841c803302b4046839100321cf4082812f0a762042082c0ad0e7a171404686ad08ea155c044850f259a455406040ad872202340828019814602b41228018820b0a8c097857307e60414046868d081a1cd43a2889f10de206c1b2872110ba214a1b2c70f05a213840a3836486ff0dfc2d0408d878a0f44046446d8ade477a046c08d0b161d0444f886f122211b43df812f0a761604232882d193911b62c58741113e206c49685d508d90e1e3df812f0e1e14ec4158387109111b66338bf916fa2f1447f8ad0861722f4236870e811b0f14046427b93da303c11b8a74811b0f4c13d808d0c9e0c2a270c26b074618ea185c73d09da0f44442873f115212ac23d830b173626c45508b5f04fa1f2c1a2846504d6107424988bd06ff08543fd430b8e7e22a4255889d1026227c270830b04fa1f2c30c846508d209ac45e853f13962ea41bf8bf28a7f23fc2498a43042a26fa24ec5d718050c2e60b88a909562274409849d09c109ee2d485af04f50a8e3d485d30baa29ba13dc08d0e7a13b432783d105461efc18687bd04f50a8e046873d09da1d1444f881b10de0f4420685730e6a18ac1f9812f0b020414151800122aa14c42d342a3825e0f442b987350a7e17642f4830b054518ae3a2889f10fe21bc20685730c9e0e2423d830b054600041d4830d0f56138c30c87bd0e1a1aa2185c6150c5618b431a8769061520be391853f0bb11ef6395873f115212ac44e8813114a1df444f881b0f560ea43e3818707f2223c1d788b505ca10740f08349105d0dfe1bf88630ade0eca3dac72b0e7e22943be88ff2222150c5e4470d85c61bde4fd85d7153117a63df85d906cb04bc3df870f06ca063418886f706fe17a237bcbc90ba62efa2ecc3870ed220dc2ec43ab87562e121c4c38707120e7441b853f005917a61f4888f120d138655d8aaf132e21e4564449d868a17a420e446b980630ec43c8bca880704f438687bc86ab1a3c3da84e0811b02340e2c7bf0ded02361e885bd0b6a0f1423a808d0eaa16ac3a2889d1026227c43f881b10de1a3c1c8830d07521eac45781b506221fd4135882b0dea04c413d8067038a0e1c156826906aa00bc16f84cf093d071646a81c484f723642eb891a838b010c2578067038a00b2046c745113e21bc457868f08ea16ac3a2889d1026227c40d886f061a0ea43d581b506221fd4135808d00560e1c31682ad04d206441aa92cd05bd02363a2889f10de1fd402186a7114a1df443f84af0722023409881230afa1da403381c5887e1274231846b09c620cc361840305c60b9413d408d8d4e1a3c2c0800300e602340e284e122aa001a0e2c71f0e2a14f426381c50db506d647f888f07f2061c0da8a0310e625ea457c3a9105a15b23f0c2390cce03fc260462382260eca2b6c56d14ce174c530456d8bae22ba1deca3b0bae2f221d9c813027a0ecc12582a50fc20d34311856d077924ce3a8875306411bde097853b0ded0a6e09788bd0513160414d8288902f0a4c40b4931970e175c517492d945e29f45068a5312a62902495c5d30bae2982494c7150e3e0ac248cc37916991a7e3ea87fb0b4216140b4816d042a16322efc5d713c9132e357836705161f6444593190996127c2ef86e90d3d24064ce81e7168d222e44582de87971c9c48c40658d5a155c2d584750112143c03283ca88f7))) (q (ReplayFast.packedGroup 6 0x23c402e8b0f17ce06e433d836504d6043c01b8be480bb1cf41aa805508320a4c47883cb0e7e0ee420d891500ba187c452877d03e62a2445f8b1c88370f2c39f889f22fe2afc59c878f0372459c11b8c2687730ee4617429380aa0d541e58293182e1c1439f889f10de098c09780c90b02100e232882d181d0a4e39e83db0526100c20c805506aa0f2c39f889f103621bc452873d04c604bc1f980c90b0211942c385c5105a0b3c20d842b085b2b144a98bb688371df4227841b0206323a20dcac5117e3112201c293083201541aa83cb0e7e106c201873f113e45fc59b81e7046e459a201c73f113a204c44f881b080605cc1b2858b10f22c220b9c9e702e62cca20dc89d1026227c4378263025e03242c08465105a09da149c41900aa0d541e5873f115212ac44e8813114a10b439e83db0e7a098c09783f30b0211942c385c5059e094c064841b052610ae246824910990a4e0028c4281930a4c064441b8e7a1a8400289e91886322c56f848d092612ec0b28f9a87732c6c4e683b9183d106602a873d04aa0f6a201cb2106ca310208fc28f050e047a1dcc89f22fe22740f3853b22cd09de4f38c4110f22f3a137c8db1671041e0ac815b020e069212ac7bf01f70dfc07d4253989227bc43c8bd680ab1cf402a83da84a31a4c3c04247837219ec11bc26b117507ce23e81f281671a4c05941f3913e45fc44e83dd04a105ce0dc853b0cf5015602a80df8526036e06387c3085600da02ac73d0b8a01541aa83cb0e7e227c43f80db1736037c3ad817316a22d5c5ac8b530c32095435b855b0d5a244c41c417387961cfc5cd81f3115212ac44f887f10de08dc48a861f0eb6091c4d48b6d0ab61ab410a81730c09091e4168465048e263c26d88e11345091e3ad821508460d042ad86ad09b61c1c37f423793561f5c11b41f387961cfc44f887f13f628ac51480050ab61ab42328a1d11c2141a06fc3cb0e7e22943be844f113e21bc48a819d105a037c0f98b5908ee2d720f9c3cb0e7e2294227877d113e21bc41688a9095617540f9847716f907ce54e89ab11ce2e5206fca2f1446040c51540db80aa0d5412980df048e07cc60783cb0e7e227c437882d08ca186443f85d51746218c2b4858102621ab40fd84db0136138c06d879d0831091e48a83cb0e7e227c0f9881b048e09bc4c98953137509be4258bd4848f0f2c39f889f113a204c45484ab03e621fc40d886f0fea119c2ea81b5136e085411b842307fa11b43e941f394aa0f2c39f889f03e6245439f889f1036091c4bd895312fd091e39f889d1016204c44f861f0bee206c0da8a35091a04f430284030b32165c35f83fd0b8e179412383b883e7206c50489531479037e2fb83cb0e7e22943be844f113e21bc48a80df04ee304c2b2882d03e611dc4e441f38c3e1cfc44e880b102622943be844f113e21bc3fa882d08ce11a423b8bf115721754246813d04aa09bc20185990b2e1afc0f985e50ade106a13bc91507961cfc44e8813114a1df444f881b0baa06d413b84730902264c45f89ea89031cfc452877d089e227c437882d08ee2762239c3cb0e7e227c2ea8915115212ac452877d089e21fc4378215046e108c1fe8473191e22a425588a5089e040c2498ac488e71fd4416846708ee2ab4236c34305f61b0c277851f04ad09de1e5873f113a204c44f881b036a17545e040df87961cfc44f887f04ee27fc5268a4f14a6216c06f427787961cfc4528a7b04ee1df422786b9020612f450142778e7e227c40d892c84a701541aa83cb0e7e2274405827704a62f9c5f78c111816163424680050b32165c23285db0ad207ec11192150b01094e1e5873f08da22a4255889f103611cc4f7899513d2094c32089bc88e70f2c39f889d10161cf4425821509da2f5c5e88bb9000a123409e882908ca165c08785690b0111b644e881314a2262452d8879147d09de02a835507961cfc45484ab122a09dc60b89f310960854555849317b909de39f88a909562274405889f10de294453e898914ee296c5398a0b0926457430b8253091a04f4302846704de09dc10785970d7a11b202ac73d00aa0f6a184ca1906ca29c202ac0550e7a097c2e242998b62141a12fc6af05160d9c1f883290eb61dcc20680010e024a9a02ac73d07b60154062c28f04be11cc240857f0189097e1f8882b053204c437a40558e7a01541ed410583721194319825e80ab24541aa873d07961cfc452844f020a067402a85c4833b2e3c5c58b8d02062db202ac9150e7a1a841e5873f113e21bc02a8b9a820b1cf408285c48197132c0ce80cb17fd041648a8355020a14bc1844565981a040c5f6452f87961cfc452844f188e323c0818c88861329cc4f48c0b10962f42082c28b122a0d5439e86a107961cfc44f886f06120156416846505160fc437a813100aa1ad403a8147020911de35c84770ff90c261f8882b02b2245439e86a10aca2fbc608858d091a00147ff8465061214bc3b8808a8bb3043c37a456593e6313c09e8d170d82183c7e382151501148639185d8847f1a4c11f435b87ea0d6a20cc75b0ac9023e1f6808e8193032414dc7bf053507ee2ad852081cf039c0fd41458afa106207cc0f90289186e3428850818b031442c41bb8e5606ea14cc0c50531040e39681028c1721bc3c78619105a2a5454884650e521b9a2f4c49502b2) (q (ReplayFast.packedGroup 6 0x4163958741113e45fc13e810502220c5210cc87f0a1d084e00685b9042615b41b28314842700342dc8213043211ec129c72b0e82227c39e861904fa0d9423288e30ad2218c58285d316050866093821904d60d6a10cc72b03721f2c59a40cb8196085e2dc800c81b711f414480da8197032c18642138b7a0032065c00d0b72032a0b4c5c90f49032e00680cb024e05a423e8037053609ac4934169824e11f401b829b04d606e427340cb8e561cfc44f887f22fe21bc0b48bff0c3220b43fa846504d622f428780ca82d3303c39583650f9609f413584650ba622f458841499672043c1f540fb8e561d0445484ab113e45fc46d40c9825a04843b240c5806e031c09681210f861d9202ac881116d0066232810f0ef500360068b9b01f61c1406f800d019200640a48745115212ac25680550dee124c49840558e0a006400680c900aa05243a2889f115221bc43f84ad0956240c37b86ad105a1fd42b9842308ca0bec2c086c30262138c28685070abe026a02ec9030dee1e3c10640198e0a031402e87050516006402a830f001a032439e81490e8a22a425583890d6a108c1a0837d06520b142d586a1121101763a2800d01920154382814900320174120889f10fe21bc3ec82e1061e1abc14583670652240c1c485ab105a1b0c48e804508ca138c0ef82988293225c5aa40c9801a1c14064817308ca1d144a78b9081f716a402a400d80aa16a400683a904260034395873f113e21bc02a816901f6084c006872b0e7e22a4255889f103645fc02a8b3903ce459c087814881f7084c006872b0e7e227c40d82170032032409780fb111e061c0c688fc842f084c006872b0e7e22a4255889f22fe09ba109c00d00aa16a460185d317ed06d62eb8bca82d315cc06485a9036a27a4639816917a106d60b987bf025e0fcc0c4846f05dd05262d4814903d619043bb8bd082932b644ca831f155503ee0b9846517a200145eb400d801a037c382405d81ae0172065cb1303d62aca037c21f1172108a006c0550b52015438280cb00de15b42c185ab0e561f2c13e8043222e227c30c886f122a119c3d59117113e206c395888f0f8e0b94006886280df445c44f886f00de05cc232882d08f5032e02a80cb0b520c32065c72b0e7e227c437840302e501be39580550e7e22a425580fb036a095403782130b52006439e86a105160fc4065842306821ad40a48329058a2422109c25f0ad906d6395873f113e21bc02a882d08ca05cc0cec5a9054503ee3958055033a16a440a892f01f5067639f80550b52227c437882d08ca05cc186416d830e2c1a088c72b038901be2d5805480bb1a4c48e405580aa044402e805500de05b451685d70b6a2e120b6c05d00de2e341aa8b93036a01541e5873f115212ac44f886f033a2ce42da816c833b129c0b9416d970a26b410f8b8d09c2108c1a088c10f2101be02e8055033a01bc2da890280df067438281b500ba01541aa85b507961cfc44f886f0fea22a425588a50efa21fc48b806f0dee0e2445f842305f61b0c2718089126101be1f882f907961cfc44f886f105a11943fa804304d612bc45484ab114e1dfc43f88a507121bd435a8423021e0d040a4842705c21ae4361806f09c605b404489ae841b28442eb8af4838b162439f41b580ba01541aa83cb0e7e227c43789a516b22d6c5ab87bb105a06d40e285b516a907162328173112d06d639f889f10de2d5c3fa826b105a21fc57789210526287c1278b3e80bb01740cec0550e7a07141ed418b8b422b7a0b9c263089905a61fc883a80bb015402e81118d2e1cf440b83da80bb015402e85b5061901760b4811100ba01541aa83cb03160f2c39f88a5113a204c3be85b5036a262c2eb8991117e05cc4f1418b8e7e22943be85b50316175c56188bf02e630f20c5ca03117e29740b9c69d00c905a60b983a882231cf41aa805500ba04441ed818b042e05a452685b5120905a614583f1095e0f2c39f889f10de1fd44168465008616d40b489810bae27020b4c73f114a113c0ce88a70efe227440582190bb204f44148169041a084c9a54219949612fc5244217948e16d42eb8bea8317062c1e5873f115212ac44e8813113e206c2da81b51316175c2ea8071137106d643c87aa833b187c35f84910cb1062e1e585b50e7e22a4255889f1036297c2eb85d500e22ed2088c05506aa0f2c39f889d101604440c589c702e6300c25f8bf683170d5402a811107961cfc44e880b102605cc0c58187137a11ac25f8bc282e716d402a411194b6175c2da8c3a80bb01541aa83cb0e7e2274409805d02e604440ce8a4f0bae08620cec73f113a204c44f881b036a16d43d5417387961cfc44e819d02e60c241b285d70b6a2cba0ceca59164206ec4e9411186aa0f2c39f889f10de2274409805d00aa0fc41458c4d033a293c4e28c090fea20b40218217021e04441d283770765085e4148217043316d4600419d86aa0f2c39f889f10de2274409805d189a0a2c1f8805504ee20b423286f5021e16d410c882911de261a02ec2531821015602a873d00ba245406483da80bb017439e819d07b50a4e232850e83e71acc14787eb0db211e4313812d0cc5067602a835507961cfc452844f113e21bc39e8263025e0fcc064858108ca161c2e282cf03e62e6c4168b6d085606720f9cb8b105a2e4a02ec0550526) (ReplayFast.packedGroup 6 0x71406c80610b52017c30684ff081a17c400f81c9073e056416180410419019e2bf8025800e0f441ea81c5186a018406c85a9014a1604306860300ce009420685f104f500961e98495073a0e8c1ea83d10b8214a4012840d0be21f040cc82090cde02fc16f40a58e2a1c7c2ba85c1125214b433b406787aa071403085a9000e0f4461a80d907460e741d08131024610342f8821104f6066403385c105b61b84015867105ea224c06e400787a20f541e981c5186a018406c800705160fc4078857f0b520e9438b87210bba029404e87b705620b0c33581f70889029622880a507c21d44161888a81e3001c03085a901b221ac035400780c2071406c83d307aa0f4461a80f10b5210342f881e705b6130c05280ab0ea2001a052c0a50d96130a078c3d107aa0f4c0e28c3500c203642d4806b024a03c437a845b0ea60bb429a86ca81e301842d480d907a20f540e28c3500d60b6c2068001024a0e74098857d0cde03c416f415985be0cc424f40d980c20f4c1ea83d105b20b4c16581b5081a07142f8819902b215ec06c865d0a96084429040d982b2152c108847f01b220f4375860d09e627dc06e8187004e0bd45428aed19421fa460d41878be210340d58709036503662d4854b042211fc2d9883d0eaa1d4c10980070a1603644874159881a17c40cc85a909da160437a85770ea605641228665030d091638f871508ba1a0429a823d0a52184a119c6b500c506d6169806107a20f541e9839d074216a42bf8495081a13b400685f1033208cc0c3c187036908ce32f86690dc106d67f38e1509663fa20d9c00d1509061e62989f7027a2e7a034c24b0f0a0a92030c3d500c20f440ef406180d20b7416882c903661c3c0b987bf013a012c030406987aa0f44119840d036600342f883d507a21d841f981990eae0f4c0da82630f7e05cc097864f0312061c41786c109f2141403482cd057a05540ee81a5048a19ac0e1c8930385092674c885f20b906ce1ea83d1036508ce1ea83d105a606cc1f988bd0422061a10bc00d15da003464f8be31836254c5cf41df8026003420681de8427114c27985310d964792108c00d12f1070e0e18890836f06dc28641df8be2077a106c1c315d907e65e68c0707f22e220f3ce9921ce12d487141df8d4219320e2c3d10019070e85e90c505fa3c620d9c00d0639068600685f0803f10340cc801f03be06840d987fa836b1ccc46241b18d7232220d3c5d318fd062e33a822902824b220c3c57f02db0dfc1d2416989f605ec1924129840e07e206ec0dd14fd03c60788128823b13d409588b3096604720a4c52901d1050619e841482573ad473e86a31d8504a61918508824b0e8c2c0845b0e2a1c7c4388316823b442488086a32181046e15d822f09620922088c6b914f5040e05e92c681bb1754634404f806e1f0c23e86b10c7e06440278003050e026c05580dd23ca456207dc86f10fe20b42628584807f1abc01f40f98e521652068c8b704fe01c619586d280bb1ca4163403f86ce0acc34689090651003610b803f001a2e142e98b7a801b085c02e800d01a2017401f8745113e45fc006807101df03bc51385d516e903be2eb85d31449036e3e18037018e0474094876480e3049c01b826b00e2174c57a899d168901c6579899d1685017600683d300e200fc0068745113e227402e80f9035e05742d780ef01b503e62e983110f9e1452077c81b22fe03e457b8a9b168e069c3cc827305c603bc1f1811b07f605a207cc60b15e5036e5ab860b15dd01c601f800d05f21d1444f889d10de45fc43f80711206083430c8211105a03e4138827908ca289c2d783dd0baa04545b584310dda16f4472846706ba03ec423851b09d2147419d407180e21d1445484ab113e45fc093810301b503e62eb80710e8a22a425580f90e52040c2d78a2282071ca42d781270442117c5b6826b0ac503e62e985d700e21d1445484ab113e45fc512812701b7071429f8af680e31d1444f887f10de2d545ab85d70c320844416854d143d00fe01f800d00e203463e1812b01b501c60388b390e561d0444f917f03ce09ac1bc9183021e00dc01fc0d1001a0574038810302222ce40dc872b0e8222a4255889f1036062c3958741113e206c44e881306f2460c0dc803f0f1e09c455583f9111e443c1d783b106d20ba494087ef0c2e03e4376411180e2003460583d300e2040c55b878f1671040e0688071020600340888a810b722ce41bc872b0e82227c40d9183036206d2088ca510b721272081c0710e5600340818741113e22a48bf84ab11b60f4c59c410380e21cac0068111180608cc08181490f2d04460388111182a1cac39f889f22fe00342de83d317ce2ce42a186f10682070a088c071001a049c1e9835b08162ce2082c07b00ee0c9a038c0710b5e0032081c233024903ee17386c280e301c4068c3d3001901c600685b901a201c4006831508fa1f0c39e81270b7a0d4401b854b0509034612380708197049c4674071842e03ec065821300e21cac3a0889d102622943be844f113e206c0068911085a16f448a88b50f6a040c56a8a8b154e150c1bc81b9030e0ebc043811101a103ee0068365062a16f41294071819600340828071165a234c0938797041605b2038c0cb020a03ec3958741113e22a4255881b1256299c2ea8071077904461fe81410761)))) (q (q (ReplayFast.packedGroup 6 0xd1c0b288230456079a01ac745113e00d4048846510de20b4077802f0d6a02641f783ad00be076c0c682bf086622dc13587c880bf043c02f409181de00d4115802f0e8a227c43f917f0d6a19b42b886a709c6149c1ac8823116e0b8413586c31672058c4ce81b2806b03bc0178745113e21bc3cb810f006a1194416805f8d6a026459c81010cfd00d6077802f0e7a15c43368527006a16ac0748567104622dc05491e6806b15c43cb866d030615f409087c506a2078c26381470d0e00d439d8437104622dc12c805e806b034412d8857071e073a017c0ef005e08e401a84650e8a227c437882d16720e0456c85d3159d00d6077802f04721d1444e880b113e08c401a848f0b0215a4442886f030e071430c87f511320e4c22b81b5164a45844d0403581de00bc11c81f6805f03bc1f78091009200bc23285a90afe221433381d70e7e14140c6889f052a164c15f402f812216a407785b907de16d409687c501aa024c017854b0b0200d4001809d0e2a1c7c05a817881270a54071811d05b2062a017c0d5012216a444280ef0b6a18c448a87c50e9a024c01782db013a1f343d680910ebe03bc2dc810f0c620fbc2da8915025a15f439f889f10de45fc10487f5105a09ac33785fb0206049403a82d70f06104a092c2df02560d0425b8086820715843a4409d85da170429a86ce805f1f14441810f0b720fbc2da812d0e7e227c43782090fea09ac017814509ea01ac0988074805f0ab404e849f005e0a82049c74d0b5216d416582d905a619d48d58103028204a4049812504ba1eb4176412591061a0438b82a1028a13f409240d5812216a407785b907de16d43188915025a1cf4350811d01aa152c3338317008a140c035411d852a038c0a340d58e7a0244077874d021e047431885b50d42004c2d4873b110a24542be873f11d61c9444f87ad10de082418b80d50fe90476318873d01221d7c07785b50d42004c2d4873b110a245438f86150e321c4c8af858111d6043c39f889f10de082431b80d581aa0fdc33a82d7023a01aa06ac0ef01220fbc442873f113e21bc0b685b9082e03540e140e381c601d2048c0910e8a119444f886f105a0712048c09103ee123a096c12d09ed024607787c507de1d1444f886f012207dc27b81c50fea20b41358465006a160400180b90e460bcc15041c5838a2ce20fbc10f030d02463a2889f10de2274442809102da1194319831b07021b9c5574187836a061c33d884e806b00d40eb4179855a1a0206ac0430c2e0f2c452877d089e227c10481790d721bcc23b87fd040a196406a8441069648b44194179913a204c44f917f0e920e040fb8afd02f22c8a0e1c89d1026227c0e1899b15f22c844398b088387206c8bf838103862aa201ac0350b01082659c8381230a2aaa102c87f07020bec2778b3883ef21fc1c08b391332267c42d899a83cf0b4c42083370dc5078e26984d90ae1059604c84c106d61d1c1f3882281c7038c8c440918fea2ce43c78164809308e4111855b0d5a1fc41b780490cea173c048865683870ffc27886f8830f061c59841b5836a2bfa0cbc89f0e8903be00680070386065c39580ee832f070c0cb88ad0c3209f42328741113e45fc1ee889906f203ba0e1c197115a22ac3ca872b1146207a0cbc1c30d6a2a045ef8353029e0afc0cb8c6a8387078c0e18b3883c72ce43c78aa1141e1cac1f5811703bf16e44cb41c58f1e2ba20e1c78f035506d63c78aa08367174c5e141ab8356174c2ea8a0683572b2c2eb8a0483430dec48c4199856618ba0c3c78f15b905e64398b0a825f18b40974145824205120b9c4d5059d04a63a8812882db20b44768c9482cb2aac2f38ae482c706e45c24161900a22c20adcb39101a2f7a0accb3b13ea093c5f041578ad61bb2064c71f019216020aac5c302ad04c63af86130b521562097c38b0569049611c87e111bd038607083288247073c33640f188aa03c2086c205078503c612d85f881bf1c840f140dd81ba2dc43968b9681bb1cbc3988c4a81b3190c61a40bf82ca124a055c1790aa6076204dc191009a1bac04d85070156058a02ecc8d1912017462340ad8fda0002034c7fd09920582003c3c5000d019e2ad89130439001e1e8800707aa0682003c06707a2001c12f81c500d2001c03383d1081a02b41ea83d313ee0f4454282151032085a056c6ad0eb614e40cc855b05ba029616b870280d30f441ea81c51835019e1e883d5001a17c400383d300d2320c03382e10fb2178a034c3d107aa003460285d317f5019e5f189f7173e087c40c910e80c31ab42ab8808800f037c003405fa63202b2003c3d107aa084402f829105060e8c41a800680bf0f441ea800704220c2c1e8800d07aa001c012c5b50639001e1ea83d103be0f4c1ea83d10c9e001c16e804505ae0b44164800d081a17c484e90c5210e01a478c4007800e0fcc012828b014a0e94391871d0e2e0342012c02500c2001c1f983d307aa0f4403380a51002098c2d4800d081a13b42f8819900be05b41418291059a0af41cd8155100211bc2a281a502b604340f381990c9e17ec16d89f7049220fc0e140a5825e001a033c00707e60b4c1c3405f8a0213fc30881dc804b05cc003401fa2aa19b2003c0d9000e0094280801f05160fc402f80670bba0e9202fc3f1051613fc193401f800e009428083d107aa) (q (ReplayFast.packedGroup 6 0x3b41db81f10a3a021400585010452487c16a40158b5e16ac1e486b50ae600542c0830f005202341878017008a13ec01f875700160edc000403f8b5216b40c040178ae600a400b85a9104200fc39c8070807f20841958719263202442c891550d32142a014c017002a0c3c2b980290e9a16040a783a7007e13ec00087ed028a194c05a403f8e9a0be420b836306420ca498c804509f6086c101822900020d842149247240100a635a830f00520b641904029861e041400b8053106219842b9823b002a00a441b88e880531ce40a886010785005e1878053002a01ac2d68573002e1a84357836706420ca40148581079213ec00085cb028900a639c85731062099431784550b01005e00a85a900d616b40298739061e15cc35a854b002e20c488d862f04ca0c842178180802f005418785730e9a051c2c0804b01c1005635a8017002a0c3c0268062802f01ac02987390ae6010c4188029002e09840cc40178052014c0218831061e03842bf806b002e020c317803f00a620c4035862f094615cc12e85a9044e052416f4083802e014c0218831005215fc31685ea802f005c39c80530786010c4188029061e16a403585ad0ae621d41038757084a1d840418265261624ca041c03f0c5d00a602180530e72073c2bf80070cda00a2021c017061e03842bf85a9074e160c101822f035a010c041802b087e018c973819b108603d43d7834d0496093410d93190449020e2b9808301b2451c00082070671036639c85730b4e0cb48aa800125920edc0058228810706b439c83a70b06193c04185a722aa00041db91ed0436066c12582a881071c6439c859d228e00041db80830d01005e00b85a90132054c18783292342076421a80e4802f005c0a880e680d71ddc09685a9061e0a3c2d6857f11120f24128876080a70e141c5838d01b201ac35a86a700a616bc247802d02661164336406b8b5e0364035838d07160e142b98053091e04cc0c184a481b303641c5838d030e01dc46e41878b520e2c06c8385061e16ac2bf82330d6a1ddc2a585d109121ee404940d98716014a035c38b00d6014e18785730d6a025c41b805300c501ae38e830f00d6446a068c395167501ae2d4838d07161c7439c830f0ae610e406c802d0b5e01ac068824081b31124121406b80d611bc21c85af0cda0902035c38b0b5e16ac16883b5071a0e141bb87390ae6181c22c85810b5a169c08780d905a601ac61a874523020e5c58f4183871a08042cf840e81c30114070807482b715cc2c085a9061e02640ea87970a8a069492e80e502b6142a0c0c3670ec105860b081ea82f30b64035417784d608620bac3ff179905c6436809a82db001c5984169933a2f320b2c7f51671058e00383da80cf1ab403340e98f8603a206ec3cb01b9056e35a816880cf1d6c033412d8e9604b20acc745113e45fc0a08bb0801f1d640074055879a171200cc0550032088201dc03b034606fa095c1f9081a3fb208dc697020104661e4801a816302bc05886d4820f125426b81068203191c23e87c3019103de2ae918881df12bc426855b0b52136c0fd82db008a046a045c3f50132022c13f40e7800e04ca06cc0e70eba0cba06bc30306e61fda045c1db05c205da043c37b0e8a2034465813e8013021c2ff800880ff0ffc4038c3106f60fd413f88b705c20d041f48119031a082c304400f851e247c09686b3229a0a3c06d869501ee01fc64d80d7025a063c18780d9047e01fc3d0869501ee1acc313863d051e035c096818f0bd603bc433830f18a6326c30a863101161cb432c887710f645fc24c800e81df08fc3d0863d051e04aa007c00721e2424c16e82cb07b6010c75790b3074e0ae400783dd0b2d022e359811f0f42189c31e808b047e035c34a807f01ee17ac0778867002641ca077c23d0c1a089a045c69501ae058c18785c480ff1acc03f830f02b101fe3d0863d0c2a0a3c08f823f01ee1acc06d8037000e1d14452877d113e21fc087807f01de056c045810081df01fc0ad810101de04444f88bdb112a2cda0b1c6b302b31d5c096c6b30e361c4438c871d0e9e03dc11f828f03da004c0968145000213ec0a7c2d90651051616c817482830ffc11b899c82631d7443e412d8c961d34392412b852e004a093c0150ed5038e1c088c2817705c44114011805e1cdc00840ab8ac61e22052c1830149004601786310e7a1ab4008871f01561a9c44185808157119439e8631005e004430a88cc80231a341e482b3056e02ec0c0867908ea11fc23785370d1611842d780110bda1d3c0a38787008a02aa008c0070d5a028c3fc918f002201d434c82de81771a3415980bb0e361c8c230812b011102ee34682b303021ab40c48581024e02ec0a384cf01c502ee0c4868d0566060435686a70e4a17b405d845909b611bc23184a106a104ae26e819482531d7c0c7408b8db6022c352410383ba040c0ed412589aa000a08ec76f26160c92019c5790b3600cc2d3410383ea0392080c159150503be39f88a50efa01a2074c0e90c52191a074c4710bc2061206ac0fd03b902ee2958766811714f4271808a81532b0413a8b1e813b014c14e409380f601dc192409190ca4c640c0405f817202ec36a403585020a3428888a0805f003400dc00701de0fbc01787a301321ad402f80350472053c09685b50036024a02fc09906d6) (ReplayFast.packedGroup 6 0xde35886b50b6a01fc035402d81fa055200dc5d30029003601b800d005a001c00d804f021e11f4358826b0f1a121c39f889f114a45fc3be804307322ce40348b36806f006c08082d3001b006c062801b005a001c041800d167602441238b4c801b003401b80390c4a01f408885d7097101f604d8b38806f1894243873f114a1df444f917f006e01f404986da8137091c1d54093821e150c00a407d801a00e601c807c805b006c34988f300361a4c0168184803700341eb80a10136024c00d8bd515c61f4405488f9113e0fbc11c810f1036075c0c687991919028600d80a08163174c63b40a9972229d40dd89ec8137006c04d80a180fe31da04dc09b007f08e43af83ed0d6a00fc3438099094a17f48f6844b00c5026e049801b172229d41bc872b2306045c2dc89ec81270f4400d8b3480ff174c0044035933a0ffc1358034807700ec03f40918f2600da047c5b501050236638801f15ad021e64686b9191d021664281b1190d00ee087803a8107020c00485d30b6e3092041c007163e30d404188f7185a1d1444f886f186620b42328619000e158c0bb80a8810730d40ac8007163d011e022804703b902062a787630c2614cc0be850a80fb1ac406380db006e11f40b8404380862cea007c6ab0d22003c1668300801f1aac34887590e06003c26384710f1617ba007c08100fa1aac34887590e0613cc355869105e2003c34188d5005a1602040c6ab0eb2186c23e84970d22191437d800f016203243f1407982d22cc2039cb3118f62b6c038c0d7179901be456878f0fb501ae63b801f15b9005e11185cf002d014e3c6847d01661a4c44380e9020201942e2403b811645cc1104009801231bc01d85bb1845002602980090076308c2da82a28013002462f803b184603142d5826b0fba01ba004c0090f1e2b4a004c00918be00ec61185b518b6047c03540098076308c2da8c5b0ac604645fe826b054622dc1a08367001231b2035c5d714c900ee0358c6f0b7e00ea035c03b079a001c595873d00762dfc03581b918be09ac06d403b800e2cac4ed807118de00ec53281170e8a227c8bf83ff178d01be3628bc6807700ec5fe807118de001c595806f04d6031462f878f11a22b4a037c07118de001c5958745113e45fc03c403b80e231bc00389db165612bc01d8c5b054601bc1358745032604fc44f810f0e1621bc27284650c7211f462f406f818a317c3c7874515a622a4255806e8077001c595807118de276c40f8743113e229c45484cd22fe1dfc255807314ca200c10a8117022a093c0b58167083e04dc0f78407103a47bc954803a80e701c46378007103e1d0c44f917f165601cc62f80c504d601e64ce8bc680e701c4637881f0e86227c0038b2b07022b4c0438bc680e30f642d683cf0b6e316c5fe89db18722dfc4228bc680d700bc6374053800e2caa025c5c500e60492021c1a101a100fe04c866680730fb40968128806b043c045403389161244610402d88fa1ac43d9810108e2026a00fc02f0792007c017878f005a05741e385af0b7a03e45988b17164a2c7c3a088a50efa111c59d8011166e12340e58b2a805b1e3c00f82f9000e2cc44d08b17043e20ec3a2889f115221bc43f84ab0936124c1a18b3b00222cdc00285d3161a2ce430e802d07f61afc2218256803f007c3c78007143500b659c851702c900a6003878f1661007e3c785d702d9005e3568382802b05d45984001861e000446380170d6a16ac2d48015026215fc000808f013200a200bc5af0b5a002c0b140158b5a00042d7800b0b5215fc0b187190e22007c2528655045605bc01940018b5a16bc005816306c6208c2d7800b02c600040e383630382048418783e7087a1d4400a8016805306dc2b84017962a0bda000c54b002e0d8c00b8797045615cc0c480990d6a01e4005830f104622dc00a83e7005a079c014817b000100a62d5830f01321ad400a8823046a0bdc0bd80bd0142169200bc5af0b520c3c35a80990f2e040c08580cf104500569958328801716ac1e4800b002a01ac02987390ae60b4c01f801505a6005c014873900a600541698039061e1f9c09180348073002c00a806b00a61ce42b98039007f005c0784039805216bc00a80530e720c3c2b985a90b02112408581cd006a0b3433680bb039d00a600585af002a01ac02987390ae6008441880f1000e21842c0402185a6005e16881468017005414682b30ae6014c0058739002a096c2d6830f0d6a446c00b815105a20f0c2128029004215fc16985a900721b243b040398e72014c0a883c30d6a10942d785a9048200542b982cd05a60c3c88d825b0b5a0e9c3b086e50c0203fc07586b50c9e0be436b85830276020428386e9007207a409a8fae807300e47248e351c8238dc3d38e388073411415387e524fe452c3ff814d1f7603341a7402180a6002c41887390ae60c3c88d8017056605441e186b5084a00842d685a90b02037c0ff87610d6a0474208850106bd00a635a85af00a604840ad401780160c3c35a805311d2463c04983df0b521222005c01500161c6439c82bd05a619f2005c015074e15cc2c184830942128c8aa85f3002e16a42c0808123da168c1689229035a0bac160819b076e147407a8085001600e4114924705a9005e00a85f322aa120c1d385830b5202042bf85a305a206b417581a90582))) (q (ReplayFast.packedGroup 6 0x2640018823059a0c9a001c01700160fd435a80cb000611fc00d800d004222dc07082d9028d0036005801300061a1c00682f70af60992006c01b001a000c23f846f00f6174400b800b019602641fa8001002602e415783350786183c06a400b802e004c001846f08fe006c00680230ba216e400582f500820bcc8d58267017202f43c383c310620422005c003002e16a42dc80270172002c23780bd0eda0044356877300ce17d400e402780360034001847f08de008c2e88039002e004c3a2889f22fe0044015899d07fe09ac087802d0a8a235401780270e4900be00b875b0d5a000c237800b0e9e06940b980ad0eda051c16c81bc804f005c01c87450b52001400f889d0c2a009c004402d8eb61ab4155812f04d21c64033805f0c420202008c01f000a2b8c00f80110072007c0058005181e007c3a288a9095622943be889f103645fc2688007000a12f488884930a32323459a82e30f3209cc01640238072005c001847f003e006c3a288a90956227c8bf800b000e0014011807b00ee028c057892f121a23d42dc87f900ae0dd403a83ff1192259c05f82fe805b10041824013805a004c0338005003e006c00687370e72020c35b805c803b156c3ad801d0ff21ab4111808100a202f409c402d8036003439c873d00a9004e00d800d0e72000c237806d0e6e007c3a288a909560e9c041800b000a1cf43508013005a00bc88483bb077e15fc87490091f5a03b40f78035006612345f68c4513a2457416a40358036003439b801f000a3222017c087010900b600d83cd0019009e0258c468007000c247810f003e0014015880d17a9000e00180178012007c00280b0800700bc00183f50d6a026445b85710d4e0d5c2a8822d005a0722001c5b9003600340418035006e1d6c356855b03f6136c07780f7063201140e981d105b6000c0bc8581002e088c01382ab07161c540864037806e00f400f800515c500f62dc801f000a002c607801f0036020c0028745115212ac44e880b114a1df444f917f000e444421d84930a82151c62381e50e5200e459a89ed07ba2674406827304da044c0af91df090a165a01cc01f000a2f5201bc01f002100d600f8745114a1df400580050f6224bc47a87f90a7a44444b3402f84d6007c0028745113e45fc015899d17a900ae00f8007000a2cd200fc0c500330b4c0804011800a323a005c3c9006d00160088745113e45fc00c881b000a00d4004889d0baa007c025802f0e8a227c008881b22fe001401a800b14bd007e00485d50c322a0200cc011000a1d1444f88a50efa22a425588ab0d6a0fd404c80190a9619440c8802708ca018c135879a803302641fa917f10de1ad4087867f04d6018c015819108ca20b413588b706ce0d8c5ee8019174d00463a2889f10de001c0b2826b10fe2ce40028619105a119428788ac800b0464003804d008600e40d78011005e0e9c3a2878f113e22944548b3b10de1344227877d0956444425e843b0926079406985190f1e007c2fb8b0d2522475c47d936524fe4aa420284090a9200f436387270c2e00143c884b106c2196a01ec82d05c600f4182404d809a001c58b404d8f1e010e021804d00fe2aca026c043000e2a1c5518745113a00242d48bf30096186455b4043800e2a3c3a288a9095622943be801115d6010c1a4842301a61b7a021c0110e8a227c40d88a909562abc1bd8053008645fc1ff804d10de013c2b1827904e22bac1ae88a50efa21fc8ef805900b61b6c289858515d1016e00880390e8a227c8bf8aaf07fe01342b1827904e221bc02783710fe60db49058aeb103606bc29286bb0a461e7c377819f0b9a0cec2d48ac880b31b743ef86de80a70fec20f81e107c9013e233808e809b044c0ef404b8e52055a021c07f15b9004601c81970d5a001c008801f0702156c59c80fb0d6e019a008c01b01061ab4008819710de012c2dc855b0632010c23281fb09b603bc04f81d30446152c8a3404b800e004454786310012174c5e688690119010e41683c08073010c01c8275001217545074043800e18c400485d500de27e201cc007015500de00d800c805b1d3403185fd03b100962e2801b8b76006c2d58009005a16d40128007006e052c06e873f113e45fc034804e806f006c2da8025005e00b42b64025804a00b62da811b0036002401c802f016100a65f18b3d19222bb42758c9e803716f42da8029021e010c3a2889f22fe001c00d8008805311d42c085770e461c7c38d8007005a21b401b819100121a9c02183c90b6a013c0268745113e45fc2dd87610eae174c014804b11420c4c339404d88ea00dc2ab80890d3a01ac02c8475006e1a740358007005a01842ab85ab024e15f4026817f00a6016c1b386fd0eea02dc49982d10181014e34e85ab0b76014c030800700ca4b34199809d05660b7a035c71b0e96051c052858080b316048aa87150e46030426e80c2805b16d42d58475006e010c3a2889f103645fc03f86a7000e2cc400a8079179a043c13585810a96022c38a871f0e46064404a8003055609a417991ab017200b41e1404b800e11d42d5801500f2043c13580030096025c02c4069821e006a014c0090ba615b401481aa808716d42dd80090073174c64140378b7616d401b86b1067e00dc2dd8009000e1ad42da86ad034e174c56d8b3104ea0f2403983451809) (q (ReplayFast.packedGroup 4 0x31dc006800508ca301c00a826b04ea2b7401d8bcc802b163c5e6400d800a000c640800918ee301c59885bf13ca005456e827501c60d141c08827111a4574249841d2222083c006877923ae10849548017053e00c418340178c2e1864363401580260fd404c866d0ae2149c053814303f900260098b311902258c23e80c9002a047c56e80090c9231f41358070802b00146038963068a07cc56e401394de004400280031136000437285df022e175c61f8013101e1dfc0b3813d10a9004e08b8014802316fc001400b8b6e000a004c695000500161ec80038012007c004800500060e4400b40038022004c001837b007609ac0054013802600641eb8001004900160038004803316e400e40018b5a00242d680070032000400b400b8952002a00cc19d003216b40628008803b007401080270d9e0f241f782390052001c2db875f009203cc2aa80470316008a014c5b7007e0022013c021000e16dc3af801d07de00fc33a82070672008e0c78016804316dc0048363000e16dc1f782d905ae051c0948016803b16dc004400d8a82020a004c0090baa0032001c0031921005e00180288027000c60d401180062f8a006c0031509002e0018c9e800b2cf4001c0050e8a227c0018007115a45fc00181411155001600180050fb5000e00583f50d6a) (ReplayFast.packedGroup 2 0xfe002c00d80030b7e000c0028009000e11940008c3f13ca0f3c34d8b890bd204f409540078006001c598800900222154001800513ca000461f800f18ee1d6460383a702c204f456e84df0d5e29bc89383f503f210340838d0a8013001c59880130012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45096 : (runProg 6 (evenMask 217) (s45096,get4 s45096 0) p45096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h3 h5 h23 h28 h30 h46 h52 h63 h64 h84 h92 h93 h102 h106 h108 h109 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s45096 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3548,Z7278,(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z4925,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1574 u23 23),Z5633,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6743,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨Z259,Z3805,Z7515,Z259⟩,⟨(R u84 Z891 84),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u106 Z1758 106),(R (R Z5851 u63 63) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2665,Z6831,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4252 u63 63) u127 127),(R Z7821 u52 52),(R u65 Z421 65)⟩,⟨Z1088,(R Z5328 u93 93),Z1088,Z1088⟩,⟨(R u102 Z1963 102),Z6176,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2929,Z6939,Z2929,Z2929⟩⟩,⟨⟨(R u92 Z584 92),Z4738,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u57 Z1253 57),Z5488,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6476,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3339,(R Z7126 u52 52),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3610,Z7346,(R u65 Z28 65)⟩,⟨Z779,Z4954,Z779,Z779⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5679 u63 63) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2521 57),(R Z6762 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),Z3860,Z7606,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,⟨Z932,(R (R Z5221 u63 63) u127 127),Z932,Z932⟩,⟨Z1805,(R (R Z5872 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2713,Z6860,Z2713,Z2713⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4390 u93 93) u109 109),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1124,Z5385,Z1124,Z1124⟩,⟨(R u7 Z1995 7),Z6248,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R Z7020 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z623 u5 5),(R (R Z4798 u63 63) u127 127),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u92 Z1326 92),(R Z5509 u93 93),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u108 Z2222 108),Z6592,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3388,(R Z7161 u52 52),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3658,Z7418,(R u1 Z44 1)⟩,⟨Z807,(R Z4976 u93 93),Z807,Z807⟩,⟨(R u1 Z1663 1),Z5802,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z6787,Z2602,Z2602⟩⟩,⟨⟨Z334,Z4014,(R Z7671 u52 52),Z334⟩,⟨(R u84 Z1000 84),(R (R Z5257 u63 63) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1845,(R Z6024 u52 52),Z1845,Z1845⟩,⟨(R Z2848 u23 23),Z6882,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨Z512,Z4594,Z512,Z512⟩,⟨Z1182,(R Z5419 u93 93),Z1182,Z1182⟩,⟨Z2036,Z6324,Z2036,Z2036⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7061,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z679,Z4831,Z679,Z679⟩,⟨Z1384,(R (R Z5561 u93 93) u109 109),Z1384,Z1384⟩,⟨(R u108 Z2285 108),Z6680,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3441,Z7195,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3755,Z7462,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z851 65),(R Z5030 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R (R Z5828 u109 109) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,Z6807,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z366 71),Z4096,Z7777,(R u71 Z366 71)⟩,⟨Z1023,Z5300,Z1023,Z1023⟩,⟨Z1867,(R Z6096 u52 52),Z1867,Z1867⟩,⟨Z2905,Z6903,Z2905,Z2905⟩⟩,⟨⟨Z548,(R (R Z4670 u63 63) u127 127),Z548,Z548⟩,⟨Z1217,(R Z5446 u109 109),Z1217,Z1217⟩,⟨Z2073,Z6400,Z2073,Z2073⟩,⟨(R Z3315 u127 127),Z7088,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4885 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1464,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1464,Z1464⟩,⟨Z2412,Z6724,Z2412,Z2412⟩,⟨Z3500,Z7240,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R Z7292 u52 52),(R u1 Z16 1)⟩,⟨Z754,Z4932,Z754,Z754⟩,⟨Z1584,Z5638,Z1584,Z1584⟩,⟨Z2489,Z6748,Z2489,Z2489⟩⟩,⟨⟨(R (R Z271 u5 5) u38 38),Z3824,Z7539,(R (R Z271 u5 5) u38 38)⟩,⟨Z899,Z5196,Z899,Z899⟩,⟨Z1770,(R (R Z5856 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u84 Z2696 84),Z6836,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u65 Z428 65),Z4286,(R Z7832 u52 52),(R u65 Z428 65)⟩,⟨Z1103,(R Z5335 u93 93),Z1103,Z1103⟩,⟨(R (R u102 Z1972 102) u110 110),Z6192,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z2945 57),(R Z6944 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4747 u117 117),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u121 Z1271 121),(R (R Z5493 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2204,Z6500,Z2204,Z2204⟩,⟨Z3353,Z7145,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,Z7380,(R u65 Z32 65)⟩,⟨Z785,Z4960,Z785,Z785⟩,⟨(R u92 Z1638 92),Z5695,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u121 Z2542 121),Z6771,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3864,Z7611,(R u71 Z321 71)⟩,⟨(R (R Z943 u3 3) u23 23),(R Z5230 u93 93),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1815,Z5968,Z1815,Z1815⟩,⟨(R (R Z2744 u54 54) u61 61),Z6864,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u106 Z481 106),Z4422,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1128,(R (R Z5393 u109 109) u117 117),Z1128,Z1128⟩,⟨(R u71 Z2010 71),Z6268,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),Z7040,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4807,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1355,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1355,Z1355⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6612,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3415,Z7166,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,Z7427,(R u65 Z64 65)⟩,⟨Z811,(R Z4983 u109 109),Z811,Z811⟩,⟨(R u1 Z1674 1),(R Z5807 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2610 u122 122),Z6792,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z4028,Z7706,(R u7 Z338 7)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z5284 u63 63) u127 127),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1850,Z6040,Z1850,Z1850⟩,⟨Z2857,Z6888,Z2857,Z2857⟩⟩,⟨⟨(R Z517 u3 3),(R (R Z4618 u63 63) u127 127),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1202,(R Z5426 u93 93),Z1202,Z1202⟩,⟨(R Z2052 u38 38),(R Z6344 u52 52),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u108 (R u92 Z3117 92) 108),Z7069,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨Z684,Z4835,Z684,Z684⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5566 u93 93),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u46 Z2297 46),Z6708,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3447,Z7204,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z159,Z3762,Z7467,Z159⟩,⟨Z859,Z5037,Z859,Z859⟩,⟨Z1728,(R (R Z5833 u109 109) u117 117),Z1728,Z1728⟩,⟨Z2647,Z6812,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z370 71),Z4190,(R Z7796 u52 52),(R u71 Z370 71)⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R (R Z1893 u5 5) u38 38),Z6112,(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,⟨Z2912,Z6910,Z2912,Z2912⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4686,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1222,(R Z5473 u109 109),Z1222,Z1222⟩,⟨Z2083,Z6420,Z2083,Z2083⟩,⟨Z3320,Z7099,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z716 7),(R Z4890 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5597 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2427 u63 63),(R Z6729 u52 52),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3506,Z7258,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,Z7299,(R u65 Z20 65)⟩,⟨Z765,Z4937,Z765,Z765⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5643 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2500,Z6752,Z2500,Z2500⟩⟩,⟨⟨(R u102 Z288 102),Z3829,(R Z7550 u52 52),(R u102 Z288 102)⟩,⟨(R u84 Z904 84),(R Z5208 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1782,(R (R Z5862 u63 63) u127 127),Z1782,Z1782⟩,⟨Z2703,Z6849,Z2703,Z2703⟩⟩,⟨⟨Z441,Z4302,Z441,Z441⟩,⟨Z1109,(R Z5344 u109 109),Z1109,Z1109⟩,⟨Z1977,Z6212,Z1977,Z1977⟩,⟨(R u121 Z2954 121),Z6984,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z603,Z4777,Z603,Z603⟩,⟨Z1288,(R (R Z5498 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2209,Z6516,Z2209,Z2209⟩,⟨Z3373,(R Z7150 u52 52),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,Z7402,(R u1 Z36 1)⟩,⟨Z796,(R (R Z4965 u63 63) u127 127),Z796,Z796⟩,⟨(R u92 Z1644 92),Z5699,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2560,(R Z6777 u52 52),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z326 71),Z3881,(R Z7616 u52 52),(R u71 Z326 71)⟩,⟨(R u84 Z950 84),(R Z5239 u109 109),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1819,Z5984,Z1819,Z1819⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6869,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u106 Z486 106),Z4450,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u71 Z1165 71),(R (R Z5402 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z6288 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),Z7046,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z653,(R (R Z4812 u63 63) u127 127),Z653,Z653⟩,⟨(R Z1364 u28 28),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2273 108),Z6636,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3425,Z7180,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,Z7438,(R u65 Z68 65)⟩,⟨(R u1 Z823 1),(R Z4987 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R (R Z5815 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,Z6797,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z342 7),Z4042,Z7712,(R u7 Z342 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5289 u109 109),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1854,Z6056,Z1854,Z1854⟩,⟨(R (R Z2875 u117 117) u127 127),Z6893,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z535,(R (R Z4636 u109 109) u117 117),Z535,Z535⟩,⟨(R Z1206 u23 23),Z5431,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u102 Z2058 102),Z6360,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u126 Z3201 126),Z7074,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z692,Z4870,Z692,Z692⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5573 u93 93) u117 117),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2310,Z6715,Z2310,Z2310⟩,⟨Z3470,Z7212,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),Z3780,(R Z7472 u52 52),(R (R Z166 u3 3) u20 20)⟩,⟨Z873,Z5042,Z873,Z873⟩,⟨(R u102 Z1744 102),Z5838,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2656,Z6818,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z395 1),Z4226,Z7802,(R u1 Z395 1)⟩,⟨(R Z1072 u117 117),Z5318,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6128,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2921,Z6916,Z2921,Z2921⟩⟩,⟨⟨Z574,(R (R (R Z4718 u63 63) u117 117) u127 127),Z574,Z574⟩,⟨(R u84 Z1227 84),Z5479,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2105 u42 42),Z6440,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3324,(R Z7105 u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4897 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1544 126),Z5622,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6733,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3522,Z7267,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,Z7324,(R u65 Z24 65)⟩,⟨Z774,Z4947,Z774,Z774⟩,⟨Z1614,(R (R Z5651 u63 63) u127 127),Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z6757,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u102 Z293 102),Z3835,Z7581,(R u102 Z293 102)⟩,⟨Z908,Z5215,Z908,Z908⟩,⟨(R Z1790 u3 3),(R (R Z5867 u63 63) u127 127),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2709,(R Z6854 u52 52),Z2709,Z2709⟩⟩,⟨⟨Z461,Z4342,Z461,Z461⟩,⟨Z1116,Z5357,Z1116,Z1116⟩,⟨(R u7 Z1987 7),Z6232,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),(R Z7007 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z615,(R Z4785 u93 93),Z615,Z615⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5502 u63 63) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2214 u44 44),Z6572,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3382,Z7155,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R Z7409 u52 52),(R u1 Z40 1)⟩,⟨Z800,(R Z4972 u93 93),Z800,Z800⟩,⟨(R u92 Z1651 92),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6782,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),Z3990,Z7624,(R u71 Z330 71)⟩,⟨Z969,Z5244,Z969,Z969⟩,⟨(R (R Z1839 u44 44) u52 52),Z6004,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2826,Z6875,Z2826,Z2826⟩⟩,⟨⟨Z499,Z4486,Z499,Z499⟩,⟨(R u71 Z1172 71),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z6304,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3060 121),(R Z7051 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4819 u93 93),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u92 Z1373 92),(R (R Z5555 u93 93) u117 117),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6656,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3433,Z7189,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z87,Z3742,Z7443,Z87⟩,⟨(R u65 Z843 65),Z5024,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R Z5821 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),Z6801,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z362 71),Z4064,Z7724,(R u71 Z362 71)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z5294 u117 117),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u108 Z1861 108),Z6076,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2888,Z6898,Z2888,Z2888⟩⟩,⟨⟨Z543,Z4650,Z543,Z543⟩,⟨Z1210,Z5438,Z1210,Z1210⟩,⟨(R u102 Z2069 102),Z6380,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u126 Z3301 126),Z7079,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z702 u110 110),(R Z4880 u109 109),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5578 u93 93),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6719,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3489,Z7224,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3789,(R Z7486 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z884,Z5048,Z884,Z884⟩,⟨(R u102 Z1751 102),(R (R Z5846 u63 63) u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2661,Z6824,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z402 1),(R Z4238 u117 117),(R Z7815 u52 52),(R u1 Z402 1)⟩,⟨Z1076,Z5322,Z1076,Z1076⟩,⟨(R u102 Z1956 102),Z6152,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2925,Z6933,Z2925,Z2925⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4732 u63 63) u127 127),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u57 Z1239 57),(R Z5483 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z6460,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3328,Z7120,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z739 71),Z4921,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1554,(R Z5629 u109 109),Z1554,Z1554⟩,⟨(R u46 Z2456 46),Z6739,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3534,Z7272,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,Z7284,(R u1 Z6 1)⟩,⟨(R u71 Z748 71),Z4928,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1577 u23 23) u63 63),(R Z5634 u117 117),(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R u108 Z2485 108),Z6745,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R Z268 u5 5),Z3806,Z7517,(R Z268 u5 5)⟩,⟨(R u84 Z892 84),(R (R Z5055 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1765,(R (R Z5852 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2693,Z6832,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z422 65),Z4266,Z7824,(R u65 Z422 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5332 u93 93) u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1966 102),Z6180,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2930,Z6940,Z2930,Z2930⟩⟩,⟨⟨(R u108 Z587 108),Z4744,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u57 Z1254 57),Z5489,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,Z6484,Z2189,Z2189⟩,⟨Z3341,Z7127,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,Z7370,(R u65 Z29 65)⟩,⟨Z780,Z4957,Z780,Z780⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5686 u63 63) u109 109) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),Z6763,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3861,Z7607,(R u71 Z318 71)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5222 u93 93),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1808,Z5956,Z1808,Z1808⟩,⟨Z2735,(R Z6861 u52 52),Z2735,Z2735⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4392 u93 93) u109 109),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1125,Z5387,Z1125,Z1125⟩,⟨(R u7 Z1996 7),Z6252,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R Z7034 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z625 u5 5),(R Z4799 u93 93),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u92 Z1328 92),(R (R Z5513 u93 93) u109 109),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u108 Z2224 108),(R Z6596 u52 52),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3390,Z7162,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,Z7420,(R u1 Z45 1)⟩,⟨Z808,(R (R (R Z4978 u63 63) u93 93) u127 127),Z808,Z808⟩,⟨(R u1 Z1666 1),(R Z5803 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,Z6788,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z335 7),(R Z4018 u109 109),Z7698,(R u7 Z335 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5278,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u108 Z1846 108),Z6028,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2849 u23 23) u63 63),(R Z6883 u52 52),(R (R Z2849 u23 23) u63 63),(R (R Z2849 u23 23) u63 63)⟩⟩,⟨⟨(R Z514 u3 3),Z4598,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1196,(R (R Z5423 u93 93) u109 109),Z1196,Z1196⟩,⟨Z2047,Z6328,Z2047,Z2047⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7065,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z680,Z4832,Z680,Z680⟩,⟨Z1393,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1393,Z1393⟩,⟨(R u108 Z2287 108),(R Z6684 u52 52),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3443,Z7197,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z7463,Z141⟩,⟨(R u65 Z853 65),(R Z5034 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1706,(R Z5829 u109 109),Z1706,Z1706⟩,⟨Z2644,Z6809,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z367 71),Z4098,(R Z7780 u52 52),(R u71 Z367 71)⟩,⟨Z1032,(R (R Z5302 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1871,Z6100,Z1871,Z1871⟩,⟨Z2909,Z6904,Z2909,Z2909⟩⟩,⟨⟨Z551,(R (R Z4672 u63 63) u127 127),Z551,Z551⟩,⟨(R u84 Z1219 84),Z5447,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2074,Z6404,Z2074,Z2074⟩,⟨Z3317,Z7090,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z710 7),Z4886,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5586 u63 63) u93 93) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2423,Z6725,Z2423,Z2423⟩,⟨Z3501,Z7241,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3566,Z7293,(R u1 Z17 1)⟩,⟨Z758,(R Z4933 u117 117),Z758,Z758⟩,⟨(R Z1600 u93 93),(R Z5639 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u108 Z2497 108),Z6749,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3825,Z7541,(R (R Z272 u5 5) u38 38)⟩,⟨(R u84 Z901 84),Z5202,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1771,(R Z5857 u117 117),Z1771,Z1771⟩,⟨Z2698,(R Z6837 u52 52),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z431 65),Z4288,Z7834,(R u65 Z431 65)⟩,⟨Z1105,(R Z5337 u93 93),Z1105,Z1105⟩,⟨(R (R u102 Z1974 102) u110 110),Z6200,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u57 Z2946 57),Z6963,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u108 (R u92 Z591 92) 108),(R (R Z4750 u63 63) u127 127),(R u108 (R u92 Z591 92) 108),(R u108 (R u92 Z591 92) 108)⟩,⟨(R u121 Z1276 121),Z5494,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2206,Z6504,Z2206,Z2206⟩,⟨Z3355,Z7146,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3619,(R Z7381 u52 52),(R u65 Z33 65)⟩,⟨Z787,Z4961,Z787,Z787⟩,⟨(R u92 Z1639 92),Z5696,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u121 Z2547 121),Z6772,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3866,Z7612,(R u71 Z322 71)⟩,⟨(R u84 Z945 84),(R (R Z5231 u93 93) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1816,Z5972,Z1816,Z1816⟩,⟨(R u126 Z2809 126),Z6866,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u106 Z482 106),Z4434,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u71 Z1158 71),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),Z6272,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),Z7041,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4808,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1358,(R (R Z5524 u93 93) u109 109),Z1358,Z1358⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6620,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3417,(R Z7170 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R Z7432 u52 52),(R u65 Z65 65)⟩,⟨(R u1 Z814 1),Z4984,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1675 1),Z5809,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2611 u122 122),Z6793,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z339 7),Z4030,Z7707,(R u7 Z339 7)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z5285 u109 109),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1851,Z6044,Z1851,Z1851⟩,⟨Z2858,Z6889,Z2858,Z2858⟩⟩,⟨⟨(R Z518 u3 3),(R Z4624 u109 109),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R Z5427 u93 93) u117 117),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R Z2053 u38 38),Z6348,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 Z3195 126),Z7070,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z686,(R (R Z4837 u63 63) u127 127),Z686,Z686⟩,⟨(R u92 Z1426 92),(R (R Z5568 u93 93) u117 117),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u46 Z2299 46),(R Z6712 u52 52),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3449,Z7207,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3763,Z7468,(R (R Z162 u3 3) u20 20)⟩,⟨Z864,(R Z5038 u117 117),Z864,Z864⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2649,Z6813,Z2649,Z2649⟩⟩,⟨⟨Z387,(R Z4198 u93 93),Z7798,Z387⟩,⟨(R (R Z1047 u5 5) u23 23),(R (R Z5311 u63 63) u127 127),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R (R Z1894 u5 5) u38 38),Z6116,(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,⟨Z2914,Z6912,Z2914,Z2914⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4702,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1223,Z5474,Z1223,Z1223⟩,⟨(R u57 Z2095 57),Z6424,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,Z7100,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),Z4891,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1539 126),Z5618,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6730,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3517,Z7262,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7300,(R u65 Z21 65)⟩,⟨Z769,(R Z4944 u109 109),Z769,Z769⟩,⟨(R Z1604 u127 127),(R (R Z5646 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2504 u110 110),Z6753,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u102 Z289 102),Z3830,Z7551,(R u102 Z289 102)⟩,⟨(R u84 Z905 84),Z5209,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1787 u3 3),(R Z5863 u117 117),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u84 Z2705 84),Z6850,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z443,Z4306,Z443,Z443⟩,⟨Z1110,Z5345,Z1110,Z1110⟩,⟨(R u7 Z1981 7),Z6216,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6985,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z605,Z4778,Z605,Z605⟩,⟨Z1296,(R Z5499 u117 117),Z1296,Z1296⟩,⟨(R Z2210 u44 44),Z6524,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3375,Z7151,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z7403,(R u1 Z37 1)⟩,⟨Z797,(R Z4967 u93 93),Z797,Z797⟩,⟨Z1646,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1646,Z1646⟩,⟨Z2570,Z6779,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z327 71),Z3974,Z7617,(R u71 Z327 71)⟩,⟨(R u84 Z952 84),Z5240,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1822,Z5988,Z1822,Z1822⟩,⟨(R u126 Z2816 126),Z6871,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z487,(R Z4456 u117 117),Z487,Z487⟩,⟨(R u71 Z1167 71),Z5403,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z6292,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),Z7047,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z654,(R Z4813 u93 93),Z654,Z654⟩,⟨(R Z1365 u28 28),(R (R Z5551 u93 93) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2275 108),Z6644,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3427,Z7181,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3706,Z7439,(R u65 Z69 65)⟩,⟨(R u1 Z825 1),Z4988,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),(R (R Z5816 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2631,Z6798,Z2631,Z2631⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4046 u63 63) u127 127),Z7713,(R u7 Z343 7)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u108 Z1858 108),Z6060,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2876 u127 127),Z6894,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z538,(R Z4642 u109 109),Z538,Z538⟩,⟨(R (R Z1207 u20 20) u23 23),Z5434,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2061,Z6368,Z2061,Z2061⟩,⟨(R u126 Z3203 126),Z7075,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z695,Z4871,Z695,Z695⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5574 u93 93),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6716,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3471,Z7219,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3783,Z7473,(R u84 Z183 84)⟩,⟨Z881,(R Z5043 u117 117),Z881,Z881⟩,⟨(R u106 Z1746 106),(R Z5839 u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2658,Z6821,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z396 1),Z4230,(R Z7806 u52 52),(R u1 Z396 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5319 u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u102 Z1951 102),Z6136,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2922,Z6923,Z2922,Z2922⟩⟩,⟨⟨(R u92 Z575 92),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1228,(R (R Z5480 u63 63) u127 127),Z1228,Z1228⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6444 u52 52),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3325,Z7106,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1545 126),(R (R Z5624 u63 63) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2452 u127 127),Z6734,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3524,Z7269,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7325,(R u65 Z25 65)⟩,⟨Z775,(R (R Z4951 u63 63) u127 127),Z775,Z775⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5652 u63 63) u127 127),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u57 Z2515 57),Z6758,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z294,Z3854,Z7598,Z294⟩,⟨Z910,Z5216,Z910,Z910⟩,⟨(R Z1791 u3 3),(R (R Z5868 u63 63) u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u84 Z2710 84),Z6856,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R Z462 u42 42),Z4344,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1118,Z5358,Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z6236,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),Z7011,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z618,Z4794,Z618,Z618⟩,⟨(R u92 Z1316 92),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u108 Z2216 108),Z6576,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3384,(R Z7156 u52 52),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,Z7412,(R u1 Z41 1)⟩,⟨Z804,(R Z4973 u93 93),Z804,Z804⟩,⟨Z1652,(R Z5798 u117 117),Z1652,Z1652⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6784,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),(R Z3994 u93 93),Z7653,(R u71 Z331 71)⟩,⟨(R u84 Z997 84),(R (R Z5246 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6008,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2828,(R Z6876 u52 52),Z2828,Z2828⟩⟩,⟨⟨Z500,Z4506,Z500,Z500⟩,⟨(R u71 Z1174 71),(R (R Z5416 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2024,Z6308,Z2024,Z2024⟩,⟨(R Z3069 u127 127),Z7052,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z663,(R Z4820 u93 93),Z663,Z663⟩,⟨(R u92 Z1374 92),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6664,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3434,Z7191,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3750,Z7454,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z845 65),(R Z5025 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2637 u52 52),(R Z6804 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z363 71),Z4086,(R Z7725 u52 52),(R u71 Z363 71)⟩,⟨(R u84 Z1015 84),Z5296,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u108 Z1862 108),Z6080,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6899 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z544,Z4654,Z544,Z544⟩,⟨Z1212,(R Z5439 u117 117),Z1212,Z1212⟩,⟨(R u102 Z2070 102),Z6384,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u126 Z3304 126),(R Z7080 u52 52),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4882 u63 63) u109 109) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u92 Z1443 92),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2401,Z6720,Z2401,Z2401⟩,⟨Z3491,(R Z7225 u52 52),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3791,Z7493,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z885 u20 20),(R (R Z5050 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u106 Z1753 106),(R Z5848 u117 117),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2662,Z6826,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z405 1),(R Z4240 u117 117),(R Z7817 u52 52),(R u1 Z405 1)⟩,⟨Z1077,(R Z5323 u117 117),Z1077,Z1077⟩,⟨(R u102 Z1957 102),Z6160,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2926,Z6935,Z2926,Z2926⟩⟩,⟨⟨(R u92 Z580 92),Z4734,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u57 Z1242 57),(R (R Z5484 u109 109) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6464,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3333,Z7121,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z740 71),Z4922,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1556,(R Z5630 u109 109),Z1556,Z1556⟩,⟨(R u46 Z2458 46),Z6740,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3545,Z7273,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3551,(R Z7285 u52 52),(R u1 Z7 1)⟩,⟨(R u71 Z749 71),(R Z4929 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1578 u23 23) u63 63),Z5636,(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨(R u108 Z2486 108),(R Z6746 u52 52),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),Z3821,Z7532,(R (R Z269 u5 5) u38 38)⟩,⟨(R u84 Z894 84),(R (R Z5056 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1767,(R Z5853 u117 117),Z1767,Z1767⟩,⟨Z2694,Z6833,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z424 65),Z4278,(R Z7825 u52 52),(R u65 Z424 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5333 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1969 102),Z6184,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z2939 57),Z6941,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u108 (R u92 Z588 92) 108),Z4745,(R u108 (R u92 Z588 92) 108),(R u108 (R u92 Z588 92) 108)⟩,⟨(R u121 Z1265 121),(R Z5490 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2200,(R Z6488 u52 52),Z2200,Z2200⟩,⟨Z3351,Z7138,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,Z7377,(R u65 Z30 65)⟩,⟨Z782,(R Z4958 u109 109),Z782,Z782⟩,⟨(R u92 Z1633 92),(R (R Z5692 u63 63) u127 127),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u121 Z2535 121),Z6764,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3862,Z7609,(R u71 Z319 71)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5227 u93 93) u109 109),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1813,Z5960,Z1813,Z1813⟩,⟨(R (R Z2740 u54 54) u61 61),Z6862,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z478,(R Z4396 u93 93),Z478,Z478⟩,⟨Z1126,(R (R Z5389 u63 63) u127 127),Z1126,Z1126⟩,⟨(R u7 Z1997 7),Z6260,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7038,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z626,Z4800,Z626,Z626⟩,⟨(R Z1339 u122 122),(R Z5515 u93 93),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2233,Z6600,Z2233,Z2233⟩,⟨Z3412,Z7164,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R Z7421 u52 52),(R u65 Z62 65)⟩,⟨Z809,Z4979,Z809,Z809⟩,⟨(R u1 Z1669 1),Z5804,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2607 u122 122),Z6790,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z4022,(R Z7703 u52 52),(R u7 Z336 7)⟩,⟨(R u84 Z1002 84),Z5279,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1848,Z6032,Z1848,Z1848⟩,⟨(R (R Z2850 u23 23) u63 63),Z6884,(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩⟩,⟨⟨(R Z515 u3 3),Z4610,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1197,(R Z5424 u93 93),Z1197,Z1197⟩,⟨Z2048,Z6332,Z2048,Z2048⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7066 u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z681,Z4833,Z681,Z681⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5563 u93 93) u109 109),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u108 Z2293 108),Z6688,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3445,Z7199,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z152,Z3757,Z7465,Z152⟩,⟨(R u65 Z854 65),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1712,Z1712⟩,⟨Z2645,Z6810,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z368 71),Z4102,(R Z7785 u52 52),(R u71 Z368 71)⟩,⟨Z1041,(R Z5303 u117 117),Z1041,Z1041⟩,⟨Z1885,Z6104,Z1885,Z1885⟩,⟨Z2910,Z6906,Z2910,Z2910⟩⟩,⟨⟨Z557,Z4682,Z557,Z557⟩,⟨(R u84 Z1220 84),Z5448,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2076,Z6408,Z2076,Z2076⟩,⟨Z3318,Z7095,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4888 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5592,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2425 u63 63),Z6726,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3503,Z7243,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3568,Z7294,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z759,Z4934,Z759,Z759⟩,⟨(R (R Z1601 u93 93) u127 127),Z5640,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u108 Z2498 108),Z6750,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u102 Z286 102),Z3827,Z7547,(R u102 Z286 102)⟩,⟨(R u84 Z902 84),Z5205,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1773,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1773,Z1773⟩,⟨(R u84 Z2699 84),Z6838,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z436,Z4292,Z436,Z436⟩,⟨Z1107,(R (R (R Z5339 u63 63) u93 93) u127 127),Z1107,Z1107⟩,⟨(R (R u102 Z1975 102) u110 110),Z6204,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z2947 57),Z6964,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,Z4768,Z599,Z599⟩,⟨(R u121 Z1277 121),(R Z5495 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,Z6508,Z2207,Z2207⟩,⟨Z3357,Z7147,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z7398,(R u65 Z34 65)⟩,⟨Z788,(R Z4962 u117 117),Z788,Z788⟩,⟨Z1640,(R (R Z5697 u63 63) u127 127),Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z6774,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3868,Z7613,(R u71 Z324 71)⟩,⟨(R u84 Z947 84),(R Z5232 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1817,Z5976,Z1817,Z1817⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6867 u52 52),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u106 Z484 106),Z4442,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u71 Z1161 71),Z5397,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z6276,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),Z7042,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4809 u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1361,(R Z5525 u93 93),Z1361,Z1361⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6628,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3422,(R Z7172 u52 52),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,Z7436,(R u65 Z66 65)⟩,⟨(R u1 Z817 1),Z4985,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1677 1),(R (R Z5810 u63 63) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2612 u122 122),Z6794,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4034 u117 117),Z7709,(R u7 Z340 7)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5287 u109 109),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u108 Z1852 108),Z6048,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6890,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4632 u109 109),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R Z1204 u20 20) u23 23),(R Z5428 u93 93),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R Z2054 u38 38),Z6352,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u126 Z3197 126),Z7071,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z689,Z4844,Z689,Z689⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u46 Z2302 46),Z6713,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3452,Z7208,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3775,Z7469,(R Z163 u3 3)⟩,⟨Z869,Z5040,Z869,Z869⟩,⟨(R u106 Z1740 106),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2651,Z6815,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z389 1),(R Z4200 u93 93),Z7800,(R u1 Z389 1)⟩,⟨(R (R Z1049 u5 5) u23 23),(R (R Z5312 u63 63) u127 127),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R (R Z1895 u5 5) u38 38),Z6120,(R (R Z1895 u5 5) u38 38),(R (R Z1895 u5 5) u38 38)⟩,⟨Z2916,Z6914,Z2916,Z2916⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4706 u63 63) u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1224,Z5475,Z1224,Z1224⟩,⟨(R u57 Z2097 57),Z6428,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3322,Z7101,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4893 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1541 126),Z5619,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2449 u109 109),Z6731,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3519,(R Z7263 u52 52),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,Z7304,(R u65 Z22 65)⟩,⟨Z770,Z4945,Z770,Z770⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5647 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2507,Z6755,Z2507,Z2507⟩⟩,⟨⟨(R u102 Z291 102),Z3832,Z7558,(R u102 Z291 102)⟩,⟨(R u84 Z906 84),Z5213,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1788 u3 3),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u84 Z2707 84),Z6851,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z446,(R Z4316 u93 93),Z446,Z446⟩,⟨Z1112,(R Z5348 u117 117),Z1112,Z1112⟩,⟨(R u7 Z1984 7),Z6224,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z6989,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z606,(R Z4780 u117 117),Z606,Z606⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5500,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2212 u44 44),(R Z6528 u52 52),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3376,Z7152,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,Z7404,(R u1 Z38 1)⟩,⟨Z798,(R Z4970 u93 93),Z798,Z798⟩,⟨(R u92 Z1649 92),(R (R Z5707 u63 63) u127 127),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6780,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z3982,(R Z7621 u52 52),(R u71 Z328 71)⟩,⟨Z958,Z5241,Z958,Z958⟩,⟨Z1825,Z5996,Z1825,Z1825⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6872 u52 52),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z493,Z4458,Z493,Z493⟩,⟨(R u71 Z1169 71),(R (R Z5407 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),Z6296,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3058 121),Z7048,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4814 u93 93),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u92 Z1370 92),(R Z5552 u93 93),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6648 u52 52),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3428,Z7183,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,Z7441,(R u65 Z70 65)⟩,⟨(R u1 Z827 1),(R (R Z4990 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1694 65),(R Z5817 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z6799,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z344 7),Z4054,Z7715,(R u7 Z344 7)⟩,⟨(R u84 Z1012 84),Z5292,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 Z1859 108),Z6068,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6895,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z540,(R (R (R Z4646 u63 63) u109 109) u127 127),Z540,Z540⟩,⟨(R Z1208 u20 20),Z5436,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u102 Z2067 102),Z6372,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u126 Z3208 126),Z7076,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4876 u109 109),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6717,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3472,Z7220,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z189,Z3784,Z7474,Z189⟩,⟨Z882,(R (R Z5046 u63 63) u127 127),Z882,Z882⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5841,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2659,Z6822,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z398 1),Z4232,Z7809,(R u1 Z398 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5320,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u102 Z1953 102),Z6144,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2923,Z6925,Z2923,Z2923⟩⟩,⟨⟨Z577,Z4722,Z577,Z577⟩,⟨Z1232,(R Z5481 u109 109),Z1232,Z1232⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6448,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3326,Z7107,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4902 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1546 126),(R Z5625 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6735,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3528,(R Z7270 u52 52),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3608,Z7336,(R u65 Z26 65)⟩,⟨Z776,(R Z4952 u93 93),Z776,Z776⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5673,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),Z6759,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3858,(R Z7603 u52 52),(R u7 Z304 7)⟩,⟨Z915,Z5217,Z915,Z915⟩,⟨Z1794,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1794,Z1794⟩,⟨(R u84 Z2711 84),Z6857,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R u106 Z470 106),Z4358,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1119,Z5360,Z1119,Z1119⟩,⟨(R u7 Z1992 7),Z6240,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),(R Z7014 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z620 u5 5),(R Z4795 u117 117),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u92 Z1317 92),(R (R Z5507 u63 63) u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u108 Z2220 108),Z6580,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3385,Z7157,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,Z7415,(R u1 Z42 1)⟩,⟨Z805,(R Z4974 u93 93),Z805,Z805⟩,⟨Z1656,Z5799,Z1656,Z1656⟩,⟨Z2589,Z6785,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z332 71),Z3998,(R Z7658 u52 52),(R u71 Z332 71)⟩,⟨(R u92 (R u84 Z998 84) 92),Z5252,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6012,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2831,Z6877,Z2831,Z2831⟩⟩,⟨⟨Z503,(R (R Z4510 u63 63) u127 127),Z503,Z503⟩,⟨(R u71 Z1175 71),(R (R Z5417 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,Z6316,Z2030,Z2030⟩,⟨Z3071,Z7057,Z3071,Z3071⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4822 u93 93) u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u92 Z1375 92),(R (R Z5559 u93 93) u109 109),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6668 u52 52),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3437,Z7193,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3753,(R Z7459 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z847 65),Z5026,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R Z5826 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,Z6805,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z364 71),(R Z4092 u109 109),Z7769,(R u71 Z364 71)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5297 u63 63) u127 127),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1863,Z6084,Z1863,Z1863⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6900,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z546,Z4662,Z546,Z546⟩,⟨(R u84 Z1213 84),Z5440,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u102 Z2071 102),Z6392,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z3305 126),Z7081,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z704 u110 110),Z4883,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1458,(R (R Z5581 u93 93) u117 117),Z1458,Z1458⟩,⟨Z2402,Z6722,Z2402,Z2402⟩,⟨Z3495,Z7230,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3801,Z7494,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z887 u20 20),(R Z5051 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2663,(R Z6827 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z415 65),Z4246,Z7818,(R u65 Z415 65)⟩,⟨Z1079,Z5324,Z1079,Z1079⟩,⟨(R u102 Z1960 102),Z6168,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2927,Z6937,Z2927,Z2927⟩⟩,⟨⟨(R u108 Z581 108),Z4736,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u57 Z1245 57),(R Z5485 u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6468,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3335,Z7122,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z742 71),(R Z4923 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1559,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1559,Z1559⟩,⟨Z2463,Z6741,Z2463,Z2463⟩,⟨Z3546,Z7275,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R Z7290 u52 52),(R u1 Z15 1)⟩,⟨(R u71 Z751 71),Z4930,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1579 u23 23) u63 63),(R (R Z5637 u63 63) u127 127),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R u108 Z2487 108),Z6747,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R (R Z270 u5 5) u38 38),Z3823,(R Z7537 u52 52),(R (R Z270 u5 5) u38 38)⟩,⟨Z897,Z5195,Z897,Z897⟩,⟨Z1768,Z5854,Z1768,Z1768⟩,⟨Z2695,Z6834,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z427 65),(R Z4284 u109 109),(R Z7830 u52 52),(R u65 Z427 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5334 u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6188,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u57 Z2941 57),Z6943,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u92 Z589 92),Z4746,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u121 Z1270 121),Z5491,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2202,Z6492,Z2202,Z2202⟩,⟨Z3352,Z7140,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,Z7378,(R u65 Z31 65)⟩,⟨Z783,Z4959,Z783,Z783⟩,⟨(R u92 Z1637 92),(R Z5694 u117 117),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u121 Z2541 121),Z6766,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3863,(R Z7610 u52 52),(R u71 Z320 71)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5229 u93 93),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1814,Z5964,Z1814,Z1814⟩,⟨(R (R Z2741 u54 54) u61 61),Z6863,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u106 Z479 106),(R Z4402 u93 93),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1127,(R Z5390 u109 109),Z1127,Z1127⟩,⟨(R u71 Z2007 71),Z6264,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),Z7039,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z646 u93 93),Z4806,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1341,(R (R Z5517 u93 93) u117 117),Z1341,Z1341⟩,⟨Z2241,Z6604,Z2241,Z2241⟩,⟨Z3413,(R Z7165 u52 52),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,Z7423,(R u65 Z63 65)⟩,⟨Z810,Z4982,Z810,Z810⟩,⟨(R u1 Z1672 1),(R (R Z5806 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u122 122),(R Z6791 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z4026,Z7705,(R u7 Z337 7)⟩,⟨(R u84 Z1003 84),(R Z5281 u117 117),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u108 Z1849 108),Z6036,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2851 u23 23) u63 63),Z6886,(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩⟩,⟨⟨Z516,Z4614,Z516,Z516⟩,⟨Z1198,(R Z5425 u93 93),Z1198,Z1198⟩,⟨Z2049,Z6340,Z2049,Z2049⟩,⟨(R u108 (R u92 Z3116 92) 108),Z7068,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨Z683,(R Z4834 u117 117),Z683,Z683⟩,⟨(R u92 Z1423 92),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R u46 Z2296 46),(R Z6704 u52 52),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3446,(R Z7200 u52 52),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z156,Z3760,(R Z7466 u52 52),Z156⟩,⟨(R u65 Z856 65),Z5036,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1715,(R (R Z5832 u109 109) u117 117),Z1715,Z1715⟩,⟨Z2646,Z6811,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z369 71),Z4114,(R Z7789 u52 52),(R u71 Z369 71)⟩,⟨(R (R Z1044 u5 5) u23 23),(R (R Z5306 u63 63) u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1888,Z6108,Z1888,Z1888⟩,⟨Z2911,Z6909,Z2911,Z2911⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4684,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1221 84),(R (R Z5453 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2081,Z6416,Z2081,Z2081⟩,⟨Z3319,Z7096,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),Z4889,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5594 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2426 u63 63),Z6728,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3505,Z7257,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,Z7298,(R u65 Z19 65)⟩,⟨Z764,(R (R Z4936 u63 63) u127 127),Z764,Z764⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5642 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u108 Z2499 108),Z6751,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨Z287,Z3828,Z7549,Z287⟩,⟨(R u84 Z903 84),(R (R Z5207 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1779,(R (R Z5861 u63 63) u127 127),Z1779,Z1779⟩,⟨(R u84 Z2702 84),Z6848,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z440,Z4294,Z440,Z440⟩,⟨Z1108,Z5340,Z1108,Z1108⟩,⟨(R (R u102 Z1976 102) u110 110),Z6208,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6969 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z602,Z4769,Z602,Z602⟩,⟨(R Z1282 u93 93),Z5496,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2208,Z6512,Z2208,Z2208⟩,⟨Z3372,Z7149,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z7400,Z35⟩,⟨Z790,Z4963,Z790,Z790⟩,⟨(R u92 Z1643 92),(R Z5698 u117 117),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R Z2556 u117 117),Z6776,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z325 71),Z3875,Z7615,(R u71 Z325 71)⟩,⟨(R u84 Z948 84),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1818,Z5980,Z1818,Z1818⟩,⟨(R u126 Z2813 126),Z6868,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u106 Z485 106),Z4448,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u71 Z1163 71),Z5398,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z6284,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),Z7045,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z652,Z4810,Z652,Z652⟩,⟨(R Z1363 u28 28),(R Z5526 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6632,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3424,Z7173,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,Z7437,(R u65 Z67 65)⟩,⟨(R u1 Z821 1),Z4986,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1678 1),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2613,Z6795,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z341 7),Z4038,(R Z7710 u52 52),(R u7 Z341 7)⟩,⟨(R u84 Z1008 84),(R (R Z5288 u109 109) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 Z1853 108),Z6052,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6892,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z526,(R (R Z4634 u109 109) u117 117),Z526,Z526⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R (R Z5430 u63 63) u93 93) u127 127),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2055,Z6356,Z2055,Z2055⟩,⟨(R u126 Z3199 126),Z7073,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z690,(R (R Z4848 u63 63) u127 127),Z690,Z690⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5572 u93 93),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u46 Z2304 46),Z6714,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3469,Z7210,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3776,Z7471,(R (R Z164 u3 3) u20 20)⟩,⟨Z871,(R (R Z5041 u63 63) u127 127),Z871,Z871⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2655,(R Z6816 u52 52),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z392 1),Z4218,(R Z7801 u52 52),(R u1 Z392 1)⟩,⟨(R Z1070 u93 93),Z5314,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1897 u5 5),Z6124,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2920,(R Z6915 u52 52),Z2920,Z2920⟩⟩,⟨⟨Z573,(R Z4710 u117 117),Z573,Z573⟩,⟨(R u84 Z1226 84),Z5476,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2099 57),Z6432,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3323,Z7102,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z722 7),(R Z4894 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1542 126),(R Z5621 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6732,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3521,Z7265,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z7313,(R u65 Z23 65)⟩,⟨Z771,Z4946,Z771,Z771⟩,⟨Z1606,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z6756,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u102 Z292 102),Z3833,(R Z7559 u52 52),(R u102 Z292 102)⟩,⟨Z907,(R Z5214 u109 109),Z907,Z907⟩,⟨(R Z1789 u3 3),Z5866,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u84 Z2708 84),Z6853,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z452,Z4322,Z452,Z452⟩,⟨Z1114,(R (R Z5351 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z6228 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z7002,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z609,(R (R Z4783 u63 63) u127 127),Z609,Z609⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5501,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),Z6532,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3378,Z7153,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,Z7406,(R u1 Z39 1)⟩,⟨Z799,(R (R Z4971 u93 93) u109 109),Z799,Z799⟩,⟨(R u92 Z1650 92),(R (R Z5792 u109 109) u117 117),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6781,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),Z3986,Z7622,(R u71 Z329 71)⟩,⟨Z961,(R Z5243 u117 117),Z961,Z961⟩,⟨Z1831,Z6000,Z1831,Z1831⟩,⟨Z2825,Z6873,Z2825,Z2825⟩⟩,⟨⟨Z496,Z4478,Z496,Z496⟩,⟨(R u71 Z1171 71),(R (R Z5411 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z6300,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),Z7050,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,(R (R Z4818 u93 93) u109 109),Z657,Z657⟩,⟨(R u92 Z1372 92),(R Z5553 u93 93),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6652,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3432,Z7188,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R Z7442 u52 52),(R u65 Z71 65)⟩,⟨(R u65 Z840 65),(R (R Z5001 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),(R Z5818 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2633,Z6800,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z361 71),Z4058,(R Z7716 u52 52),(R u71 Z361 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z5293,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1860,Z6072,Z1860,Z1860⟩,⟨Z2878,Z6896,Z2878,Z2878⟩⟩,⟨⟨Z541,(R (R (R Z4648 u63 63) u109 109) u127 127),Z541,Z541⟩,⟨(R u84 Z1209 84),Z5437,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u102 Z2068 102),Z6376,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7077,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4879 u109 109) u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5577 u93 93) u117 117),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6718,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3488,Z7222,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3786,(R Z7481 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z883,(R Z5047 u117 117),Z883,Z883⟩,⟨(R u102 Z1750 102),(R (R Z5842 u63 63) u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2660,Z6823,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z401 1),Z4234,(R Z7810 u52 52),(R u1 Z401 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5321,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u102 Z1954 102),Z6148,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2924,Z6932,Z2924,Z2924⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4730 u63 63) u127 127),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1235,(R Z5482 u109 109),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6452,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3327,Z7110,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4903 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1553,(R (R Z5628 u109 109) u117 117),Z1553,Z1553⟩,⟨Z2454,Z6737,Z2454,Z2454⟩,⟨Z3530,Z7271,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3609,Z7345,(R u65 Z27 65)⟩,⟨Z777,Z4953,Z777,Z777⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5675,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6761,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3859,Z7605,(R u7 Z306 7)⟩,⟨Z917,(R Z5218 u117 117),Z917,Z917⟩,⟨Z1797,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1797,Z1797⟩,⟨(R u84 Z2712 84),Z6858,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z472,Z4362,Z472,Z472⟩,⟨Z1123,(R (R Z5362 u63 63) u127 127),Z1123,Z1123⟩,⟨(R u7 Z1993 7),Z6244,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z7017,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z621 u5 5),Z4796,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u92 Z1325 92),(R (R Z5508 u63 63) u127 127),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u108 Z2221 108),Z6584,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3386,Z7158,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,Z7416,(R u1 Z43 1)⟩,⟨Z806,(R (R Z4975 u93 93) u117 117),Z806,Z806⟩,⟨Z1659,(R (R Z5801 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2598,Z6786,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z333 71),Z4002,(R Z7665 u52 52),(R u71 Z333 71)⟩,⟨(R u84 Z999 84),(R Z5254 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6020,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2837,(R Z6881 u52 52),Z2837,Z2837⟩⟩,⟨⟨Z509,(R Z4590 u109 109),Z509,Z509⟩,⟨Z1177,(R Z5418 u93 93),Z1177,Z1177⟩,⟨Z2035,Z6320,Z2035,Z2035⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7059,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4825 u63 63) u93 93) u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u92 Z1377 92),(R (R Z5560 u93 93) u109 109),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6672,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3439,Z7194,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,Z7461,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z849 65),(R (R Z5028 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,Z6806,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z365 71),Z4094,(R Z7774 u52 52),(R u71 Z365 71)⟩,⟨(R u84 Z1019 84),(R Z5299 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 Z1864 108),Z6092,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6902,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z547,Z4666,Z547,Z547⟩,⟨(R u84 Z1215 84),(R (R Z5442 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u102 Z2072 102),(R Z6396 u52 52),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 Z3306 126),Z7084,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z705,Z4884,Z705,Z705⟩,⟨Z1461,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1461,Z1461⟩,⟨Z2403,Z6723,Z2403,Z2403⟩,⟨Z3498,Z7231,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z247,Z3803,Z7505,Z247⟩,⟨(R Z888 u20 20),(R Z5052 u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5850,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2664,Z6830,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4250 u63 63) u127 127),Z7820,(R u65 Z418 65)⟩,⟨Z1082,(R (R Z5326 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u102 Z1962 102),Z6172,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2928,Z6938,Z2928,Z2928⟩⟩,⟨⟨(R u108 (R u92 Z582 92) 108),(R Z4737 u93 93),(R u108 (R u92 Z582 92) 108),(R u108 (R u92 Z582 92) 108)⟩,⟨(R u57 Z1248 57),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6472,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3337,Z7123,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z745 71),Z4924,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1565,Z5632,Z1565,Z1565⟩,⟨(R u46 Z2469 46),Z6742,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3547,(R Z7276 u52 52),Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45096 ok45096)
