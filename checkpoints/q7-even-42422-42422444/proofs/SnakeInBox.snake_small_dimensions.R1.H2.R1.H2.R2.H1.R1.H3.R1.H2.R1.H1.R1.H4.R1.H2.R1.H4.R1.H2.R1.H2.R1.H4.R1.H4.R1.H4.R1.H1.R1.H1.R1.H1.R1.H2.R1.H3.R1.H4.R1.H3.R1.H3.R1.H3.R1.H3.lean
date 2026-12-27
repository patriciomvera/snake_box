import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s33673 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139646432919563) (lf 90117) (lf 90117)) (node (lf 59926672416811) (lf 8043645201829859950636) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085556937) (lf 1035944469642133588) (lf 123709085556937) (lf 123709085556937)) (node (lf 140754603163838) (lf 7674701293364533772296) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 1663115) (lf 1144039658134208523) (lf 1663115) (lf 1663115)) (node (lf 105015777091763) (lf 8412616117599299239990) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510321749) (lf 1130488178260787212) (lf 6510321749) (lf 6510321749)) (node (lf 3457325) (lf 101165002440724) (lf 3457325) (lf 3457325))) (node (node (lf 117108257235077) (lf 7822320290746845429784) (lf 117108257235077) (lf 117108257235077)) (node (lf 5033730115) (lf 1008926169741606970) (lf 5033730115) (lf 5033730115)) (node (lf 2040039) (lf 1130514568150859812) (lf 2040039) (lf 2040039)) (lf 3162463)) (node (node (lf 2617548835) (lf 900825483422728232) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 8412670170690432434248) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007715) (lf 138001460543550) (lf 1007715) (lf 1007715)) (lf 1026904284635267083))) (node (node (node (lf 1597579) (lf 1144019866924613639) (lf 1597579) (lf 1597579)) (node (lf 8707655931444491223180) (lf 8412634126500250615852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531274456545771540) (lf 9371981937213971415130) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 3260675) (lf 7674512144379207122956) (lf 3260675) (lf 3260675))) (node (node (lf 647199) (lf 900803493189976088) (lf 647199) (lf 647199)) (node (lf 136352328261784) (lf 8412697182392592056374) (lf 136352328261784) (lf 136352328261784)) (node (lf 69825364451359) (lf 134699570413580) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522871) (lf 828755800930730020) (lf 3522871) (lf 3522871))) (node (node (lf 153933305774088) (lf 9150539907251877609496) (lf 153933305774088) (lf 153933305774088)) (node (lf 55531042086981) (lf 1144040757645852730) (lf 55531042086981) (lf 55531042086981)) (node (lf 109412288167125515646877738) (lf 137999849930790) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3457383)) (node (node (lf 6778298403) (lf 954875276826345512) (lf 6778298403) (lf 6778298403)) (node (lf 42336231399437) (lf 8486529204579442917448) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 138002668585030) (lf 2007253) (lf 2007253)) (lf 139646432772107))) (node (node (node (lf 11074084997) (lf 1035940073810214988) (lf 11074084997) (lf 11074084997)) (node (lf 35737416605737) (lf 9150566939844758159404) (lf 35737416605737) (lf 35737416605737)) (node (lf 2039961) (lf 1117019159479009382) (lf 2039961) (lf 2039961)) (node (lf 3195149) (lf 738667309400621068) (lf 3195149) (lf 3195149))) (node (node (lf 3288473613) (lf 819738698957897752) (lf 3288473613) (lf 3288473613)) (node (lf 11732696719620923932702) (lf 9372062982216054931510) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 15369789635) (lf 1103492969312894996) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 882806693175001126) (lf 3195205) (lf 3195205))) (node (node (lf 85232590957989897410068490) (lf 1143997876692402200) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182341) (lf 8043735284817523802176) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324327) (lf 138000118562858) (lf 69826438324327) (lf 69826438324327)) (lf 3375481)) (node (node (lf 30239321546787) (lf 1035947767908483112) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912724033677) (lf 9371900864724097204300) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007707) (lf 6493884492663606050824) (lf 1007707) (lf 1007707)) (lf 1116987274916986924))) (node (node (node (lf 79790579942186610048679940) (lf 1035947767908483083) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 483379) (lf 900819985864540214) (lf 483379) (lf 483379)) (node (lf 50033349713947) (lf 1103486371437723656) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178785) (lf 828747003763834900) (lf 3178785) (lf 3178785))) (node (node (lf 1812111379) (lf 1026904284635545624) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 109958276907066) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 1130517866014703642) (lf 15906676901) (lf 15906676901)) (node (lf 3293521) (lf 882809992917844030) (lf 3293521) (lf 3293521))) (node (node (lf 4228112411) (lf 918834384642424872) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 9150593972437638709312) (lf 44535120453641) (lf 44535120453641)) (node (lf 2105583) (lf 1130534360165761072) (lf 2105583) (lf 2105583)) (lf 3359103)) (node (node (lf 1333088032240467976) (lf 8043600165833586163756) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449731147) (lf 1144026463994724428) (lf 7449731147) (lf 7449731147)) (node (lf 2007261) (lf 7231862342004387381256) (lf 2007261) (lf 2007261)) (lf 109960491499578)))) (node (node (node (node (lf 286731) (lf 981890277923356679) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 7527172396562072010796) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206729) (lf 1144030862041235540) (lf 15101206729) (lf 15101206729)) (node (lf 17249067233) (lf 936823495592640520) (lf 17249067233) (lf 17249067233))) (node (node (lf 95117487743109) (lf 1117019160754192486) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819308727) (lf 7822338321638029361206) (lf 12819308727) (lf 12819308727)) (node (lf 761941) (lf 1130496974353940492) (lf 761941) (lf 761941)) (node (lf 3211569) (lf 7674728321559367811092) (lf 3211569) (lf 3211569))) (node (node (lf 954846693886673028) (lf 8486403077401597247512) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 6644359235) (lf 1117012562409111610) (lf 6644359235) (lf 6644359235)) (node (lf 16711983305) (lf 137999715909668) (lf 16711983305) (lf 16711983305)) (lf 3440993)) (node (node (lf 6644129827) (lf 1026926274868150312) (lf 6644129827) (lf 6644129827)) (node (lf 99740291233317385788735498) (lf 9371900862525073948744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 138001460740158) (lf 811059) (lf 811059)) (lf 1116976279800709144))) (node (node (node (lf 873787397950750852) (lf 981894679258415176) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11879702699) (lf 9371864818334892130348) (lf 11879702699) (lf 11879702699)) (node (lf 14832803989) (lf 1026943867457142880) (lf 14832803989) (lf 14832803989)) (node (lf 3350935) (lf 6125012663782550487052) (lf 3350935) (lf 3350935))) (node (node (lf 1433745) (lf 1008889885857480728) (lf 1433745) (lf 1433745)) (node (lf 11585104751532957909018) (lf 8412724203990356328502) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913288357382577569822) (lf 1103472078591655956) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3473723) (lf 882806693040783396) (lf 3473723) (lf 3473723))) (node (node (lf 12416393353) (lf 9150566928849641881624) (lf 12416393353) (lf 12416393353)) (node (lf 97926681115943860034904068) (lf 8043681241621995257920) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7315742797) (lf 134701315244070) (lf 7315742797) (lf 7315742797)) (lf 3457387)) (node (node (lf 6778363941) (lf 112157300195368) (lf 6778363941) (lf 6778363941)) (node (lf 44535388872717) (lf 1035937872572366920) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800679) (lf 1103496271471706186) (lf 8523800679) (lf 8523800679)) (lf 864785695783780396))) (node (node (node (lf 13221601413) (lf 1117004867103031372) (lf 13221601413) (lf 13221601413)) (node (lf 1369129474381414416) (lf 9150593961442522431532) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14295834777) (lf 1130484879457419272) (lf 14295834777) (lf 14295834777)) (node (lf 3244303) (lf 828753600296828940) (lf 3244303) (lf 3244303))) (node (node (lf 5435957257) (lf 7822239225953552613400) (lf 5435957257) (lf 5435957257)) (node (lf 106115691372703) (lf 981890277923356730) (lf 106115691372703) (lf 106115691372703)) (node (lf 1035953273856082082) (lf 137998642167828) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227975) (lf 101166210596902) (lf 3227975) (lf 3227975))) (node (node (lf 981871590588432522) (lf 864785690750451752) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670170696942895236) (lf 954868681233039424) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1648378493627318350) (lf 138001058758704) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 3473785)) (node (node (lf 10847144912192706764806) (lf 1026943867054456872) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8117504253868195217548) (lf 9150566957436944203852) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007725) (lf 6051198663690790535176) (lf 1007725) (lf 1007725)) (lf 864791193341919286))) (node (node (node (lf 900803498022609028) (lf 1117012562409111563) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12282388627) (lf 1026920777309962294) (lf 12282388627) (lf 12282388627)) (node (lf 104576584816600607743361050) (lf 134699301781512) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227943) (lf 7674539170375017906196) (lf 3227943) (lf 3227943))) (node (node (lf 1220755) (lf 1143997876692008984) (lf 1220755) (lf 1220755)) (node (lf 106115691389105) (lf 981896874993221690) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808365607) (lf 1103475378200330276) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375445) (lf 909834889216999492) (lf 3375445) (lf 3375445))) (node (node (lf 12819095707) (lf 100062672109608) (lf 12819095707) (lf 12819095707)) (node (lf 114912455598217) (lf 9150620994035402981440) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941713) (lf 16443179078) (lf 1941713) (lf 1941713)) (lf 3473791)) (node (node (lf 10994520700901422022666) (lf 9150404810258172526636) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14027448523) (lf 8486484175180238897236) (lf 14027448523) (lf 14027448523)) (node (lf 1810621) (lf 6494019600652427411464) (lf 1810621) (lf 1810621)) (lf 119852807700491)))) (node (node (node (node (lf 548899) (lf 1008911878976176192) (lf 548899) (lf 548899)) (node (lf 97318390292645) (lf 8412616112101741101100) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 1008926170412744794) (lf 6107603027) (lf 6107603027)) (node (lf 2105569) (lf 6124985642184786214924) (lf 2105569) (lf 2105569))) (node (node (lf 774698310208405636) (lf 139646433312779) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819292327) (lf 9150503894947532996662) (lf 12819292327) (lf 12819292327)) (node (lf 14832853197) (lf 1130507969470382092) (lf 14832853197) (lf 14832853197)) (node (lf 3391797) (lf 6493992588950267789338) (lf 3391797) (lf 3391797))) (node (node (lf 1253523) (lf 7822338305145354944536) (lf 1253523) (lf 1253523)) (node (lf 15235326147) (lf 123152416636986) (lf 15235326147) (lf 15235326147)) (node (lf 61030211084331) (lf 1130500274633703462) (lf 61030211084331) (lf 61030211084331)) (lf 3391845)) (node (node (lf 15235063971) (lf 954873077803057192) (lf 15235063971) (lf 15235063971)) (node (lf 927853687049044106) (lf 981894677043822664) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007267) (lf 1103496271069052996) (lf 2007267) (lf 2007267)) (lf 9328607272))) (node (node (node (lf 2483101701) (lf 1117002668079775816) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 8486457131592242069548) (lf 11745452199) (lf 11745452199)) (node (lf 1745097) (lf 9150621011627589025888) (lf 1745097) (lf 1745097)) (node (lf 3547567) (lf 7010456379322219577356) (lf 3547567) (lf 3547567))) (node (node (lf 1695883) (lf 1116976278524985368) (lf 1695883) (lf 1695883)) (node (lf 12886450348) (lf 8486529194683838267446) (lf 12886450348) (lf 12886450348)) (node (lf 1585320401457348688) (lf 1130500273425743892) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277119) (lf 1071957877390688292) (lf 3277119) (lf 3277119))) (node (node (lf 10268876937) (lf 1008889886529028120) (lf 10268876937) (lf 10268876937)) (node (lf 125908377182403) (lf 900825485704495168) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315497005) (lf 134702523826218) (lf 7315497005) (lf 7315497005)) (lf 3285391)) (node (node (lf 125905692565637) (lf 1008922871206674472) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939109294114897932) (lf 1144024264971468872) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 25233924214) (lf 134704133816400) (lf 25233924214) (lf 25233924214)) (lf 954857684640038923))) (node (node (node (lf 7231862348606289805445) (lf 1035944469373550603) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12953460911) (lf 9371972904725949218860) (lf 12953460911) (lf 12953460911)) (node (lf 1117015867118911640) (lf 1103473177297993736) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3490073) (lf 828759097855049740) (lf 3490073) (lf 3490073))) (node (node (lf 9731940489) (lf 8486322012608304431128) (lf 9731940489) (lf 9731940489)) (node (lf 140200551833775) (lf 1116998268757737530) (lf 140200551833775) (lf 140200551833775)) (node (lf 1603340847750594628) (lf 1130496975293464602) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3457353) (lf 7453367404769078444074) (lf 3457353) (lf 3457353))) (node (node (lf 1812111373) (lf 981879282806915112) (lf 1812111373) (lf 1812111373)) (node (lf 12027628456416746422278) (lf 8412697187890150195264) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040911055) (lf 1130511270421233712) (lf 16040911055) (lf 16040911055)) (lf 3219847)) (node (node (lf 126456052375714) (lf 1144039658134208552) (lf 126456052375714) (lf 126456052375714)) (node (lf 8707854109071898083468) (lf 9150593979034708475980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056429) (lf 828743704423596040) (lf 2056429) (lf 2056429)) (lf 1008906381418037302))) (node (node (node (lf 1138699) (lf 123152416636939) (lf 1138699) (lf 1138699)) (node (lf 169328146415636) (lf 7822284278442500816950) (lf 169328146415636) (lf 169328146415636)) (node (lf 137453719216282) (lf 1130517864806744072) (lf 137453719216282) (lf 137453719216282)) (node (lf 3408169) (lf 828752501322055700) (lf 3408169) (lf 3408169))) (node (node (lf 12013756563) (lf 8043645190834743672856) (lf 12013756563) (lf 12013756563)) (node (lf 869299194305118384) (lf 1117004865827602490) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400242012121219110) (lf 134702523777060) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490133) (lf 936859785516154954) (lf 3490133) (lf 3490133))) (node (node (lf 204817) (lf 116553870164008) (lf 204817) (lf 204817)) (node (lf 1712329) (lf 7822338331533634011208) (lf 1712329) (lf 1712329)) (node (lf 2105521) (lf 138002669437008) (lf 2105521) (lf 2105521)) (lf 83566776221707)) (node (node (lf 96218878664867) (lf 954857684640153644) (lf 96218878664867) (lf 96218878664867)) (node (lf 1712209) (lf 8412724220483030745172) (lf 1712209) (lf 1712209)) (node (lf 69826975227967) (lf 855785093397463048) (lf 69826975227967) (lf 69826975227967)) (lf 125351036928011)))) (node (node (node (node (lf 1335429) (lf 105562445267008) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 9371846803936382615596) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 9150612001129799385178) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 7010429357724455305228) (lf 3187075) (lf 3187075))) (node (node (lf 918828891447050372) (lf 774702701744554008) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136902151184537) (lf 8486457137089800208438) (lf 136902151184537) (lf 136902151184537)) (node (lf 1008927827197329612) (lf 137998105100300) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3522869) (lf 855785094605422618) (lf 3522869) (lf 3522869))) (node (node (lf 1499295) (lf 8265096191712208519192) (lf 1499295) (lf 1499295)) (node (lf 55530236715075) (lf 1117018059967332410) (lf 55530236715075) (lf 55530236715075)) (node (lf 58830516477995) (lf 1130507971215212582) (lf 58830516477995) (lf 58830516477995)) (lf 3539301)) (node (node (lf 12013887651) (lf 1035937872303685672) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 8486511190180933402696) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 1103512763743715396) (lf 1859763) (lf 1859763)) (lf 125351036780555))) (node (node (node (lf 2483200005) (lf 1008918476045942860) (lf 2483200005) (lf 2483200005)) (node (lf 16040452263) (lf 8265123224305089069100) (lf 16040452263) (lf 16040452263)) (node (lf 2040033) (lf 9150621013826612281444) (lf 2040033) (lf 2040033)) (node (lf 3227913) (lf 6125057699778824273932) (lf 3227913) (lf 3227913))) (node (node (lf 927837191354318986) (lf 7822194189957278826520) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 69823350956087) (lf 9150620988537844842550) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181475939) (lf 1130507970007253012) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 7674755351953225105444) (lf 3440961) (lf 3440961))) (node (node (lf 3959644179) (lf 9150611964845915668504) (lf 3959644179) (lf 3959644179)) (node (lf 125908377215173) (lf 8265060184905422045248) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676941) (lf 1130511270018580522) (lf 15906676941) (lf 15906676941)) (lf 3359091)) (node (node (lf 125355399856260) (lf 1117009263874179112) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849541) (lf 8412670172889455689804) (lf 121509793849541) (lf 121509793849541)) (node (lf 2039993) (lf 5460866824533992112136) (lf 2039993) (lf 2039993)) (lf 1035922479140667403))) (node (node (node (lf 1122313) (lf 1117009263874179083) (lf 1122313) (lf 1122313)) (node (lf 12953460881) (lf 1116987273641803820) (lf 12953460881) (lf 12953460881)) (node (lf 51133398278171) (lf 1130500272620437512) (lf 51133398278171) (lf 51133398278171)) (node (lf 3391773) (lf 936849886958714892) (lf 3391773) (lf 3391773))) (node (node (lf 14026940553) (lf 918817891968040984) (lf 14026940553) (lf 14026940553)) (node (lf 1144019871287656606) (lf 981894675969933370) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1603340847750348836) (lf 1130507970409906202) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3457357) (lf 882806693846089776) (lf 3457357) (lf 3457357))) (node (node (lf 1302559) (lf 94565113888808) (lf 1302559) (lf 1302559)) (node (lf 12027736546106338197510) (lf 9371927879724791709760) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140203773452495) (lf 1103496269726875696) (lf 140203773452495) (lf 140203773452495)) (lf 3441021)) (node (node (lf 22542605918217) (lf 1144050653250650152) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 9371972922318135263308) (lf 6376005711) (lf 6376005711)) (node (lf 2105581) (lf 7674512142180183867400) (lf 2105581) (lf 2105581)) (lf 1116992772475125814))) (node (node (node (lf 614411) (lf 1035953265466703883) (lf 614411) (lf 614411)) (node (lf 65425170161703) (lf 7527172402059630149686) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321755) (lf 1130534357481406472) (lf 6510321755) (lf 6510321755)) (node (lf 3244331) (lf 6494019607249497178132) (lf 3244331) (lf 3244331))) (node (node (lf 5704458261) (lf 864774698452910104) (lf 5704458261) (lf 5704458261)) (node (lf 1153027620231119024) (lf 1026937269984591930) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040911015) (lf 1103489671851704356) (lf 16040911015) (lf 16040911015)) (node (lf 3440987) (lf 936853181466984510) (lf 3440987) (lf 3440987))) (node (node (lf 4362280977) (lf 126450682773544) (lf 4362280977) (lf 4362280977)) (node (lf 1663051) (lf 8486421118188385828936) (lf 1663051) (lf 1663051)) (node (lf 1007735) (lf 138004682702958) (lf 1007735) (lf 1007735)) (lf 864774700667502616)) (node (node (lf 95668988559498) (lf 94565114003500) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396644407632502292496) (lf 9371954912317672259668) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 14093884496544902529086) (lf 101164197330952) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 7114014731))))) (node (node (node (node (node (lf 155653) (lf 139647305891898) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 8412580083304722071596) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432137) (lf 9150621005030519259220) (lf 14027432137) (lf 14027432137)) (node (lf 140204511707326) (lf 882780300064096264) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1155085) (lf 126450951569419) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 900819988146356278) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321741) (lf 1103472078054785036) (lf 6510321741) (lf 6510321741)) (node (lf 3506477) (lf 936849887495585812) (lf 3506477) (lf 3506477))) (node (node (lf 83572884127876) (lf 8043681219631762702360) (lf 83572884127876) (lf 83572884127876)) (node (lf 5570601027) (lf 1026940568519524410) (lf 5570601027) (lf 5570601027)) (node (lf 1892553) (lf 1103496268921569316) (lf 1892553) (lf 1892553)) (lf 3277151)) (node (node (lf 2885984291) (lf 954868679756480552) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 8486457146985404858440) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007699) (lf 1130514569895690302) (lf 1007699) (lf 1007699)) (lf 1035911484024225803))) (node (node (node (lf 1335443) (lf 1144019866924613643) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486540) (lf 8486421102795223040044) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544200348022960848916) (lf 1117012562409242714) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3293443) (lf 666609716973174796) (lf 3293443) (lf 3293443))) (node (node (lf 9961593097067841011718) (lf 918817891967893528) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 34638576050203) (lf 981884781439172662) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 137998105296908) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359035) (lf 7453250307880231714852) (lf 3359035) (lf 3359035))) (node (node (lf 10268876937) (lf 9371900836136794882072) (lf 10268876937) (lf 10268876937)) (node (lf 97926090784102505085681668) (lf 136347495776314) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176132714901618730) (lf 1130514568285077542) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3359083)) (node (node (lf 3020234789) (lf 981896874993221672) (lf 3020234789) (lf 3020234789)) (node (lf 59928551710733) (lf 1026930673317609544) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523817079) (lf 16442441798) (lf 8523817079) (lf 8523817079)) (lf 819749699509993516))) (node (node (node (lf 13221568645) (lf 112157300195339) (lf 13221568645) (lf 13221568645)) (node (lf 35737416572945) (lf 8412724198492798189612) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101239497) (lf 9372063008604333998182) (lf 15101239497) (lf 15101239497)) (node (lf 3244301) (lf 7453223273088327909388) (lf 3244301) (lf 3244301))) (node (node (lf 5435957261) (lf 7084369463003828371480) (lf 5435957261) (lf 5435957261)) (node (lf 11732696719620923899934) (lf 900825483422728250) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 15369789603) (lf 1130514567077117972) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 101166210400294) (lf 3227973) (lf 3227973))) (node (node (lf 86871821664394) (lf 9372062965723380514840) (lf 86871821664394) (lf 86871821664394)) (node (lf 8412670172896167502018) (lf 8265096213702441074752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076833871) (lf 1130534359763107882) (lf 61030076833871) (lf 61030076833871)) (lf 3408249)) (node (node (lf 56628540153895) (lf 119853881704488) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510062301325) (lf 8265123241897275113548) (lf 121510062301325) (lf 121510062301325)) (node (lf 1007675) (lf 7453115184498247565320) (lf 1007675) (lf 1007675)) (lf 1144008872681259052))) (node (node (node (lf 79791760533807327459983364) (lf 1035947770391609434) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 417811) (lf 918834384642457654) (lf 417811) (lf 417811)) (node (lf 104576584825608357357961290) (lf 1130507969201946632) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195173) (lf 7010456383720266088468) (lf 3195173) (lf 3195173))) (node (node (lf 5570207763) (lf 1035911484024504344) (lf 5570207763) (lf 5570207763)) (node (lf 4362592305) (lf 1117002666804314170) (lf 4362592305) (lf 4362592305)) (node (lf 15369543845) (lf 137999044821018) (lf 15369543845) (lf 15369543845)) (node (lf 3342673) (lf 909831590682116158) (lf 3342673) (lf 3342673))) (node (node (lf 6375596059) (lf 1008906378532012072) (lf 6375596059) (lf 6375596059)) (node (lf 44535120437257) (lf 9371954901322555981888) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958097) (lf 134702926594110) (lf 1958097) (lf 1958097)) (lf 3383707)) (node (node (lf 1333091880732491784) (lf 8264961094718503436332) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6375989319) (lf 9372062994310682837068) (lf 6375989319) (lf 6375989319)) (node (lf 2007229) (lf 738665110377365512) (lf 2007229) (lf 2007229)) (lf 116553870163975)))) (node (node (node (node (lf 548875) (lf 981890277923356683) (lf 548875) (lf 548875)) (node (lf 59926672416805) (lf 7822320301741961707564) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399313) (lf 9372062998708729348180) (lf 14027399313) (lf 14027399313)) (node (lf 17249067201) (lf 8781587002582412951560) (lf 17249067201) (lf 17249067201))) (node (node (lf 112709673787525) (lf 1144040757645852683) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416639143) (lf 8265060179407863906358) (lf 12416639143) (lf 12416639143)) (node (lf 761933) (lf 1130500272888872972) (lf 761933) (lf 761933)) (node (lf 3244337) (lf 936830091722801172) (lf 3244337) (lf 3244337))) (node (node (lf 116558232961156) (lf 900803495471939608) (lf 116558232961156) (lf 116558232961156)) (node (lf 5570650179) (lf 1144034160575987770) (lf 5570650179) (lf 5570650179)) (node (lf 2040009) (lf 1103512761596231716) (lf 2040009) (lf 2040009)) (lf 3490145)) (node (node (lf 11208532131) (lf 105560230330408) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 8265123239698251857992) (lf 120410416455883) (lf 120410416455883)) (node (lf 679987) (lf 1130534361105285182) (lf 679987) (lf 679987)) (lf 94560953106439))) (node (node (node (lf 1089541) (lf 109958276907015) (lf 1089541) (lf 1089541)) (node (lf 11879702695) (lf 8043735273822407524396) (lf 11879702695) (lf 11879702695)) (node (lf 14295802005) (lf 9150612004428334268512) (lf 14295802005) (lf 14295802005)) (node (lf 3449251) (lf 6272586616372495335436) (lf 3449251) (lf 3449251))) (node (node (lf 1695889) (lf 1026904284635398168) (lf 1695889) (lf 1695889)) (node (lf 11585104751532957843482) (lf 8486511180285328752694) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843297) (lf 1130493676355878932) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 101166076182564) (lf 3506491) (lf 3506491))) (node (node (lf 1253513) (lf 9371927857734559154200) (lf 1253513) (lf 1253513)) (node (lf 112713432342723) (lf 8265042170506912530496) (lf 112713432342723) (lf 112713432342723)) (node (lf 7315742765) (lf 137999850127398) (lf 7315742765) (lf 7315742765)) (lf 3506539)) (node (node (lf 6778298373) (lf 1117004865827602472) (lf 6778298373) (lf 6778298373)) (node (lf 100344827939109294114947140) (lf 9150620998433449492552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523800631) (lf 1130517869235929162) (lf 8523800631) (lf 8523800631)) (lf 900814492802809900))) (node (node (node (lf 11074183301) (lf 1144026464867303500) (lf 11074183301) (lf 11074183301)) (node (lf 1369129474381381648) (lf 8486529189186280128556) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 16711852185) (lf 1130488177992351752) (lf 16711852185) (lf 16711852185)) (node (lf 3260687) (lf 7674593209172499939340) (lf 3260687) (lf 3260687))) (node (node (lf 401425) (lf 8043600154838469885976) (lf 401425) (lf 401425)) (node (lf 140200686117047) (lf 1008911876090232890) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876069) (lf 1130534358286712852) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 1071957877524906022) (lf 3260743) (lf 3260743))) (node (node (lf 221205) (lf 900814488306286632) (lf 221205) (lf 221205)) (node (lf 8412670172895966150788) (lf 9150539929242110165056) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1648386740300103758) (lf 1103486374122078256) (lf 1648386740300103758) (lf 1648386740300103758)) (lf 3506553)) (node (node (lf 10847144912192639614982) (lf 1117015860944044072) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707800064226900869260) (lf 9371927886321861476428) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893021) (lf 6124985639985762959368) (lf 893021) (lf 893021)) (lf 954863182198259723))) (node (node (node (lf 109960827576452) (lf 1117012563684425818) (lf 109960827576452) (lf 109960827576452)) (node (lf 100067571941522) (lf 100062672142390) (lf 100067571941522) (lf 100067571941522)) (node (lf 104576584825607806998102042) (lf 137997836664840) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260711) (lf 6125057704176870785044) (lf 3260711) (lf 3260711))) (node (node (lf 10403094675) (lf 7379562404179991855128) (lf 10403094675) (lf 10403094675)) (node (lf 141300197744817) (lf 1008918473160097850) (lf 141300197744817) (lf 141300197744817)) (node (lf 65428391780391) (lf 1130496975964553252) (lf 65428391780391) (lf 65428391780391)) (node (lf 3391829) (lf 936856486981271620) (lf 3391829) (lf 3391829))) (node (node (lf 1564831) (lf 105557411708968) (lf 1564831) (lf 1564831)) (node (lf 1646789) (lf 1116998268758081600) (lf 1646789) (lf 1646789)) (node (lf 1941681) (lf 16845832262) (lf 1941681) (lf 1941681)) (lf 3539327)) (node (node (lf 10994736873683535806474) (lf 864785690750566444) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16040730831) (lf 981901274113589332) (lf 16040730831) (lf 16040730831)) (node (lf 9445858999802391134396) (lf 7453250292487068925960) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 119856096297018)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026926274868150283) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511147) (lf 8486403088396713525292) (lf 103915728511147) (lf 103915728511147)) (node (lf 5704933395) (lf 9150593986731289870426) (lf 5704933395) (lf 5704933395)) (node (lf 2105537) (lf 6272559594774731063308) (lf 2105537) (lf 2105537))) (node (node (lf 918813498284261508) (lf 139647305891946) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 855785096552530086) (lf 8043735279319965663286) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101305045) (lf 1103489670241091596) (lf 15101305045) (lf 15101305045)) (node (lf 3424565) (lf 828753601236353050) (lf 3424565) (lf 3424565))) (node (node (lf 1302681) (lf 8412634115505134338072) (lf 1302681) (lf 1302681)) (node (lf 15235375299) (lf 1117015860944044090) (lf 15235375299) (lf 15235375299)) (node (lf 59930564976683) (lf 101166210834470) (lf 59930564976683) (lf 59930564976683)) (lf 3424613)) (node (node (lf 11476983971) (lf 981894675969933352) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300426) (lf 9150566955237920948296) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007219) (lf 1130517868833275972) (lf 2007219) (lf 2007219)) (lf 105557411561483))) (node (node (node (lf 4630585349) (lf 954875280517398604) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 954857686116761644) (lf 12819226795) (lf 12819226795)) (node (lf 2040021) (lf 9371981940512506298464) (lf 2040021) (lf 2040021)) (node (lf 3383707) (lf 7231817308207136849932) (lf 3383707) (lf 3383707))) (node (node (lf 1433759) (lf 774702702684110872) (lf 1433759) (lf 1433759)) (node (lf 1564735) (lf 1026920777712959542) (lf 1564735) (lf 1564735)) (node (lf 140752589652176) (lf 134702523645972) (lf 140752589652176) (lf 140752589652176)) (node (lf 3309887) (lf 882795691616272420) (lf 3309887) (lf 3309887))) (node (node (lf 12416393365) (lf 9150593950447406153752) (lf 12416393365) (lf 12416393365)) (node (lf 117111747322053) (lf 9150485886046581620800) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941733) (lf 101166479269930) (lf 1941733) (lf 1941733)) (lf 3309935)) (node (node (lf 94569074278532) (lf 1026937269984591912) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082885) (lf 9372062992111659581512) (lf 114912724082885) (lf 114912724082885)) (node (lf 25233924214) (lf 138002668699728) (lf 25233924214) (lf 25233924214)) (lf 954857688331354156))) (node (node (node (lf 73735) (lf 1035944471856726100) (lf 73735) (lf 73735)) (node (lf 106114751766673) (lf 1035922479409578028) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 1130494775062216712) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 855785093665898508) (lf 3195163) (lf 3195163))) (node (node (lf 11879456909) (lf 819738702179123224) (lf 11879456909) (lf 11879456909)) (node (lf 140200551833759) (lf 1144019866924613690) (lf 140200551833759) (lf 140200551833759)) (node (lf 1603340847750594596) (lf 1130500273828397082) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3195211) (lf 7674755355251759988778) (lf 3195211) (lf 3195211))) (node (node (lf 6241345549) (lf 1008900880973791272) (lf 6241345549) (lf 6241345549)) (node (lf 98531217785703672605851654) (lf 8486484164185122619456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911023) (lf 134701986136112) (lf 16040911023) (lf 16040911023)) (lf 3375485)) (node (node (lf 126456052433063) (lf 1117019159478976552) (lf 126456052433063) (lf 126456052433063)) (node (lf 1695823) (lf 9371954907919625748556) (lf 1695823) (lf 1695823)) (node (lf 2056413) (lf 7231790284410349322248) (lf 2056413) (lf 2056413)) (lf 1026920777309929483))) (node (node (node (lf 106507) (lf 1117015860944044043) (lf 106507) (lf 106507)) (node (lf 20669825044) (lf 8043645207327418089526) (lf 20669825044) (lf 20669825044)) (node (lf 1126020867820175514) (lf 134699301978120) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3457321) (lf 7453223277486374420500) (lf 3457321) (lf 3457321))) (node (node (lf 1220629) (lf 8265006119719660945432) (lf 1220629) (lf 1220629)) (node (lf 9445602264933595545776) (lf 1144026463994478650) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13208400238163494748198) (lf 138001058660388) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539285) (lf 114361558089808) (lf 3539285) (lf 3539285))) (node (node (lf 532505) (lf 119852807700520) (lf 532505) (lf 532505)) (node (lf 14027399305) (lf 8043699260418551283784) (lf 14027399305) (lf 14027399305)) (node (lf 1712305) (lf 16443179102) (lf 1712305) (lf 1712305)) (lf 83572212318232)) (node (node (lf 783720904639398026) (lf 981879282807029804) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750395977) (lf 8486511196778003169364) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975096895) (lf 882806691161735176) (lf 69826975096895) (lf 69826975096895)) (lf 126450682773515)))) (node (node (node (node (lf 1597573) (lf 1116998268757737479) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 7822338316140471222316) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132995625029) (lf 9371972930014716657754) (lf 51132995625029) (lf 51132995625029)) (node (lf 3195139) (lf 7231790286609372577804) (lf 3195139) (lf 3195139))) (node (node (lf 139275) (lf 819738698689347608) (lf 139275) (lf 139275)) (node (lf 136352328261814) (lf 954863183674900534) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 1130514566540247052) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359031) (lf 101165405093914) (lf 3359031) (lf 3359031))) (node (node (lf 100066162573458) (lf 8412670144302153367576) (lf 100066162573458) (lf 100066162573458)) (node (lf 46734412161093) (lf 1144039658134208570) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288176133265261609034) (lf 1103489671985922086) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359079)) (node (node (lf 15235113123) (lf 109958276907048) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 1008916274808094792) (lf 44535388921925) (lf 44535388921925)) (node (lf 137455329886386) (lf 1130534361507938372) (lf 137455329886386) (lf 137455329886386)) (lf 126450682626059))) (node (node (node (lf 4630814725) (lf 1026932871938015243) (lf 4630814725) (lf 4630814725)) (node (lf 16040583343) (lf 8412697176895033917484) (lf 16040583343) (lf 16040583343)) (node (lf 1843353) (lf 1117018059967381604) (lf 1843353) (lf 1843353)) (node (lf 3293449) (lf 6272631652368769122316) (lf 3293449) (lf 3293449))) (node (node (lf 1187857) (lf 8412490000317058220056) (lf 1187857) (lf 1187857)) (node (lf 69823350956063) (lf 9371981917422762115126) (lf 69823350956063) (lf 69823350956063)) (node (lf 6778806339) (lf 1103489670777962516) (lf 6778806339) (lf 6778806339)) (node (lf 3522881) (lf 828755801064947750) (lf 3522881) (lf 3522881))) (node (node (lf 6107127827) (lf 9371972893730832941080) (lf 6107127827) (lf 6107127827)) (node (lf 125908377247941) (lf 8412634137495366893632) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676909) (lf 138000118366250) (lf 15906676909) (lf 15906676909)) (lf 3391859)) (node (node (lf 1026915284114751620) (lf 1144030862041055272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 8486457149184428113996) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056315) (lf 5682227753418909384712) (lf 2056315) (lf 2056315)) (lf 94565113888779))) (node (node (node (lf 22541666164741) (lf 1117009265149542484) (lf 22541666164741) (lf 22541666164741)) (node (lf 864788446912544912) (lf 1144008871808679980) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51133398212635) (lf 134702523547656) (lf 51133398212635) (lf 51133398212635)) (node (lf 3440925) (lf 6051225691885624573972) (lf 3440925) (lf 3440925))) (node (node (lf 14027202705) (lf 954846689523875864) (lf 14027202705) (lf 14027202705)) (node (lf 1144019871287591070) (lf 1008916274136809530) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15369789637) (lf 1130511268944838682) (lf 15369789637) (lf 15369789637)) (node (lf 3490125) (lf 101166881488944) (lf 3490125) (lf 3490125))) (node (node (lf 253979) (lf 1116987273641295912) (lf 253979) (lf 253979)) (node (lf 1646665) (lf 8412724209487914467392) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 1130517867491098672) (lf 140203773452463) (lf 140203773452463)) (lf 3473789)) (node (node (lf 26940786663433) (lf 7379517379178834346028) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 1035940071595622476) (lf 7449747535) (lf 7449747535)) (node (lf 2105565) (lf 6272631650169745866760) (lf 2105565) (lf 2105565)) (lf 1144014370239397942))) (node (node (node (lf 1155211) (lf 125351439925259) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578662) (lf 7822320307239519846454) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869909) (lf 1103463281961631756) (lf 6241869909) (lf 6241869909)) (node (lf 3309867) (lf 7453250299084138692628) (lf 3309867) (lf 3309867))) (node (node (lf 5704458261) (lf 9150449835259330035736) (lf 5704458261) (lf 5704458261)) (node (lf 1153027620096901296) (lf 116555346772026) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 130857387704486) (lf 134701180829732) (lf 130857387704486) (lf 130857387704486)) (node (lf 3473755) (lf 107758448328772) (lf 3473755) (lf 3473755))) (node (node (lf 6510092313) (lf 7114014760) (lf 6510092313) (lf 6510092313)) (node (lf 50032947060803) (lf 918844282260521032) (lf 50032947060803) (lf 50032947060803)) (node (lf 974947) (lf 1103489673596534846) (lf 974947) (lf 974947)) (lf 954846689523597323)) (node (node (lf 1417261) (lf 1116987273641410604) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502259728) (lf 1026937270387376212) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 14093884496544902398014) (lf 1071957875511640072) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 9329000506))))) (node (node (node (node (node (lf 286725) (lf 954868679756480523) (lf 286725) (lf 286725)) (node (lf 59926403964965) (lf 864785693569187884) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101206733) (lf 9371981933915436531796) (lf 15101206733) (lf 15101206733)) (node (lf 17249067257) (lf 74773099495432) (lf 17249067257) (lf 17249067257))) (node (node (lf 5167751181) (lf 1117019159478976519) (lf 5167751181) (lf 5167751181)) (node (lf 12416639155) (lf 9150485880549023481910) (lf 12416639155) (lf 12416639155)) (node (lf 794717) (lf 1130493675819008012) (lf 794717) (lf 794717)) (node (lf 3522861) (lf 882786895523250196) (lf 3522861) (lf 3522861))) (node (node (lf 954846693886673028) (lf 8265042148516679974936) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 5033746499) (lf 1035947767908483130) (lf 5033746499) (lf 5033746499)) (node (lf 2040037) (lf 1130517866685792292) (lf 2040037) (lf 2040037)) (lf 3318163)) (node (node (lf 2886000675) (lf 981890277923356712) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 954873079279550536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007667) (lf 1103496270666399806) (lf 1007667) (lf 1007667)) (lf 83569997447179))) (node (node (node (lf 1597587) (lf 1144019867797536832) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 918828889097732140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1531274456545656852) (lf 1144034160576118874) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 3318163) (lf 8781316788803793485836) (lf 3318163) (lf 3318163))) (node (node (lf 1187979) (lf 954846689523728408) (lf 1187979) (lf 1187979)) (node (lf 32439015923739) (lf 9150566945342316298294) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658228184424664121374) (lf 1130534357749841932) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391803) (lf 828759099465662500) (lf 3391803) (lf 3391803))) (node (node (lf 12416393365) (lf 8265123213309972791320) (lf 12416393365) (lf 12416393365)) (node (lf 97926681079912863791333380) (lf 139646433312826) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 1103496269055787046) (lf 1941613) (lf 1941613)) (lf 3391851)) (node (node (lf 55528357437477) (lf 1008918473160097832) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132727140421) (lf 9150611991234194735176) (lf 51132727140421) (lf 51132727140421)) (node (lf 8121147495) (lf 16845094982) (lf 8121147495) (lf 8121147495)) (lf 94561892663307))) (node (node (node (lf 10000375941) (lf 112159515033676) (lf 10000375941) (lf 10000375941)) (node (lf 11215908654132547092496) (lf 8486511174787770613804) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 16711950549) (lf 1144050653250650218) (lf 16711950549) (lf 16711950549)) (node (lf 3162383) (lf 7674584201973245181964) (lf 3162383) (lf 3162383))) (node (node (lf 139273) (lf 7379517368183718068248) (lf 139273) (lf 139273)) (node (lf 11732696719070832541726) (lf 918839882200645690) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15504007363) (lf 1103496267847827476) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 909828290939273254) (lf 3162439) (lf 3162439))) (node (node (lf 119857371897994) (lf 819749693805658152) (lf 119857371897994) (lf 119857371897994)) (node (lf 7822338331541218279556) (lf 8412670166292385923136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826438324303) (lf 134702523875376) (lf 69826438324303) (lf 69826438324303)) (lf 3424633)) (node (node (lf 10846928731713944436742) (lf 1117012562409111592) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 121509793800333) (lf 8412697194487219961932) (lf 121509793800333) (lf 121509793800333)) (node (lf 2089211) (lf 7674476113383164837896) (lf 2089211) (lf 2089211)) (lf 100059450884107))) (node (node (node (lf 79791760605864921497911300) (lf 119853881704455) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3959873587) (lf 954863182198292534) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 1103489669972656136) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162407) (lf 7231817312605183361044) (lf 3162407) (lf 3162407))) (node (node (lf 3422773267) (lf 83569997725720) (lf 3422773267) (lf 3422773267)) (node (lf 175926223028272) (lf 1144024264971190330) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074083391570215076) (lf 1130534358689366042) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277139) (lf 936853188446388286) (lf 3277139) (lf 3277139))) (node (node (lf 6375858207) (lf 1026920777309929512) (lf 6375858207) (lf 6375858207)) (node (lf 1477224663142137864) (lf 1026926275271098432) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1958065) (lf 138001461477438) (lf 1958065) (lf 1958065)) (lf 3408255)) (node (node (lf 1400875) (lf 8412535047308448284716) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 8265123246295321624660) (lf 7449731143) (lf 7449731143)) (node (lf 1941725) (lf 7674584199774221926408) (lf 1941725) (lf 1941725)) (lf 116553870163979)))) (node (node (node (node (lf 286739) (lf 981890281211904064) (lf 286739) (lf 286739)) (node (lf 11068532859376786292772) (lf 8043681230626878980140) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15101206673) (lf 8412724223781565628506) (lf 15101206673) (lf 15101206673)) (node (lf 2105593) (lf 5682263784414951669772) (lf 2105593) (lf 2105593))) (node (node (lf 112711552868493) (lf 136347495776267) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819292339) (lf 8412634131997808754742) (lf 12819292339) (lf 12819292339)) (node (lf 15101305051) (lf 134702523580428) (lf 15101305051) (lf 15101305051)) (node (lf 3309873) (lf 7674755343157132083220) (lf 3309873) (lf 3309873))) (node (node (lf 116558434312324) (lf 9150485864056349065240) (lf 116558434312324) (lf 116558434312324)) (node (lf 6644392003) (lf 1026943867054456890) (lf 6644392003) (lf 6644392003)) (node (lf 136354878750920) (lf 1130534359360454692) (lf 136354878750920) (lf 136354878750920)) (lf 3514795)) (node (node (lf 11476967587) (lf 1116998268757737512) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 8412697192288196706376) (lf 120410282221763) (lf 120410282221763)) (node (lf 13651140118577370775602) (lf 134703328313412) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 94560953106443))) (node (node (node (lf 872488965) (lf 109958276907019) (lf 872488965) (lf 872488965)) (node (lf 12819243183) (lf 8265096202707324796972) (lf 12819243183) (lf 12819243183)) (node (lf 1098999269653250196) (lf 9371972933313251541088) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3482023) (lf 6493947545257412608012) (lf 3482023) (lf 3482023))) (node (node (lf 1302667) (lf 1035911484024356888) (lf 1302667) (lf 1302667)) (node (lf 11585104749883086422042) (lf 9150593966940080570422) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510338129) (lf 1130494775867523092) (lf 6510338129) (lf 6510338129)) (node (lf 3522875) (lf 936849888569327652) (lf 3522875) (lf 3522875))) (node (node (lf 1515673) (lf 8412724187497681911832) (lf 1515673) (lf 1515673)) (node (lf 117111747289283) (lf 8412616123096857378880) (lf 117111747289283) (lf 117111747289283)) (node (lf 7315693645) (lf 1130534359494672422) (lf 7315693645) (lf 7315693645)) (lf 3539307)) (node (node (lf 88255274378863047984037892) (lf 1144026463994478632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947084) (lf 9371981927318366765128) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798647) (lf 138002266046538) (lf 7986798647) (lf 7986798647)) (lf 918828887084204043))) (node (node (node (lf 13221666949) (lf 981901273039798283) (lf 13221666949) (lf 13221666949)) (node (lf 106114751783085) (lf 1026915280154820652) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101141145) (lf 1103472077786349576) (lf 15101141145) (lf 15101141145)) (node (lf 3293455) (lf 828755799320117260) (lf 3293455) (lf 3293455))) (node (node (lf 663569) (lf 8264961083723387158552) (lf 663569) (lf 663569)) (node (lf 140200686117039) (lf 1026926274868150330) (lf 140200686117039) (lf 140200686117039)) (node (lf 55531981545509) (lf 1130493676758532122) (lf 55531981545509) (lf 55531981545509)) (node (lf 3293511) (lf 7674755353052736733222) (lf 3293511) (lf 3293511))) (node (node (lf 221197) (lf 918828887084204072) (lf 221197) (lf 221197)) (node (lf 8412670172896167501956) (lf 9371900858127027437632) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1648386740300070990) (lf 1130507971886301232) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 3539321)) (node (node (lf 100067236438178) (lf 125351439925288) (lf 100067236438178) (lf 100067236438178)) (node (lf 8707854109071898132620) (lf 8412724216084984234060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 208915397443676) (lf 6272559592575707807752) (lf 208915397443676) (lf 208915397443676)) (lf 981884783653765174))) (node (node (node (lf 109961364447364) (lf 1144034161448697946) (lf 109961364447364) (lf 109961364447364)) (node (lf 20669939748) (lf 1116992771199549494) (lf 20669939748) (lf 20669939748)) (node (lf 121510733373595) (lf 1130514566271811592) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309863) (lf 6272631656766815633428) (lf 3309863) (lf 3309863))) (node (node (lf 1269907) (lf 7527136356769936703512) (lf 1269907) (lf 1269907)) (node (lf 106115557171377) (lf 1026932871938015290) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808136231) (lf 1103478676735262756) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 1071964475802632260) (lf 3424597) (lf 3424597))) (node (node (lf 253977) (lf 109955995090984) (lf 253977) (lf 253977)) (node (lf 13490495625) (lf 1144019866924957760) (lf 13490495625) (lf 13490495625)) (node (lf 15906513073) (lf 138002266783818) (lf 15906513073) (lf 15906513073)) (lf 83565568262155)) (node (node (lf 10994736881380184383498) (lf 900814488306401324) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16040714443) (lf 9150566961834990714964) (lf 16040714443) (lf 16040714443)) (node (lf 2089087) (lf 7674611221371986198536) (lf 2089087) (lf 2089087)) (lf 123151745236999)))) (node (node (node (node (lf 1138821) (lf 1035933474257109003) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 900814490588217388) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586627) (lf 9371954915616207143002) (lf 6107586627) (lf 6107586627)) (node (lf 17248821441) (lf 6493920523659648335884) (lf 17248821441) (lf 17248821441))) (node (node (lf 7527046280383705464964) (lf 1144050653250650123) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106115288719513) (lf 8265096208204882935862) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305037) (lf 1130511268005314572) (lf 15101305037) (lf 15101305037)) (node (lf 3473717) (lf 828755800259641370) (lf 3473717) (lf 3473717))) (node (node (lf 1499289) (lf 9150503878454858579992) (lf 1499289) (lf 1499289)) (node (lf 124258371535043) (lf 1144037459110920250) (lf 124258371535043) (lf 124258371535043)) (node (lf 61030076801067) (lf 138001058676774) (lf 61030076801067) (lf 61030076801067)) (lf 3457381)) (node (node (lf 12013854883) (lf 1008916274136809512) (lf 12013854883) (lf 12013854883)) (node (lf 981896882577490058) (lf 9371927884122838220872) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056419) (lf 134703328510020) (lf 2056419) (lf 2056419)) (lf 116557561364520))) (node (node (node (lf 2483134469) (lf 981896878281670732) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 9150539918246993887276) (lf 16040452267) (lf 16040452267)) (node (lf 1745049) (lf 1117015860944126048) (lf 1745049) (lf 1745049)) (node (lf 3178761) (lf 693631313126834188) (lf 3178761) (lf 3178761))) (node (node (lf 1695903) (lf 7379472332187444281368) (lf 1695903) (lf 1695903)) (node (lf 35738356244535) (lf 9150611981338590085174) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 101165002874900) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7674728330355460833316) (lf 3350935) (lf 3350935))) (node (node (lf 12416393353) (lf 9371954879332323426328) (lf 12416393353) (lf 12416393353)) (node (lf 125907840344261) (lf 9371846814931498893376) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941709) (lf 138001058709546) (lf 1941709) (lf 1941709)) (lf 3342703)) (node (node (lf 125355869642914) (lf 1035944469373550632) (lf 125355869642914) (lf 125355869642914)) (node (lf 121510062301387) (lf 8043735291414593568844) (lf 121510062301387) (lf 121510062301387)) (node (lf 25233924214) (lf 1130534362313244752) (lf 25233924214) (lf 25233924214)) (lf 1008900880973791243))) (node (node (node (lf 319495) (lf 116555346771979) (lf 319495) (lf 319495)) (node (lf 12953460909) (lf 9150620983040286703660) (lf 12953460909) (lf 12953460909)) (node (lf 52233044189211) (lf 1130496974085505032) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277083) (lf 882806691430170636) (lf 3277083) (lf 3277083))) (node (node (lf 14026940557) (lf 864774695634288664) (lf 14026940557) (lf 14026940557)) (node (lf 864796144030826654) (lf 918844280247222330) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603336999258325028) (lf 134702523695130) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342667) (lf 909820589526040618) (lf 3342667) (lf 3342667))) (node (node (lf 172045) (lf 1026915279751708712) (lf 172045) (lf 172045)) (node (lf 12027736542807803314182) (lf 981890278997311552) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 17114718415) (lf 138000521019440) (lf 17114718415) (lf 17114718415)) (lf 3391869)) (node (node (lf 1035927981531652258) (lf 136347495776296) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436465227) (lf 1026932872340865100) (lf 5436465227) (lf 5436465227)) (node (lf 2056381) (lf 666607516339306504) (lf 2056381) (lf 2056381)) (lf 1035927976698888203))) (node (node (node (lf 221195) (lf 1117015862219309152) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 864791191127326774) (lf 1499191) (lf 1499191)) (node (lf 137453651968154) (lf 137997836861448) (lf 137453651968154) (lf 137453651968154)) (node (lf 3162411) (lf 6494001592850987663380) (lf 3162411) (lf 3162411))) (node (node (lf 172051) (lf 8412580072309605793816) (lf 172051) (lf 172051)) (node (lf 1153027620231151800) (lf 981901273039798330) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911075) (lf 1103486373316771876) (lf 16040911075) (lf 16040911075)) (node (lf 3359067) (lf 882809985267433534) (lf 3359067) (lf 3359067))) (node (node (lf 794649) (lf 123151745237032) (lf 794649) (lf 794649)) (node (lf 14027399305) (lf 8265060189303468556360) (lf 14027399305) (lf 14027399305)) (node (lf 17248690353) (lf 16845832286) (lf 17248690353) (lf 17248690353)) (lf 864774695634010119)) (node (node (lf 95669055742090) (lf 1008900880973905964) (lf 95669055742090) (lf 95669055742090)) (node (lf 101553310987325458780586000) (lf 1008922871877861460) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438225983) (lf 101164197134344) (lf 69826438225983) (lf 69826438225983)) (lf 126453166161978)))) (node (node (node (node (lf 1204363) (lf 1116998268757737483) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 8043699245025388494892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 46734814781461) (lf 1035947768177016922) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227907) (lf 666609715362562060) (lf 3227907) (lf 3227907))) (node (node (lf 253969) (lf 83566776352792) (lf 253969) (lf 253969)) (node (lf 136351858475160) (lf 9150539923744552026166) (lf 136351858475160) (lf 136351858475160)) (node (lf 69825498701903) (lf 1103496267310956556) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408183) (lf 936849887898239002) (lf 3408183) (lf 3408183))) (node (node (lf 1253401) (lf 8486457120597125791768) (lf 1253401) (lf 1253401)) (node (lf 55530505183301) (lf 126450951569466) (lf 55530505183301) (lf 55530505183301)) (node (lf 109412288176133265261609002) (lf 1130511269750145062) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3408231)) (node (node (lf 8338730055520019054755) (lf 1117002666804314152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132727140427) (lf 9150593976835685220424) (lf 51132727140427) (lf 51132727140427)) (node (lf 2040053) (lf 138002265882694) (lf 2040053) (lf 2040053)) (lf 9329000488))) (node (node (node (lf 9463472261) (lf 1026932874555457612) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715651750) (lf 8486484153190006341676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2040009) (lf 1144039658134257764) (lf 2040009) (lf 2040009)) (node (lf 3326217) (lf 6493992581253686394892) (lf 3326217) (lf 3326217))) (node (node (lf 1140957193) (lf 774702705905336344) (lf 1140957193) (lf 1140957193)) (node (lf 69823216705591) (lf 1116992771199942710) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181492323) (lf 1130511268542185492) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 828759099599880230) (lf 3547567) (lf 3547567))) (node (node (lf 6107389979) (lf 9150620972045170425880) (lf 6107389979) (lf 6107389979)) (node (lf 117111747289221) (lf 918839884214009920) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906480301) (lf 1130514568553513002) (lf 15906480301) (lf 15906480301)) (lf 3424627)) (node (node (lf 125355869642884) (lf 1008926169741606952) (lf 125355869642884) (lf 125355869642884)) (node (lf 121509793849485) (lf 954875278302806092) (lf 121509793849485) (lf 121509793849485)) (node (lf 1040507) (lf 6051162634893771505672) (lf 1040507) (lf 1040507)) (lf 94567328989228))) (node (node (node (lf 22541666230281) (lf 1008926169741606923) (lf 22541666230281) (lf 22541666230281)) (node (lf 1466419) (lf 9372062976718496792620) (lf 1466419) (lf 1466419)) (node (lf 52232909905947) (lf 101164197568520) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490077) (lf 6125012668180596998164) (lf 3490077) (lf 3490077))) (node (node (lf 936845489248239752) (lf 981868287690752024) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9371810785588483047582) (lf 1026930672914726970) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789605) (lf 137999044624410) (lf 15369789605) (lf 15369789605)) (node (lf 3178833) (lf 1071957878195994672) (lf 3178833) (lf 3178833))) (node (node (lf 516127) (lf 1144008871808172072) (lf 516127) (lf 516127)) (node (lf 44535120453701) (lf 8486511185782886891584) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144045712428351662) (lf 134701986332720) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3506557)) (node (node (lf 26940786647049) (lf 7527091331768779194412) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 9150621000632472748108) (lf 5302214727) (lf 5302214727)) (node (lf 2105533) (lf 6493992579054663139336) (lf 2105533) (lf 2105533)) (lf 105557411708939))) (node (node (node (lf 1269899) (lf 1117018059967332363) (lf 1269899) (lf 1269899)) (node (lf 1396180759832092722) (lf 8043681236124437119030) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 6241869901) (lf 666609718919331852) (lf 6241869901) (lf 6241869901)) (node (lf 3326251) (lf 7453277320681902964756) (lf 3326251) (lf 3326251))) (node (node (lf 696341) (lf 9371810764144247308312) (lf 696341) (lf 696341)) (node (lf 1597507) (lf 1117009263874179130) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 137999715713060) (lf 1892581) (lf 1892581)) (node (lf 3490139) (lf 936856480941473860) (lf 3490139) (lf 3490139))) (node (node (lf 10625756967207314849808) (lf 136347495383080) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 58829979623499) (lf 9150503904843137646664) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 1130511271360757822) (lf 974931) (lf 974931)) (lf 981868287690473483)) (node (node (lf 26941055131685) (lf 7527136367765052981292) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448525) (lf 9150611997831264501844) (lf 14027448525) (lf 14027448525)) (node (lf 140754603163886) (lf 7231979435594699227144) (lf 140754603163886) (lf 140754603163886)) (lf 136347495383051))))) (node (node (node (node (node (lf 548869) (lf 954868683447631936) (lf 548869) (lf 548869)) (node (lf 59926403964941) (lf 9371810775139363586092) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027432081) (lf 1117009263874359380) (lf 14027432081) (lf 14027432081)) (node (lf 2105599) (lf 7674755336560062316552) (lf 2105599) (lf 2105599))) (node (node (lf 81000834017446539126980612) (lf 1117019159478976523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015777091751) (lf 9371846809433940754486) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241820749) (lf 1130494775330652172) (lf 6241820749) (lf 6241820749)) (node (lf 3178801) (lf 7453367392674450538516) (lf 3178801) (lf 3178801))) (node (node (lf 116558434312338) (lf 8412616101106624823320) (lf 116558434312338) (lf 116558434312338)) (node (lf 5570617411) (lf 119853881704506) (lf 5570617411) (lf 5570617411)) (node (lf 1876169) (lf 134701181026340) (lf 1876169) (lf 1876169)) (lf 3342687)) (node (node (lf 3422904355) (lf 1008911876090232872) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385855918090) (lf 9150539933640156676168) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 1130517868430622782) (lf 811091) (lf 811091)) (lf 1116976278524854283))) (node (node (node (lf 1597603) (lf 918844284475113544) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488437388) (lf 9150503889449974857772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832804037) (lf 9372063002007264231514) (lf 14832804037) (lf 14832804037)) (node (lf 3326211) (lf 6051225687487578062860) (lf 3326211) (lf 3326211))) (node (node (lf 1302673) (lf 981868287690604568) (lf 1302673) (lf 1302673)) (node (lf 11585104751532957909034) (lf 9371927874227233570870) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913288357932668928030) (lf 1130488178797658132) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3440955) (lf 855785095276511268) (lf 3440955) (lf 3440955))) (node (node (lf 1253525) (lf 8412697165899917639704) (lf 1253525) (lf 1253525)) (node (lf 97926681115941660810297348) (lf 1144050653250650170) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742821) (lf 1130517866820010022) (lf 7315742821) (lf 7315742821)) (lf 3441003)) (node (node (lf 6778331173) (lf 1026932871938015272) (lf 6778331173) (lf 6778331173)) (node (lf 59928820162629) (lf 9371972920119112007752) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121147447) (lf 138004682096710) (lf 8121147447) (lf 8121147447)) (lf 94567328596012))) (node (node (node (lf 11074117765) (lf 1117004865827602443) (lf 11074117765) (lf 11074117765)) (node (lf 1369121227708629008) (lf 1008900881645305900) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 15101239449) (lf 1130480481410842632) (lf 15101239449) (lf 15101239449)) (node (lf 3211535) (lf 8781388846397831544844) (lf 3211535) (lf 3211535))) (node (node (lf 3288473609) (lf 7527091320773662916632) (lf 3288473609) (lf 3288473609)) (node (lf 106115691372719) (lf 954868679756480570) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 1130517865612050452) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 936849888703545382) (lf 3211591) (lf 3211591))) (node (node (lf 119857170497674) (lf 94561892663336) (lf 119857170497674) (lf 119857170497674)) (node (lf 8412634141899923931268) (lf 8486457142587358347328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438291535) (lf 101166881923120) (lf 69826438291535) (lf 69826438291535)) (lf 3449251)) (node (node (lf 10847144904496058220550) (lf 1144034160575987752) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854109071898132676) (lf 981896876067078220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056411) (lf 5682263782215928414216) (lf 2056411) (lf 2056411)) (lf 100064886734902))) (node (node (node (lf 83572548509828) (lf 119856096428122) (lf 83572548509828) (lf 83572548509828)) (node (lf 12282388643) (lf 981884780365168694) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357895706) (lf 1130511267736879112) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211559) (lf 693635711173345300) (lf 3211559) (lf 3211559))) (node (node (lf 5570256915) (lf 1116976278525132824) (lf 5570256915) (lf 5570256915)) (node (lf 106115691421873) (lf 954875276826345530) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892455) (lf 1130494776941264932) (lf 1892455) (lf 1892455)) (node (lf 3342675) (lf 107764488126532) (lf 3342675) (lf 3342675))) (node (node (lf 1302683) (lf 1035927976698888232) (lf 1302683) (lf 1302683)) (node (lf 14027399365) (lf 9150611986836148224064) (lf 14027399365) (lf 14027399365)) (node (lf 16040730801) (lf 134703329247300) (lf 16040730801) (lf 16040730801)) (lf 3441023)) (node (node (lf 58827831877675) (lf 819749697295401004) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 8412697198885266473044) (lf 7449862223) (lf 7449862223)) (node (lf 1941693) (lf 828753600028393480) (lf 1941693) (lf 1941693)) (lf 116557561364538)))) (node (node (node (node (lf 548883) (lf 1008911876090232843) (lf 548883) (lf 548883)) (node (lf 11068532857727317475340) (lf 8265042159511796252716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8265082710607389065360) (lf 8486511200076538052698) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249018049) (lf 6051198665889813790732) (lf 17249018049) (lf 17249018049))) (node (node (lf 112711552835717) (lf 136348770959466) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388647) (lf 918834386655871030) (lf 12282388647) (lf 12282388647)) (node (lf 14832853205) (lf 138001058463756) (lf 14832853205) (lf 14832853205)) (node (lf 3375413) (lf 6272631660065350516762) (lf 3375413) (lf 3375413))) (node (node (lf 12282175635) (lf 9371846792941266337816) (lf 12282175635) (lf 12282175635)) (node (lf 13624713411) (lf 1035951066443415610) (lf 13624713411) (lf 13624713411)) (node (lf 61030211084363) (lf 1130496976098770982) (lf 61030211084363) (lf 61030211084363)) (lf 3375461)) (node (node (lf 12013838499) (lf 918844280247222312) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 8486484168583169130568) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056437) (lf 138001863196740) (lf 2056437) (lf 2056437)) (lf 94567328481320))) (node (node (node (lf 1409359877) (lf 109960491778120) (lf 1409359877) (lf 1409359877)) (node (lf 16040468655) (lf 8412670155297269645356) (lf 16040468655) (lf 16040468655)) (node (lf 1843413) (lf 1035951066711900256) (lf 1843413) (lf 1843413)) (node (lf 3514795) (lf 828747003226963980) (lf 3514795) (lf 3514795))) (node (node (lf 1433739) (lf 83569997578264) (lf 1433739) (lf 1433739)) (node (lf 12953559213) (lf 9371954895824997842998) (lf 12953559213) (lf 12953559213)) (node (lf 6510321745) (lf 1130496974890811412) (lf 6510321745) (lf 6510321745)) (node (lf 3244351) (lf 101166076379172) (lf 3244351) (lf 3244351))) (node (node (lf 101715094446217) (lf 8486511163792654336024) (lf 101715094446217) (lf 101715094446217)) (node (lf 125907840311491) (lf 8486403099391829803072) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315693613) (lf 1130500274902138922) (lf 7315693613) (lf 7315693613)) (lf 3244399)) (node (node (lf 125905692565667) (lf 981901273039798312) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939107644646129676) (lf 1117002666804592712) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2039929) (lf 1130534361910591562) (lf 2039929) (lf 2039929)) (lf 918828891312324652))) (node (node (node (lf 13221798021) (lf 1008922874092453972) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 9150611975841031946284) (lf 11879702701) (lf 11879702701)) (node (lf 16711950489) (lf 1130493675550572552) (lf 16711950489) (lf 16711950489)) (node (lf 3326223) (lf 7453250294686092181516) (lf 3326223) (lf 3326223))) (node (node (lf 5436219409) (lf 8412535036313332006936) (lf 5436219409) (lf 5436219409)) (node (lf 140200686117023) (lf 105560230330426) (lf 140200686117023) (lf 140200686117023)) (node (lf 59930162274341) (lf 1130494776270176282) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342663) (lf 828759099868315690) (lf 3342663) (lf 3342663))) (node (node (lf 761883) (lf 954857684640038952) (lf 761883) (lf 761883)) (node (lf 56630151028807) (lf 8265123235300205346880) (lf 56630151028807) (lf 56630151028807)) (node (lf 17114718439) (lf 1103489672657010736) (lf 17114718439) (lf 17114718439)) (lf 3187075)) (node (node (lf 126455515504802) (lf 1117018059967332392) (lf 126455515504802) (lf 126455515504802)) (node (lf 8707854107422429315212) (lf 1008918473831350348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105595) (lf 6493920521460625080328) (lf 2105595) (lf 2105595)) (lf 1008906378532012043))) (node (node (node (lf 109961364504713) (lf 1035951066443415563) (lf 109961364504713) (lf 109961364504713)) (node (lf 20669939732) (lf 7379562420672666271798) (lf 20669939732) (lf 20669939732)) (node (lf 137453719216330) (lf 1103496267042521096) (lf 137453719216330) (lf 137453719216330)) (node (lf 3326247) (lf 6493992585651732906004) (lf 3326247) (lf 3326247))) (node (node (lf 1466515) (lf 7822284261949826400280) (lf 1466515) (lf 1466515)) (node (lf 141300197695665) (lf 112157300195386) (lf 141300197695665) (lf 141300197695665)) (node (lf 13208400242012121219142) (lf 1130500274499485732) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473749) (lf 114361557975110) (lf 3473749) (lf 3473749))) (node (node (lf 532511) (lf 112155286781992) (lf 532511) (lf 532511)) (node (lf 13490495625) (lf 9372062987713613070400) (lf 13490495625) (lf 13490495625)) (node (lf 2105553) (lf 134704134553680) (lf 2105553) (lf 2105553)) (lf 774702701744422923)) (node (node (lf 10994736881380117200906) (lf 918828887084318764) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130855844045002) (lf 9371927890719907987540) (lf 130855844045002) (lf 130855844045002)) (node (lf 69826975227999) (lf 828759097586614280) (lf 69826975227999) (lf 69826975227999)) (lf 123154631229498)))) (node (node (node (node (lf 1204357) (lf 1035933476740448320) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 9150485875051465343020) (lf 95119232770189) (lf 95119232770189)) (node (lf 12470404363979179180050) (lf 1026940568922259546) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3162371) (lf 828743704692031500) (lf 3162371) (lf 3162371))) (node (node (lf 918828891648401546) (lf 1144050654123114616) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 136902151184567) (lf 8412670160794827784246) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832804045) (lf 134699570216972) (lf 14832804045) (lf 14832804045)) (node (lf 3506485) (lf 765696605356900378) (lf 3506485) (lf 3506485))) (node (node (lf 1499283) (lf 8043735262827291246616) (lf 1499283) (lf 1499283)) (node (lf 1613893) (lf 125351439925306) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 1103486373450989606) (lf 61030076604459) (lf 61030076604459)) (lf 3506533)) (node (node (lf 15235080355) (lf 1026930672914726952) (lf 15235080355) (lf 15235080355)) (node (lf 981897982089117834) (lf 8412724213885960978504) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056371) (lf 138001863393348) (lf 2056371) (lf 2056371)) (lf 123151745089547))) (node (node (node (lf 4630618117) (lf 1008918473160097803) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 9371900847131911159852) (lf 12819226791) (lf 12819226791)) (node (lf 1843401) (lf 9372063005305799114848) (lf 1843401) (lf 1843401)) (node (lf 3211529) (lf 7674539165976971395084) (lf 3211529) (lf 3211529))) (node (node (lf 1695919) (lf 7527046284777389129752) (lf 1695919) (lf 1695919)) (node (lf 69823350956091) (lf 9371972910223507357750) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 138001058529300) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 936838887815823396) (lf 3408193) (lf 3408193))) (node (node (lf 1269787) (lf 1026904285038542872) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 7822338327135587500096) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941677) (lf 1130507971483648042) (lf 1941677) (lf 1941677)) (lf 3482023)) (node (node (lf 1026915284114751620) (lf 116555346772008) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 8265096220299510841420) (lf 114912724082829) (lf 114912724082829)) (node (lf 3080313) (lf 138004682096734) (lf 3080313) (lf 3080313)) (lf 1026915279751708683))) (node (node (node (lf 581639) (lf 116557561544788) (lf 581639) (lf 581639)) (node (lf 11879686289) (lf 9371981911925203976236) (lf 11879686289) (lf 11879686289)) (node (lf 51133398278219) (lf 1103478674856214536) (lf 51133398278219) (lf 51133398278219)) (node (lf 3375389) (lf 909828289194442764) (lf 3375389) (lf 3375389))) (node (node (lf 11879456905) (lf 900803493190123544) (lf 11879456905) (lf 11879456905)) (node (lf 1144019871287656622) (lf 954873077803057210) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 13134568224772871192612) (lf 138001058578458) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3391821) (lf 855785096081817648) (lf 3391821) (lf 3391821))) (node (node (lf 1279072873453092876) (lf 1035922479140667432) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12027736546106405347334) (lf 9150566950839874437184) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 17114718383) (lf 1130514568956166192) (lf 17114718383) (lf 17114718383)) (lf 3416479)) (node (node (lf 26940786663461) (lf 139646433312808) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 9150611993433217990732) (lf 5436465223) (lf 5436465223)) (node (lf 2105589) (lf 7453151213295266594824) (lf 2105589) (lf 2105589)) (lf 100064887128118))) (node (node (node (lf 352267) (lf 1144037459110920203) (lf 352267) (lf 352267)) (node (lf 34638307680295) (lf 9150449851752004452406) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810525) (lf 1103512759717183496) (lf 1810525) (lf 1810525)) (node (lf 3195179) (lf 828753600833699860) (lf 3195179) (lf 3195179))) (node (node (lf 204821) (lf 8486367048604578218008) (lf 204821) (lf 204821)) (node (lf 1153027620231151792) (lf 1008922871206674490) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15504007335) (lf 1130507971080994852) (lf 15504007335) (lf 15504007335)) (node (lf 3391835) (lf 7674728344649111994430) (lf 3391835) (lf 3391835))) (node (node (lf 794689) (lf 125351036928040) (lf 794689) (lf 794689)) (node (lf 1646729) (lf 8412634141893413404744) (lf 1646729) (lf 1646729)) (node (lf 1153052362329948336) (lf 134706147819630) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 864774695634010123)) (node (node (lf 94569476931722) (lf 1026915279751823404) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396576851988690042896) (lf 9150593983432754987092) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14093884496544902529118) (lf 936849886690279432) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 7114014727)))) (node (node (node (node (lf 1335435) (lf 1116998270033264704) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486564) (lf 8265060173910305767468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1531274456545771588) (lf 9150621008329054142554) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 3252619) (lf 7453151215494289850380) (lf 3252619) (lf 3252619))) (node (node (lf 647179) (lf 864774695634141208) (lf 647179) (lf 647179)) (node (lf 1116998273120780440) (lf 8265123229802647207990) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 69825364451407) (lf 1130517865075179532) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424567) (lf 828753601907441700) (lf 3424567) (lf 3424567))) (node (node (lf 1677893641) (lf 954846691000483864) (lf 1677893641) (lf 1677893641)) (node (lf 55531042054213) (lf 1117019159478976570) (lf 55531042054213) (lf 55531042054213)) (node (lf 109412288176133265261412394) (lf 134701315047462) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3424615)) (node (node (lf 1351717) (lf 1144024264971190312) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 9371954905720602493000) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007269) (lf 134704133701702) (lf 2007269) (lf 2007269)) (lf 136348770959400))) (node (node (node (lf 10000343173) (lf 1035940071326973963) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 981879283881033772) (lf 1450033) (lf 1450033)) (node (lf 1646745) (lf 9372063007504822370404) (lf 1646745) (lf 1646745)) (node (lf 3178765) (lf 828752500785184780) (lf 3178765) (lf 3178765))) (node (node (lf 139277) (lf 9150359763266782461976) (lf 139277) (lf 139277)) (node (lf 11732417495893935570974) (lf 1144014369366818870) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15504023779) (lf 134700107087892) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 855785095410728998) (lf 3178821) (lf 3178821))) (node (node (lf 50031738740763) (lf 1116976278525526040) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311429) (lf 9150503900445091135552) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 1130517867088445482) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 1368103) (lf 1026940568519524392) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 9150539935839179931724) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007723) (lf 6272523563778688778248) (lf 1007723) (lf 1007723)) (lf 1116987273641295883))) (node (node (node (lf 40134926082057) (lf 1008926172627337306) (lf 40134926082057) (lf 40134926082057)) (node (lf 450611) (lf 864791188308705334) (lf 450611) (lf 450611)) (node (lf 52232909840411) (lf 138001058430984) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522845) (lf 6272586620770541846548) (lf 3522845) (lf 3522845))) (node (node (lf 1204243) (lf 1008889885857628184) (lf 1204243) (lf 1204243)) (node (lf 1144019320927797406) (lf 1035937872303685690) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 125909316706469) (lf 1130514567479771162) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244369) (lf 7674755358550294872112) (lf 3244369) (lf 3244369))) (node (node (lf 778271) (lf 900819985864507432) (lf 778271) (lf 778271)) (node (lf 40136939708425) (lf 1008911876761583680) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958125) (lf 138000521216048) (lf 1958125) (lf 1958125)) (lf 3539325)) (node (node (lf 1333091880732508196) (lf 7822239236948668891180) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989323) (lf 1117004865827848268) (lf 6375989323) (lf 6375989323)) (node (lf 2007277) (lf 828752500516749320) (lf 2007277) (lf 2007277)) (lf 105562444922938))) (node (node (node (lf 1400971) (lf 1117018061242564708) (lf 1400971) (lf 1400971)) (node (lf 1396180759362289702) (lf 8265042165009354391606) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 761947) (lf 1130484879725854732) (lf 761947) (lf 761947)) (node (lf 3375405) (lf 882806691967041556) (lf 3375405) (lf 3375405))) (node (node (lf 117108257235091) (lf 7527172385566955733016) (lf 117108257235091) (lf 117108257235091)) (node (lf 4765294659) (lf 1144030862041055290) (lf 4765294659) (lf 4765294659)) (node (lf 16711999717) (lf 1103492970386636836) (lf 16711999717) (lf 16711999717)) (node (lf 3539291) (lf 114355518177350) (lf 3539291) (lf 3539291))) (node (node (lf 1335331) (lf 139646432919592) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 8043735289215570313288) (lf 58829979639883) (lf 58829979639883)) (node (lf 974899) (lf 134702925660222) (lf 974899) (lf 974899)) (lf 1008889885857349643)) (node (node (lf 26941055131661) (lf 7822284272944942678060) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206735) (lf 9371972926716181774420) (lf 15101206735) (lf 15101206735)) (node (lf 1153061709118554302) (lf 855758700689211400) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 136348770959418))))))
set_option maxRecDepth 524288 in
private def p33673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf40484f9d80c2028c7ce86348cab1cc432a49799a92077462f46178b8a079c4bf854112f105262e2895912ba15044ab41398baa17440a48fcd00f604e430b82371f5e087c7e2c19303f13ebe30b8f9b1af13e9e27383589f371714174828705ad185e09c8d0d1f9a3f14696861703b231e47cac03d06ee01aa30bcfa70c2d3e1613a82e11fa53cce79c82448c2f34b430b8d611e6605247e682151a8601dc02a85c51b6e3e5c05186490c3e19a47d182751f093cce0a48fcd0c2e358410a81390b2a165c0ce807b1f8a03140668c791b6a00f40b58f329f0b3ebc16b4f33845a17142ca82df01720fa41b48067062a043c79946178272343469681811f9a01ec0a481fb0baa174411f821f046607e40118fb919ca01d430b80cb05b1185e7cb8db685b301542e280a31f421924170861f05ae19a413a81c4827305ac7e68149043217542e785c5027208dc16f82db050e0bea09ccfcd029208646b08f9518f2031c10b8d431a5a061402a8f851f5233940238fc500f6024c03b81fb0b8a3e9c16c82d705c209147cd86871b6a18641e083b70c2e19d46cd8daf03d200cc180813900253f561b286649f2b3f347d48ce5008e3f147ca4f859f5233947e68149043235840238fc51f0a34b40ed8c791f2b35e4033812f1f293e1611b818b1f0a07327e9c2451e7207127e8c74f0cc93f366528fd102d23f327e8c1491f9608b42e28faf05b53f3e3a886529f9b05346724fcb8baa17447e4c223044e01fc1198fc69f8b05242ea85d10b8a029405380a905b6094c7e28223044e3f1e0c681f89f8b052405385c501520b6c1298d6105c23e3c05580a503f617542e785c7011a035406883931b6a0bec63c8daf1f4e0a1c02980791a5a076c7cd4fc387760edc6d38d9b1b6a0bfc1ae8fbf1b6d3f063a786c49f7f0f5c02b81631f7b028c324861f0d920d427dbc7510c8d05260a48d788da317542e785c50da13e667cc814d00f632920a4c5c51f6e05246b082e905b63eee053825a829306f46a1814903fa34340ff8ca5008e01ec04882891f1d3ee60b48f889f6f05240de8d43015202bc1168d6103fa07fc6868ca51f6b011c0484fb3825e019a1b2c74f0c6905267da8d7905d235840b5814906ca17140da8d0d03ae34b47d9828705bd3ed60b585c505b63ece0a48365046e08b46968d6103ae06d46864fb18ec61ce27d7c2e91af106f603f81bc9f5b0edc1c94f878c4a19b2392c7570e4905264a3878f0b8e25440b581491f0d3eae33680a30c4a19320a4c5c7029106f611981f4836b06d400c81bc9f53171c7d24fa782b2171c0ad8ce51f4b01f40a44fa3830a07120a4c0ed02913e861228f9f81461a1c7cec74f0c893e6e06782450d0e186432280a307ae369a7ccc14b029a332c652804501213e5e1f18da69f2b052c6654f8f8b8a1d9e05380a905bd1c7e11b871b83160732315c42b02110d961b285b91af10d9628383650b8a297452c85bb0566285c38d8c7912b613f452a84bd0b523e3c38f862b0ece17e27c7c4ef1f1e13c238dc62d0baa173c2e2871a86cb17142dd82b31e160d942d284fd14ad1c6e036806b026a029c368c0a901ae18ce17d82da8c5b17442ca858f0082010c2724365856616ec78585c50a0e286452d85d10b9e16c43a087490c6618b438d86d109fa257452b84bd09de13c47c78c7906ca0fc41ae85771b363e4e06b8f91808601aa1b2cc790ba216542c78db506ca036418b806b008213927c7c36103b636d42b98d609f1b006c01381b29f17010c1b447538ea617327c4c5c700fa05227c3c13d19c93c2e2d18f0a9f0b0a1c6bc42d9851235e216bc2d901660b5a7b2c5c50476157405a82da8d4311ec7b245ff8c0e153c2ff46318c621a827bcc2a91ed33de4351462f9ed21a8a0cac195032e166a2dac4210de216d4317874a9f03168c7c087619ef21d827c1c5a50b613e062d18f6c9eb33d643514f7f8e863df63ab86909ef71d1431586b905c93de631987410b693dde1f885769eeb03cc1374f7382ea22ea7b8c5a30b693dbe2d585fa8d371d8c34d4f6d8b7a17ea7b5c7611ed31d8c3474f2f84de1a4e2e68f2f0d253d9e12f826e9ecb10442104f638a6a17aa7b0c25f038609ea39ec73d0b193d7e20385768ddb1d1c3764f5d8b8a17fa328c62f0ca13d6e37486f58ec61bd27acc7630e813d5e315869f04f93d3e7a7859a9eab196c7a9c7470d253d4612c82510171157e2af85ea9e9f008c01284c89e9b08c40f94f4b892e14e419d83c68e1312c43a287470e113d262d582b904f53d1e00b802506893d1606b80669e870ddc0364f41855e27ba79fc0e902053cf6081802303713cee1238f398cca1d3c3434f378b8a182c79ac2af0bd53cce05880289e6317343898f2f8e8e1d620c8c18f0322166a796c49507991c063a787009e5712541e84f2986ea01aa793c5c516493c9606b806a9e470dbc0354f218d8a3c7e3a786dc9e3b31b422f8c749e3702041878f1a86d303641b4806a9e370ecc1f4838e8d6f173417287550eae1ada78cc7630ea53c5e11a81f49e2b1704294837d0a3d3c4e2d984d31e231d0c388c7570e213c3e2e686810e6e1d6a24fc4950bd511ae2e0849f08d60f842fb4f0d88f21192785c5b30bf23c263a08f078ec61d82782c5a70b693c0e2bf826c9e03170c13282b5054d07560c9823103a9) (ReplayFast.packedGroup 6 0x1af43a68f70829308ac38d4145a0be13fc4c587fb0292051465380f701fa239421a8afa829317542e88fb919ae19d4669869f199a068c0eb8149199e087c11b8fc48d3f3ee433a8cd31f1e1c7c0258ccf03b63ecc62546758b8a0ba416b44ff8b7613fc0cf903a89ff1a7c2e2906709fe1a8c33a816905be08cc53a82e9131617542dd85d1043e279c13081a3204519d653a82e91f1e1f5c2e28abf1316334c1b2823304763344814818503ae19d466646a38d3e335c0b48fea8d3f359427f85c5157e16ec13082a90d461d8c3a08f710b722af233ac13919a6334406581db189640f4020867503f607fc0488c808bf71d5c37b44ff9ef216ac132898b0b7641b415486a30d4e1ab43b187470d7a1a3c34f876b04da09ec0d381d9038613fc61d85fb20d60a746b28c5f1f1e18b403344ff8b763dbc83784ff0b8e307424d8439185d41be2e38c17093610e4614506d8b5616ec2d987430eae1a943684f7984ca16ec2e2906d188a169c7bc41458b8e0512836c2650b8a262c2dd82a90d461d8c34785b91aca335c0b482df046e08b468a8d4903ae09b2835c5c5188a171c611849b087630d2833c5c505c20b5c82f4f698b463da23a2c7470e89419632680a2931725ec2e289d70baa173c83282b3056e0af44c5896905ea0a5c14a89d50b4609848339069a03a09ba833c0f7115d419682f9063051241920a2c169028941964bd85c513ae16ec4b482650b5609f434e87570d4a0aa2831d03919ad1bae3ab86eaa0c30984137505fa072336282bc1f91a6d2db61708b6d20ae3c9a82ec5c513f2296c15b8a04a0b72db4567505985d2335a5b6c5c520b20ad415e8b6ca0b3171455f82b714e9415e15c8a6aa0ab10142bb505384c209b2828cd8307c2362a827c16905bd40e60b38fa8a05701f42e3878b81d6051a368c265057a0aa2319c2b30b8e16ec2e2863302721b444ae894712a225643c6878b205615144ad85a3207241361308f78a07304fc81c504b99a2145c66f46d1847e18cc7f181491a2a075c0ed8cf318be412c05386d0a09708fc2e785d11fda15da319c149047e17542e285cf047605ac31950499e3a312a823c13f0942338a822c3eb0171052611f814920513f7e01f8fdea0870f8c69043658b8a05ac1b2503f81a23eba7dcc0eb1f7106fe0df8c7f029632020dfc155029a329a0a4c1bf026a06fc0a4823b1fbe005c79d4fdf8b8a019c03680ab0a0615720dfc1bf002e3cec0a4823b0b8a3f7a0dfc149047617140df8fdf82d60b7c14a82da837f06fc79dc16b207d0dfe2e2855d07a63f6a0dfc1490476032c82181bf00aa06f42e385c5004600740129045014e02d42ae839709ce05a40488fd7036640647ef85c712a225647cf837f1e754116012801d0046052411d80cb208606fc02a81bd0b8e171416d82e1036640644a889590f1a3e841e9837f0aba0e5c2738f3b1a79410e0a4823b0b8a05641b2c28905bd05261b2903d029141061f48576a07b056481e8017025240fe144811aa07b04a41448f8f00cd40ee1309022829304e41b281591f52056c0df85951896076c27d8148a073032c7cf4365847e0d9280dc1eb1f6f028c7db86768ceb01dc02a8fdb0492151434381eb0e9e19d2661ccc32036322281bc5d10b9e3dda81ac0d100cd3d0e0208f428c3f03641ba806e86cb04e41b290288c33015405186490c3e19a432286190d0e40d216cc07f046607d40fc81fb02fe0b6281ac5c51f4609d416b82e1049540ce0c284ed039540c602a8fa3039213b469d502f9fba3e8a816c73f0cd140ae2808148a033075c0ed8c4e998708240ff8cea86cb17140b582891f1e0b7c05780b70466032c1b246658252019a1b2cfa91fae0d94668812d023603a431cc14b195d150e39f863886cb3ea43328cc3023a04a40928c4b0a86329c1b2901899873ea42e3811b002e00940748067072e329c6258cdf03b6047c28b88ae8ccb171c096811b002e00940748067072e052c6248cc303b6145c4bd813d1385150e02a85c50c8a199405183e518d6076c7fb85430a8e275a80cc05503b64062814cfe302d63ea41448ccf2056046c0929028a0573ea466780e92053052c65650278a2e348a812c3e51a41408e136862f055140863b186a2876f171c040839319320edc6d0501f84da40767bf85b2a03707f46425019805e018280bc69104d9405669184ed1b3919063a886409f3f3e7c12350139a4e3eb4643501184ea3e8a807cccf201b13b466e4f198b1a173478c87389f63134c2c68fb10e1d402e3a886769fbb3f743344f3b9a4631b47fb80c71e754026322874f0c7d401e02480949f5f01ec7d74fad87d23eb2802c3e107ca36727ecc6cf0c53028c314864e8c4b199433686190c4a18d43668fd8a007187c800c64901453ffe05186450c92186430f86350d923f667ec80649ffb1cfc3644ffb80aa015c6904ff982fe07e27fbc185038d3fd62768ff49f5b01ec2e38fac9feb0c141ac4ff380aa07147d1817f1a5e08cc0fc4ff187ca35527f7c517060a117c1c44fe39fc617542e785c505f60a4416b4fed80823ca27f5cfa919ad3fa63a886889fcf00fc0334fe581020fa405c4fe3846e1714143816b05bd3f860a68c8a9fbf32240a68cd09fbb1cfc3244fdb81461934124868d8c4a1a327ecc00706a53f5e03a807719a13f3614882de9f5f)) (q (ReplayFast.packedGroup 6 0x336c3648fdca01b40e40ac80b3015a014c0fc81df19ce05fc6408ccd00e60764806830aa12b0f9c062815900a601d405186490e7e1b240a782a50c961cc4381816b0166425c2fa909508be34f484cc1df029a326a84bc0b31a6e077c0a68c90a12b056425445ef8b8e171469b8d3d0bea117c61042a5816a02cc05680530b8e0e5c01382fd061e07e469c8d0f070e34ea0a7c3e7018a056402980750146192c39886b10c921cfc36486470ea21b4c33b816b016a02b42e3814f072e0bf4152830f1f5a41bc2f7814d193117be02984ed06a60d7c0a68c94870f13b47ee42a58b9e174c25980ad0b8e02d40b583e702b2014c03a80a30c8e1d4433b86d30c961cc4358814f07260e64322874f0dba171415285f505460b040bb8b14854b361c6c084ad06c20fd20a7c07507ce05642e385bb0b8a3eac68c90571b06117c28b8b0703d630941c38389054a17bc0a74fab8b8e16ec2e285f505462c2c1628b2508be117422a85150a22348c186c27904ee3c62185cfab038d053e298830b061a053c78c5093818a028a848c5171a6d423e02980c71959423605a80b30b8a157427381c71e733ce4125508b84aa06f239dc7570e761632844c185054607ec0f44a678b8e171453382b505722c2a539c5c70b8a29cc5ac82bd1591421e02981d900620182345c5430d15415e05980ad02fe061482b508589ce1572841c14d191142066a18ce71a1941fe32580a2a0eb0b8c125502b81661c6a7eec35f06a53f1e27381ce9a9312b41fd4cef816a02cc2e28cb989f21572658c3e71f2d07267ee81c894cf171c2e28aa7056e299a657c7310d6132b60518b6d8c8a1d3c343824a85870b840fd825a80bb0f7c051405b80be017402d81db03b20b0c6798cad1a912b3e5b68ace995b339c69a8077195919ee382867a995b014c831815b1aea35ac1f180a30c921cfc364835709da15946bc4cab99de34bc357c07f1f8d0b0e02d81db023a16bc2ea85cf0586047c6588329064d0b0e02d81d905861abc3598cf68d5f047408f86af0d670a2433a46af8d5e32e2161c11f0b5e04741508cab0b5e016c02e811d00a60a7413a82c30d5e3322161d03919ce3f5c0ae82e1195a0b0c65786af80963cfa161c1850d5e0afc16182a30bea159467246af8b8a1abc359873f0e0a19a432681cb0146139c1f38f97045e1572656cce705c205741e98fd70146192c39886b1057e0b0c2fa8565195a3392673c18d20e932ae2d7805b03b2017402f811d00a632ac0ae903901d233346848ce704ea0a84170807520561acc382864d01460f9c2b28f96a0570b0c2fa85651a19339e6849039199a01d42e3811b015a02d467e83e30146192439f86c906a20bf418283971a0132b61518d428d9f063411146c38452343a194c0e91e75016e02d8c87195a40ac0a68cce864f0bdc15043018d6a1b3a02dccad2056333c0ad805a83bf01ec10a81f480b732b48158ccf00ea011403d8d1500b6017402f811d0b5e014c150829d05c209d41448d1920fe03a40848419085634740ef81a706021b043a88647014640942b28d2c8603171c193832905fa0c041cc83951a45077e069823f00f6339c0ef8219058606d404a86af09960e6439f86c3065141fe2ea85cf05ed32b607b8caca0134024051507d8c8e028a78fc0a307f63c7c322507b9a5e0a8c6a6507980fe40f283bc0d304b5323e0a68fb5191d41d603f821103ed41ce12a8222a0e304f4493506f829a321a836c5430c85416e15181e8a0b308b416d501780ee07a20efcf7103be1d227efc757202d262e15b82e48f1708a40fc46738d321af43a685b683bf1cdc33981de8d4b40e42c7462d8eae1a922c7c145131618b4669858f1896076c3c58cd68b1f4164316858f194e173c2e8803f00ce02a406c8fdf0aed1a463a187570d22418282cc58f194e04cc66b462d8b1e329c316803f01ae3c9e09880668c5b312c31690590c5a163c65386f701d2262c82d8ccf03b241b2316c14520de18b408e905b0b2e3c9c149506f8b8a08b40b582da8c5b163c6538cd9024e1714316506d999a41ae0258102a0cf034c10c825a8b1f163c0968cd69f6b01ec06982191f6918a631486e28b1f335c2c78f278b720a82316c94111ca0adc47c458f81ee3c9c62585bb11ca416c667862d199a40ec159858e8c5b262c0d381d7126e334c3168f44a0b7335c1458144a07b064c11881f88b1f17542e7858f1e8a0bda793c14519ae0a5c2e2811f1282239449f8f270eae408e3a18f709e4f09840a2898b0d2209b40ec878b8516333a2c7c0f30ba6163c027842d0ed703dc07e891e8d3f0d7c66d4145828a1a7c3c59039194e3c9c07b876a9e4f1e2c81c85c50d3e051479382bd194e03f421a8c089e4f17540a28b6d20b6173c15982f5025a173c2ea814516da416c15982f720721e2c0df80d3194e1a7c4c5876b1e4e047c6254feb845607327f3c5b31f8b17343a187570ea93ee634a8fb38e6e19ca793c5d30b1e1dac0338041008618b42168ab31536069c07d8caa8f17171c793807d0f153de6398864a9e4f05141598b6d20b61bdc79344ff84c213fc1374f2799ae30be2dc829c8ed7171446982bd12811c7e0538fe68def17542e786a3824a0bd234fd03919c640e42e38b071e4e05145b6905b056617d424d8ce5162217542e985cf05ee159c25944ff8d32) (ReplayFast.packedGroup 6 0x61e23f82a30b76171428b846107022c940f681ef070a17c40c3414f831232540a78cc91fdf32c46d24cc98ace36941ec8da0829f053c83c8c951a7605ac81c8fd702b2014c051864b0e621ac48218da51b020a8c6d385f5058217140a5817311d204b40938cb6992b40e40a790791fae05640298fff192a33240514c95992a3ffc8219039029e41e47eb815900a605ac6c48d371b16028c32387510da642947f78d82a14b40e40a790791fae3ffc0ac8053192a028c05a80b3015a171c851c39720ba0c3c6be509f8bea12a264ac14f207241e47eb8fff02b2014c0518c9519933ffc821814f207202d405980ad0b8e427c1cb905d061e336a65ec3990725325681c814f20f23f5c7ff815900a6028c32387510cee194c0c480a7016602b46648c95037e18e415182c30282003407081e9197a07ec0248090992b33248529039029e41e47eb8fff02b2014c05186470ea219dc32980a7015a42a41518141029a003c0068c9503d207ec04890a306c2327a854d0a52072053c83c8fd71ffe056402980a30c8a1d3c36e86350312029c0568d3f06c205346448fb5008a024c675839900620fd40ba8062999342942e985cf0966410c852813d0296053485485c5198e332c66484ad0bea2c52854c0e9024e040c64ac14f20f23ffc0c490391fae056405380b3009a011464482c31929429e27e81b8a14b15cc0c450a3a072053c83c8fd71ffe056402980a30c961cc435886490e7e1b240c480a701660d4c27390a183a6096c13a82e1057d0b0e02980a30c961cc435886490e7e1b2432387510cee0d7c17f835309ce073c0e9817f04ea07a416182bea13f053c83c9039213b1a948258ce48713145c1c4505d8c921cfc36482fd004e014c1af8fc706a540160a68ca29fff410c81c83e507ae18a46728db51f5a3c7e0a68ca48c9f193c0514cef895a3c7a2a2cf9b1ae906260a7854503123f8c6a64189829e15147ff8ff119de35820c3c189030e14c478c43818546003c0088141070207ba7ffd039029e41e47eb815900a6028c32587310d6240e42a28cd3029e056405a80b3015a33bc6b08d5f20f234bc15185c70b8a17d458582c508be09d46ab8397004e07327edc0531ffd33de7ec8356940f0d441af8d9a8d3f0bf4187869f06a1151681c814f20f23f5c0ac80530baa173c2e88cf720863f8c2bb82f70a8a07ec1118fad0c523f6c1718d888c5340146d383dd1b5d151681c814f20f23f5c0ac80531b1235042a281fd0c5115162e282e3211e41747ed8a070a8a339284dc645014518a60a78d090c5235d284bcfad1b05423e17182a313d533de81c80b519ee0f641ef83e316da3674815c14d076d33de81c814f20f23f5c0ac80b300a6410c7f180a30c961cc4358908f03ba33dc1718fdb03f640ac6868ccd19d617d415182c0a057062c0e784fd036933de8158cf6a11f028c322874f0d0e41e41529075031607341458d64a08733bc0a7502b9aca18a6145902a854b028c7cf86450e9e1a1c83a8d3703fa33da0a7d03902b202cc05680530baa174c2e7816b029e0a946678d191a56410c03a80c50c520bdc68882e31fb607ec0fa85631a1e12cc6938f97854612b456546298aca053a152c0b3029e02b402982a50c52031484785651abe0b8c846817f030a3e5a847c629029e076c2b28d5e9f2f07e46a04629816a02cc2e2814f0aba139c81c8159015a014c2e38f970c5203145b6905703f2009c0bf8397061601e466f50579fae33440c2830a96db0f8c66e4629818a01d47cb82a5029e0564029856520ae18a405182e316d9415e05980ad07c63554171908d02fe06140fc8d3a9f2f053c0ed8565018a158c31483d91ab518a681c814f201a01d40ac80530c523e5a806c56519a53e5e0a785650ac635546ad8c2f895a0d841fd482385462c02152c0b5016617140a7855d09ce05ac0ac805320be415c6c48075018a0a9418581db0aca3532152c3e31b01053e062816b2072056405980ad00a6053c6968ce51b1636dc7cb807501461914324874f0e7e18d433482a51a8607e40bf818d1a1a076484381c5023a09d46178d78854b40e4672807502b2014c7cb80a30c8e1d4433b80a7054606140f481fb1f31053e062816b2072053c6958d8919c60a946a082a310463f761f28da490470a946a081852072338c03a8159016a02b402985c70146191c32487510e7e19dc36481ef0a2e36b41cb8da505fa0c3c2768fdd1b2d0a9681c8ce300ea056405a80b3015a014c2e381f9004e05fc0c683971a1236b40ec83e1061613b46d2414f818a05ac0ac80530baa171c2e285cf07ce403417b814f104601d405186490e7e1b24152908f1a32348c68885f5212d423e059909b211e076c0ec8caaa137173c2ea816b05ee02cc05685c70b8a05fc0c0905703f232ac2fa8d3d212f0b8c22f8b58a11f0f9c0ac805300ea028c324873f0cd219143a786870b9e17540b582f7038a09d484780b3015a34dc6a681f5212b07ec123508f8bea423c171909514cd423e03a83e70b8e17145ac908f212b117c6ab48238b9e17540b582f707ce40e40ac85c5199e336466985f503b60b8c411908e829f05ac80683e72072056403b814f199e336466981db05c6423a806c3e7018a40e40ac80b5015a014c2e390950d4a333c8068fd72096028c1cb8649201e337417e830f0e7e))) (q (q (ReplayFast.packedGroup 6 0x1d402982a30bea0c341158d57018e028c32587310d620b02186c1ed08be36bc7ff8d3d1962058c03a80532126117c69185c50bea0a8c59285150a22115422e81630b76192c39886b1061a0b12160c2e305813ffe0f68cb100ea058c64d805308be08a46ab80c7015e40f46d782331b0617d480a80a30c9a3eae38287330a99326e0f6845f1f5632c40b1807500a6326c05180c71ffd326e0f6845f193634f47d5814f0b8a192439f8669216e360c16f82db04ea35b41488d22a16f192c39886b11b5e058c15185f5058215cc1718d56a00736bc2ca85c52185326e0f6845f1b5e32c40b180752006031c05e8d5703be326a7d5c1ed08be32c40b1807500a636ac06490b70146192c39886b1218234f47d58d83046e08b4863cd231aae43160ed86189f57173c2e88fab045615da7d5c45f1f5636ba861c4fb202a2c82860c5cf0ba208a42bb50b788be36ac06481ed1b5e115422e8cb102c601d40a780530b8a400c69e80a30c8e192432587510e7e1cc433b86690d6242dc8608fcd1b0543066d782a30bea36ac2e985c50b9e42fe25984ad162942de0a785c51a4642dc6c182df05b609d46b650b79a4606140b180750b760a8c2fa81e903de0b1429585150619400e029807f207a07e4691817f031a34040ec9015061535b60298fa303b635b41748d569f57058c7d54f21823a0a9613a811a83db01d40a780530b8e04f415281ed01020fb41c990ab072e36941cc8d4105fa0c3c6cb803306be3c846d98fad194602f4801822f0472357c69581ff030a076c0f480650a8619e2801c3ed21593c8603a805301920f5c100822f047208ec6af8d2b1b12076c0b0904284030f5c06485c50aba139c1fb8f21213107b62b182a51b5a116c230813d00ea014c2dd8db301920f540f6822f047208ec11a8d5f1a5636246a081db030a058405186470c921d4439f86770cd23e7c0f78fa30402146418641ed854a36cc0f6815b200542ce0ed8f38a00717142ae84e7054a36b48018da5212f0f540298305212d4266029909786c20d4a0f6c2a51b5a36cc0f690b31b113ce679c8fa2a00f0ba46ba50039b5a0f54064807500a63f6209dc13b002507b61528da506c202ac05883d5019204f403a805302c2364c6a080a30c8a191c3a787510dba19dc1fb839906fa0e6c1cf81ed1b2e328c7e3c1fb200d364e029903d03f234ac0c690971a110a962b182a49aa3014c1f190031a39322e06380bd1915347602986c90cd20d4c1af8d1d1aa206140ed81c68f4f058c03a80530dee34bc69d8d0f1a7202f401683e303b642da152c2a5047602dc057845f0b8e1e9c6c08d831b0e42641cb47a7854a08e411780b7015e115422e845f02c604f403a80530b8e1e9c7e38393072e0e6417e830f216a349c6ad8da11b26076c06383e3006642de1af9043a086028a85ac16300ea014c06483d91f7e028c6c7864506c642be3a786dd07ed42a61af8fda9f8f014c2dd8dab1aae348c06483d9030a076c051830b0c8a191c324874f0ea21cfc34386770cd2091c0f781c50a5612f418647a7854a08d40b190a8854b158c152813d029e174c2e385c50b9e17443d38fc70aba42bc0408393072e009c00d830f01720f4404680d3096613f428181b7216a42dc1b0835f1b2542de2e28ae509362b6a857c2a508be42ba7e3c2a508be0fb485747a788be058c03a85c70f4e3f1c04090ab072e34fc69d909985fa3efa7e3c14f0b8a360c6d58d3d05b603241ec807f207a07d469182551aae076c16c47a780ea02c41e983ed1b0636ac69e80c9207a07e4691818d1a02076416c90991aad0a9622f813d029e17542e882a507d6159c7e390ad1a7a355c85b80b900f6326c11181ff0f4d42de6ab8d3d056617542e785d101aa0bdc858cc9b0446423e0ff908ea15b171c04090b107253f1e2ea85d100fe07d40fc80b9031a42b2152c2b302c604f403a814f00a6174c2e385c50ba242dc0f28fc701020fb41c9839701721574013801b05fa0c3c05d83d1011a034c27c84fd036e42fc6d08d211aaa0f640ed82a4a17f058c03a805307c63efc6828d271ab607641524fc788be058c03a80530b8a36ac06483d90146192439f86c91f8e15742738d9d217b0f6485cc05306c20d5a7e3c07508be36ac064816300a60f6405186490e7e1b2432387510cee19143a786dd016202ac6ce83611f8e42e40f450bb801e0d427e3c05302fe00440c283531f8e348a85cc5d30ba207ec85c8091012e01241e350b99b560f642e985c50ba20f3464d808515e6126c1fa50b788be058c03a90b7215642a68548d3aa16f36ac1ec90a51b3942d66c08cfd1aaa18ce0fe8632a1670d946ba50af9b0608ec85750b1880e02e2857c3651ad942b606a8226a15701fc11a81f9004e171c1f68396a153158c1f1845f00ea174c2e385d1214a02041f68393072e009c17e830f07a2020c7df86f7046a07e27dfc07501920d847df50a580a634f46d580c500fe40f411a81f906c2348c0c68d01212f028c0ec8031208719242a18064a05735542b38da09fff15cc6ab4f9999463eb46d94cc9994a3eb46da4c959b12361c648845f212d1bde6a08c891a7e117c7d68d3c829f031481c8c95029e337231ccda70c520f6c81545f19b163e6415181fb028200340f441898b8e171469b86391a82350c2fa84a502ee05d45ac86f71255) (ReplayFast.packedGroup 6 0x8f40c38d4100ea04dc2e2820b1abe076c4eb8619208e25ea105c14f0b8a08b480382da830f01d40a780530b8a01fc81e82331a5607e416f817f031a09d468481d9038a19b4382864d02b6028a09dc1ed047a36dc1f0807500a6058405186470ea2194c33b86d3027641e40c38d40827707b411e8db707c201d40b080530146191c3a886771a5604ec6a08517054606140f7413b847a34ac0f68db707c201d40b080530146116c230813b1abe076c10542c189da0d62105c07f0146192439f86690b763e7c0fd81f702fe063418581c51a1213ac274827704163c6209dc07f0c8e1d4430d86450e9e18fc11e807500a608a40ef81f503f2328c0fd817f005a14541bd813a847b031418681ed058208f41c380811962058c03a80530b8e028c32286490e9e1cfc31f86dd0d922c847f18d4d1b021ccc6c387a7192911560ff8454964307b4658807502c60c34160823d070e014c05186490e7e1b24322874f0dba053c1158d39027a2c840a78d390ba617142e78fff217d1cce04080530e652c866c38f9b1ae1281e05186450e9e1b74324873f0d920204399c5c706c20fdc1cc835105fa0e521c3c16300ea0a8c1c3822b20ba02042e38387016e0e5c013822b1962014c0518a070c9619342fa87310e0a1ac439982c50a9a09d427381d0870f03140a783871f7e3f0a503ccb100a6028c322874f0c7e173c2e88d611eee02042e38cc91b6a1e9e0ff83e908ab32f428a43879962014c051864d0e0a1ccc32587310d620e1c2fa82c504ea1e9c2a64387829e34e465880530146192c39886b10c921cfc36486450e9e1b746d38db508aa0b1413a83870f4f139c0e9438780a6028c324873f0d9242f211ec30d058207b43d3823d070e031c05e80c9192a08b4645438783da0b0418687a7047a1bdc04085c7016e0e5c18782fd1962058c03a80530146192439f86c9070e08b48498d5109da42a21c3c1ed0dee014c6c08d19070e35f211ec0810b8e02dc1cb830f05fa0e4c1cc859509f60794658816300ea014c2e282b3054608f450380a3017a03241db8cc90bea2c842769012940f165427d81630b8a192c39886b1140e17d41628b21216a25fc0e185731a4d281e324873f0d9232c40298a071b4d1e9e062830d03da1e9c37b85c705820204658816300ea014c05186490e7e19a46c59093215a30bc7d68f1b07d20e5c17e8d1d09da41ba856ccb100ea058c37b80530146192439f86c9215a13b485e50ad9a3242a68148d14a127360469090c51aa9362e0f68cb100ea058c18687a70dee014c05186490e7e19a436486450e9e1b74160814f0ba617142e78d391b163ffc09e90be9fff053c2e284551b020b6c1748d6a9b1730bc6d04d398102362a617c14f00a617146938d87030a13b416f827503951e9e0f682c10b2a13ec186816300ea053c2e282a31a7217d45908fbf185e03243d34c2f8bea173c2e8814f1f7e15dc658805301461914325874f0e621b743588c2f05893efe1f490ac985f171c040814f0ba617446178393072e02e48568cc3861e034c1e84c2f8bea17142ca84fb164232c41f48cc309da30bc6934cc38b8a330c6904d399a7202f40648cc89a7334b40c285c70b2a13ec0408cb100a6028c32286470c92192c3a787510e7e1cc431a86dd0cee1b2435881e91a72358464d81ff061e32941dd83949a73369c0408cb1029e34e422a8db51b170fa406d80b888ab014c1b084549a73171459082c51987070c4bf44558102171c24d835107ea0bf41cc8394861b053c2e2830d08aa41e469b845d846e3f3222ac1ed061a1bdc16080811962058c03a85c708aa117405b823304520e5c6c08d191a9a0c3c27680c703b642a46be445d88aa07b418686f7058232142e3808103f2009c1ca8399072e0fa40c681f503f632c40b1807500a6173c2e880a30c8a1d3c31f845c8f4f349c2768da08def04e46c54455861a34dc22a830d1a6e34ec16080810b8e02dc116839705fa0c3c7df87a688ab0d9469a430d858202040f68cb102c601d402985d50b8e174418680b707260e5c1cc802700360bf4187845520f208ac69d8d391a5e3efc019835f018e1bdc05180830c8a088c3a7863f0d7e021c1928cc3099606da22ac2c1061a02dc22a82291ffe417606380c91917322c7d68d5a9fff07b42e382c101020e5c18780251962058c03a8137029e014c05186450c961d3c39886350d62326c2fa8fc31f5a04f416282750236049c0df4fc38b9e17442bb4c9b80a634b46d38d611b36076c019835f00c911560f684551a850c36160808103da32c40b1807500a6171c642830d20f234ec0518c9b1e360fa469c905d072d326e83c8d3f06c232c403a816300a6028c324873f0d9219143a786dd2172139c04085c7039e009c643c39507320fda642c081029e02ec06380bd01921bdc05c83e91ab6077c64f430d83da171c16080811962058c03a80530b9e174405186450e9e18fc186845503ea07e40fd8027031a0e5c1ca83e9073211762bb81df08ba1456016808688bb327c6438c99190a0d8427681d91fb511562fa81ed0b2a13ec2e28d3b1a1e13b409e8b20861b020403a85c71a8607d40fc81fb004e06341ca8d0d07323f0c018808719490b0622f81ed1962058c03a8c9b1ffe34f41608d83046e08b406290c68583117c7ff8d3d193607b46d78cb102c6)) (q (ReplayFast.packedGroup 6 0x1ac46438da48d871b0c6c14c8780ea014c35880a30aca321c6c046b180ea014c35885650146362467ec6470ea21b4c645c3f520f20b1609d80751b6e350416283891b591ac635883f5045641e409d807500a6171c2b280a30c8e1d443698c871a6e1bdc1c48d830102428a643c64b0e621c0c09d8cfd190d1ac61fa822b029e17147e686b087130c141c446b19a2a1ac46c08c8b00ea014c051864b0e621c0c358813b1b4e427c6d246b19a2a35946c483f500ea014c051864b0e621ac4324873f0d92191c3a886770ca63594055822b0276362c1518141001e003484c81e909ce07ec8504d8ba0f235026b2c36119160fd403a80530146192439f86c91b1e362c6b24d8f80ea014c05186470ea2194c322874f0c6a0fc41f78361015602c41fa822b0276171c2e282a505462c2c1618ad9028217d46cd80df00060384187806319960e5408e804d06660412152c64b0e621c0c09d909f0549362e115828b03a6139c1ab4c8b87ea41e409d807500a6171c2dd85c507da34546458d811a7636946ce82a3160e2c2c05185130a3217cc32387510ca619dc3698141070234766c583829a2b05840b18d88991701d402980a319160fb41b089d71ac9322e1fa822b0aa20a2c0e941878c921cfc36486470ea2194c84b9099030e360a1fac14f07ea322c67b8565045a04e41f28da11a7218a267bc3d71a3932f628b8d349917056c1fa822d029e171416d82e91ad615941fa8139045a053c2e282db05d2322c68a4c8f87e2174c2e385c50b9e12cc69584ad182a30442a08c0e9917053c2e283f5045a0b7c13a82db05d201d402984ed039207646478cf283930724051486789163c62361c5c700fe424443345f18dee34642e3859509da13ec4318c1d160a02e41148d37049e079c51e43f587ea17c42b98d868be304ec0a786c30be118e61e986388d870f4c2b28cb11b6e0f9467b45f187ea04ec0a785c70b8a322c2b285f11a56349c69685f501b62c2c43680b905461b0a2f8c16100ea014c645856501460fd409d814f0b8e16542e284fb19ee17c42768b0518420a8c2fa8cbd1a8117c632387510cee194c0b0813b00ea36d415280db0be1322e1fa85651916058403a80530146192c39887030276165427d8c9502c201d402980a30c921cfc33480b7016204ec2e385c51b1e13b45828c2105460af42fa8d411ff2072a6c7c16100ea014c05186470ea21b4c33b86530276171c2dd85c51b6e36d415283e9216e0a8c1c08b07161605041c185130a3217cc6c5c48b01ce039478c4d718ea21b4a6a8c0810725321685d814087eb0fd46428d809a3b0f646d24c85990a0fd409d814f0aca33da67ec5f5095a129267bc5c70b8a36946d385f516160a8c69d8cbd845232f2664c053014619143a7863500ca00141854cbd80fe07d464cc257017132161fa8c851b010e761ce8f18990b0fd4029813b190a322a64acd2b213e34b2645c13b0b8e17146d28d211b4e17d458582a31a76339c67e81d9138d32160b083d3016e02c403a83ed1b3a348405186450c8e1d3c3a8863f0ca619dc3698c850706001c1c08d3b03be07d464c81fb010d321605580b100ea0e641cd839f1b1e32640ef80491a76422404a43f580ea014c1eb836107ea15946458d8902c63212645c3f50aca0d841eb807500a60584642c0a30c921cfc3648c84990f0fc42e785d3096604ec2e38db7054a208e2568822990b0d441ab82fd060a193480a8dae87eb0d841eb807500a60fd46c48d1902c6159437b84ed19ed30be64881df1a6d0fd61eb83f100ea014c0b08c2f07de028c324873f0d9219143a786dd0c6a02c41b083d700a6171c1a882fd000e0e54031839902ea0fd2617c3ed02c20d841eb8b2180ea014c05189d780a6191c32487510e7e194c3648351030f058409d8075001e0c140a082a3030d1e9e2b186f68e67001c1a8464d8b8e186604083968a8b028c324873f0d920d84275c30506a113a611580b886f717141bd446180a6139c18581db1aa9116e69d83d71a7e3eb484142c1860a014c05186490e7e1b24160438780a613b40ec830a854b192439f86690c8a1d3c31a8d4300fe40f4696814f00a6420411481d90302421c0fc81c5023a008c152437b847232e211ec20b1b3a0f542b18da084170f741eb85631b5507b60298d211a76355403f823503f2076c0bf81c6830f158c852413b83da08f409d8da5030e0e1c1628d8902b636dc1bd83e500ea014c0c2820b09da118418542c5870e01d40b082a305890e1e05e80c91f310b166db85c71b4a0f940408053014619143a7863f058a357c81b8db31f5a0fa422a8ca2858b116c6db8da507ca014c05186450e9e192439f86c9070e192c39886b10c8e1d4433b86dd029e08ac69c8db309d2426427381cf03a605fc13a81ef0a820b12274c0810b8e0bf464343879b6e36941f280531a5613b41ab418783da08f46db813b1b4a0f9404080751a8240f469584ed09d2061c6c48161070d13a611e8d410276031c64282291abd0e1e040903d1a56116c6d283871fb611860ed8d5e88b7171c6d2835f06c2365c78d8db2870f3694040814f0452364c69c83611b6504ee11e813b018e357c06485731b650c366958db70b2a369427d84ed1639077e11481de827707b411e8db71b5a0f8409d8d89030e350428b830d06f734ac2a28fe2861b) (q (ReplayFast.packedGroup 6 0x12c0558090839308e483c85c51a7e03961f58cb88007056c162807500a6039405186450c8e19243a787510e7e18d432986770cd207b40e48d810276016c0f2886702b601d42e382a3160e050400681e903fe0edc00190271a59000e0ad807502760a8c0a0800301be053c02981db1f463c840304461823a046a0e4c1ed1b02056c03a805301ca028c32587310e0604ec64a81ed02b601d402980e5014619143a78687058a04ec2e385c503b611840e48da7138e171c2a08b07056e092a230c1ed1a75072603f80a30c8a1d3c34381c9061609d40bf8a6703ee07ec12241ed82b601d402980e50146192439f86690c8e1d4433b86530c8a1d3c31a82c5054a3f0c0f684610546346437b81db09da3fda230c59509f60a9409d80750b8e17145838b0b0fd60504582800d01c215040f48ccb193607ec0ff804d194a0fd606a809083db03940ad82c500ea014c0f68d191a6e1bdc0ed807f09da0c2c0bf81f703f63e7a0f6c13b01ca056c03a80530146192c3988703192a04ec072859509f6056c03a80530146192439f86690c8a1d3c34382c503b607b403f8f9f049607ec53381f704ea05fc0e241ed8b8e17146a1903109da2c1415e8c2081cb03942b182c500b604ec2e38d2703da361a072c563058a016c6938d3f1b0e01fc11a81f903ea05840bf81fb01c90b1602d82a50276356c16284611aaa3f8c6888d610baa171c2ca85d109da13ec60e8b05138207641fa81e50a2e079c6ab8a3d1f5a088a1facd2f046632aa162c2a51aaa0a946a6816100ea014c23080a30c8e1d44369813b07ea41e46978c8705891186152805b0ac6356a1cec04d0c55016e67b805a83db076c361405b87e20a942e785d100b615da073c1db2151039603a80530146192439f86690276076c7d081c504ea299a02dc05b029e1714072823b05be039c1438d6a81cf0a946aa814f0b8a08ec16f827500ea014c6908da503b6058c16c80a3205e34ea072c05b027601d402985c70b7617140f6907906f60fb468a8d9d1b4a360469d80a30546191c5838b0b0ea2144c28c85f30ca619dc369838102820e0c07380e5073907b668a805b1b02016c29f82a5027601d402985c70b76171405186470ea2194c0f682a3160e2c2c0a0800d01ce03942308b05097a16a4277873b0e3911862308d2083db0a9403a805300b613ac05186490e7e19a43588d3b0b8a08d42ae84e703d91ac609d807500a602c405b8d151a4236040ed80a30c8a19243a7873f0d0e19a47cf824b03f6299c0fa82751f4634ea275c2a51aa9016e1f882a50b9e174402d857687eb165427d85c70b8a35346888d611abe061e2fa84ed1841016e1fa83610276171c2dd85c50a7e016c159823b0aba140c2808b951e162e4a02dc3f506f634541b0807500a6061c05186450c8e19243a787510e7e18d432986c909d6016c1518d1903b61ccc032405b827601d402985c715b20504001806500c6142c02d8b0889d701d402982a50146192439f86c90c8e1d4432981e5027641ec642418789d60fd41b0807500a6171405186b1215608d484281868d6301d402980a30c921cfc33486470ea2194c322874f0d0e18d409d8d0f1a6e076c0328003000a05040e282b5049513ae1528d4d1a5e42ac35843f587e20a942e785d10aee0fd405b814f0b8a13ac7e68d1489d70fd405b814f0b8a3f341f6807500a6028c324873f0d920d8402989d709d6360a1fac3f1054a173c2e883f50aed321e6a68c8b1ac10fd605b82a5029e014c2e283f502c634546958d5f05b60b7c0ed82e104ea2c8479c8d40964302dc05881f903ea05fc0fd8fd287eb2c840a785c5016e0fd416f827505b60fb403a80530146192439f8669190e35b46914c8780ea014c2a24b2187ea0a9403a80b70162053c2e282db05c22c840fa81fb07da014c05186490e7e1b243348c8706fe3e8427381db212e348a643c14f0b8a02dc16f82750162344465581d91fe52c860298d2f1a1e076c65646c3854625ca358c36116410fd61f680ab01620d84152807500a6028c322874f0dba0fdc4eb83991a32360c6a6839f0736076c7cf8c911f8e35f2152c14f047e0fd41528cf70d6240ac7f746b199ee08ac1f18db31a72159c31442a582b60fd4115814f0b8a3f3415286b107ea08ac83c823f0276053c433902b0d8636946438d1c8d87361c37b80db1a721b0c05c4c878b8e0a8c64587eb190d34762e385c51a8634dc69f85f501b621b405c48679a76219c6c08cfd9b4a322e2e385c5054617d458548679b4e0fac6d042c38586028a152c2a507ea053c2e2822b1f990b0e6b88646854b1ac41fa822b20f204ec03a814f00a6159405186470ea21b4c4338cfd00ea014c1fa822b0d620b0c2b280a30276053c2e385c5054a0a8c58587eb0bea321e05c80db1b690b0e03a80530586028c6c486470ea21b4c3588c8b07d636ca161c6b107ea08ac83c813b00ea053c0298c870146191c3a886d30586219e69b8d870dee34e41c48d82858701d402980a30c8e1d4436986770ca602ac35883f5045604ec2e385bb0b8a0a941518b0716160b0c0a085f50be6366c007800d01ce03946da8f1b03d242dc295851910ce0e0a643c0750b8e16ec2e283ed07d636ac6c38d3f060a0a8c0518b071616191c28985190be61d4432986d31a3a0502358c15b07ea08ac0a785c51f9a) (ReplayFast.packedGroup 6 0xa8c1868daf200617d46d6430d854617141fa8517164a17d418643f58ba6173c6db845f0ae60e1e25983871b690fbe2b283ee872f04f458e4393819a028a1c3c5c710450b662568b00858b000c2e38c6318da31e4151851720922c1a100c0cd1b0d072600180cd18e106266a185951a7613ec22d85ee829f34f42b28d4307c2343c02a800318aa33447eb814f014602fc0668c891a7e0dd401e8f24829f192c39887031a860f846a0845f0311039601e903481c3117c6ba40a188be027625684a2800717140a781c908ba146416c8081058a080404e81c90006053c2e385c5199e334c0508cd104660b6c16f81f905c209d401380e5072d0286162800319a6333c0ed82d919ba0804050809d03921a94029859501c204e427d900f0c2e255c7fb8fcb0c4a3eb41b08ce081c3080404e81c9029e171407042d98a320b14100809d0392000c0a780530b8a333c66981db05b201fc0de823303f207ec16d82df02fe3e1216cc003040202740e4814f0b8a11540708cd08403053c7d4814f039203141c98519070e0b140e4800300a616546678cdd19a6076c100813909f60f9427690570f360b621c3c14f1f5207241c3814f0727171411b82df050e000c66b4387818a146416281c90566000c6698cdf199e0e1c1f083d50f4e33821c3c1db0006337c03c81c9029e014c2e280a305b2192422a8cd10e7e08ec334901105bd0b160e48003029e171411682db05d2418a152c3dd1b01072600181c90a3233620e4c2c503920a9483c82c102ba000c1c3800300a640e46698fd719ca031c1f280a30c921cfc36483930d3e19321c9c5cf0ba24102160c3ed06f50a960ae8003070e0b140e490390402000c0298ce519a6333c80783e5018e076c152864d061e336c1af8cc90c4a00240e342a580060fa41fa8ce08403000c0a7805307da42ac3268025061e3e2466d8cd319ba333c7eb803306be031c0ed80650c6a1d3c32280a307ae158c67041c989d6072410090790a321152100c2c503921464314800319ca337c667815d00f2000c66980c705810726275814f1f520a940018cdf06f60b140018cd30006333c0ed8201046a33440c283dd00f2031c35280530b8e17140e480a30c8a19243a7873f0d0e1b743348563048e092c0e28ce103ce0ae41b083f706fa2c2a100c30500061a942e385c50aba140c2b18ce106c208041be8992854b40e400181c907d60a941e9805319be338466e80790a890bf61828fbc858b000c82f8565029e174c2e385d1058a0bf483c822b1f5213bc22a83f101020e4c1cb8cc309d10bf62758565058a000c0a780530b8e144c0408393072e0e64013802505fa0c3c7c48cdb19ca333c807803306be0f941ac86c50d8e1b343a787510e0a1afc30d866d064a0c8c3c580030d4a149c25c80530b763f5c66881851fee40cc00981d904f209dc2098fb08a27053c2b28fa90a2514660a78fa88a2718a4001805319ca333c66f845509da0c146738359199a1b340c081d90e0a19b40e3445580064272162c455058a02dc2b29079207213ba1f7c57307dd13be00186a5029e33846728d3920950b1600182c5070f40e466e42c588aa02dc001814f070e34e41624387800607242b2814f1f520f4c05b80b100061a946728ccf19be412c03c8ce703be07e46668c8102fe02f41c3445588aa13ae81c800319b911562b2903908a9116e6a184ed1a1d115606483d300061a940298ce507ea41e47eb904b0392281a1fac00319ca333c276859509f603241e980530b8a072467185f511160ede05186490e7e1b2485c42c5a0723382152c003029e03247d48ce083db3f0431a41c982ca40e4671413b814642bc32240e780a601e47ec909680070314001405b9a321bdc2e3859509f636042768c1c800704ec152800301ce016c09c8fe303d240940ed81c881cf000c152813b0baa171c2e780e700b607a40f682a305ee08f61718ac883db000c02d81ed0ded016e2b1805b1b42000c02d83e31b65082e5338a7281cf000c152813b01ce32c40f48fdd0baa171c2e786f71a8601fc81e8d2d05ee076c171898483db0f9431c41e99fe23582073c003001a34ec22d820a801b42ac11e4003854a04ec1628003001a04e47f180e70393171c2ca85c5138e270c2a084fb1381039602981db16410036001805b029e171411d82df001a158c1488d26801b0b14006814f0b8a000c070c23b05be09d416d82e1001f014c859400d800608ec162805b0ac6053c2e282df04ea0b6c17080531a7e01fc81e81bd03f2349c0fd817f03b63f4a001c2c5054a04ec03a805302b6028c32387510ca619dc0728003001e36040ad80750b8e0a8c3f581411f86003407081e903f607fc0fe8cfd0391003e00180e500b6056c03a8053058a028c32387510da619143a7863f0276171c0078d870dee0e246c180811f5a0fa422a8c90801f000c072815b00ea014c16282a50146192439f86c90c8e1d4433b86530276171c2e282a3160e2c2c3f58141001e003407081e903f607fc0fe8fc3039215041ac41c999963294686804b07e9000e00190791a6a000c83c8d37054a04ec2ea85cf0516299c17b8a7281cb016c0ad807500a60b1400180a30c8e1d4433b86530b8a08e40e481ed01ca361a0f6c05b027601d42e382a30fd6050400680e103d207ec0ff81fd0ac6331c64f8d0506f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad436a414f837e028e01f8f2681430174359800c813b000c0a7858e80bb000c62f400da072003483c805d19be427466e83dd060a027483c8fd719b2057466e805719a6032c05186490e7e1b2417182390142062c7d381ce8143334c66e8057047241e46688fd7199a07f427c837e813b017400690790aca427204ac18b047213e40e7405d80060174631809501b20e5c001837518c5025602e8d83001a41e47eb809d054a056c6a680cb1b02015c051864b0e621c0c6c380a11b1101762e785d5013a0bdc0069079000601746368d571a7a116c171817e80bb003404e85cf0baa0bdc02e809502f9017604e8fc3001a02742e785d505ee05f402e8095858a0364794405d801a08e404e85cf0baa0bdc0be816120f23f5c2e985d106f602c405580b5047a077c0f48513007a017432386490ea21cfc32986770d920e040bc806b039e0dbc0c583c7012905e683c81e902c2139c0bc835b00d505e60bc83531b4a36840678cee82fb41e4209417987ba0f546d0409d801a41e47eb80030b8e345404e8c631b0634dc6c480d707be117c0bc86f70a2e21946c083890da61d4432380a3017e3e5464841799b120f7c2b38d870402360425680570146192c39887030945027604e800318da035c09582c500cd027600690790aca0e1c04e818902fa36dc6a0828b02f105f683c817d031335d422f8d35191635e20bec45f0516082a04ecd1520f23f5c2ea85cf05ea02742b98189019a0f540be41899b660c3469f417d8b9e174c259817d031236dc6a082a30a2e060c3fb8fb703dd06262e785d30966171c2e2845f061a06246a141e98b9e174c25980571a7636946d082a3095a1fb20bec5c719d63424151845f05b102760208f45052a052202dc07f1e2d003602d800d19b2173c2ea82f7199e334c0658cdf00f2057402a8ce316da028c322874f0d0e1984171809d20ea000c62580d903ae3fb4666409d99c6032c0018c4b19be163c2e985c70b9e174467084b3095a2d3c0be837d023a2ce407283cc801b003402d8d8300ea056c04e90511a9a032c68c80550146191c3a886770dee000c6318fc301b20dd40f4806b1a6e00541b441e98006318c0c2851703d607ec0ff81e886d303642ea85d106ea3fb40358019007a089c0fb409d813a34620f4cfaf1921061e020806a813b158c0ad80751a9a032c02a8d8907be028c32587310e06117c04e8d8682f30a8c1fa400d8b9e175402d82f7001a05e46ab82e31b5a36bc2e385c50bea2d6409e8ad282ff0a8c1b4417980b600340bf85cf0baa016c17b800d0b8e061c0f482e3072634b48128d2b08be20240bc43938726058403a80cb00aa0f8405186490e7e1b242e785d505ee05e41f080551fea36921c9c03d09d636da0f4c0030b8e171463c904918ea0b8c2fa8b58830f173c2ea82f70b8a061c17181e91e3e015441085f51a5507a678f83e102f240120bfc5cf0baa0bdc0018c591a2207a46b080551abe05e60b080750b8e171422f85f507262d64094892b02f605e4252812381463de4381400d88aa08d403f81f9031a07d40fd805b02c201d40918d231aae340402a81d705c6032c0068fa08247016c22a807f046a07e40c6817f0032171409180a7016a157428c84ef0006314c065901900aa0b8c84645198032000c2778c58824717442ea807f046a07d40fc818d044e00640fd800d0b9e175417b816100ea174c2e385130a32034405c83eb09663fec2a28d27024634aa2a2c07502c20174322874f0d0e13ac68480cb03ae41d228cc00318a6032c80c805505c63e82289c0030ba6171c2e285cf18b2357c068845f01720fac2598d5b095a2d3c58082b7182913be281806a88ab016c22a8d3d0546000c6368d570baa173c17b82e308b60da6068803d0b8e2b242e28ad3000631b46d6849b06d22b2a22dcd3d1aae17542e890b0812b087c04a44558b9e175402d82f7082608f401e845b08be11546ba445b807a116a275c45f08b70e4c22ac129206908f62ea85d10446420c1518fe1047a117c8478ca2847b171c11e44138006171c62a8c5920920a8c11e43938baa165c2e7829305e6082a1b4c43b086e01a202ec3691ab636cc065805c86d30f541c941df8b9e174c25985c71a5e350469f812385c6117c2568b4e80b7048c05680b302b2016c66f8ccf00f20154209909d19ca339c0ef81f503f20f846668c8103f6006401a8369017e0fba1b4c00318960e841cf8cdb06d23382209c23f20190fd628b8ace870f000c63c904918ea322c62a81df029d0c3622f8c8b070d06262fa84ad1829061e001814f829a311a02dc14f1b06159437b8d8908be016c28b814d185d053e2b985650b2a13ec0a78daf202a36ac2e985c50b9e12cc6d684ad0bea30ca0a7c1230aca02cc05685d50b2e173c0c3830d029e07e41fa829305ea082c22f81df2009053e0c48d408247104c0018c63029e01fc11481f90046077c2cb812287eb035c1fa412381ae0fd4149811b024606fa209c565029e01fc11481f9030e035c20941878b2a13ec00185c70b8a314c63c8c6b2092061c63a44138046165c1fa82930256046a1fac0190cc90fbe8048086829f053c2b28d1521390e5e03582c5807e00f40df414f829e159484e83ef05890e1e6db85d30b9e0e1a162c59509f60b1406b83f51b0634646c086f70be213b428b839687eb) (ReplayFast.packedGroup 6 0x1c9a569c5330bd50d362de856686870d0c00d834c959f18342f54a7384be191c1364a678c4e163a51ec0fd0845281e293875e93af1bac38884d10b0e107a155c2b70555270619d83929117159c30e85208cff180433f46b38d66222c2d185b30e8618b43b1488386760e5a075c0eb028521e635388679ea64182432c58b04dd218637686a688cf126c23346f980ea01e43ab84110df220fe3768420904708cc16d48158e8616c23fbc6130bd51ace30386b28f4f1e9c13747f38986130401447a78afe16c23b1c07500ee1d8a3adc24f19311ace22d88830d661bec30e86ff0c9201d403c80770a7e148c2c482ad0fe51d5e23d87568d671fdc42886b310de1d6c03884890f4e2184216881507fe103422a845b02d220862ab80b8902b1acc437875b09651fde359842f10dd1f5607e81568f7318742b347a78d6621bc03a80790eae10bc428475b80ea01e423b848d09262082359c7a70eb601d40ba878302ee20542f485c908aa0acc16587f30faa1fdc3dc825505f60a643598886904321843ab88508eb71e9c3ad88790a4e220a3adc75b0b3e1fdc3dc8f3702ee2052404d0210cad1fde3d3852b11051e9e24287a68fdb16ec2bc85b08f17170c03a80770f151e9e03a80770fe61e6e2e1878b8ea6098481082ac8ec71fcc3aec26105591d6e292875d0eb6180444185bf0ea51d7e03c80770eb11d76292807900e601dc241883f0a7a14e43dc888310f212e4290872d0c8a083c0d2879a8eb701e403b853310f2220c3acc4b90a411d5e20884688eab08cc827400980aa1b347fe8f87200200240e3475180f20f84329474f802e06ca3a3c49108251cfe02480928e7b354430c830f1e551ce602581b883db0d4c0f680648e6f167c0dc4735807a024a399c16701da050a398c22d04b60bac7b1472981ae010c7914723891a0fd2390c0c3006e0ea4043471f87ea3e9238ac21b0bd51c4e18083508e1b12541e3470b8aaa116a383c181210e3f540e2470587b2194a381c16b01711bf617685ea8def182422a46f182523cec00b80668dcf05ac11682e905120b52372c4790a8904ee1ed813a8adb15d42b685ea8dc702dc20746db8c163d7236cc4970bd51b5e17f8350833b05ac0ce46d586220d22369c28d0b351b4613082a686db0db403646c9804e06e2362c191037115be2b785690bd51b0e329864f0c6a0c04032800706a11afe35f82d48d83150c03246bf8476116a110c0e90235087611085e704390c46188859a8d7b182422d46bb84f61a6c34746b581aa02421f7c07307dd0c2e02a830a8d67169c82640e787ba039a312c0570c491ac603b905a8d5b0f646a4438980f20e22352c3e7213d1a7e0258f3c8d330f5c84c451580e61452342c5c320751a062e186d08cef012c0d946758b7a3c2a336c5bd1edd19a60018f1c80cb014c032406180a60182031c05300c5148e2df85228a3f16fc28f45218b7e148228ec5bf0a39146e2df851a88cf170423344638b82118a0e2c0550389021e039808683d701dc0f5414180ea05021aac05706a90d4e02b8352870b01e41c2435180ae0d421acc05706b10d5e02b8356839701540e541c780aa071a1c1c079070507be03b81ee8bef16f42fb42a78b860a9a234c5c108d111962e084648cc7170478642ad8b860ab2155c5c305550aa62e182a88bf316f42fc46618e8e1cf232fc7470e2516363ab858c8cbb1d5c36b46598eae1962252c73f0949194e3a7909a8c971af435d46498d7a1ab2323c6bd0d31191635e86848c731af432f462b8e1a1c2a314c70d0df9189e38686f08c471c3436d46218e1a197230ec7370e51186e39b87208c2f1cdc36c46038e6e1c5228cc7630a3118063b18722882f1ad420b45ff8d6a1cd22fec6b50e0d17ce35a86e28a271cc428945f18e621c0a2f7c7510d8117363a886628b771d7c2e6458f8eba17322c6c7550b99159e3ad85cc8a8b1d642e645198e72163220bc6e7082d144e37284168027189c00944eb8c46004a272c6210025129630e8012894708cc0fc447580aa3e8a239c5c50bfd11c603f8f4c871f02041c7409980f602621c8c08107210e56040839483f301fc0fc41f380fe07ca0fac07f03e907de03f81f688df1714301445b8b8a17f222ac5c50c0110b62e384708827171c23943f58b8e11ba049c07b0125024603d8090812f01ec04b43978b3e13921c9c5a10859050e03e8142828f01f40a343878b8e11d204ec37901390ca6092832887030104792437f81b23fb21bdc00318f10da60018c748657000c638430d800631b217cc00318d50bc60018c6685b3000c62c42c580063152152c00318a508f60018c4e8417000c62442018006311a0f4c0031895077e0018c62837f18242f5419d847641120c4c5390bd505fe107817d8d2a053e39b868082730abc10f410f8a7a087a070cfe90ced028617c85dd05e1027681c800d0b8a028416b908b0142053c04e80e1001a19d42e38aa300ba00f47c7806b1386159409c810f183a070c64783731a4d043e2ca84fa81c3053c2c7800d0142038204ec14f001a08b42e280a105be043c04e414f801a028433a8565197a04e2087c1bf02621c7a070c67501c1028605080d7021e01fc3c58019022a019a087c0a1021e035c0a7410f81ae3ebc06b807b007a165c2ca8219206a01ac0ce810f0052024c195831482f3)) (q (ReplayFast.packedGroup 6 0xc2a26cc52f035209cc66d84d88e0f07643834e2d806a0fba703d01d1ecd18ce31982c4813b02741864dc59c0e0e846e24dd5a03a41826e9c1d91d59371e3a18f7d1ecd36ee733814d1c3936de2d885190e8136d625c852709a536ce7be82729b5f0d7c7754dad82aa052c71a4ad38b3e2b4a38ac3c50e29270624b89c09b57168c2fb4da78b6e14ac7e24da59fbe1d0a6d0c1a720a51a4634885b69b3b36746dc814d1b8d36760aa814b1b7507b66c78df4800b004400281ec9b370e641a54d9786c20d8c7424d939baa0d746e94d8f86c20d8c7734d8b8c6a3f041a84d898a7617aa6c3ccdb04d9360e108825a9b031f1c8304d7d83b607647524d79861635d600883589adb076c76d47378bc61cda6b5c37700dd189631281c69acb06040e346c18d821b7a6b0c03d01a201a21b6c04306d91c2e303870a871f0c3c1c74d5f818240026adc1950399355e22f81409aab0c4c2cd438b89220e2c1fa454981a201aa0f5c1eb0cfa17fc2a44d4d87da0c4c1c84d49826e0de42094d438ace187428d46fb8c3a1bea39ec73d1e593506300868e9a7f03dc07e891a9a7b073c00f80b89a77185479a4d39807e01b269bc31f1a5f12e426848198afa15fc40c47d785961f5a20ec587083a135a231c4790936118a696c049013134ae6f38ec106be3b0a693c4851fcd348e15984729a430acc7ae4d1d857a31c268cc2091c99345609e8e94993f125464f4d118b863f9a686c5bb0c8e3432687c627083d34360d49052990b14c46424d098e863c12682c58d0e8616da680ce61029a385a67ec26f19ef191c3a68f04993f14d464f47bd8a521ef2675c53f1eb9338e03d801500fe007c0dc8224999701ec03f8223043a14ec6654ce189a6336e30186948fa30abc03d807f04aa1f4266cc25f01ee09ba66bc08506fa390a669c14d1c1d333615e867496432c842dd4cc98d26414a656c5b1194732243a14c9f810201ec20283cc991712e426947c983ce1f240a687c900f601fc0a58e128f5301ec03f807d027a02143d48e2d03fa38aa642c52b1089224e040807d091e104a412c37d0a41206621087d984de1f1e32386f28f5301ec03f807d1c4e3a3c0ff8e908d47005400f81b285ab0b5405780ad0d461ea464282df0c16007408d84410fb21f1c2d688890fb7153c22d47c78f8e1ea435180ad003a046c22087d904ca330c651886a8faf182c22a42d58f520b5227ac4f50b351ea635187c7003a02b408d87a908821f6415a881e8f530acc35187c7003a02b408d87d7088211543d447d78c1e182c3d447378e6e08923e8c53704451f3629581e7055a147430e86a88f531f6415e88968f47159c30184d08d4720943e380ad003a32b464582b308ee176c08d87a90d4609843e887db0f9a1e8c15e87c30fae1f223e6c08100fa04f43e647a38b861e8c64f85bb0c920ab43ebc1e70fad1f6e15988928fa317a42ed82f68f9301ec03f807d1c56055472f47a9904a1f1c6568c8b056611dc2ed85c30fb61bdc7ae84730fa214fc3e482b51032205c66487a89963187428e47c982ee1f22412cc8b195a1f1c6588ccd0fb720943ed82b70f91209615a82bd1049333603d8cad0bca17a403f822319160acc2ed88938aca3d723ebc7d7057a224a3e6c38710da0af43e64ccb802a007c0dc4cc9897a14ac0f38cc78f721472658c5e90bca01ec03f907299171f1c6568cb104c2330c23b85c30b1a16ec34e8649055204f464587cc9987020403e8386997b170c2c64cb1995a1f1c16a8cb1197309946554cb18bd2179403d807f193e41cc3d146a38bd2176c3514c8b8b4e09f2638c5c318e1321600e80ad190932267be905285ab02b405782d5003a321608d807b19120494642807d1d31322603d807d1912322a656c7c7003a02b408d8127025a32b400e80ad0236049c3f787c70f9a32c4309826519560acc15e845510d932ae2d38caa99631f1c3e685a704ca02bc056807b05aa203415a827d19120aa4316869c8c6318c413e4cad827a01ec03e8e2f02aa3982655c27d194b16c4318c6310e99328e09e82a91eae1a9a64fc52b0fad326e1308f2e9023126c23247ef810201f420947e7805a018c83685148fa3204415a87d08f8f1f1c00e80ad0236020403e84410ffe169c21d8435070e1fbc3f387eb090a10442d887430dd603f42104c9982aa052c71b4c95855e095417d483f907e1512648ca67083d323e2f482fa9917398c0aa8e309913052c0a68e18990f14b47f34c85829a394a640c2310326073a63cc22b18d531d64d989a1063a2642638c52b03ce1d4c81082a6833306640cd859a98db01dc8324c6b8316073a633c3e1060a13b41ac4c6389da0d5a62fc3910c323166248842c98ab05948004c538b5217e2627ce8306c639fa625c04100d1312678885b2988f12e426b4c33873e0e6c70d4c2f9f8a3c1260ec6ed0e4d0e0e22f838296db012c0844887845a096a2a5c5170a9521be027825389c606e2122c253055e14f4046822281c30914070901690a30e5c29c853b01311e0e0c181fd03d51ae67a986b88ec712dc26946b38c1e17aa086c4930bd5041e0868017020d11163b18b6d0c4201cc03a81570d66221c222886f02ea1e0c22580fd10a111163598887088a113c42880f90f051d8e355876296db1acc4438489090a2144222886e964318e40ab4b1d8cbe) (q (ReplayFast.packedGroup 6 0x122c5e950a5891e428e027804b07253a462998e909f1f2fc45168f8f136142862948527177138e62998d51072a0fa41f68e391d2142060d49080a13f14dc71c509d88fe12145f24f7b9ef616ca84dc53f213308fc2bb5093890a318a624c527189234ba687c52f0b191c5e6878716929306a40d38948a1233cc46974f038c8e3c0a847c04f069142362d28fe69b6f097c6db508b81f6333a844c1a90a5e38da842c52b1405420e2448ff8a103068c4d9507b8fb2109283ac1a712b941ce00c8feaa0df1a543018762a0db097c2d68518a0c71d0c7be826d0b123c4a82fc1a7129d417607b8918a0b706a46d2cda51e09415e2de85baa0a3041c654504f880a12ca826c25f2097412c34a826ca09712e430184d29a8714fc6a150498b5a3f9a823c3f1208b14fc2bb5041835240f612f826c9c6f38dc2dd503b8ace187481a5037835209ca817c527205d3a46013801b1d2140d625e85410a3540ce04283aea063036c12d4a7394e616ea512d0310a5e14b45125031949a14c45ea502f8a5614a45104f0f9e1e083a748c313061e3a42815c3970a0e0d12813c489090a122c5db5025808e024a80ac48b1779404e12f9008a023149c631500f847e087a51ec32114794036294852717ad206607e88191fa940260cf826ca00f0fa41f68576a00b069c3b1500381fa381a7ffc6970c8e189c2dd8583084528f62dd858f0c8e189c51e486590ca108a7fcc0fd199d299e5338424999f20646674ff787e60eaa7fac3ed0ab93fce293858c9fe310447d74fef834e3fb62df84b90a4e3fa679884d29b4b097c6d24fe18a4e32527eec5bf0972149c6a14fdb8b8a166a7ecd06104de097c5344fd782ee05cc4964fd59abe16c27e9c61907fa0f42359c2af0d653f36393865f1a5d3f2e30384549f8f181422a4fc5827a1d723acc5270eb13f0e1508cf09f7f16ac15c85f89f6f0c4c30c4fb18c16116a7d7c5bf097a16946db4fa98c5e1b427d3c5c31935219e43387269eb30adc7b88f590da13e8e1f6823503f2009c30c4f6b9ed617e27d0c1671f49333e2d887431efa1bac6674f9b9b4a16da7ccc7450b6d3e562c685450e863d4c3d34f558882041a79eca670845313e6278dd09e4b1a3c1364d5f9b661d0a51eca3d0b16357a76ac49b1f013b4e2938b5a959f16745674ed1803606e2751c6110965391e1fe83ed1e511ace2ce86b29c8b1d7431790529c8712f42a085229c830adc58c4dc79b8e3c1267ec25f01fa33f271ec33f1c7706c41cb4e3984aa3ca26f5c5451ea63d9a6afc0fd04dd355e15b86849a6f168c7894ce581fa09ca66ec17511e9334605480a703f2008c0a1488b8b7e149c4454ccf90ca1082445c4b9111520ee30e883a964303f45904c958b7a318e2d18fe68e6f177c39b4c5580e6357a623c05518a9039e06480e6801f031c00748558a4e3cf237ec0350df920b60b18d568fb7149c69b47bd8b42166a3dbc3e518c5119e23c84668d5b03343564799819641d21c4c3dd07111a960b286a4831b013c0c646f98c263252378c527188d11760b5845c8d0711ec37c467f81ae1bc228ac0bd0a2915be03a807919be337403b8cd120f2333c8558ce50b2a3d522a4c60b1f2913be27b8f2488e314c43de41bb8c0e1f6a01ec03d0a91027e3028f5c800b1edc002807300f214dc299809f036a390a04fc5330a6e1e6204dc391061e0e4a002c5370f6e19fc1cc807300ee14cc00280ab1f360e44013801b013d001600287b700e601dc29b8533036a026a04fc1bb01371e6471d40058a6e19fc1cc85e70bca177c2e8809b0ade001204dc019003607cc05b8390800b1a0c00285250b7e01e403b84ef1f321112002c5370cfe0e640028027072202dc0fa40058a6e11c429987b70136027c03981f3037608d411487991c8a39047238dbd1c7238f41b084ed03b600123ddc4ed00091ede41687bb01aa034405485370cfe0e64299809b000201e403b8d2d0132006402381f31daa3a8c7688deb1da61edc1b186c10d5920b633f83990f7602ac1c8801b0a6e02623ddc67f073214dc04b47998f321ede0d381a30f6d1a0e33f852500f201cc03b87bb0a6621ec0d4820f0d06188c1d78321063a2154218882c9f3f01d403b875c9f3702a405581f3004e0e423ccc79903521e327ccc4bd11153d5627684fb0889210e7aa826e8f7714dc3dd483b8b86159a3d6c1a9041d1d7e07982728cff14cc33f8535107519fe29a85370a4a01cc03b87ad0352210c107867f0ebd3e561658f5c9f1f069429787629f1308ac0e94f858046005c0dc4f79831607427bbc6531edf002c1a8462581aa025a002c0050c493d5e0c281ca9e9b012c0854f3d8642311a79cc0fd17013cd6190831f131d1cd60688734831b0844271818d036d030e06183db07dd3cb626380288ec3168c3b04f298c2615da238c19308e13c9e00d81029e4b16442ca81951e4708ac0e74f218092024278fc2ff07ae1c843218ffd06a13c76021836f00d13c6606b8d6a9e2f14b42684f0d89da071a785c15f02ba3e02773c35d1c113a6623d8411083d1d863b085f69d2b05546e14e9183660e5a747c4a305ed31b680b867b18d93a1630385ea9ccf0f0c2b74e638a563f9a730c4511cbf125c1c946fd8412021a177c2ef0df9394e0c081c49c9b079c7804e378c8e09ca71acdd11d020d847414e31830a) (ReplayFast.packedGroup 6 0x69c0d189e4a3d700c48f551f38062018a8f8c74f020547be0118102a3db13dc2cd51eb83ba01828f4d03903d1479e1f490dca3cb021445f51e38286478600b91e08c5f099415441838c5e0aa2070c18303fa03828f0c025068d0c4601380250621477e0c982310399477600580110615476e8ed8b6302ea23f28edc17702e624d28ecc4ef18f20e5a258c3e707b612c28ebc05504fd04e629b8138a3ab08e40e9506381e613fa77ed0630af63bf2831d0630b65474e2448ccea3a3414c4f751cf87aa0fda8e6c53f213d472e23f858ca393122c64a51a18972180c30e91a109a5445e1578255222d471e61d852d17bd410e0299042832b06540e851c587ba0c141a851c3891e10b28e0c2cb053946fe29b8f36a37b031c03251bb8902333a8dcc2b5236546de07e8f66a36b097c8c551b384c20aa28d8c26504f546be09b8680a35b03cc83451ab891210928d4c5c304c214628d3cf7d0b86098428c858d08ee3dd28d2cde709da37d28d1c265056a09ea8d0d105033e079410f519f8a86018a28dc5270a35441629391049d0b1714742509d8912427271ec53d1c7934be2938d2e910714e444146fd81821bf2592c48d08590f2e2de8b2487930f2c2f283c8a33b0d8c0198062a32346448cdc6090965466623e8544a32f12342595195809a04167a38104a32700fc034455b8ab63d728c8c5630d79463e07e9060a31b09848c5c0f720d120862aa8820a3130b3c16680b8849b089c112824d03f1461e24d866ca30b010c036518380f602041e75181965e1504598517f815e00a28bec411084545ee1f4840ea2f301b402e51778aa607e2560cac116dd3afe75f81d91be145d66a8800c9d43130c75051738a6608941138397049e130c0fc5171a25e15da8b7c225044e093c0fc516d83ce1e6a7b5c2b71ed6414a106c1e7041940762d2901ca2d7079c8a18d419a8214728b4c26122c5459e19d83d0964b170c2df8b24a2cb0cc41c9502b8a6214ac5774b3d8a6214ac59e4ecf83ca1b42750c533205534667678d191d41455e0409156a2c70adc154463385b20034319823ca2c30a4c08a82a09d233a441c8425b816e096a87ec0a721f9457e12081e29f7702cc7dd425b8156096a8aece910c31456e0b380ed0235456605480b7081e15da3a7c0230e9d455e1878028a2ab0e54260830f072d40ae00c80272055454e12a8226a2a344bc794514f8c2609548a6ce8f043d18ce0de8632a297193400651498a6226928a3c237039d451611d855ca27b44f452e4ac1964e0ad45605133a00e3542318c5a30c623dc2891d123226544a615b8a609afb44a46ef8d7d1d3d450e0d19052a28326ec74c89c6a27f02a405382daa27b31140f38b26a273099c89c513b850a166a897c0a901561572894d12f225144e61348028a26f08e40e74f659eca003289ac2a100b944ce56882bd14ed44c65918541163d107e294841ea25f07740eb8de6a25b09a42cd512b822a1142894cebd1afa37ba188c26b0621449e0268108a24b2b1c15e8a70a2470ae415b8a6c9f53414c15b8fa89947328c7b84f4983863d22890c565043d447e4e581c3186142c60d490b09dff06a477f451b8972146a886c3ed22190b7611682dca23b16f42df8c08a2330c8488c505f8352417a88dd11b08f611f45df511b97da121c5e45119863e2df288bc61305ed44563098f5105f53bf677e84d29e5b166c262c4c51e59442619683928cbf14bc32f46f1862e361c378465f8352151432f8f5304e609b4079858922120e4a645c5271915444e29a83d0a22314bc2938a589f9b3f348824c6d830a31b26dbc5a71b6d3c4629785271465322e2d88f1119153d8e3038f62a21f1f1c211510d810202e283ac1a920e9442e2be8662a2130c5c26b51078a6a2b3a882c4b90a3941360d3904ca12316fc8485103863e3a62658c567097232c2880c1c309e11bee3ab86fb0a3540be0d18996944b40bc5124f318b7e3cc442a50ff808a042287ec0b5081d43ee1f48d50a1f30de418b83c6a1ef17042df8bc68fb303ec3ec86a0a1eb14fc86450f38b7a16fc622467981f61a82252c183094a19e480b441f88220df418d83f3083e0eac30b86ee8e131c242d850f1a1e214c42948a32a1e32ef42958a1aa1df00640138344a1a316fc86850ed8fda191c13685850afe3f9a408c41110212f3e5e785290a56287a5e7cbcf0a62291a875c5c10b7e2faa874c5a70b4a2a62873c25f0b4e09ea872c48108492aee2d185a70b4a2aea871c3ed219143861598454a1bf17042df8c228fdb1d343f64fd39fa60f3a742c59f0a663a1286ec30f0721436e86d85290a5628a286dca5b0a622f8286cd0d90a5214ac51350d994b214c45ef4f758b163dd286bc1a304d93dd67ba8392a1ab06440d950d3834e2562868c5bd0b823092867c1a32079433607b8272a1970c3c1ca50c98c0a116a863c5a30b4e2afa7cacf950af216148344effa0c63dc277ec57f1b0d382677e8eff06be3822862cd5f0b6d29ce2978a72a18706a40d3895294e706a453944c7898e166a860c1a9034e256a85fc48508fe304a85ec3f3096142ee2958a3a9087097c07b884302ad42de0d189c89e273c4c85ac57f1f3542ce07b88f4a10b149c84250b199c209ca857c48b090a2f42856c435127142a624290a8a15712142458b38a153122c5e64bd3890a)))) (q (q (ReplayFast.packedGroup 6 0x13b41f282ff1c2e19fc0948e1900de0d6c1ba83531bd2388264ec1291c2d325e27682ff07ca0d62649c87923652db609a8f4295831c2c05c45cd8b7e1732514c52f0a5a28a245cce2f1a01215e7208b668fcf430c5a24737a2462b02390cf05156d1b0607e8b4a8c8703f4491464181ee03f445c45cd8b82170c583421998663a220d6c1ad1d1a0e8471041ad87520e6c70f419381921b048e740bd81fa215a051c0a3017904960968c5a817b095405e9241022a4912051c25704aa028c095812501ca4932092c59d026a0a8205ec2550b3a02f409682a0817b02f42f085d70ae612ca05ec0bd043233542ce85a104aa031409290ff2492047c228857306b635bc8f9863d0be61ab46b94125818a086405e82151a62014c08e85730aca35bc6bb83db024a18d408591f2824b01dc329815f1ae5042e1b08d68817b095405e8c8d025a1cda05ec0bd0192064c10c8031035a018c31b864103f61f9c39083990b9a09540858155024a06b40c981fb017a03243f3839f0732086401880630c6e19043908cd50bc232ec660830f0c8517362cf85a11a0e359a085c5a1021506b612a859d2251042e0838155249102f62ce8255017a0474150924a817b064c66a85a103f606b4085801b009a2db405e87e7073217842b98643192514561f38652835b06b42b98cc4835b15cc0aa8c9c832714dc2f18219033e089466a85e10b3e16742d081fb06b615cc28684e7192e32740d68d250326367c1af8d9106860f348ab804d02aa33120d6c0bd06b600c42cf85a103b206046b286671fa219042e686350a2a06b4843839901ee0c7408e8343020e32ea64bc25506c2325c2ce8d69054204cc0aa8cbe992736441d08da896db15cc64e47378b3a0a84646464387220e5405a814308590d2e2ce8fc28433031429b85730c860d2c39b821916d91cde39b8b6d99f6340a39bc35b242a36441b08d8c8697190c2b98cd50b3e1684127825503f60d2c6818d9120ce08440278b6d193a1cdc6cd87e68697190c66a85a119fe33e41a58c9302aa3d3465d434b8b3e013c2d082110e6e0d2c1cc8cd504aa07ec5b68f4d0fce31ec0178ca099f3168467c8c8302aa32a4912c04d021533fe321859f0b42086467c804919fe0c3c9124cff8c86086467c804904aa493c66a85a119fe4944031802f021632a2928c3d50b3e168431e85f307ee0e64683c36b0685190e2b982550066190c10c8d0306c6493c031863d0432340c2f986ad1a0d493e2ce92508c8709542b9803319aa190c64e8c8306c62db4650c0630c7a17cc3568ca0a39f0e6c8e7464399aa09540fd864306c60d7c6cf4643806616749278d030e42190c2a1806324a304747e1524f806616845b680630c6e05543208f4d0e4233125b6c5a1023a047c5b69248a49b48ac9244cd581d23352925c5731add33562ce825502220a8492480ed02963352924c59d054232ca923c0fd114949162ce829b18b5490e6408c79044949062ce82a118b51cde013801b0e6d48562f0859f0b420d0c02783cd061e0d22894c5a1023a041c150811f19653ee67dc817502e6261a7dcc8a902ee227a72dc1350c3d393e07881429c5703648c94ddd857244a24c4c9491311370606b806e9b7f006401383488f9312242458bba8f4f03f43d3479d81fa48523c7c78f0f921e7241cc539107136f60f3808100f601fc03e80851c9e38ac1be813d0ff520ce244848b090a20cc64f884e9b7703dc7ca4839892e0cec8c147eb8b82170c3f548359b7620e423c88349b7711f4241885e8fb309843ec4dad840607fc7374cd385961bda1d8c085076121b66698e5a90973ee482948039b5a36ea3e1cdbf0f8636f40fe8dc08f8707fc1018ddc8f53200c436884b0f521f0a0a8c15104e148fe21583489bd30c048fd4ddba04246ca6dfcdbf1bb608246f44d5f834e357c7b8523d804e00941354acf8a6e2b3a91dc5bf0a52122c2c6504d8a4e413291cc48509122bda91bc485168548d62e5920ca46711fc2448af4837f17140df4b0188fe12145805231890a11fc5a74e3b8a760d0471d4263844a034c04940f584c603d4137522f890a163267dc36119f53f7e07e88c88b133f7c2c484d4a45b14b477e4d598192031c6ac4ced9a0615cc67650c3856e2be2364c04f0d920d2285bd0c3216e290a914c58904d94206840859f0b4248a44a750818b3e1684840522b82aa3232914c1a7145d275e07e8920882f14bc4eb40138606105c0095227811a089a912c3bb0695488e1e0873ea44312dc3d1521f81924672848c5272121487607e8bf6a43706a449c521981fa300a90bc26103ce0ab2880c1a71945403e2d691009e030ad478082e503ca403a90ac4891e5d484e07986909a4314fc69049d783523bf240ac9d71029484609e8684a41f011404c520b89fa24b445485011266482c906c1a71df9482e27e892d0a4e24c28d8c1c3236148260c587389dff168c2978efea40f0b2c05052058b42171c24785ea9b57126c6d552038bca17a4111520193ee069c4a351ffa2960c3c00651fd857a0994153470d880a1c32717c1551c5d38a60aa814b1c511eee1f287baa3f70574066864ea34708d40fc510b8b5a070c8d145f789363c1c37a910b0bed47e6305918908a947de244858c9c67052c0aa8e329cbb39747084e65829a399272ec14d1cb938be0a58e2ea3eb) (ReplayFast.packedGroup 6 0xba470c8e230d5a17d47d586e0839b387463f8c7b03de096c2b581cc83df15ac0c08db918fe31ec2b285731c4a38842b885eb0426059e0b38e12839b0bbc70b41cb86c219f20cec19d1c2215947e18e24833b36a42738c811c2615947128e1d030236e40b3c1671c4506060c086871c4106066818e1d0302386c021836f0f05060617f835d07ae033402b80df02560d447fe900100ea366a0b0ce1d1c220584707819d1c4a33046dc83770301058602b80cd07a6331471283ed1c3e388c03c830519fe05820cec3ed1c3e388c67f8079019a0f4c3978db90062057c821416182be3ef20acc12d2276046a0a0c23909f234f2094c2831c2d03b62768cd5001300248ee835881bf38740b081291c4a08e470882351c2608bc70a805501da383411d8e190546032c0ce807501be05640a0865520fe0f8c7114159802e058405481291c4a08e4708822f1c2a073411a8e130396385c0c281c70cca36e402a80cb033a03b4706807508a607bc31b907d07ba0f5c1a78e1f1c420edc78d815883df114c0b081291c4a08bc11d80ed046a383470c8e130546005c0548e15047238440e690871c2e06143328db9016e0094011900b0bde1ac40f781fb036e186426584e31c3e386c182837d06be00cc19241cd83b632746dc41cb82c204a471282391c2201540768e0d0476386411a8e13054608bc70a80cb033a02dc03a80df004a199c8168fcf200205041ee81cc825309dc0b081cb1c2a08ac708805501da38341148e13033a01d4718907d025203146dc427781da38340b081cb1c2a08b470c82291c260a8c1158e11030a067405b80df004a402c7e781ef0282145c0e6c4530c32387a0e5c1cb1c22385c07780230516341c0e841cb8396335470e41cb8196388c1f3819d00aa03b4706807520023ff48328f871c3a13b46ba8f0c833b03b41858e0c82c338740e58e2502c20074095819d017202ec0e68e1101da383403a84ed07ca056c0048d7882c338740b08e19039a38440e583091c49072e01280ed01de067400e812b017231fc63d81cd1c2213d413b80bb02c2386402a8e0d00ea388c0b1907f0be2072c62f8e1e8397058c22f91450bda12a20cec1611c320734708805501da383403a801d01560f4c0e582791c3a0c24712819d07da0bf4710430999aa385c3738e1484f338741848e21039a38440e58cef1c260f4c02a80ed1c1a01d413c8e2507da0bf67118e1f02c633fc17e427987a603b413c8e0c8617058c7114309839633bc70983d30156058470c81cd1c2203b4706801d033a387471282799c4613b40b18cf8839703348398e2082c303b470680df0046072c0b0865506120fb413c8e22861303b4706802502c2195406f80231c46317c13cce1f105a0a8c13c42779c460f7c3cc8e1e82c3072c13b80ed1c1a05840e68e1100aa01d483f83078a2a388a13bc01d025602ec06680b907d638820e5c0ed1c1a0734708801d025638940e580bb019a02e471083e91c3a388c70f845f04ed09e60fc8e1284ef319c36586a4839738940768e0d02c20734708805500ea31f46f48e3120ca40047c38ffd022238742768c970f6e0d6470d835b00220c24183830b039609e413b91851c2e14646dc874100be16c42dc893c9bd3139c71280ed1c1a058415981cd1c2201540778017004631fc63d859b097e07e47098185054637a435881fb1c6233e40db8e0f034a388c23785f5163537a603a900b1c6241f20e6c54b0399341e63d8c7f23d9073601181cc99ff0d8467f8db899df008c0fc479987da317a263c267098d0ede0ed91bc830338440c08e1d1e1a19bc816830107ca13b402a8c9706b2386c00580431c46057c80080bb00d50d4e1808c9682cf057c1b080cd07ca015c03b86530c6a059c1a984ed1c2231e470780311a0e01921a9c07707ca015c06683b682cf015c066864f06023a32095c12b1c3905660198e1a8257419c708815902ce383403a83531c4203347118055025636e41b08cee825737a409587989cb70d7436b4de986a638840b38e0d00ea05648338e1100aa0334711835b19dd1e66053806e8a2b0f8c70e43538a2a36e41ba80a706a51a1e72d8e168a2b14540b58e188a2b37a406281671c1a01d471190671c22076c8338e1100aa05642b187991c4a145434350c38ac6389285cc19903f1419e0598c7f18f6419c70b50879c26383c70a821d03fa251a64ecc9d00cd1c6e145871aa0e7032c6f446cb8be21b2a833c28b1ab53f0e2768e1c9d1b139c85c4d07845631e40e98d071c1d39062b18e209c630f9470e4e2f843a07f40ee894a848f07f41234cef87b233ba6f4c5731c2936a62b98e209b37050c7064d6580ee4002683c1d91c2e0a2c7084d0382be388a680c5651c4933fe1ae8e1b00860d6c3c1cc9d00d91cbe1eb8057019e02ac1f68e231c3e01e40af90011ffa47141ae8e1b193a3c72344ce1503ba033c640824703fa384a33ec0c900c917fe6628e1103161cbc7fe82bb09ce07442a5c28b1c2d0aee1b083e506ad092628b80770f0607f433e900b0bfe1a2483e854b0576092267dd07300d533e603b8e3099ab075c0ed8e0f1b7233141bf8e20998b33046dc8b6d1c2d330606781db0f770d843dd4cbf8766479a33fc67f1c2d32860968e168cff056c706812d22b504a60948e1c86a7327403741298e52386c06b807700aa)) (q (ReplayFast.packedGroup 6 0x19fe23d8810877714d4723434780920c3c1dd834685d70b9c17585ea83db07b47774237846e074a333c17502ee23e2332c4830642205232ac5ad2361194e2a785488c7b14dc12a833d22a518ee24285448bff12540df45f3897e220a2f8c4b7201d15ae2cf8d888ab30ad42a6c14b0c5d152e09b8b24821b168408645158c221254827413f855e184c09f44f581fa46aa278c4d319b60f72277c5270a5e2812274c4bd0a8213c2254c0fd169911d638f841288c316742cd426b81de09aa212d1a304391006298922e87ef01dc80d43eb809a48fa082c04d085604121eec26104e10f6e2198f5487a70af44fd43b7834e0e262b385bb0c06191c1b743838a5e06a43888f7d06df48a42694355969611044774351a41a25b219ec1b5037214dc36743259dbe3ae40eb8ecc861721848d94309890642f2183c4f923a90bf62ac845a85df169480f42bb8c160bd213cc3f5028d09de13b8279134d07fe04181ff1a3109e663a82770636265a13bcf3518e9092607e80f71239091e35f845484730ad415e8b3484630f7c1c141cb83960f5c6c5422f8a8a160426842298a5a14a461e4213855e14dc90241ef808a024a0e6cbc90a6229020c9c1a7032609ca0e3c1311c550716020806c836f14d4308849e821b1844086419d8a4e32c20c6c33d1cbd06062ed83d082a306340c085a5181e11cc0c689bd031a169460781b7033a14942d3818d153e060416982d110be0544297852d14722f0c303870b0eb63d7c56041b7831a1694607920d033b13f4606418d8302054435e41818b4a168c2bf857b182a30840c68c1b138e069c13686950c0613540c085031729064e66d84d4831b168c2d284fd184105460a885a30b4a308461284fd0b46306c2d189c70a4e15fc0d3904a83030c7c2178bee82a3153c0a841678a7a087411385e91f460f320b0c0f71e5d05661e883cd061e18620a8c5a5181e169458286f7056610bc5f4857f0afa12242db87430c5a1bac154814b084105260128f2682831004795413f84aa0bca095c2610a4e06a490b81e702a21eb2094c48901fa360421240ed8a6202142458f0e81bf14ec1cb407d8d26433a015c599052500461ec81650ca5002e1dd90ca8013032c8004007819a1c12000c007017606046dc805301be04ac00080db1c42002c7e083070012118470b82891c3238740ae83611eed002600883070016001c05d81811b72014c70b82891c32057432980771c2601f470881811b7200ac0ec8e0f000e000406d8e210176063470d919d0c7a17cc004402b80fa38440058fd1002209d423a8e13000e000405d81811b72339c3838e0e802300ac0088e10805738740058fc1000e000406d8e21030236e41b087b71a01004600380a918fe31ec6ad400b8dba0026003800101b638840c08db91c3a388c1b086ac8003387470a807d1c2206046dc81db000218d47e08fd10012002c01581c700220d52005c18101ba001a004c0010c6a01f470881811b720d84710802b0016388a000ce1500fa384471181811b72076c1f1815f000e02ec0c08db900a600240158e2106c2000203ec0df025632842a5811a80031b0c00081ca80170f8c7e08007017606046dc805306b2002c0af8652800f38746818006805713b4861400780fa00ac70880cb000e38941f280ec800f390403e802b1c2206046dc81db025633040b08e25000e384c03f82350171019602986c2800f00ac708818500ee0f5c0c08db906c201f40ed80cb00a61b0c1eb81811b720d8403e802b1c22076c09f81c50cde3f4431a83b7000e1c4a015c07d019606046dc802b047208c411b8e251c2638640948e2107b638741b080651c1e17fc0a084e70a9a17d47114141830236e403e80cb005608c470981291c4238741b080651c1e152c7bc412986e204a2032c03103ba019431d868d048d04a670e8129028232fc70f4141805608c470982391c4a04a41f282371c3201f406581811b72014c0a082491c1d05060c5886e825306046dc8e1b06be04a401582311c2601f411f854b1ef238bc707412989ee037c0958c7f18f6056470b402b825600ac7108fe51c3e3874711802b1c4201f42b18e2502be0c141ee8079019606046dc805320023ff41ac80cb030236e402987510c6a037c09584e718d6383c8f5854b08c100ae03e81811b72387409484e709f238940a0802b03ba383c38d8e168057032c0c08db9039600ac003803300621a6470d8e0f0d9a138c0c5868d212a06da0a0c1811b7218d47e082ba8253387403e823f030236e46358e0f006207740e5863b0d1a1a2203ec07d1c29039e0198363032501f62b981291c3a06740c08db902563884066836107ae052470f90971ffa1b7c03e8e1300fe13a4708856507ee38946198213031a0764707407d9c3a06740c08db91c42052470f90970d9a3e1c03e8e111eae039c09fc2750cfd01f670e819d030236e471081491c3e425c3638d71025204ac0a084e91c4a01f428b83891c1a039c09f87fa829304a4095808109d2384470e8f51030236e42b28e251c42084c0ec8e0f02ce08a46c141299c3a31fc63d81cd0bca17a40f785650ae63894710822f1c2213bc0a481290b35096e2138342845f06046dc821303b2383c1088166842706046dc80cd0f7505268ef8149044907be0ce85651c4a15cc710825b030236e41b083d31c2e) (q (ReplayFast.packedGroup 6 0x2c4c6628c13027a17748c7868f2042230a1eec5a909363db2043c08702df05dc1e740878f7605b42fb8433213a0f3c0fd8087088205cc49240878866021c57b8b0f01fa25d40b78505161905be25b8193063e142c56d4087810e11046584087827a104407e918f02de1a3c34b86f520421884313875708ca45a4386842307be0e8401b8087094e1c0431f43cf8bee11ac0b687bb055e17a42f3923109522b2c5a78b6116ba04f42198b4301fa0f745ad8509231e03f4208868f0d2e1bd431086270eae1c34211837901060c5c1e78cbe87bb12dc4c381a707ba1a54301850b09aa0c7c59544a98f760abc2fb846b09522d5c5a98ac908662d0407e86f316a2261425b81a707ba1a54301850b09aa0c7c59446f389521eec157846b0a0a2d5a254c46b0de60abc2548cff16951bce157846b095210cc0ba835489530abc3dd846b08321bcc08e844109522b42379c7c70de6191c07e90610ef11f1e07e86a08f5b1f1c35046638a0a34fa0acc5e90bce0562314c62d0bf60aa42c586628bef0abc23585010f5a2b443dd8b57027a05b45b090bf11fa2dbc47782af15a2170c3cd858f0ea618a42fb84670a2e2daa47ec2af08d614043d68ad10f762d5c09e82610b8605b485f88ef0ea6408469182a891df2dac29384fd16cd1eb63d6816d08d61eec280891d0bba41843479021118604f40bb8c12918746cc8b481770566115461b47ad82da11ac28080fd01ee05dc660446b8f5a11ac34847ad91860abc0b687ad19f62b2a461c16d08d61eb43dd8b01199e2bda3d6c1770f5a1eec0b68b0108d60abc67747ad855e05dc21a877982ea23523bac1670aed15366ee8ae488d711ac07982af0bd217542a687750f5a0e4c21a916506821de447780f711851de607b877891df44e43de886f822e1fca3d6c2af0a9a03dc07e88ef08d61eb23bac0fd0a9a0abc3ba843521660abc2a685e901e610d41c9831702da1eec918909101ee23e23bac2af0a9a2d143ba852716911dd690689828a9b05dc3ba84350a9a05b43dd886f01fa04f45f2486f81fa15340b68775086a21bc1598c0f0bba11545fc486fa36621867cc86a68eeb05dc2a6816d0f76177407b8925027a303c49a920b125e3e0c3a1862d21c246ca2a6c16d0eea10d42a6883f81ee237a2a6c2af02ee153240dc0f711ad1dd607e877488d703f4157846b0a9a05b407b881b02ee237a40dc43508d61dd60b682af10c21532374c4bd201d153607e80f7158e10d446a446b855e05b437485dd0f76153415982bd0eea11542354775886a11548ed46e9856a1536684862d0a991b0621781068cf346dc52f416d887605b2254c35516ae1b041d144a181fa2992235cb59169a12a41d143ef9e8e4892185c0f7164105c607e83a282db05c40b68439085e1eec0b9830b13ae03f44378c0f027a245a185c30b124213fc46d430b8912333c49488e70d42098409e86e92042458a0b8c16d085e10e43dd85dd02e2122407e8ccf07de115415981731252239c350813d06150fbe0b9894282e305c415986f702e6248a0b8c173122e248446d8923027a46cc3538f530e8a05c483043a39b021a820b8cf83037609220b6c42f08721eec157816d085e17740b89083168223bc5a68ac701ee060e22a8261027a4184159818282e310bc21c85dd16ae2d2c4eb8b6f15a21a8422a813d0dd20acc6ed416d855e07ec2de83ef16ae2d2c4eb8ad1103623ec23d813d082219e441f86e90de605b40b886f50c72191c23484650e1a0f741ef83a31c590fbe2f685bd0b4623f4478877511de235423d813d082203f4210883f0dd21bcc78386f50c72191c234846508d61c341ee84a1074600d405fc0bf07dd23f607b88fd1baa172c677cccf158d23f647e8cef091223bc5638b4b01ee13fa677c5bd0a8a3d4c64a8cf891fb2d3467788fd091236ea69ec7331649275e07b89d69a0f170c6174d0381ee190a680c0f70d2133fe21a817511f533e667c8ad099f710d40b988de99f31b048304cef964e302c2e18c9a95d712145754ce7890a2c4a66ad20d12fd021e05f8086998b05cc660cbf7086a24ca65fcb3906362caa48cc8ef02ee2462658c173123132867278f4f0285327613081a70d7d326e24480fd1935325e244923698ff2fc42938bf498fb246c293891e818303041f74c7b863e04a263acd61230a187c1e84c678b5e1432619d083171130965a38541169130568418bc0966f420c59b4c0f9ed245a25afd08313651f9e3f38bfe964303f44774a719da62d7a498d08314e124760bb8b1290df03f407b88da90c305dc57b482d81fa2bea40cd1af164920568db8af8902305dc57547d5967e05dc5e846678cce2d7c0b989308f7717a43c147ad822a29c23ccccdd16b51e0e399842c8ea3420c5ff472f985605dc5b3471fa1062e9238dd08317f51c4e09b842c89d31ccc8e144138b26165c85c427984f2104a078c0f1028d0fd62d484e886270c4c3cc438d871a0fd2106c52b04191c3624487d48427184c109470787ae396a382c0d719f51b9e24b91088dc314d4386413984aa04e2344c5370d110dce24783f4838f0dcc0e346cd81aa488a365c537229d1b1e1ae8f1e849b0abc12646c38a6e45ba35fc52720951ac62968f308d5b122440c46a589122c8234cc52f0f591a362e3859a8d130abc8a946878a4e3f3220fc47b083d) (ReplayFast.packedGroup 6 0x46d4487427d82e233f45c4423982e208e413e8a73166a10bc7b88ac30e861d04316895f0c5e04f4594cb2902ee2e2a59ac171166a37747084e198a4e2ec26eec4471bb929ce537817302ee23142238a7e8c6314b48e4427d82e208e4539827d1c322b0c132863095872b0c0bb8ada9c332cd4708c177173d09f653981710876169c11c8ddd1ee21d0434d8e1104ca09f2708cac302e6235a6eecb3502e6243a539c171150e2a045308a6f14f6168c2448d1102ee14b45398a7e9a470af47b887430c5a328c82d86d1033e2e5c5064d0d8a4e46825cbc1e5027115360b88a87150215345304a738a2a29e24afc2bd20423864317471f8c2a0bea2a6d10112bd08e62a68a6f0a9a08e4561454d8a9a0ad46ee8a868e1f088c0c888fc86a306640fb417182e210cc1a88e1a8a1309647af4351972e0d446f4870f172e0d442e281710c0e0abc6c4899286a31c3c53983511c222e5c38781711a1a348c28484850e3e36a453e89db091e197a284cb8b0a1229fa691cda914c237146174d0d82e216846d48213237e29f423b8c2e8a13386428443518e1e0d44539c2cb1a850d461a88b971b52388409e847f1a1a1d4c810862f056611cc8248da914e6284a284c265141e06a42848d230d0934366d48d0d13b51426507850917313886387835102e216848df8477027a36a43a990211c3f46cc70ec2b3222d0d461a88b969bb7097c1774b97972e38746ed8a109c3b17140b886070e1e2e5c29282af0db22ddc2948ba2972f1c3c6d48e11172e12143eb8c2f15011c3e3878e1b974a181c0b885c51c22386c292852f0a5a285c70f8b7c9c372b8c6d48b9d090a16ec3238da113391c3e387843502e12e3609e8b8c8e1f1c3c30381710b8a241c70d88b50a6e387429688ff1c3f021c36c4e1da41a228270dc417120d1c3e7088da90e1e2e945ce8ae3090a03dc1308f2f1a03149c5d7470f82e6340456146018e1e18048824e19826e470a70bc48514fd37162428ada96eb11fc56c43a1891612145ba439b874237141cf839b1ca9371677483a91cad370e6e2839b0752370a1d0ce591de20e847754e159eea36da709ca6120b627b2708c42f02e1350e239850c99b709645c0c70b23f12dc6069809695ab336c26a48c38a7e1e9e159846e8e3f36a461746f38b1a15143a18f530f4d1186297846089030c8447f44618352230a0b8c17109021c2c2ce86070b8a2b54248845b1f8e06ec38f838706260e44230802508820a343794ad58f0605c238fc169194112060b884810afb12443c14481890215f45c08b710a5a2e1c2458cbd0e86350a2bec48915aa1c7c0dd8da9132615143a2857d1b5a42445d7457d9f062de42be8b9895ab34f40b849938a5a149c5bd44d38a7a3cda240cadd132605c47088ad50a022b7c25b85c50922441c56b843915b61204269852f010e27b2269cda90ace180c26981a712d9384656b84870a5a36a41db896c975314f43594b7f8e862dce7be91b693272b8c8418ad68afb121c19086650af615f438b8f1682e32dcc3eb81711702264453d904d170905c64c98b730fae05c45d4499396fe2b5a0b8c17114fa264c8268b9097532e3479c83a296ff2dfc5b98da915ba2b644b6850108222b7c5d487d714c12ea60d384b704be41b47924b7396e62b5c5c082611322069c35f8b8496e72dfc6d48b73213a2ea47088b8d1326069c66485271721384670887d9088223aa708c17702e611044824ba995ba25b40d38fed15c12dfe5d48b7e9a873e0c7084b7f96fe11fc5c38b811b522e14293908d1c212ea65d4871f1a86420c5c94d4388f6326c2938d429c1f07e48d182331eb9326e6d48c9a9bd314bc2938a149bb714ac5d14b7396e6373e24a84052335350e7fc8bae9753420c5714b7397522dcc56a8b7116ee2dec4c7852708f636a42a28f531b412ea67098ba916fe2e045c2837d08fa383c8644ba99c26350c5d48ddb17212ea6190852d090e37a46e785011751350e0dd8b8d090e2e845d184bd21920df42948da91a85384e0dd850c9c2306ec5c14e0f8a7e3f72706c37d16a537a6190837d21ea2d4a6edc321090e4242154c2b30551373e6d492209b730abc17d4dad970e44645d24da98b8616fc5704d9b8a6a3caa191c2ff064516d62bc85830b69362e0cf8da49b1314d436c4d838b4e46d26c0c0fb1ba935e675784ad1d5935d66fc84ad1bed35c673a8dcf03b239ba684c48f072533fe2948fe699f717048cc4cf98a7a089a332c52d0cc933be75584ed1d61331630884090aed3306387871920421914323812a92cf16942d38966997f45dc2864cb19ffe09bc2c2858b1e79303e30d900e96b30b4c7e54b539a5e2c8658e851a90db2c844364b51829a052c0004b2b810e087a3cdc13d0f352c860aa814b1c4d29960428000930f07f471f4985810e089a0c5c041130a01ac0548c6b0316429a4c2c0410316141c0dc41418a7a050249ac0410371248e7a69225072d24761e2873e91fb011c0dc48ef881a15da461c48901fa38da26ac4b7034e135236cc5a10db11eee7828f091f7d1de6303845a8e0336b400046f382d6046a017c02f018a047c03045f79ffe09ba284c1a905dd12a61e68f21078d11ae2358bd70a62293a235c52f0a5a289a1e7d111149e14ac61d416f834e41bc6d0416d833e414a043c16d08d61eec04383cf02de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27fc8138fe70a523c143a085a709fa420c12f869b118e09fa4ffc4350075133652f85a7099a16fc81388a31fcd133678287430c5a3df42df84cd21523d9c617855913fd297e85585bf0b4e00ec7f38529086a2cda4ffc52713df14a457644a5940e12943ac48f98a5227ba469c5e9072520d6449883491a311fc60648cfa4761d0a464ca37219e26ea463cbbb03862682461c03d0e52089a451d0832141227e18b8d08913746dc4ff47bba36e2d123d3c5bf1e5919ee37b8c08856b0c5c84841a18a5614a445b40138b4e16cc3a18f7d1ece369401c87410d36097c8eb87250b7e149c25c8a07189206848fb8c2f0e7603d423f8012807700ec15a88d302e629d215ac03b1b0623e445785a70b621d0434d87431efa239415a80e28c8726a467d89c288372fec4db829f834e40f201dc03b083616dc3a18f7d2476231c14f88cf2106232424b833b09fa3dd44688faf04c2230214fc29f1135106e0b9803b01ee1a4452f429f8972149c0d38f1281c7169c81e8f7b03ae439a01dc03b0cf60a7c07185a70b621d0c7be8f670836433c217864088373df47b380f319b246dc91d88a51382228a14fc0e30b5e0a7c20d85a70b621d2430d87431efa3d9c27e87a7085e092425e900f0f7614fc66c86bd0c851e9e7be842f19b246dc452441b8b4e16c43a18f7d0a661e9c043841a8f4f0c2c7b340e38b5e114427e80e31f72169c2d887490c36384c25e87bb0386403c8ed88c31949038e2d385b10e863df42df8f6701e6270466c80e30a5223b233dc5070075144e294894c88af3e248ea857685cb08fc2b287a705c9106e249810d08ae106a275c5370152095c209821e89cb1d6c10f403b8b4e16c43a18f7d0076139469f8f6689cb10bc3cc445786da017201dc03b08ad13362d385b10e861c4469785271efa16fc2664459890a341201dc5a70b621d0c3888db51a5e1c9429387410d3618b47be85bf1fce4104181803a88af169c2d887431efa1c4422c84571b69116666c88f488af069c7b380f7113d106e086805d0726110c69c43038a4e3c143a085bf0b4e097c20d8fe681c7349c479403b8076281c25c85bf0b4e097c7b381a11b6e475c18180e309d6139433d851308ae11643ac91b9202d3cc6295852913b93cb6295922e899b30bc23b84cc9c2b40ac4fc44cd9b4a0c5c2668e148f333f5c3cc4d9b852a481a284c5350a1123be30888ee9a4705a47d24cdd880a366a1c6c49107192e9e0b88ba6999318246914cc78b7e331a365c0531f391ac615786ca83970d840e5419d8b7e06720ffc23f03fd001e0af800689a3170c66444bb890e1ac218cc31909761342538c6670a4e3f5c66e8a709e5703dc4674f278a6e0432792c01b011e01347e945b59a0a16d487540eb86e60e4405a80eb23852e3618f831d1221146605a8b8c883712e4624841b0a313c861e58d049527122423f8a9293c712144f14f1f88fe122c5e34f1b829619fa78bc48b17b13c3e2ec85dd043d1eee2a087ba9c7f122c71f4f0d81fa32d43ce4f0981e634225dac47f17693c0e24490149dd3122c5464ab18b4e16945584e11855e14dc70881389cbb12147fc8b4c9c5338a472e4edf8b8616fc4bd4ba389122e8a545c48509162a2a5e0c48909162f024d2c48b090a26925b2cb6513ca149c4f34b658a5614bc55944ef89de42145b24c3d8a5630f2769cf11145e14ac5fd4ecd8912122c5444e1b8912386a75cc52b13513ac62458b3a9d5f12142448bf08bef097c07e83210bed3a3624480fd20f539d68c491449cdf04f41564b7b827a3912504cb7b141214a450a4b7b8a5614c45bd4e5b8a7a1b62652cca521cd395e06a82229cab16847964e4f8d9a04cc1c94e4781aa4092720c435053938fe23f8bc49c6347f458b4e2f820e0002716c52b22d938ae24682789c4f384410f4e258b4e097c07d90689c47170c2df89f89c33034c0f74d4999023862168c2d10aae11ba28fc1e7242e352428f4e218a7634ea70dc48b13411fb63f68fe69c33073c115821e94af169452b47ed9e061fb2709c17302ee24ba708d0250445377689c87bc87fb101c1fe80b89a470b4c22a4d018a520df481d4bdb8a5a149c5ed4cb9891a17aa5d1c48b177118be2e1862e973f450c4df4b8d9a12478c8e14b778e660e1a31ec2af0c79264e5bb8993174523f610f88fd04452e2e0518fba96ef264c2948b769667045c08147098b4611e424d870894e70acc8a548198b86343a35cd0530d72262a3a9c5bd0b7e30f2317c5bf162d153616480b884fb1a6c873423982e236a411c8bb3174a2a14571854d0c5e2e74242827d0c522e4c109895f142e14bc3a94629857a461c24d813d0c521d9213ec239150a2b8c5c38265174a36a413e462f95c605c45d98ba5085e2e1c3178b93236e1a3c81088188c5f09942d58da9027a104434086a70cc212e45d7447b88f6104488790608a9b08e4599854d02ee2e722a6c23916662a140b9890d15c609942238ba51b522e1c13ecd010f3908e611c854d04fa18bc5394b35855e3622317cf710e861d043168b35057a18bc4af813d1a462e3259acb3515b92dd670e9186966b2cd41098e12966b2dd47f08ae095873df48c74a7384fa153453982bd197129ce2a6827d1ee21d0c7be91b715ad09f62a685a702e236a45d3827d14e62e7c2428e191fcd29ce0b885a7088e) (ReplayFast.packedGroup 6 0x16dc3a18f7d18ba13f445e8a2313ba16947038435116d22f601c85b70e863df462e852913ce16dc01c87431efa31742948d83086a22f262ec531219e298e8a18a6281c3068c8678a8b21d900e6009842f09fa259c30989a50b661d0c7be8eb91fce1614834826d086a00e2030cd09138500e601c85c3085e269400982e10b5e0a747d58d4718ba031c0708d3323be344c6dd80609d7310d479645139d72144c4ac4eb98b92100475c4953a292254a796cf2d1b063cc44b44cd78346335a7d7c53b044d3eae8c28d3911a60bea075c14901d53e7687b8bc30b193e1e7a98cd8916f03dc45b4f778bd2089a7b6cda9074234127b4c1a31b49276e8db89da9ec7122c81941ef84c607bc05481f89973184465c4f5f8e5245c47c84625812e44bc3124bc79c662f1c8788e99143a14a451f4f57a1b634120d0c1a111793d3e6408d7c9e93185465c4f3d8a5a14bc4ee4f358a5a14bc4a64ebf95da14c44fb4e158b4616f47b88fe70e862554687852d129923e670a902b11f125564aa8531134d2bae75f8ea6948f122c5754791948e149c521478f8f1e1e42796c1a1115d3c4e072861f07913c166828f0382ee2f3a780c4911dcd34862b28d209df3007c01084c89c8f391c9014ef792520df448a4ef5915605d44e44ee78b8a3d8a690c56301ba2082300c6011b6923360e188cc98e3079c6388d21198d19964b889750cca25ba75dd00d238d06662e281991c1d156e30582cd0ab5093e29b80a9049e08cc7138223078615da75bc48b08fe2f22757c0f313813a2e15d82cf0e164452744c47f091226ba312cb710c4a15da743c0b502852f1e87885310a563a645e348d1890a2342688cd1113e939b65fb832117a139962428c349cbb12246034c91831632440344e4d814a01a2715c48b17b9026e04d91e11c5536b65eb8dac90af215c61f4dbd911e1ffc3e088491b7a21aa35aca592122293a0b4cfa502d21152048cfd3008a1ad404883c701563eda3e4ce330b4a1f22719cfe70b622d8e781848916c61d0a714c7011cd9324689f8292945328a46484b3789122cda702c48908fe28aa701d12f11dd32465ec853114a124ce24289328a332ebc5be837d172512064808481120d026e865851901352ed68988b2694cf301c5da8afc883b159c5338c910c061072642cc850a5a14bc50d426384c6087a5ebce0317ae2ff2642ca2f0a622ee23d7c48908fe2fb2238cc8508e21eba5ebc31b063e2f5a701c31d063e2efa700c7c103ce1ffa6ffc17502e62d826fec93302ee23ea65cc5c719712f0e23f8485178523ce478849b11e523de70988f69bcb0e3424887ef0051378e2998396904f020403d839b104d3786271850c9bbb0d7c75b44c5898a13ea481c903121e126c4824dd982b647a2436c86d1b392b066ec8ac106be0d8c77c4dd99dee37f41b08ef49b97200c6ce835f1b2f38cc73280009b27365c744835f1d1508666c98dd8835b06b410c8e869b9337240eb8dca9b6f00941a44daf8e1635426c7d019054933ee29984c3072d21b643681d91c512b066ff835d1c0120a64148de6905f124c69d48299d860d8476347e19c063b9c70243b5876a45ea1dfc3bf06851eae41788270fc21eac6de88288d173a7c72482031d75092e1668ac080c3031c0ed824b0d160182671cedb1db20d7c6f74ca59bc637941ae8de096432c846da4b7f86560bc41ae82f883db07b45bf8daf1bed1b6629c86d8992f03640374c0f8b320c52600c1e7198d2eee02f8276976b079c51a4b7f9b1e0d746f94145827a05125b9c7f31bb92d8e91d8bb4966f11fc5f74a45891611fc50e49ff891611fc57449319992123435e847507da0e4459280250285146e38887251a5e43e428d48c7891211fc5f3489f871a44e201dd16902964182009c013087600ea44dc5070079040623f8a9e81ff20e44e0888301fe04043f9401393fe004c44d90831529226e00989ff02ee24c233dc2611fe119e62df8d04899b149c2948a8c883703f4519422fa36e26da0dfc5b30e861d14388822e81c712340df40138b4e13342d987410d361d0c7be801304be19e444d841b236e13f44db8c0101c63d24159867a8837169c2d987431efa46dc20d489b885e19e626680130b4e16cc3a18f7d13fe46dc0bb8bf4899b004c01d9083086a2d22211c587084509f6079889e802709f401d8013086a133421d86790b4e16cc3a0869b09fa05dc4fa8a452216254a33cc5a70b661d0c31685bf0a56393491c8c2e899b00ec266827d0b4e16cc3a18b73086a021c29a81770876169c2d9874d0c961d0c316867915ed1eee03f807b0449004e01d843b002519e66c58f00802700ec13e85a70b661d0c7be8435002646dc2df8c2f02ee31fa009c0131d5d09f601d827d086a10ec64b85bf0b4e16c43a18f7d1b4e226a13ec03b08761eec01d84350b4e19e413e8b630b661d047838b7f16822d0c59b8daa84fb10d42d384fd04fa400c2d38b47130616cc25e88c684fb14fc23782b319fa169c5a389830b66070c13e87408cf31eec04384cd09223a1401d85a7086a16cc3a187411efa3c1c5b18bbb0bf2333433c9124977746dc59b4b639cba2d8a59bcb4d09fa30923ddc03b087627fc64b85bf0b4e16cc7f387430a4e3df43dd4a75897a150480744cd807610ec2664a5f8a6e338a463cc0f0e9113362d384cd0b7e)) (q (ReplayFast.packedGroup 6 0x32120d0c1ed104d0486146868c820b13f401540898b4a32b201cc04503dd00ae0158089085e041421a84e9007216dc7ce8742807316dc46786668057022421a842f020a00e4090802b011210bc2db86070e9a192c292859f1e06021c1728199043d048659c817511d900e6294866680570224082842f086a476c01c80890a0e10d40d084c30a660414289808704c635247b8874b0ca210bc2d782a100b600ac15986751f02048433385411c2504868c088f301ee048402f8fb884c7021c2ca85330682098c03f85e7822e03c2289c039020a3dc43a181a1011210bc289871f0e7e10d402d85e68e3f20d438f473f868221ba2f3c5e70e3e172c7ce471f8b7a3c122f3c5bd09163c12289cf710e8642ac64a8b3d140a48ec4fe41a180720224283842f0a6604142d7839706820cc428987bd04ce44e441a84350542179c0d045138b9e1e6c21a913487df2bec2948ae68113144c04380390a76167c04483ef0c0e2d643858e850932330c272c19909c9022628980871d4214ec01c83ef05a22d6435e81f90d86098c03d808887df144c75083ef0b5e041415080390bcf021c29d86c30e6a017438f80df0bce1a2a38fc0871a9200ac0b584a320b2087a044c08910411a2e2cf859a8bcf13ac39f45138a2614cc2cf81050bce0bd42dac5b716c616d22f3c2b119710bd62e582f48a27144c81385e68cbb12641588e848bcf34142e185bf105a3e522dac5b51a0a03f48754513a04e0bd67fc90f085db141c22842eb8a8212f460041058a0e003a078c34106622dca007c4fd001e095400780390a261974007825900de14cc078859f05da068423b805d05d604120d0c1a11e41041632e800f007203c430982ed04b201bc1288b710bce0bd41a083310baa17a408287831f42045c5b9801f0f1e073c43641a1a1b6168c0d042ed8c2614cc2cf82e905da481471c90d1001a17ac23b868b0b463d5a345cfe7034319cc0d0465d886a03c6007825507de16bc2288039001e03c434583ef020e2dc42cf85331d4209641288397039e01bc2ca84c100560bac399848d0cb9179e17a85e7072e4764015468b8b5e00e414a845101e200e46f1800f0b3e1ccc26084c3052a041c1768b710a66096465c806f0cbb045c38f40f18b5e03c41f784508a2715942a443ef822a00e20d0c7a9034103c60788f4721de0fbc007825904a23e440e785130bd215cc75145138a66185418b8b710072167c17a8cb90596051c2e68513178210ec32e40f19e8e43bc1f78317001e00e414a82e905da461430a8b710072167c2998cb91c7209440a385cd001a073c2898ad308ee334c32e40b7a1de33ea007c4fd001d016e0758d08801f00e400782af00b6182c16582f680b714ec15782270d62006467d80930d9a4542007c039016e481c01c80f1016e184c3d588bd0a663eac17d85e90f06028402d862505c209d44ee88331a321f0c4698cfb228e1a2c0078ce291a73e8408288b88f5710d407840b780721f5c45e8039052a184c3d580f112a62564469405b83ea016c05480b691a720cc1e5803912c2234c07985b70e863df43d48d0520c22c024eeca091ed920ce41985a314ad25862ea84db050a1ef24acc5e90baa167c075827911a6136c89649538c260bdc1448038917b10bc0784833879629140d08fe68f5714cc8038e90834323e48c681a08f5323e42958531228626a2078c5af007203c489540b7816e103c794479b9f163d7a319d083132103c629980f10c2a0e5c2618633055e4532319c039022e00e408a86328e3f01440148dcb0f5518ce69e80f1007218546698107072e130426186251c0601bc0288029106611c464a87a885070a5438f40f18a6600e46698e030e7e1a2426d803919a614cc69e83ef1e8e185431280f1028e22e2078c03919a614cc30a86250b3e34f48688e3907de0c5c14a91850c66166c14180f10a262f0432ec79b0b4a16c43a186eb0cb91e6e1248ccf1809197643691408a27168c7b887430dd62f1a15dc79b138d09fe07b88d881c30b2c15d4039807213f413f90e901c23b345448a9b0b7e33fa070c01301c200e475086b081c313f401c827f21d2144c24585b10e8643c43a280e08a2726847b48a1a876329e42948a8284ff00e467e8ecd1ff103862a28cbd0b7e2bea01cc5070071018606b82268073018400980390b5e1a2409c8255007a477c7208d7c80c313f44b385b30e860ec4009803904be445c1598caa8073038401c89dd0b6e1d0c91d89e68073169c2d8874301c2004c01c85330c2622f450e84831c4630ba01cc0e100c200e42178bcf141213f42d385b104be1d0434d85131446070c13f451389fa3e242d385b10e863df47b38b7107e614a452981c302aa287a070c0611ed210bc2db80e10e8614c47be8a6280c313f44b385b10e8601844a6923b12b1018627e89670b621d0c03083b192c248ec4b44061885e13f44b385b10e86144c7be8f6701e619744d28d051eda17042e185bf00c20c5c4a9896f07e60ec24a9c5c312e9144e2898952943f15cc72548b78b661d0c7be90cf21ae2a2c2c28fe68073004c2998613116e00e42db8743117a287c50ec485197a11647a085c1240a287250fc8b7007222f424188b70072388c68248bd89fa10bc50f88bd0916344201cc8b7007210bc07048bd8b4a169c55540e18b6e3dfc07048b78072) (q (ReplayFast.packedGroup 6 0x2afc12f90c7231610d44a041458b6e1d0c3ac81bf1efa051414f822e8eb3105c4f390d31b491c7e8418a328af33dc43a187110f2236d40cf85270e3e0abc0df853d0e4a1d242d7825502721a243d18d0d03ca14fc3ac909f06f20f0c2bc86f91c9e0a722bccf710e8616f42bc827900461ac23d1c2af0a7a0954202879a8f2306fc38f8f710e8618b47be81451b4a0a7c0cf813903ca47f44bd41458c260abc8418a9b0426396c535814515451c7e38d87a309961c7c77f8679192a149c5b28791147e0af476a47a38e363dc43a18f7d0e8216f438f8eff0f4647dc2c689e312be121451647a389962d948db895f1e211c7e7b887430b7a3bfc4fc89f50a4e48ba38dc515037d1426202850882031214080467988fe121451c45f19e361a822bcd09d0b1906fe0df80eb033e3bf42938da5151d139629f85f0837f03ac0cf922c81d703ac08281bf17aa16fc38d8bd90af219e45e69083177220f422c85a10a4a1394512471b821a04140df80eb167604147b88aed094b1d0c7be862d007503ae0df810501d6129421790a91f2a03dc38d85bf086a24da38dc0eb094a10bc08281bf21523412252c4a501d606fc0828529085e05dc6144679885e03ae0df8105174603ac33c871a81d706fc08280ea894b129421a8105021a06fc47a80f70d222b32252c10d020a06fc75884a48b6b021c15844a59ff22d1213ec379094900e601c916e837f1c7c3d485b50f5648340df85c3134a34120dfca470f4606fc13e8f948f5716d42d0871f0af2041429285270f5628944228be109cb181c0438b590e1613923d5c7a90b6a1c7c0868f710e8618b47be85a30f5600ec130918b086a23b23d5c81115891ea621785b48f4727fc68285c115d116d638f85b5204e1e8a3c7c5bf0a4e34122dac5790f1e1ea42e58bc1126216d23d4c71f0f471e8c9068f9501fa26823d1c5271ff22ef23c7c71f0f1e172c413478f9ee21d0c3758f7d192a149c5de84cf81fa09cc26788648e3f122c296920d037e0c843c7871f037e0c5c7ca80f31a12483468285c112e51e3e4b8871f8b863412379d0d11a0915ee273850c8af3043400941bf837e15ec2bc87a28bef122c29685f68ccf24b466c8aa887e30fc48e64665992a340c7ca46439226246c18d890689032e34240451f81fa3e52284c615232d121e3098508882714ac28f42bba0723282146c5bf1a0107ae2ed8c8e83370954708410d83d604340cd81ef8596445a0cdc10d03d604e434485af020a07bc15d89a503360794146853f0a9e067476f8967190e26a215dc10d03d604e40f2819b034e0aec29f854f0c0248342968bdb1bb62a3a15dc2bb0219066e2d7810d03d604e408281ef0576155c2a791a308262ac40cd81050c5e42a47f380eb0b423f6a15dc689051b1f4484f80d5170107be0f7854f0df20a74226850c83df1f4412a8537213e23bc1ff84092312350a0f5c10d020a07ac14681ef0ca6289424389a51dbe105c8468956851b07bc0f5810505760a344d2864285770aec9064643882e251c68389448577199c67b8f3c83d7043408281ef03d6194c15d81151de90aee8548a250c5e3f9c2dd857f0b4a191c86b8a4a83d704140f790a903d60a344bb8d0712c907ae08290a903d6169c54689e523ea29a429884d083d7041451290a91fce22dc0f541ef821a06ec08285af086e14320f5c5c313ed07060e081ea821b04340f7427f98921d0c3a08317234d0436217827f021a190a13fc10d020a2f641148f17085e1d4c3798bfe83df04345e9827f03de04e40f28643042619942968cd5241a0aea332c9ad15e62f2c0d38b7a8c87305438f8631a10626ea13fc10d03de041409c81e51636420c5ff8213183604f4430875c821b04347b887430c5a07bc082813903ca18c43c7864304261eac2968665220209fc6af46439066190a3c7c7a904263dc43a1862d1efa1e3c830875d01ee41c23c7c8e102ea2c32318c10d0c621e3c3d5cc95241a26923c7c63103de04e40f2810d1ee21d0c31685270a5a190c109866522022bba332c96f1f8a268a321cf710e863df42d188cf0c86463c3324643834e1ab2318c1ef0d121cd409c81e504aa04347b887430c5a04148548c9520f203ac109863115da3f145e246318a5218c44e682951af903ae451871a8137124c22180eb0136016a086cf710e863df40f782af0a6e1a2439a843b0f56190c45e810d04261e3c8f4896f027a268a45ec5a3117a233c07d8d811faa069c4b748cf95ce44044d048bd91b2463c48846438f5607bc7b887450e8614b441982130f1e48ec32148338a5a209e9068e1b19291eae0f7868908761cd429b82af020a1ea408682130f1e47a44bb813d137d1ea65d18d3f09fe23848458af88f37427c29f8d0c8f1f0abc29b825502721a2408690790e6a363c16c473f9b56411c38446318a5238c455941ef820a07bc3188a29082e48344ae463183de0414318471f8a5a4832318ceff0c622534243ca25241907be08281ef14a227440d18a291e2e43b20f7c10503de3dc43a18f7d0b7a121c3c7842f0e3d07be39f8a2103de47223c7c28d22863afa243c4871ee21d0c7be85a30b7a2e8c7f38c850346339239fc42f148610d47b94487934e26cc2438e148e3f42a42c64667853e3cf2328cd3f03521902289c23b05bd0a3679a895484c748f46aa41efa106) (ReplayFast.packedGroup 6 0xa7c29d82af02fa2ae40428c03240a307c09e8e1f0d4e3d4c66c82e6810b05f455c8251053e14ec2cf8f37055e07d413280fd236e1a5434786970c2e408431080bf183e038c2488c3117ba021409b8c410a0e0e1c2948bab06f20c6c7fb40bf82fa2ae4128829f236e1a5c310868f20421bd407e853b0b3e0abc0fa826503f6221409e841108f602143ab846502ae057c1ef80be853f30e4620829f107a149c25c921909e10a7e61c82510426307c09e8e1f02fa2ae43538f53053e274a128c2c904a230c40ba82e7886a24f2164ca55188214ac2df8251186205f490c8ab9090a37aa156c62708450aa62178c0284a310ec1288c1f02fa2ae449e80f719b21a5c313842f0d42300a128ca5518822c7c0f3817d1572097c592813708760ab449e8f870d4d06f6298854482fb2c7c0be8bdd037a29542988e2b0b861a4c0de8a55163e098452141bd837a0a5437c41bd963e09840be8e2b17ba24f407b90610d1e1a5c8108621010a04dc09e8c1f164a05d46184085855202120bfc47f09a105f60be89d30bd22c7c620825114aa079c0de817f0346450c72286950d1e04f430e90210826307a0becb1f1882094452a81bd02fe274c309817d03ce068c4f18e45097204f461c8c1f0b8e127a0bec25114aa06f46208c31148a184c58f82f313a608fc0be4251837a445a0fac48508fe30c47a48c1e82ff310429f817f14aa04fc84f8405148a30c20bfcb1f0a56079c0bf81a313a505fe2688e4520a6054c0bf41bd858e0b2416581bd18822c7c444853507fa094452a81e703ea121c79482e905ce34c469a87310922307c7d28d1483eb2c7c6208a5503ce310c897914507da12a40fa8491092a307c7d28c3109363a5a128c2c911120b1c1fe82b3163e091409c909f0172067c1f6868503eb04dc09e8747183d06f66208b1f111207940fa82b305920b1c0de86d107fa1a9c354909f1ea6187429f9061220a03cc90c89c1187107d629a861303ea094411a8f29080a30c452282f3027e17542f18350948b0a540ba893c83eb445c0fa408582ae021488b8a549487435c4e940bf806e02fa519c59f072e17442cd4a299a7e05144eb4a238a0a05c2510c0fd1539287e5f68bc906362e4a50ec47b12f9286e4d581a3144d00060008e28940b00648f743578dae0d5c77684ed1d81273e86089cf0346293a501cc3d14a127f627e912e9013202438649e7833e328a4f2c6eb1efa47dc267c489099d278e295916a8cab0af432a42418a56079c6a09060841b09040bec1a3041a05f48a149dd802a39324d4c529206920ee7e585050a0e13f41bc89a9020a2ecc5be8bab09162b8c5d78529107640d24e6c6470c9200ea4d4c4e3033e141c7e5850509fa0de44e68adf15c63e0c3a18f7d04e603cc07e881b15ae342422389a8939b067c7e5850709fa2734283850516fa122c0cf84d10a522eba4e6cca3175a40744d6d05315c926a67be85fb04da414c2c58adb15b2118c57249a7836206bc01449a58b7a340c65a418f831e166a1e9c3d313d109ae4588cad1139063e0c7826a8bb30dfc1c0857683af075c72941818bb206024c4c9491312068c50149a382ea42da4d0c11d1c2605d45ae42478c0a091c7e34561809e01248b7455f8ac2157a4b3c55109f5258660f8aa5038627124aecad51b41146e2028611092a14d428d8576893f167c24f4959917e079c473456d810e15b4113424782d6091a4abc0d901a20f224a9c53712a5255600b8db692a70394030806e8dc702a4371449f8a72127a489c23723aa027a401cd9d12260d84401494d80a6015c6fa402b938200aa4a0d21b117d24c602a818487ef38044474185830a0fda489cb51193239a2488c53b1902073c8ec80a91c4d0cfe19f83968fc31f8470448ed898223b2479c53b003206c4047824c91db045c01447e18fc20d841b18efa91a714ec26181af072d233e2e38491175122f62e285e6812f22fc48a810713ae025c53248b78e9e41aa453c3fd079909fe07e827f1eb61a82175c52b05d5228e07f81049133171c2d090a521a921962de85c118350cfe02887f2865f0cbc19f913890c303f45ff4845880a056241ec1a713a520ce6848bf6904f03f46034811890a272a3d5c0fd13711ea607e8a3484171dac1054475892211d206ec08d01b9038615780e08e030c7c20e400180021c041048e788dcf06a40d388988433364c10c414982921b9a38bca4902ea22fa2c1c5c30b7e239226bc52f03523fa220ec41d0b02160c38b84d68f473acc75a836119491e6e09e8ae28f23122c5e1475988fe229a19bc2d307f90506047833702811cee1bc831716a51c6e05980b50ab919fe0f286868af30a740f64459895a42da181c0271da104360da810c84ff04f433f4145828a004a0dfc0871cb505162bc81bf028a16fc29383030b42125c38d827f0a7a3cdc39d85a708b11cee38d81bf04fe14f418184970b423cdc2bc81450972149c2df8c49062e16cc3a18f7d037e125c7ba873b04be116622c8aae84ff1c6c0a285270b7e105c13f85a713c6341213fc1450e36105c18185270b7e09fc69389f484ff12e4293827f0b651c6e21783028a3714fc28d4303828a149c2df871b0eb2169c693904d060626c23acc71b028a149c2df908308b22a52117c2af0a7a0954201879a828b15e40df87590a7a051424b85a11e6e)))) (q (q (ReplayFast.packedGroup 6 0x3704037806d038a461469c84b3226615dc0548019020a124c21281f3000100562718c0f134d003e052807f033601ec00a801f0366003c4358849111e1e7c66b87c085cf2a644da90cf14610b967028e891ed22a4a171cae3175e285c4ce82c9897a278a162c3ff1d210b0e43188410fea11f426842c189820e5a154c0af01621572153cae324222e4a151d1e512290a7e19d83330a1909968fa894503522592128d07513a2068c52840e9824e03a2098c6e7026108c685b81771311089606991708443067c300421793ae38ba104c59f1c4108061688b5907f907d616886070a6a15dc19b8f5c83bf070c00341c989be0e4a0d6cdfb03b63b720ccd1a51bf505360cc814d17e106664d881a715ee098435f8bf4829b14140a641859ed63ea46ab86b90a82151c0ad8243030905f607b8dd082c704f4340414d829a2fdc0b18a950b4e16cc3a4861b01862fe464a8bf502fa2fcc53a89b0829b2fdc0b18a950b4e053451681ad0a4a06645f8859f15ee07246d28e070b66067c3a1862d0ab22d0c79b849117ca04f45cb875c839306645f88163152a2fdc0e3cd8b020906665fb814502c72bdc0b18b4317ea2fdc061819917f232547ac8511038106660cc8bf502c62d0c5fb884f035a149463f8529176e0b4427e860708de2fcc15982d30b4a3dec1fe9098835b2fd42df8bf701863f9c2d28bf309fa06b20ccc16316862fd42df8bf7018614fc0e08bf903323f9c2d2854f17e506660e08bf917ea05345168c7f0a52167c5db84fd0c0e2fcc2d285b30e861d340cc8f7d0c96021c1729053033e043a0e0c2b70ce906b65f8920d1361058e57b8bf7029a28b40f78bf902c63dc20bec4fd18fd058e3a1862d1efa0534516826120a641840cf813903ca0a9c159813f052a41720a6caf703f605344d8826121ae1a5430185010a0a3e3c5f9414d97ee105c5f884fd17e616942d987431efa450c4d841319176068c45540d193962d8461a8a49041a2c4a062c0fd196100064eb81ad0002289a031c0871f5d001e0038e77029604c2003c00708761b02003c063087e001c083406380c6001c7aa4063800e049c228402d8a1a15cc01640078862018c7638007086610d40624007886a018c763842b1d82058c20c80d1000e464c6f38033029a487a0b1c35d1d8503162158ec101e603441d283a9074e39246b08de706c63e54486406381a2001c031842b018a10c42078ec906e6071c69584350e16240a062c063000e0fa4218840e80c70e6420c842b1d82071c6f38d2b018a00cc0688063029b18dc2f783231d8503a6074839c81a303446f3811d029a3b1c0038f1d1d820ddc7a18f191d86358474f8ebd1c920824363414d81a2379c08e861e81a30344724814d02631ccc74940d1823a047c73b80451e7d00b62718d7c800f001c0168ec7095a3b22017c453071d001e7618ec9005a3b1c1ec802f01760fec02b802d1d8e0f6401786df0dba3ff47b78006805f0d6c0168ec710523b0c06b80d100ae0d7475e8e491d8201cc017863f000e3b22017c043005e0e641cf8ec5061e05541a2842b1ced00be37e81551d3e39dc0988f42805b00b42b18eca805b3b240af80d51c9203646f383e701b63af4016805318aa14fc7fe8d2b06ae3b0a016c02d02be3b22016cec307ca036c75e853f01b2379c02980d51c9200b403980bb014e31542a1817d0d9600bc08e81631cee045c1ce417d86ce036406a8e4901b602946be84e3009e05f401284c50a1a055473b8407086611048ca417d87d6055473b41639bce047c1108e7681c70b4405c40c388ee1e0c84e40c181fa03dc480403781ee229201ac9a111ed002e2e983990a7607ec0719079001606bc10884e3042e468c1e8837f05f23fec17891e905b208041bd83e5006e056c060400b81c641e481c856f0baa171c2cb8595073214ec0fd8a33066a230c8f4823d054a015400582270402027401a83b31f460da4195837b02c6030a005d079054a01542e3839900160f0410a830d06560b641ea80cf05f20da4182823102c60b0a071c5951c7a17542e385c50a76038c1128851021e002c394800d08ba0272071c5d50ba614ec27180e302fa226c6ec417d8a7605f404681fb038209442e984e3078e07d41328ffb113647a416281df0656072417c82a505460f5c63642658582062c1bd42518ba6138c1e382511f6a15da128c23b221907d67da904483833ed47d6837f001a47a416282d9061a158c0ad80cb06f63f8c28b83e112620a920bec53b0ba6138c8c180b3014e02d40be80250e06452a0bec0b30a76174c27191830b2a38f42ea89a702fa3ed40fa81c105f60d9417b41f58b2a3eb418a41c189c63ed405a80a70166174c8c181c10e0607d48f482c505b2077c1b4832b05c63e5a0fac0a70226019a0e0c5d3096505f627185d50ba614ec071c2230ae60f42042c0e3186202140bb8b6881c7038c159808516d22c7c15b86f71885038e1548b1f231e1a3c81091b3026e04f45928c1e817f45d42f54085963e05f455c808518860af42d5861304a20a7c4e9853b0b3e09942e182af03f602fc60f85c71e9248142b58c31180612448db8bdd0f3a1a3c2948f070d36408433685f904f647f424e81c0817f05f455c8251053e021462182bd0a76167c09e8629017e1a146188c03033e110c4178689007a47a2042c61304a2) (ReplayFast.packedGroup 6 0xdfc2db87431efa05b4458889d04d637541cfc19f01e60e3e4e0810482db169445684bf02da020a1c1c33b086239821bfc8b1210622920b6c16d11390dee0cf810486d30db478943678a623d8a1b2c5a1105d0d5e41a80c280cf019c2e2912f0a0601b21a8c04119210d3e0968450849f08ec127418381fa060a1a2c33508720cd44ca844102ea228219bc50506190cd66d4899d066a263c4cd852901d6122c0cf87ec866b0cd419b433f80020c3219bc99d066e267c7b88981094a25b219bc337132a00040b8433789560cdc4ca898102f610d445043378c66267219ac99d066a267c0b884fd1332169484185b313221d0c3a0849706763df419b4335933a168c7b887430e823df419a830d2106264424b833b066f25b47ba8332866b26747b887430b4636a420b894b04aa0cd44ca899b0a4e349a19ac51b1335002e2e7800a8667414c8d4819f096a020a195cc3317650c6e186831b118a141427e8a8515764634530431b950e0c340008505150a385c7b890830e8629ec7be88a3033e09cc07989c11b520ec4631430d95ba0c6c1868b2d02e61104483430d86360c34829868f174e0ccc19a8a810d360caa19ac2970df206d2199c31b061a414c347869b06660a5c2198f391eaa39c2199c31b174e2a04195c9970caa14045d0430d861a2e9c1958a81057a067c12a86890272265c01e81e523be1b446be86a705323d4c66c89068657067c14b89970a02068c50882550d1204e401e8f4e86372e9c5d284ff1e7203dc21a8906861b40bc508428d8a823daa0bed11f1559037e0be850509fa2ab44e580850b5a097c0e19117056609ec34e862d01be138c09c81e50da2058206fc25509fa05f42828aad010a272c0e1831b222e40a427e8505010a2ab42d689cb0386097c159827b0d3a1c947be8613055e3d9c8db903d051a05340cf8c130db204e406f8bd103ca12d41868c34864f138c48e868882fb05f421a82c482fb184c2d782af053a13f4283831b064601742b5817d1556360c497417d82fa2334454417d8b4a141c0be91b512c505f62d781c314fe017c228842902f90c8e0e28952863704fc11b8006862b03e40a640e1852e0382186c52910490b4e169875a809b1774026804522e50a3607980fd1065058614681610a162c4a0b0c1610a060a320b0cb0f0b4a0a34186850702c22c32186c5b30e863df41868ce502990c36218828c860b012436142fb8b723a0a146c305051a0b160618ff902990a3614682c5162625d4186819f0346041404189f501fe165446f80871b12184c17d430d858a2c4c1868b0f0b4a16c43a18f7d04e610d441f430d89fa0a32182cb13058b1414146c28d162616dc3a182c5060a2c32162c2c511be03f421a814c860b05846d942c5858a0bee0b98aca858b0a345898b0d028a25d40d382c513ea07bc58a85a319162c42162ceff07062c543a186530b621694587428d8a022b6c5868975161e10cc25b814d063e03f40c94161834e25d2091d0bf02c102260d388b08107220c08240018a2a167c2998001197218448cb8723010e0b12000c51509fa10bc000808302463c7c082819f011232546518ff907dd048e00080830a2a3c7c082819f085e3f2c1598ff915f648445f540899ff230140448afe818b172c3e440bb8946389a041c515000204140cf90b5000216c43a18f7d0b7e1454082819f085e38cc007c6ad20a60fba000c0bb001e10bc28a8505223613f40428507000226e44ce89c513aa10ec18d88b101f20a32000c0bb0a0a003c27e842f0002141c28a80c51c72048c17d8bed170e0df421d892113ae041c04142fb8176141c28284fd085e02140078515024614a42a084bd05f62e4c28c879b0df50bee2838505085e02ec28a812308760c6c29485052236275c658428d86fa45f460e89a88247308c5d78c07063603f423d8b22818b03145b5843b02e624fa062c529223602141468a1f018a2fb205dc42f0a2a14145df80fd0a0a14542178bbf01762f22007c42f0a0a14540078bc9177e03f405dc3a315e1003e17d842f0a0a003c605831b0a0a10bc6058c2701fa11ec593408380be375a007c00f0a0a13f4042808303ca0bec1a780770a2a015c000853309561af42b2856323220c142f48e27043e02ec27187e102be048c25343058a0a10bc28a86bd00020c146648a6707ee348407e920f1a5a0862182c43b13ae041c14e8e3485f71414217850717262e1c07e83a315c5020e21785150a0a13f40428507060a020c5c98baf170e146425e85290a421c9c37687c68107141421780831846301c21d876b07462c8a041c50509fa021421785070a2a12f4294808306fa1af450f853f0a3a1c9c376830c810714a428284fd010a12f4007842f0a2a446c00085210e56188c17d835d06be0eb404186bd0e16158c6a88dc285f7003c21785150a0a446c00083ab075e0d84041870b0876354408382fa861b13d45f64305988a302c6138bb3097a14a418d837d0a421c9c3768e9885f30a741408326850b13f404a8ea1226d003e21d86c1085e1414283800105f213f428a85330b3e18447d08305020a4554750830d053a0a8414281170fae1ac4007859b0c4a136c19f430d93ae3a02182c2f90b3e13742cd82851d02052c74d4285850a0a7217dce951bad0bce77b893e800310ec28385150a6618446b085050c3e)) (q (ReplayFast.packedGroup 6 0x13e24b8f24809b01148b74039886a045c01c8f3b0866063201cc431005200e43de84c10866021c08a8117009a124c24b804f134e1be4165404f8a76029405889dd0f76103c26f81a0809b00a401c81170f7a14ec043804d072607243dd80f0809b00e4043856b022e0454081804b009900e62ca8e3b086210d48bc80390512003201cc5d30016171c29d839522aa432c87d916516da2dfc194883a805310cc01c80290b3214ec1cb8435033e10bc12e804f0df20a0488b404f9f360a1201cc433086200e4014826904ce013a01cc435005210bc1348267010e016c3c885cd028e00e40dc90a30bb6094c17c825514e2341217cc2670372011c34f82f911710c16133808701c6383c12b88fc84a710d421782530502063688b82a0807300a41338087031a0e4c29b8038831b10d421780eb04ce021c2f2916f031a0854069825303360a82129c6f9050906362ed85e5085e099c2cb80870b4223f485c91a322b1013e0c684350206397a014c04f04ce09a4129807b0052165c0788303065a021c275809284a7021c027826704a61b0a027c267010e013c182418d810e14f4047818d009645ba034c56d07a101866b0806100d10b2e0758284858726340bb89ca850b37fc6fe401f864a1c2c06890dd16ee0c94068801f01c617142cf828501b60354161856309b615241ab42c389c6018a142c0d1064a007c30385c5050a021c2b588bd09310a16192801f01a2138c08283170a66181c2e2859f072215dc28284db225a03c414282cb1b360db489389d705850b2e2e2859f01a2136c8968325003e0b2a161c3eb05850e46192801f01a21c2c5ac85c50b3e3d4426d8357a25a0b2e078865c81a33f2c06885c50b3e137436940d18a0e007c19282d109fa107c1ab8533072e14147e582cb0c0e33ec707870b09820e4408280e316b216d40428115022e3cec00380d10aee33bc3ad80d30736286a068c53f0aca087c06880bd1af207b450d80e50735107e0e78c6b19f50d5e2b18778864b0b4400f8b5907fa1414283912b0e1610d47a584e902921862171c52b198d0b0e4e28a1d137102f61718084803f0b0c661807b0e16181c00f82cb0a92158c2b2815905ed007e161883919860c9400f87fb017a1a4200fccc3003e20340bb885e803f0b0c661832509fa20e400f8807102e19ec3ef401f99860b0c19284fd107214cc00f817702c1007e03d801f06ae214c3ca85a5041a32b43d9819f06f7021c8b743578c0e060a192c5051072181c43587ff0306216a161ccc3014a1c2c2838357081e11c428284fd064a0dec161881f10ea21ac4248831083e05ec42d84350f110c96168801f09fa073c28280810a921f442b286a3020a21d4435888f109220c43cf837d07e60c92238c471010e332c303849d8aca116a1bdc7fb111e0dec26842c386ae1fac082819f1fce169416144838b763cbc323826104e625f40d189fa88fb32cc65b85ea88f742dc0ba813088df0794737442b86860d240248cf8884b03dc7ef442384aa06d2209c4e10a6e06d213cc39104f10ffe830816087f7052404843ef904202e47ae822d0aed0fae6b88dc903ba076c73543e983ba3aaa1f3cdd31bed0f866be81ed06890f7e829816087ab14a42df847d0f723c521d9c115031d0ec612f86bb1ecd0eae25b84d6870710cc06141f5837a05b428288e10a1606fc21983aa838f438c1c841bd838e23840de88e911ce23941c7800102c1071e0de88e911ce3dc43a185bd13ca236c0e388e7037a23a42d185bd1a4e10bc0b041bd91ce06f4470837f03e9038e3858b5901c507d677e81c78a4e23920dec8e71f32239c0de81c70002230412f85a703ea420c46d41f5a35a0e0a0e3c1bd1182071c47341bd91ce06f446e8d3d02c207d446c81050906067c1d888b30a6243b21d8cd3d0a76021c303920505d907d63b983b103ea22ca1d8c1bd11ba23942c18d3d02c214ac31d41bd8ee61704000816108f206f40fa88b30a8a14ac47241f596b21c2c16880b9010e1d6c046850703ea0c8c69041bd91ce1dcc27e88e30b4a16cc3a18f7d0002058423c86070b82114c2e288d9020a067c0de88b3010e06bc0d8856b11da1264136825d0f790e3e1d98529071e03ac4f388d8871f0ecc29390230f4e18b47be838f0762238482984ff02ee067c69f88f50272084c0f28fc5124d0ec61d9852720463df43d3838f09560f541ef83b102ee23521efc5af09560bb21eac5af055e002c30986d905d90e3e45d88b320a613fc0cf80f3071e19021d9c5bf21250ec62d7906307050ebe65e91a701850eb62f9802a8757236c18f8489055b03f40c9c1a704e6064c1568696837f06fc48543a98d6e13442dd823f033e1924767821e837f235c0df830d193a05b20dfc505037d0dfe0d3816c837f24346d4816d06fe243c2e281710c0e13f40008909120a16948418d27120214ac29488b5037e23fa1bfcf710b461d0c1bf88eb0c260ea44828001061a149c25c81a71a6d0ea691d88ff1b52420c69387a71202149c45a830d074f0abc00586d886ff3dc425288d684d714b424183b681f31c440d38588806f03e401b416d82da09ac69e8485115109ae3ac816d913a09ac45885c31a0a05b41bf88aa871314bc1c4426b8a1610cc1a2826b11490e960d4852f09a10dfe29388ae84d705b4455831f212222ba0b6c5051162) (q (ReplayFast.packedGroup 6 0x9c126407180e2000449c40719242013c48a8071127d018600089390112000449c804f122a24fc25d809b1241013e0de8077009e22fc2178921091224fc2958fa6809f01dc24a815700e623ec157853d009e041c03085c71e9208240d0406180e623ec0ab8929027a01841048d3b034324e40448ca880c340e4653404f8a7a01cc47d82af00ee055c30a84431cb6481481c8929027a329c0f4804f00c1055e0de826102ae0a1c079893f000224e40cf89d70de2397a0abc19f03421c643238156850f06f449f8001127212e4293819f09e106860008939127e067c48a8855085e24820abd05303e901e62068537011a1cf203bc42f13ad01d60d188b080e706f413082e1054206841708921050a041c7868001127e149c49c4071811212ea002c071000a01cc5038f990e4d01ce03a874300e501d6316828680e301c403a887b000205dc438407582ae001403a87270e8a3dc42d988810b4a0d1a03ac00502ae01e422284fd1102408c038807500ee18b415587f080f301c403c80771c862204000817710ed055e0ab800500e20b8400982258002007a0abc0730e8618b411240738b6e0012038c00500e60b1c038835105f101c6002832500e601c40a281571ee20a644484325858e0014192834d06a300140398f71058e01c444082998ca60a621a6c1a7035200140398f7100e21e840f7878c858f01cc1638004868f13f4222432d833e228a192c14500e60be63e985a70b660012163c4fd05333e0c222407380e201cc3a1862d044a1c943168a07050d08967cf87f081bf13f411240738e8617ec32c807500f201cc06f82990c2614cc0008161058e0abc0f7880108ce1fa4902832485331d0c3168f9e81bf17ec316865905320be47cf807500f201cc400800101be119c3f48213064b1c343f242f98c5a3e7c163c7a5000205843d387f885331c94316807900ee0a6425a82870a460a9629f8fb0853318b47cf8f7d0cb2001403a80730f8a40f4386819f01061f92143cf9f0ff1055e6da8b1d140d01c603a807700e2055c4078001050d055e0cf8157050f204c0d3879282af00148418805114605d43bb40719c8a1f72002c07108660b1c0ab8005050e0a640a681750ef50a66152885d101605ec3be4287888201c20abc1571a7a05840388157000a1f740bd829882af01c414382f902ae34f407b844b0efd0be6143807500e634f417c814c850f05dc2298071000a01d403982871f3e1aac310870d02ea2014225877685f320247cf42c7887201c6002881d00e205dc439429988821dc2070c61d069900160028439000a01c6070888d140e01c439640e1800221f2002c07900ea0014070829910d20b1c42c87570dfe18e4039870c858f03840028299058e10d43c340718c9201c2163c17501c10a662208299054a05d4219877a854b03f4341429988821df4219884d01f61fa40abc8791f3d0386002887310ba10cc220814d0efe03ec3414005800a038403c807702ae21dc0b088711f3e1aa430e8e430a0211120abc07900ee055c3fc8485111614143f8415782ae12143c541578a0a01d40398157119e3e7c35586210e1a05d4769844b0ede14ac3c24157944a16e437c40e190e6121400288950b7a01d403982990f7e0a942dd858f0d4a18e4322862310b2055c0708f08854b1efc295888c85330a641098858853301d4039870d0cae4084038cf9f0ff9001603a8073054a01c43fe8f9f0d521aac0a786170c4212143868157000a21640798d0901c216842478f370f7d038618b807900e601dc34c887d06ce0cec423407180e2038414c87d70f890a66038844100e601dc7cf86a9029e1a640ba85050f0103860ba84410ee23e7c3538f53219e1db2038c2c70b8e01c4247844b0d6605d43b74071890a01d4039807102ae038432d407180e203dc07e877b0f620a641578e8a81c31bb47a98f6704de162c21087cb01c21ec2152c07500e621cc15287b501c2233c3e788370916210c220877e854b0a9403a80771c8a0582163c38300090a960d18796850f202c69e880e850316842284253858e1532125c49109a508f6167824a843f14d482a4215a0c207d2108c0871e4d075e21981b883931c3c10f41b9801a06e40098435053a1be20dcc435001a0a7437c81a1885e0a120c6c6cf044d01260068144808f30a40ba893680530844747400d886200e4006818c804b17141a8805c801b10d4024819f007210cc0148087001a1ef4012842f2146011c2f281a104aa3f2488b41a1896a06ec142879914e234dc8ed40258b42003401c86c50091003621a80490372012421a85d30072071402e800d24120a1c8ff8392801b012421a85d30072068401281c5004e16542e8808709f615948d1873904460e4c1a3800c834306840dcc5950156312c02e828b12cd06863268117038a0032024c435086201342198275010e01242e885d3072606840dc82270e5244d20dcc2750342358489a41a18ba207ec1708255043e089c83c8d61054a08f416c81d72032032c79940498a6e021c2198049043e09540d080870ae2396a0d0c42f0595012604387bb034200a42d084c7022e3954024821522dd0126043804d085e10cc1138049011e0e4c07585db09460bdc14241a180720636219850c809b14dc026400d80ba3cec00640f18f4632941b18ddc809b021c59980190099) (ReplayFast.packedGroup 6 0x184c05b80df03f20a9c0148253059a02fa014c53b04aa00a4794824b13f90b360068498854f14ec12a80291e5202dc1538245011a3e8c34484e307910a9e06f87d103f2094c88b41f98a7609540148f290a7e037c283824b0a0a02dc30982af0002167c055818d00160e9c47985eb00d60c9c46991a30272067c0fc829502cd07e609f81ed05660a9c33a832a831b389c8d180938032024c0c640298a0e095415780010a760d1c46980290dc60b3405581f91c4d00a61a388d304aa184c157853b0b3e002c73386890052088a166c50704aa0abc000853b081e445c06ac0d51f91037e88b82cd04661abc06f909f068e234c16680010a0e0abc29d859f0d120e5c2ca8e670dc607e21a3c4e30d9a1a2219ec03d0d1108d611a90070ab90b361258255055e14ec09c8223059a40943b39116859b14ec12a859f055e088c0058e671e52037e12584fd0e36144c88b40b78a0e184c29d859f055e171c2f580750496095405b920303360cf406f40b78c2614ec2cf82af0b8e17ac88b824f042601d405b424b8c2611541a3859f0496084c11285c5059a141c05b850502721be414e84dd07650d1e3e88b8103ae00042cf91bf04aa0abc29d8499048a02340c684a3222d0cf612a8e47027102de25186af016d0be612a8613055e14ec2cf813901d61a2400585eb078a0f0c46991a31e510bce42581e085db170437242e383520e2200fc98305c62d14282801f00262d2a00fc2ed05de260c171801f16890bb61798b4b169a0bb40cf8ca3158d0bb6177814d169a0be424d8b4105e62d2c1768b45064b15f408242ed85da2d345a482f3169616f417780c3168e3e0c7f9874285f30bcc5a58b4d05da30943b042f3930614145a282e3834e0bcc17782e306a90bce2db87431efa414c56342ef930600045a281a708722d2c2db87430e2200045a28db516910bb627e8b45158e14045a585b70e863df482981a713050106385859d010e3c0402042e382ea0532163c16b08a90aae4a38129129d0a8e05e8001003e004c21a8433050902f621a84e9017a0cec00082990a0a136c19c84fd1bc2020c03085c50b3e36f445e8d5b053a001c0ba817c817b13a400082990ef215548ae801f05aa2e04053850705560b1c000801f0a7e13f42cf85050ac60a8c0828435017a34e42bc42a380960a8a163c393086610d4000801f05aa2e0412c829d03d50aae1fe8f4a8547171486a429f995a23e46824299859a155c36d40258b2e009467942878a72459a13dd0a516e504ee401886d06890016002813a801300140044065800a0192008c005002109e600291fa849b00148214217800a311a107c0050c9d0826002900084072f7c51381e715e1030606081a706890306217811d04063dc43a180c11b65080e2658171171203ec86241fda0a62b820b3c00d08a105668bf81ce81bb03f43d68270815302a40ba8173169d02a647881771249027e2dc81ec80831814020875b0a6e18142e2859d0152155c1f7809f0466021c733822280831d6c29b83fd017203742bb808d02ce0564020833c81a7013406981fd02e2142c6118c19138a10dc85f8fee83ff180c80289c483fb141c5118b92831314ac1308c7081a716bc069818903fa13f45c785a503fe0cd47c187410d3607bc53e825f0386387413d41ff831213f45c785a50b5e28342d983350e86068c7be905315b107f60698507031306240b881fd028a07bc20b867912a23fbc51f41fda10610c45f34189800210dc0b840d3831205c421881fd1606140c58285a501a604aa0fec2610342420c4d78503034e0bbc5f441f3a10628aa0d0d08317cd062628380011651055e0da80ea82a7420c5f541498b661d0c7be812b04e63abc076412b8b661d0c7be9053021f420c57a40ed8b661d0c7be9053160e48ec57440d3834e25ca04dd083135d02460a9820e809b013404d8c26809b01348418bee809b01342188b94809b271c0698c270b6e1d0c7be804d1836069c076404d81a6309c2db87431efa0134809804d01a6309c2db87431efa04148418cd917de03fc495404d81a6309c55384fd021e041429c908317de020c01580ff053e125c260804d0121043e0698c270b6e1d0c7be819f01db414c58540d38a0211042828c1b138e069c49585051836271c61090cd0d2a180c26a831f01a5026e2828c1b0136034e2198bee8137106404d8b3701a5026e20c809a81a7271c2858b95063e064c07d84411255026e5f780fd166e309c8dd81511f2a16cc2e489e50e85025e68c81ff04063a92044c18d126901de0d38c3a80eb12440c440739f1a1d3c13c407182f60532030c061037224fc45f895900e2245449f85bf00ea03b2038c061009e24fc03988fb00e2250c3098077127213f44998085097a15041d388bf12b20b8a03bc93f0a4e018403988fb03ea098402785bf1266159c2dd814f0c8e192409588bf055e13441098255033e24a4237810e80e301cc47d8061092e168426988bf127e1e240fa8071127225046608db480e305242748b810e1618642038f4a80c3275c02780c3127e16fc03089390a4e16ec323808904e50186176804f82ae013c03082f300e222fc151842f13ae041c04b8217015202ac04c80d31aa2006473e8e7303e607f473d4071809e0184179892902ae01cc47d80710a6e0d9481c81f5027a07a466f8735072a))))) (q (q (q (ReplayFast.packedGroup 6 0x51c2308b87091e197c242848b173a2df430882b11b11051e09d8a17061a36a42308b87091e197c242848b173a14245be413b802a08e45d7830d0a4e00345c38c9b15c5044608884cb027605c4061831f02520ab44bd413b887e01e42858c3502ea0182088c14d022201e42208c06822305d448f40ed834e25ea073c225013903860a6918f02c101e603c802d03f201e40618ff881bf205425040dd8b8616142df882d04dd03160618d04815b1c2c12540799b9e03ac0cf8d3d00f219cc056407981d6067c03c8001144a43b2056d05313fd01e6016800100f216d452f40798a6e0274168870b199234f43ad80b911de01e42a785b70e8634f42e680c50b1a003e075819f0b6e1d0c7be800e813b00b400940979a32025c4c38e50805b00b4014809c805b027411280ad05aa00b4057c70b0ac601ca03ac9c1086a22dc041402d813a02b416a802d0b3e1c2c03a8f4b0a7216bc06e83c9078e2e040398565015e022c0f5829d01be378c0cf825f218a098425040af805a02742cf870b00ea02b429c80dd078e0f2416a8f4b0b5e13f45c080730aca022c0f5829d015e16c43a18f7d01be40246f140df82221fca06ec09d015a0b54016859f0e1601d47a582e50b9a171418b84fd00e602bc26d853f0b621d0c3a48f7d0dd6186c345825d01ba034468240dda1ae1c7c0f98e9913be1ba417340d1855614ac27a89b6817b0fb403a40838a7217cc04180ff092e00ac19d83fa816f17048e540afa10643a2056c09d000200b405685cd0f220bd468240ad817a0276057802d0bda02741ad80d30b8202b42db81ef0e863df405d84790b1a420c0688ed2815b02dc0568145156203440a285af145216c43a18f7d1fb10346218809c817742dc1ef40b7887e0272057c437013902b6281809c8157423c215409d98ce0274055847305aa153c2ad80eb021a1abc157853704aa427c72b823c8157027463382d50a9e182c17e8072813b194c633407b99b229a203ac5c504c61862039c60b1eba121c8c4402d80e601ec3eb8145005a34f403a81372386030c075819f1b4a2acc54b84cd0a3d01d6039807b0fae05140168d3d0c16115415980eb215201d40cf8da5099a2aca03dc60b09221fbc1c5842d08aa4624668824480eb18bc2dd8649185e46cc5344073805a15f40ab406996ca33f4769402d864a1f5c2cf85c509ba063a010c48f0e9e01cc74391c2803b0adc04383a8802b002c014802d09c6000400a80d1002500560058001005213f4282802d01ba3de414d801480171414014802d09fa00040058074802b01a4003400b800200a4282800b005a138c26e81af0362067c28384fd003a00541bc8021010a42bc1e5807b0d2a191c30e85bb013a02b40558c3513522f42056cbe30a523112055c0ab135202dc59f40ab82ee2daa04ecb23164e26a4578407ba0a62c8c5938af1135214a4070402186f2067c2cf85b70e863df42fd83df04da09cc829858b04ba15fc0798a470d1a03b46a8846308d202ac4d68137204a061c6e5401d803a008405680af02b20b6c03d8f9b04ba458203dc0850ffe225c44780b7103d0056016807b04d2005203dc4fd001600b427181af010e244426e85070a0a00a429d859f0b3645842e78f6500f6176404e407ba27e02ea005c07b005a067c00584dd0b3e3e6c12e859a81bb138c068407b8a0a00b403d800b09ba06bc0d8819f0b3e037c006912d0b362bf46f2825d01ba2c2206fc50500f600a400080df16c205d408a88fa81bf1414016819f09fa021403d84e3000205dc61a80b701a230da05bc5a9051901ee2828029005a13f400080759ef20a6c003801300d302dc161406384ae489a016c02d0016141c27e853b0b3e018c03d806901ce008c2618cfb01be05ac2b88729010e490c03a8147124604ea0b5c227043a17742f481f10aee3fd41e640df80f6037a073c07b010e1b0a034c02d001614ec2cf8497067601a203dc16b01ce00b4047807b10de378a0b5c087005a0f14073807b065e00a42828063001613f456985711e1e32048b0816b104507e60a68177003d039e016800b0b3e039c0438e6681cf1414031802900261cdc16b8507007a00b400584fd0a76167c0fc8f890ae2086c38a85eb077a0a6c7718ee515d63b840738df083f313f429d81f919023c3c22b41f98a0a00a40098001053607e2031c607005a002c29d859f010e1c2c3dd8063011a0b1c73383ee80c7181c24e80628497181c7ae82d30aed00b600080290a0a00b40828115050902fe006868d093100b62828029053600b205bc08502fa070c0bb8a76805b14ec00084fd0a0e02fc05b802d1f2600f403140bf99020c1c0e98f891e1e4562016c5070002041428284fd016e001c0be802d017d037e2b98062805b001c04281c3005a2a1454883f307cd02fe08280010a0a00a416140b78a0e13f446981d10a0a00a414d80b7007a0004082824b01be001c0be80850a7602fc12985770436386490282a703862a145108c4e854f0d143d58c4e84a715c46be8177131902fe28384fd11a607442828029053602dc01e8001020a092c06f8007010a258405f86070ae23c3c6be81e513aa26ac4ec854107a9092e01e857303f335f416140df8aca0f8205fc5051bc6000405b85950a76167c2bb821b0bd606e424c40b78a76234c1bd4029800214ec2cf87d1055e) (ReplayFast.packedGroup 6 0x31c0298d8d0ac60f8c6cc820f0bfa057c2cf859d0b4204b425385f51af60ca41448a29197500ce02b80c100aa0024008859f0b3a16841a780331b45015e1b8801080ab00441b880090022167c2d080c100aa10141a18d6706be35a202ac0c10bc2167c2f185d70b3a16842ef8281024e11f46b4835f1ace0d0c0aa805480670d7c20283431b29002663980110b3a1684092800906e21142004cc6907c6015c0028c570b3e16742d08409080a0d0c632815f05fe00247fe857b06b100460088c5b002231a402b8c6f18e60f64066859d025a00cc63287071ffa0a7414480f118c100ce09685e10bae16742d0836b01ad004600285d70bbe15dc2cf859d0b42014c6ac80a301b600cc1ad836106c6033c1a18955073203ec6d184511e760f642558d7f00220fe2019c0c1000a0dac0328d691ace351417f8033039607740ed8cf1012a001a032c0050b3a0a74144828b021236346a78d951af6346c1eb816503b60192084c005006604246d18d531afe347c1ec816503b60932084c03300a600141eb870705fe3ff40e5810901e235740ed8d288213001468b81db1a9503c60b2820881b700146ac859d1b6235bc6cf83e301b603041b5829d1b220a2414586d71b0a34947fe821681b717842eb859d0b420d6c06bc4b308a1028e21f812d0145004600886dc819f36346c8836118c903360028d59019e315a064c0fd152d028e07d80c080ab359c1e08c8c8063420c48d4005800a1644018856509f500c602a80310b3e0a2c051842319e1028e02a8031000a13e42a4819f04aa04fa02ac031000a1644051825905aa2e0428185650ae6015427d803105d203042cf81b50b3a16847f587050032009c1a480f11582273c1328251057a05144fb81a312ed01560028503018215cc2b285911ade13ec6b4870506c2316a018c03101462e2c2ce829b0b3e16840da8cf1139e2624132807905ba094415c8d628063164c2ce8031045a08ac8b04031814640c4018843b00aa167c0da90770192320c09981551951032621d859f046101562cf81b5046233c2018c59f036a17841a5898900aa04c2002c0050b3e16741bb850c8047273c65440058046035c002859d014617842cf81b506960a844e78131131200c406d805582f63a8c85b40318b26221c1498012800b028c2cf859d04b206d4002802d1702273c03f83f719d100162ce80d70b3e028c0da85a1000a01844e78c4d023e4142002c0a30b3a167c0da823f021a0e640028c4d19da33c402985650a1a03241748d0b06b6042c67a40058146008c06b81090b3e094484080d700460014051859f04ea008c2ce80310ae6143421b8d2508b234a2018c0a30b3e04c42d182e103b200c43b0867502ca394c3358caf1b020afa018c1d90062394c3378fd1060218d42cf859d0ae614341ad87b70cfa367a002c59f014604341cc859d18a201542b985650a1a31bc63b835b019a3c2c002410b82ba0012084c59d0b3e06d42d0829d18b633c400389cf04ca04c40ec81451c4a26ca07dc10b1add035e2cf859d087e1432011c0d718f208ac2d081d3039e006401180fb087e042409d828b18b504ee21f80a30b4204ec03c8565027f167c145829119e235dc6b18d730bea094209dc0a30b3e16744e78061023e32a207dc59f0b3a143206bcf2301ae0064035843f1e89030607d8439018103ee09d814701f605c40df40fb827e055c5c78b8301f60e8c56f41578182141409f8157028e2e640bb8b2e82af0c340608501068a030409f8da917322e0c230826b1426233c5bc413f830a030419b816b02b603040ab82b30b7204fa0abc15b02ae05ac0ac8345034e36a426583b71326061c3b280c1119e2e4412a860f18a60f7429f821f1735061e7be81fc830b030428281870619056e0ac85a902ae056c06083450a0a0c340d38fef16623dac570415b81821414186834502b205ac0fd84e70a82151c8c0882b15c2069c2d4895d0d72355c0c28fa90486056c17981731aca00cc8cf415981820cdc0ac8bb1030f055c6d485270ace180c802834482d703041a284330182141406081571b520c340da81a70756282c1ed85b91ce203ec0b54171888203020b5c441037d056651180c082af172c0608505061a055c1a29005034e1c6432382731b8a113c40d4157818214141868261068a172c80281a71b0d051e28080c0827710cc060c13b028e055c19f8da90b6e1d0c2c68527018206fc4f284471709055e09d81710002051e09d816b061a055c061817f028e003470b414782d60c340ab80c3027616dc3a18f7d074205644e080f3028e09ca0bfcda5073e371a0abc13b02fe05ac1868da902ae16dc11287430e823df42c68a09030e168c0c7852b2106282c19d84971eea0ccc4f6418f861a28548418345170a068c3af89c082af04ec1868da900260b840ab85a71fce16cc50487431efa063c8678334831f276c81e8f671416067c07983ac830f2ec42958a1882ff05ac00a830c82d704ec6d481450b6e1d0c3a2816b0a8a37a429389e5001a2e120b5c16b027505c6186816ba46a0cd20acc485141d055e18d802d14dd051e0d183348277051c09d8a16828f2b8c0a38b9302ae00045ce8479027a38b45d74157828e2e4c186852f035205fa0a3c14700022e74242813b142e0d140d18ae309a214ac5d741478276285c2e38da9061a)) (q (ReplayFast.packedGroup 6 0x169c016814500d61d0434d91d70e9618ac78387430bf61d14176808308f2126c8c38dab0e120c24258827902f2052c23384650a1e10541c24069828a00b403587431efa01a48308dc714d101a6016814500d601a43a1406b9ee21c82034c14500aa00b47be808300d21d047b840698b5e01a4795895f010501a603d81bc80ab10d4048805500d601a401681450ea614240624095952e03248e94091828a10d421d8091012a2a5c06491ba812b00b40a28435118e219402a8069185d01f60a2802d1b8e2adc27f8a6880d7043402ac0c100aa01ac075819f005a051403e8da5156d01f6075819f028a3dc43a18f7d0d5a40f45548a8d152e0fcc1098709004501ae016814500aa01ac0418f7100fa1d0c7be866681072adc6c1893a80fb0abc29e8083005a051469f87511ee21d0c7be86eb009e1a8403e8022812305145548cfd0299020e04182130045020e7b887411e0e1c241f88daa80d7015421a82c5000a00b40a287510a7a0abc8418a97010601ac01140839ee21d047838b7480fb0014035c5c709221fda02ac145005a015455b825f0b4e41a407b8861088e24ea02ac005055e051402a853d1e92008c0358f711b8e1d0c07b8f7d0c5a058c06f844703e901ae00282af00aa14f47a48023092a34ec0a28a69027a47a4651819f067901560a2802d0ea603ac0cf8da515663ba426687ec809f3d9c54b403f83da0302011c03f0002008c027806b1831013e01f804f0046015422789c480cb140c060405580ca069c02a804f004600fc223844d0f5e2fb438080c080ab008c032807d00a901ae227804f80d6008c01f8439009d013618f80c08047020c03c80230b6e0134252810e804716dc3a18f7d0106008c00f918f1591020e217803e80d700fc217806a80fb000401f406b80ca008c035817316ad01ae01f84ab02a201e402685bd1ee246343a1806b13ca2bd2035c03f210600045f34065887200fe01180a90882008c01f8b4f16ae008c841801f00262d542db87430f4e0034500403f82ee304c2db803f00ca013201fc0e70b6e1d043a18c1102a230342938c49097200fc0b04065894a058202ac0551831014e90989c0807f0c5c1d7402380d60194029803f0b6e008c51c87431efa26f48a1816080cb008c029803f005a013400080650b6e1d0c7be8eff173e2c0a032ca3b13e644044a840238046014c01f802d009a168c006812b033e0be403281a7013501ae2558053007e00b4026802300d61bcc061800d0cf201f477f88d080d7014c01f802d009a008c2db87430b9601ac006807d01062c1c51f8819182d020e2e585bd202242ea03ec053007e00b402685a30292067c04180ea80d7172c029803f005a01342de8153202214ac032802903e5019602981a1007d014e2208433020e008c14b85050a1603047d0805301ee015c6e8805f137e26bc63d897280af00f445c4053924e07d463d8916807f271401f80291832069c0118b0900a60abc12a828300c203dc83086950c0636d4611405380a63064584826121be015c03080550245015e86f8b0900a6306402b843517d9015e130879d00ab149c6114053805200fe01f80851482008c584805318320894000804d217e0bac6114053807e0214520852f0352414c0ff8694807f2904584803f0002306429781a920a61a54347814f2042308c0f392170122134201fcb09217e13f41d28c188047008c01f805300aa2a9460c87af17da097c0328a4100ae030406985bd0bee27945e4871d0806140c84f89c509ca0212032c0fd0a5e06a4138864700ae415c0694057863e3a3202ac053004605140d040538046014c0a28aa100ca3034016804d1b4a3dc402b819f0e8604e431681e500a901960298023028a2a846e380f7088e249a02bca3b005a01342d188651b4a3dc46938743040a18b402ad1fd1605014e011803f154a30644e2904d1845010e22180c0804700fc0118aa504be00a40008a41217e010c151804d161234746114043808600fc00090bf005229045528bed00a6013428385ab018203f4552825f138a3d9c74681a30d2a1a5c7d9861b0c4e13f4210808512c2161c0f0835f09e5014e5f680fd0052290443584fd1846021458484bd0e1601cc29f8240808700fc00090bf0052290455281cd21be01f44e24023805a01342d185bd005200040218da502fe3dc40f981a300461d0a021c10113c2398c551403f8872110428580c10866010c54f814d04be3a3418f803e808705d4219850b0182245c465825f1d1a0c7c2828926807f14146064033a13e095403382d8806306948af402392a2270c00087a7137900461148bd91b6a2f82004c27500250016004800501b20dd4004806f007a01ac01f81350bbe178c2f085d7245611f2002c011000a175c2ef8576802300c40048011026a010c0088009000a167c2f1859d0b42177c0e28d61044e275c0198022808700440048031026a00242f085df038a31d4075403380121684097810680230044018c377001100462b18d691ade0304008835d1acd004600485e10b3e16842ef804306860d24187803d0799002602b85a10b3e002402a859d002201941a140098022015402b80330012014c04a80c10b3e16842028bbb0b3e167406085a117ae04b42408030812b015c02a859d0b420d3a032c405069d014e2ce85a1069e12ac0af80051a9e) (q (ReplayFast.packedGroup 6 0x3c248807b14be099c13480c9113e050c2b0808f01660604066857511f9032664a800d18b2003a05bced5016e0acc024800d222e1f9a04ec04922862932008c0490022328c4f78b1680f32c5c29589f6805b039c04e8079005a171406484931992035c07582110369035e3858d3d0c0e14d406b8405193e2114158808d07dd032607380c90b6e1d0c7be807903ae02ea064c07903ae16dc3a2807901ba008c17682a300f200b451284970191037603c802d091e226406480ea816f3dc43a185fb0dd617c2010c04900422d7c010804912ee16dc3a18f7d20c203dc21a88aa804302dc06e85b70e863df4029802112fe00b40bb896a804303742db87431efa00840cf827301e602dc02985bd138225bc2008177128e00a44b54021816e037428380210b6e1d0c7be8053095616bc451816712f61e9c4a34053a0a6067c02940dd81ba0384651819f016e3dc43a687432106273400f89b70f4e0be44a740e180f218c206ed08312e102de05b85b70e863df406e80e107fe058407b9053065a05b2070c001016d037605b85b70e863df400080e0816f01244e489770b6e1d0c7be8049231e10bc4d9405380a60412034c5070041019e24c807a8093051409481230b6e1d0c034819f1efa0124916806680d301240754067a0a62b9a024c14500d2003402480dd0b6e1d0c39280ed0b9601a477e87111a5e0c5c03380c10fb606ac18c8f7d03f6030c3f180f5016d012606e85b70e8603b403487111a5e0c5c03380c10fb648d402485c71efa41840798d0900f2030c085801f094a26ea076c78f01bb012424885c7028a16dc3a18f7d0e9a01a4006807901ba27946048afb139a04bc00f4049809216dc3a18f7d0256414c0d386eb00ce0304011910300f226ec2db874302563df40999053034e173480880ec826716dc3a18f7d0256414c0d380491d1104ae0348145001a16dc3a186eb00ce030401191030b9a01e457d8aff0a4e48cc6314129801a01a2024c04900d103e629e82270bba1dd2076c9e5136d019e21f84310b6e1d0c388874900d216bc094814100ce0a840768d2f0a360c5c7a280f900ba031a076cf7d01d9019e0a084030862041c29e810b04aa3ca41178067041504a621885b70e863df43a48069025208bc076c76b1b6641840764129886201e40618665099629c2086c5b70e9a192c4c5909b038103e666e821b0a3501a620b84cb0b6e1d0c7be80692402463c0d3906120be03dc21a816c80d301a4265810d0b6e1d0c7be90531b66251c07c831701e603f472f89f0824f470c01140698b6e1d0c7be812720a601a40bb8948824f01a420b817713d502de13e86e080d316dc3a680690562049c05b852501a2149c29784cb09de296c4e689f8816f049c15885b70e8602dc2e380c6816f02dc01141278b6e1d0c7be871101d6067c093852d06dd049e075819f0b6e1d0c7be871106de14bc8e84069899601a42db41238b6e1d0c3758f7d099e122428f4121a2862be2064c2b101ad020e0648bfd01fa12240418122819310bc0644083819210ec04140c98192049c03040c9825610fc06080c9163209840908b67187e16f42e3843517fa1e740948bd709220f3c097c2af025904ae08e8c2b1632032461f802304fe42b45fe412185c21cbc58c80c902560b840908c3e819304bc03080c902e62d9a097c43b0e5e032661d8b190192008c09e82610192008c30385bf0fae116c0dd8fcb156a14fc04282b30b5a12f48d987cd0d4e293c33081d708222ff2064c87f1702029c38585c50fae06ec064838701f6317a095c2e110ae2c64170812b192604dc592872e825b14d4309807a825703f45fe80f72159020e217893901ee14945fe812b0b8e123458c90610d1e1a5c8108621164a05cc09b8b670eba1c340418207149d04ae49c802316321f645fe412782ea30aa092c7131925048e7d38b188243008c5b382b7027a10bc5fe810f81fa324a085c53d092a020a084cabd16460af4622410189ee01aa01bc037248d02f62f28f76800b001405e40bf800a02fa07dc00504c503c600281c881bf00142af40db800a048206cc0051971035e0028ee681a700148df40d1800a17fa067c0050da5033600290b88193001415d40c7800a06da062c0051ccd02a600284c681470014188409b800a065204ac0050da90246002868c8107001469d407d800a064203dc0050bd501ae002859a80d31d0c7be80ba80ab006400d84c88043013c0008021002a015425f80790b6e030c162908300d244744db8da7129d015602784fd009e005401080010a6601ac1cb819f00f22aec2d887431efa01ec162903d00aa25a203dc079157616c41628069a10601a2035c04f0002008418b82c5002a01e41e58abb0b621d0c375800101863414068806901fa4392034c7431efa0b9c0348a9b0f4e277a034c7490c361d0c7be8079038623246e390cf07ea106a010c04f00d20a8c27e8abb000200844e080f30b621d0c7be83ff00d6228c0ba821480d719dc21a8a048043013c000806905460414010879121a2067c27e8abb053d01a600a804e80ab1e9c4a2404f828a002602a8a69001201540eb826104ca3e6a004c04f0012025202ac009009f01540348145005a01ac3a18f7d1a7e474c0274069885e051402a807d1e5603040a2805500d2008c03e802d00d61d0c7be866704be) (ReplayFast.packedGroup 6 0x4c061802901063fbc007400b855e00a429b800b0679018e008806300520abc3e882550c2614dc178807b013a0f0c04685770a1a154c2a881130171027634480290c7a012c12a82af0a6e184c178807b09220bdc6918d9680c7075c008845080a7030414e842703d90046007802901060abc12a86130a6e004420185770a7e0274122805300c5027601480830c26095400885370a0602142018577045e1da437786950862027405a85550776445c15984750046145421f810b07fe1a841ee8064813b095430985370022100c2bb85030fa239d488b401180223ec412a82af0a6e004484f840b1c4e079466280ed0a0600a4041819d010a150408c8c9d0139004628182af04aa184c29b91171b7200448e0912f0319004612a86131b720abc01480830a7e14dc6868695052a00448c791b7008d014e0f28220802300a40418011034e10c402987190c8e414c02140538052020c00881a71b6a003a015c07501b218a402740118862004a007c011019a00ac2178011019a003c015c177016d003e029800f0056004406682b702a2008c064854b021d054602980c9001e00ac00880cd056e04f4087400980124872041c0090105053e0048202829700243d54061801201820a4c0090585051e00487d4828b00242414143801205f20a0c009050904fe00483d2810b0024042413b8012273a09bc0090e2d04d60048810826700243d4412f801239b2096c0091d6d04ae0048ce68253002435a4125801236b2091c0090f5d048600483ce823300245da411580122f5a086c00908d5042e00489d68213002489e4105801243ca080c00921b103d600490be81db002485740eb80122122073c00910e903860048ad081bb00245df40d980122a4206bc009144d03360048b6a8193002460340c780122af205bc009186902ce0048a76813b00244ec409180121e7a047c009146902260048a4880f3002452e407780122dba03ac00917c501a60048c3680cb0024605405380122c8a027c00915e1012600489fa808f0024536404380122bf201ec0090ffd00ee00489e8807300244be4033801226aa016c00912b500ae0048c44802700244dc401180122c8c0098023002200ac0048013004600b461a800f00222c8c6228629104e003455e402d801200445918013004600ac41380f7088e0182015c13d1c3a324a009c0090026397460385c700220abc00790f30c2600a429b808300f612445ef8ebb1479004e109801180122964591801101060f3c0d48013085e00245918a5900220f3c04181a920a61a543018c071cba10743b1831f00ca0212009c0091cca1342008c009002243640098c071646098400790f30f39004600080090026209c591800f188a30d40088abd021218a401184910249004608a8010802710d4008c00900c2002400081751869003e0048013157a003c0088b6b0c1600a427e82a3010a209c2d689d50386008687083b080270894007c009001e00244ea8077010600445b5860b0b8a12ac08880131646414c34a8603200a06ec042401380120f3c59a8eba802300240bb800f986a0024591842f001234f401186090306301a005c03d07020222004c00909fa008400980090072004c00585b70e863df40078009002200ac45180f3042a05d41ff40118026224c2e3802100121d3c7c6827a8017002c0048029004611fc009800b001200b403a80108027004c010c0690011004e004800f0a0e16bc8954011805216dc3a18f7d020a067c82983cb11f21632005c02d0012003c0088021001616dc3a18f7d002600cc8a187431efa463c00f84a5146d00ce84189f10a562bea009c5b70e863df42d7805302c205d421a81bc802316dc3a1800f00120044082819f1912291c8764011805a16dc3a1801107961632008c009001e16dc3a18f7d01862704079848507fd003e0008009801e004c004802d0021003e0048013192a003c7b887431efa168c0108049006601e404e918d086a0e3a009c00f005a0124242801300673dc43a18f7d001e002421780ba802710bc61640118b6e1d14024875314061512007c02d00420024841804917fe3dc402487431efa04845174009805a003c00480490ea10026024800d08620022007c049001e00448418bfb009210d402340118092003c0088bfb1ee21d0c7be918f162d0046007804300920d6c0279083001a2fea007c00f0092004421b80088023021c007801304aa0a0c21b853701b20084191801101d604e434480c7080a41e40478d8f0065004e29b800f01b23dc43a18f7d00260244006803a81230124841800d15f100ee07584050c2204348c782ee802710dc008c19f0c223dc43a48fb3005a00842d783030022031c001850d03c608fc10f853f0aa229cc33a40119ee21d0c38880491c7e0044876400f8092003c7b887430c5a3df4010816124762f340098091058a0f7c1ff84970076067c07b8b5b0d1224b41578255025a00f414a897881233df4218918f0299004e024800900262aa420191cd1999003e016800f0026095415786130a6e3dc43a08f070e7e008c2e3807b092203ac88b82af0c261d9c12786af0335003e007802d016e008c2e38537010e024407882330199024612a811920b1003e01680b70046171c88b8485192a00342d7800f071a02cc0489161032e040426440b38a6e171c0438c95001a)))) (q (q (ReplayFast.packedGroup 6 0x3bc04d81270236001c05a90fd028600bc04080270055005e00c8393086a270421784310866003400b80a721fa35ac0294017853a005408d801700da1d3c029857303d60b2a00cc4350032012c00a91f0803310cc00c8015020200140828033015d006621984fd010a14cc0028033085203cc218800d067603fc67d8061053a0054007810518ea0744016805f013a377a006c03b0a0a10d401d800d00c2006419c833b0662461421780230036015c81c81e900b619a2011c00500fe029405884fd01ce03ac04882a9081e0214013805f0159006e2f3803a803300ec299800d0076006400d800f0b7e01841cb82c109860114214843100da008a022c01916660e4a00dc74f0366040c03e85d30725006601d8507085e00ec1a0801b00320184055800d000a0414028804f207e0114011839280a3003400c8005020a006c03090a3038a19dc011c497004600cc00781f700b603dc016805f001e37340498dd6809f00cc1a0801900c2003c0fb804f192e15cc02880f3005a017c3e18136805b00b42958144809f0d0427e85330066013c080806f00a202be0798144815b003c7058ded0a820422037c0051b82454403740ab886a028e217814081133bac6fb80691ddd00ee219803b092e00340868083086a01840068493014605d404440a38046170423b85451ea610d40518060807710cc01d40a989b2022201dc03b000a0414019800d0106197c04fc03301e601240908fa6807710cc01d809e814703dc81b403b80660014082803a813f10cc0068393062e00cc094409982ea0182021c0fd0085024e1be814e81030204778408d80663e9a01ec03d0c85022e21d842f0872042a040cef308be3a7203dc0331c6d01d606b80750b7a0b8a039c35d018101a61af80c080cf0d84060405f80be030202dc4530729008e247802280af171c011404f892e0a1a020c107134900f626584808077197c0414033807610bc019403b806634f40914033807603d407680c3001e270407980330b9613f40958373010a0de443390348077020c0958135193a003a019c005090a01a2018c0311a1e19c2010c4410c3d004632380ba800b00440024013863a0302008c7d7002617143bc80df00220ac2009c011044a11dc009850b001e0084041402981ee0182009c5c51f96033c7e5860708b6158c3eb801316ee03042f48011044a06ec01485c50b323be402a80e3051200cc6c4912b012a255c04f40338932026412d84330736051a009c6070026115422d846d0626036a009c1bb01021c2c1128daf0c3208041dc801b01821434220806d013d00460028015037600a401e85bf00820214041852700761c2c00880ed0a1a013c009844900b5004e0199221025e0c84135801280230054041801109220b4429b820101c6092c053808d0a7e444c39d88a6809f0c5c910403b802a013c0148041010600f407a8fed033e015c2b1856501f2023401d4057809e005402081bb0a1a005429b8403002202b2027c0290a6e181c2e2800d010e019a019c04f02de00ca020c0150a6e00a430385c5001a021c5ac8acf14be0c140208499017e116c6a68b76807b0054014803d03ae044201ec00f185205d422089368077021c52f80e2802300f400780110105008609d8fec800b00141238020800b0084219870b00420b5401d80af0b72142c29a807b053214142e28073000a159405081eb059e462445383c70116028c1a4403b80f6181c01081690076024c2dc8441020e015a049c0930042141401d83430376244c03d80290932034c0da85b91afa09dc2208107006e39fa049c2d519b501ee010857d16ee171407d81c68077142c010c1bb0c0e00848ea82371eb90086010801503760214010800b0536001c041803b0125011e293800e8077070c0238c9d018d00860dd8085001e12f401082a3010604ec0908ce100f500860dd8085097a00a430380c3004200e40c4802c804306ec0428607015200ec0e185ad02660082054c1bb010a12f40548047041a0b2415280b2815306ec04286070b5a433c34a868f0c361a6c7b082b319d6403a04ec1a303be00ea049c00b0052052203dc07b20a600e203dd04d20a6011a031c2b5001d00a669e84390a2a04b401480010106003c29380230dee0acc027813d1f4e043c07b80dd088e0182014c4391a7a008c007837d0872003c0008083086e1af4014853f164100a6007819f0182132c69e86bd085e008c29f80291b9e045470681a901ad00a606086bd0a7e10bc00784cb0a6e021c06881150d0e0794890402787e60302008cc9d0121002e0058515222e00a400881d70686049429b82af0182095430980270aee08ec03d80a71b72018c09c82230a1a1cd47c2854f1e9a0b7c10c82950215018e12a86130a6e15dc29f802900c6020a03dc2550c2614dc01385770a7e00a400881d7024a020c1578e2700c70794343800e804f002c15782550a6e103471380930945002e008800b03ae00a404182af04aa184c29b8027024a0d0c17880630aee14fc007867f01e1018e309856308b6445c00880290a1a009c0eb8613055e14dc1a1800b024a0bc403d849904aa018c71383b5013a02a4251409d8eaa0e1a031c2af04aa14dc06a402780c6075c00882af04aa00a430985370156009c00d88fd0c7a1b3465f857680c7004400580c10052020c031831f03ae) (ReplayFast.packedGroup 5 0xdc01a400b80060164007800d001235f4008828f00d201ac00580550129002e0058014803b004c016400b9be6077476c4009801a009c009800f003e006c01680050012092421280390386001c01d82371f123de40054009805a030c017801d001100ee6b081d503161c1404b821d0c8100e66818425057200ca01bc007035a06642768d6c80230fa476d40098022002201ac01100690096008802480670044185402f80221e62016c0111f71000656780008057183400040298b720002011c0871a910066000850b0002110400084390002004400680291d06006448c802b00463baa015c001001a1414008801902da1b243cc81a71d5900a60068106803300a400c8df68053000421e811d01ca396469c81551d0500660008059023e3a0c074843d0111005e0438322802300042dc80010a1600440008505001a004c00b80f7006e001404580c30082006463e83b6804f141400040178002142c07e801680470134331401780020046009800d020e004400b82fa802300340098107002200868c2861f1cfe3a0c0398e80803f1404000401d809a064a00dc43900010066000800d088234fa00bc001000a141437c8017036a15cc050801908ba35f200cc0010a0a1be40da800d08721104083803708f639c200bc021000100567558ea900d2377a009c441000100466e880671d01003e2858000801737c475381dd1dad002600f8071123100060068011000a002400581050002030c0078144802300240a5800b026600040d1801080030014004808b0002002c09d8105001e01ea008c0c3001e134402140098012001403b85bd003e003c01985bb0c8e463c0704009802205dc004401180260044000813b010600cc07e8005001e38dc2de8581216201e2004c033001e00247d38160802700440bb814d000a023c01980650b7a0004009401182ee001408285370066003c00a808d003a004200ac005020a00cc007804302c215140008f53010609cc0d38038801f003c0238082801f00540008507002e003c295808f00922b0c3b2801909fa021200cc54118a644ac09f4017800a01e4295800e80270b8c041401181fa0192006c4330372005c0da8435085e006c00680170866002c09d8083001e3fb46da84af00221c62006c4330032004c0068405086a050200cc0130032397c0798433002e00cc04180050016027c08290888033005c219803300c6020a009c433002e10c421781d7000a020c0198075002610d40148018801b10d4219800d053a3ab40eb8433002e04ea00dc4330145006604c80a8802f10d400684330862006421789c109fa005c8ad9185053a017426d800500d6)) (q (ReplayFast.packedGroup 3 0xfc6ef82770ad215cc6be8c811656268a00ac013001e005c009800f1a7200840138003001a030c0098041005a34fc320803100650046005802b0006004c007800d0a6a004430f8d611b8234e41b489850aee008411a80970c81004629a8027001e017401f8ddf0ae6268c04380c51309002e0048117004e000c009800f001a0db41ce86c91ba2377c328801306da37440068027001e1b246ef800b062a01740438001077e35d2005c37f1a7d000e009800f001a016400e805f000600640338027007e0d0c3648dbf0a6a3aac0ec81310046001a001c01d0006016400980270ad2158c2b9800b036a01f404388fd1902) (q (ReplayFast.packedGroup 2 0x3c000819f038a104c0da8025129a37d46f9803f010e158c2b98dfb1bde0f940658df901e2057c640820f06a6001a000c00b004e000c009800f002200040988ddf1d563aa430f8073003100060138013001e0034043832300ba37cc01f8001007a15cc06280bc8023002c0138003001e003400880151be6) (ReplayFast.packedGroup 0 0x52001400d801f0016002401380030026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33673 : (runProg 6 (evenMask 217) (s33673,get4 s33673 0) p33673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h23 h26 h28 h30 h64 h75 h78 h84 h90 h93 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u80 := (R u16 Z758 16)
  have u43 := (R u107 Z2189 107)
  have u105 := (R u108 (R u107 (R u75 Z2219 75) 107) 108)
  have u111 := (R u108 (R u107 (R u75 Z2222 75) 107) 108)
  have u99 := (R u108 (R u107 (R u75 Z2224 75) 107) 108)
  have u123 := (R u108 (R u107 (R u75 Z2225 75) 107) 108)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s33673 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4419 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1080,Z5239,Z1080,Z1080⟩,⟨Z2067,(R Z5779 u117 117),Z2067,Z2067⟩,⟨(R (R Z3260 u111 111) u123 123),Z6851,(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4691,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1368,Z5448,Z1368,Z1368⟩,⟨(R u62 Z2360 62),Z6040,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3531,(R (R Z7130 u28 28) u99 99),Z3531,Z3531⟩⟩,⟨⟨Z481,Z4839,Z481,Z481⟩,⟨(R u1 Z1666 1),(R Z5559 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6380,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3750⟩,⟨⟨(R u1 Z814 1),(R Z5115 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,Z5666,Z1888,Z1888⟩,⟨(R u57 Z2942 57),(R Z6576 u99 99),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4027⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4465,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1125,Z5262,Z1125,Z1125⟩,⟨(R (R Z2159 u44 44) u58 58),Z5831,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3323,Z6896,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z315 7),(R Z4756 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5482,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2417,(R Z6090 u111 111),Z2417,Z2417⟩,⟨Z3579,(R Z7502 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z4866,(R (R (R Z570 u11 11) u28 28) u44 44),(R (R (R Z570 u11 11) u28 28) u44 44)⟩,⟨Z1729,(R Z5580 u93 93),Z1729,Z1729⟩,⟨Z2744,(R Z6424 u99 99),Z2744,Z2744⟩,Z3789⟩,⟨⟨(R u26 Z873 26),(R Z5138 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1931,Z5693,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6636 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4536,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,Z5290,Z1193,Z1193⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z5864 u117 117),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3373,(R Z6952 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z337 7),(R Z4799 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1577 u23 23),Z5508,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u121 Z2541 121),Z6146,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,(R Z7589 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z625,(R Z4900 u117 117),Z625,Z625⟩,⟨Z1758,Z5609,Z1758,Z1758⟩,⟨Z2836,(R Z6484 u111 111),Z2836,Z2836⟩,Z3858⟩,⟨⟨Z919,(R Z5167 u84 84),Z919,Z919⟩,⟨Z1963,Z5716,Z1963,Z1963⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6720,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4248⟩⟩,⟨⟨⟨Z162,Z4631,Z162,Z162⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5419 u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2313,Z5994,Z2313,Z2313⟩,⟨Z3469,(R Z7058 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z392 1),(R Z4820 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1606,(R (R Z5528 u93 93) u117 117),Z1606,Z1606⟩,⟨(R u116 Z2599 116),Z6276,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3694,(R Z7733 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R u7 Z719 7),(R Z5091 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,Z5636,Z1825,Z1825⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6532,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3880⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5214,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R Z5749 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3205 126),Z6798,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4376 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4437,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,Z5247,Z1088,Z1088⟩,⟨(R u120 Z2073 120),(R Z5785 u117 117),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3293 126),(R Z6875 u111 111),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z285,Z4704,Z285,Z285⟩,⟨(R u75 Z1373 75),Z5454,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6056,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3546,Z7147,Z3546,Z3546⟩⟩,⟨⟨(R Z490 u90 90),Z4844,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u1 Z1675 1),(R Z5564 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2706 116),(R Z6392 u111 111),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3760⟩,⟨⟨(R u1 Z830 1),(R Z5121 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1897,Z5671,Z1897,Z1897⟩,⟨(R u57 Z2946 57),(R Z6592 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4044⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4484,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u71 Z1158 71),Z5267,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2175 108),(R Z5839 u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3328,Z6919,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z321 71),(R Z4761 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1470 u30 30),Z5488,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2427 u43 43),Z6114,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3594,(R Z7523 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u75 Z580 75),Z4881,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1738,Z5590,Z1738,Z1738⟩,⟨(R u62 Z2780 62),(R Z6438 u111 111),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3806⟩,⟨⟨(R u26 Z882 26),(R (R Z5144 u84 84) u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1937,(R Z5698 u117 117),Z1937,Z1937⟩,⟨(R u57 Z3029 57),Z6654,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4548,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1206 u23 23) u56 56),Z5296,(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R u108 Z2283 108),Z5960,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3385,(R Z6961 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z341 7),Z4803,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1585,(R Z5513 u93 93),Z1585,Z1585⟩,⟨(R Z2556 u117 117),(R Z6160 u111 111),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3645,(R (R Z7594 u28 28) u111 111),Z3645,Z3645⟩⟩,⟨⟨(R Z651 u93 93),(R Z5060 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1762,(R Z5613 u117 117),Z1762,Z1762⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z6496 u28 28),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,Z3862⟩,⟨⟨(R Z942 u23 23),(R Z5172 u84 84),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1972,Z5730,Z1972,Z1972⟩,⟨(R u62 Z3181 62),Z6734,(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4320⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4643,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u121 Z1277 121),(R Z5425 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2320,(R Z6002 u99 99),Z2320,Z2320⟩,⟨Z3501,Z7063,Z3501,Z3501⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4825 u93 93),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1637,(R Z5534 u93 93),Z1637,Z1637⟩,⟨Z2626,Z6354,Z2626,Z2626⟩,⟨Z3707,(R Z7742 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5098 u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1857,Z5645,Z1857,Z1857⟩,⟨(R u120 (R u116 Z2916 116) 120),(R (R Z6542 u28 28) u99 99),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z3884⟩,⟨⟨(R Z1044 u23 23),Z5220,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u71 Z2007 71),Z5763,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3209 126),Z6818,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4444,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1103,Z5252,Z1103,Z1103⟩,⟨(R u57 Z2089 57),(R Z5819 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6888,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4719 u117 117),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u75 Z1384 75),Z5462,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u126 Z2382 126),Z6068,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3564,Z7309,Z3564,Z3564⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),Z4849,(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R u65 Z1695 65),(R (R Z5568 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2723,Z6408,Z2723,Z2723⟩,Z3776⟩,⟨⟨(R u65 Z847 65),(R Z5128 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u117 117),(R Z5683 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2951 121),Z6610,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4508,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1167 71),Z5272,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5845,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3339,Z6923,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z326 71),(R Z4766 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z5494,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6128,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3610,(R Z7530 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u108 Z587 108),(R Z4885 u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1746,(R Z5594 u117 117),Z1746,Z1746⟩,⟨(R u62 Z2792 62),(R Z6454 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3823⟩,⟨⟨Z909,(R Z5150 u84 84),Z909,Z909⟩,⟨Z1950,(R Z5704 u117 117),Z1950,Z1950⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z6678 u111 111),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4215⟩⟩,⟨⟨⟨Z87,Z4571,Z87,Z87⟩,⟨(R u120 Z1217 120),Z5302,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 Z2294 108),Z5978,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3437,(R Z6982 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z361 71),Z4808,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1597,(R Z5519 u93 93),Z1597,Z1597⟩,⟨(R (R Z2581 u52 52) u58 58),Z6248,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3656,Z7661,Z3656,Z3656⟩⟩,⟨⟨(R u14 Z657 14),(R Z5065 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1787 u43 43),Z5626,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 Z2857 120),Z6504,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3868⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5182 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1976,Z5736,Z1976,Z1976⟩,⟨(R u126 Z3197 126),(R Z6738 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4344⟩⟩,⟨⟨⟨Z194,(R Z4659 u117 117),Z194,Z194⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5433,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2344 u105 105) u111 111),Z6012,(R (R Z2344 u105 105) u111 111),(R (R Z2344 u105 105) u111 111)⟩,⟨Z3509,(R Z7085 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z430 65),Z4830,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1653 u80 80),(R Z5540 u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2635 u52 52),(R Z6362 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3713,(R Z7754 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u16 (R u14 Z769 14) 16),(R (R Z5105 u84 84) u93 93),(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5653,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6552 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R Z3995 u93 93)⟩,⟨⟨Z1050,(R Z5225 u93 93),Z1050,Z1050⟩,⟨Z2030,Z5768,Z2030,Z2030⟩,⟨Z3229,(R Z6839 u28 28),Z3229,Z3229⟩,(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4456 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z5257,Z1114,Z1114⟩,⟨Z2136,Z5826,Z2136,Z2136⟩,⟨Z3318,Z6892,Z3318,Z3318⟩⟩,⟨⟨(R Z298 u78 78),(R Z4751 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1439,Z5468,Z1439,Z1439⟩,⟨(R Z2396 u78 78),(R Z6076 u99 99),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3570,(R Z7353 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),Z4861,(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1715,(R Z5575 u93 93),Z1715,Z1715⟩,⟨Z2738,Z6416,Z2738,Z2738⟩,Z3783⟩,⟨⟨(R u65 Z854 65),(R Z5133 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z5688,Z1924,Z1924⟩,⟨(R u121 Z2962 121),Z6626,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4528,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1174 71),Z5285,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5855,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3353,Z6946,Z3353,Z3353⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4774,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1560,Z5501,Z1560,Z1560⟩,⟨(R u57 Z2512 57),Z6136,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,Z7552,Z3616,Z3616⟩⟩,⟨⟨(R u14 Z605 14),Z4892,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1752,Z5601,Z1752,Z1752⟩,⟨(R u126 Z2815 126),Z6464,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3833⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5155 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1955,Z5711,Z1955,Z1955⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6713,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,Z4235⟩⟩,⟨⟨⟨Z141,Z4583,Z141,Z141⟩,⟨(R u120 Z1228 120),(R Z5308 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2302,Z5988,Z2302,Z2302⟩,⟨Z3452,(R Z6996 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z367 71),(R Z4815 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1602 u93 93),(R Z5524 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6260,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3675,(R Z7689 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z705,(R (R Z5069 u84 84) u117 117),Z705,Z705⟩,⟨(R Z1791 u43 43),Z5631,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2868,Z6514,Z2868,Z2868⟩,Z3876⟩,⟨⟨Z973,(R Z5192 u84 84),Z973,Z973⟩,⟨(R u7 Z1986 7),Z5742,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3201 126),Z6743,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4364⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4675,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1359,Z5443,Z1359,Z1359⟩,⟨(R u62 Z2351 62),Z6028,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3521,Z7107,Z3521,Z3521⟩⟩,⟨⟨(R u14 Z453 14),(R Z4834 u117 117),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1657 u80 80),(R Z5545 u93 93),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u116 Z2646 116),Z6370,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3737,(R Z7777 u99 99),Z3737,Z3737⟩⟩,⟨⟨(R u16 Z775 16),(R (R Z5110 u84 84) u93 93),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1871,Z5658,Z1871,Z1871⟩,⟨(R u57 Z2938 57),(R Z6568 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4000⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z5231 u93 93) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2054 u56 56),Z5773,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3233 u64 64),(R (R Z6845 u28 28) u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4420 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,Z5241,Z1082,Z1082⟩,⟨(R u120 Z2068 120),Z5781,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z6860 u111 111),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨Z247,(R Z4695 u117 117),Z247,Z247⟩,⟨Z1369,(R Z5450 u117 117),Z1369,Z1369⟩,⟨(R u62 Z2362 62),Z6046,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3533,(R Z7132 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4841,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u1 Z1668 1),(R Z5560 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6382,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3754⟩,⟨⟨(R u1 Z817 1),(R Z5117 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,Z5667,Z1893,Z1893⟩,⟨(R u57 Z2943 57),Z6580,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4031⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4467,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1126,Z5263,Z1126,Z1126⟩,⟨(R Z2161 u58 58),(R Z5833 u117 117),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3325,(R Z6898 u111 111),Z3325,Z3325⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4757 u84 84),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1461,(R Z5484 u117 117),Z1461,Z1461⟩,⟨(R Z2423 u43 43),(R Z6092 u111 111),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3589,Z7506,Z3589,Z3589⟩⟩,⟨⟨(R u75 Z574 75),Z4867,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1734,(R (R Z5582 u93 93) u117 117),Z1734,Z1734⟩,⟨Z2745,Z6428,Z2745,Z2745⟩,Z3801⟩,⟨⟨(R u26 Z875 26),(R Z5140 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1934,(R Z5694 u117 117),Z1934,Z1934⟩,⟨(R u57 Z3019 57),(R (R Z6642 u99 99) u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4539 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1199,Z5292,Z1199,Z1199⟩,⟨(R u108 Z2279 108),Z5868,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3375,Z6953,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z338 7),Z4800,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1578 u23 23),(R Z5509 u93 93),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u121 Z2542 121),Z6148,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,(R (R Z7590 u28 28) u99 99),Z3635,Z3635⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4903,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1759,Z5610,Z1759,Z1759⟩,⟨Z2837,Z6492,Z2837,Z2837⟩,Z3859⟩,⟨⟨Z926,(R (R Z5168 u84 84) u117 117),Z926,Z926⟩,⟨Z1965,Z5725,Z1965,Z1965⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6725,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4252⟩⟩,⟨⟨⟨Z163,Z4632,Z163,Z163⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5420 u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2316,Z5996,Z2316,Z2316⟩,⟨Z3489,Z7059,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z396 1),(R Z4821 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u16 Z1614 16),(R Z5530 u93 93),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u116 Z2602 116),(R Z6284 u111 111),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3696,(R Z7735 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z720 7),(R Z5095 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1831,Z5637,Z1831,Z1831⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6534 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3881⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5215,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z5752,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3206 126),(R Z6799 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4381 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4439,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1089,Z5248,Z1089,Z1089⟩,⟨(R u120 Z2075 120),Z5788,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3294 126),Z6877,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z286,Z4707,Z286,Z286⟩,⟨(R u75 Z1375 75),Z5457,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6060,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3547,(R Z7153 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4845 u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u1 Z1677 1),(R Z5565 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6398,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3762⟩,⟨⟨(R u65 Z840 65),(R (R Z5123 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,Z5680,Z1899,Z1899⟩,⟨(R u57 Z2947 57),Z6600,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4121 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4497 u117 117),Z35,Z35⟩,⟨(R u71 Z1161 71),Z5269,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2177 108),Z5841,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3333,Z6920,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z322 71),(R Z4762 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1471 u30 30),Z5489,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2454,Z6116,Z2454,Z2454⟩,⟨Z3595,(R (R Z7524 u28 28) u99 99),Z3595,Z3595⟩⟩,⟨⟨(R u108 (R u75 Z581 75) 108),Z4882,(R u108 (R u75 Z581 75) 108),(R u108 (R u75 Z581 75) 108)⟩,⟨Z1739,Z5591,Z1739,Z1739⟩,⟨(R u62 Z2781 62),(R Z6440 u111 111),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3808⟩,⟨⟨(R u26 Z884 26),(R Z5146 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1945,Z5700,Z1945,Z1945⟩,⟨(R u57 Z3031 57),Z6656,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4552,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1207 u23 23) u56 56),Z5298,(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R u108 Z2284 108),Z5968,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3386,Z6966,Z3386,Z3386⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4805,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1586,(R Z5514 u93 93),Z1586,Z1586⟩,⟨Z2560,Z6168,Z2560,Z2560⟩,⟨Z3647,(R Z7596 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z5061 u84 84),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1763,Z5615,Z1763,Z1763⟩,⟨(R (R Z2849 u23 23) u56 56),Z6498,(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,Z3863⟩,⟨⟨(R Z943 u23 23),(R Z5176 u84 84),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1973,Z5731,Z1973,Z1973⟩,⟨(R u62 Z3191 62),Z6735,(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4331⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4644,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5427 u93 93) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2321,(R Z6004 u99 99),Z2321,Z2321⟩,⟨Z3503,Z7082,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z418 65),Z4826,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1641,(R Z5535 u93 93),Z1641,Z1641⟩,⟨Z2631,Z6356,Z2631,Z2631⟩,⟨Z3708,(R Z7743 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5102 u84 84) u93 93),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5648 u117 117),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R (R Z6544 u28 28) u99 99),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z3886⟩,⟨⟨(R Z1046 u23 23),(R Z5222 u93 93),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u71 Z2013 71),(R Z5764 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3210 126),Z6823,(R u126 Z3210 126),(R u126 Z3210 126)⟩,(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4447,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1104,Z5253,Z1104,Z1104⟩,⟨(R u57 Z2093 57),Z5821,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6889,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4720 u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1389 u123 123),Z5465,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u126 Z2386 126),Z6070,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3566,(R Z7322 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),Z4853,(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R u65 Z1704 65),(R Z5570 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2729,(R Z6411 u28 28),Z2729,Z2729⟩,Z3778⟩,⟨⟨(R u65 Z849 65),(R Z5130 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1921 u117 117),Z5685,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2953 121),Z6612,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4516,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),(R Z5273 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5846,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3341,Z6924,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z330 71),(R Z4770 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1553,(R Z5495 u117 117),Z1553,Z1553⟩,⟨(R (R Z2504 u80 80) u111 111),(R Z6130 u28 28),(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3611,(R Z7539 u99 99),Z3611,Z3611⟩⟩,⟨⟨(R u108 Z588 108),Z4887,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1749,Z5596,Z1749,Z1749⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6455 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3824⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5151 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1951,Z5707,Z1951,Z1951⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6680 u111 111),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4216⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4572,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1222,(R Z5303 u117 117),Z1222,Z1222⟩,⟨Z2295,Z5980,Z2295,Z2295⟩,⟨Z3443,(R Z6992 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z363 71),(R Z4809 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1598,(R Z5520 u93 93),Z1598,Z1598⟩,⟨(R (R Z2582 u52 52) u58 58),Z6252,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3663,Z7673,Z3663,Z3663⟩⟩,⟨⟨(R u14 Z661 14),(R Z5066 u84 84),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1788,Z5627,Z1788,Z1788⟩,⟨(R u120 Z2858 120),(R Z6506 u99 99),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3873⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5185 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1977,Z5737,Z1977,Z1977⟩,⟨(R u126 Z3198 126),Z6740,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4667,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5435,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2346 u105 105),(R Z6018 u111 111),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3512,Z7089,Z3512,Z3512⟩⟩,⟨⟨Z440,Z4831,Z440,Z440⟩,⟨Z1654,(R Z5541 u93 93),Z1654,Z1654⟩,⟨(R Z2637 u52 52),(R Z6364 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3715,(R (R Z7760 u28 28) u111 111),Z3715,Z3715⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R (R Z5107 u84 84) u93 93),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R u108 Z1862 108),Z5655,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z6558 u28 28) u111 111),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z3996 u93 93)⟩,⟨⟨(R Z1072 u117 117),(R Z5227 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2041,Z5769,Z2041,Z2041⟩,⟨Z3230,(R Z6840 u28 28),Z3230,Z3230⟩,(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4461,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1116,Z5258,Z1116,Z1116⟩,⟨Z2141,Z5827,Z2141,Z2141⟩,⟨Z3319,Z6893,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z302 7),(R Z4753 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5469 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2404,Z6080,Z2404,Z2404⟩,⟨Z3572,(R (R Z7355 u28 28) u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4862,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1723,(R Z5576 u93 93),Z1723,Z1723⟩,⟨Z2740,Z6418,Z2740,Z2740⟩,Z3784⟩,⟨⟨(R u65 Z856 65),(R (R Z5134 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,(R Z5689 u117 117),Z1925,Z1925⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u123 123),Z6628,(R (R u121 (R Z2964 u105 105) 121) u123 123),(R (R u121 (R Z2964 u105 105) 121) u123 123)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4531,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1175 71),Z5286,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z5858 u117 117),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3357,Z6947,Z3357,Z3357⟩⟩,⟨⟨Z334,Z4778,Z334,Z334⟩,⟨Z1563,Z5502,Z1563,Z1563⟩,⟨(R u57 Z2515 57),Z6138,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3619,(R Z7568 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u14 Z606 14),Z4893,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1755,Z5602,Z1755,Z1755⟩,⟨(R u126 Z2816 126),(R Z6468 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3835⟩,⟨⟨(R Z915 u90 90),(R Z5156 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1957,Z5712,Z1957,Z1957⟩,⟨Z3124,Z6715,Z3124,Z3124⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨Z155,Z4584,Z155,Z155⟩,⟨(R Z1229 u84 84),(R Z5309 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2304,(R Z5990 u28 28),Z2304,Z2304⟩,⟨Z3454,Z7054,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z370 71),(R Z4816 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1603 u93 93),(R Z5525 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u116 Z2589 116),Z6264,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3677,(R (R Z7690 u28 28) u99 99),Z3677,Z3677⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5071 u84 84),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1818,Z5632,Z1818,Z1818⟩,⟨Z2869,Z6516,Z2869,Z2869⟩,Z3877⟩,⟨⟨Z976,Z5210,Z976,Z976⟩,⟨(R u7 Z1987 7),(R Z5743 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3202 126),Z6794,(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4368⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4679 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1363 u28 28),Z5444,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2354 62),Z6030,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3524,Z7112,Z3524,Z3524⟩⟩,⟨⟨(R u26 Z456 26),Z4836,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1658 u80 80),(R (R Z5547 u93 93) u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2665 u99 99) u123 123),(R Z6374 u99 99),(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3738,(R (R Z7800 u99 99) u111 111),Z3738,Z3738⟩⟩,⟨⟨(R u16 Z777 16),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1876,(R Z5659 u117 117),Z1876,Z1876⟩,⟨(R u57 Z2939 57),Z6570,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4011⟩,⟨⟨Z1076,(R Z5233 u93 93),Z1076,Z1076⟩,⟨(R Z2055 u56 56),(R Z5775 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3234 u64 64),(R Z6847 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4431,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1083,(R Z5243 u117 117),Z1083,Z1083⟩,⟨(R u120 Z2070 120),Z5782,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 Z3291 126),(R (R Z6866 u99 99) u111 111),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u14 Z267 14),Z4701,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u75 Z1370 75),Z5452,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6048,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3534,(R Z7145 u99 99),Z3534,Z3534⟩⟩,⟨⟨(R Z488 u78 78),Z4842,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u1 Z1672 1),(R Z5561 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6384,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3756⟩,⟨⟨(R u1 Z823 1),(R Z5119 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R Z5668 u117 117),Z1894,Z1894⟩,⟨(R u57 Z2944 57),Z6582,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4468,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,(R Z5264 u117 117),Z1127,Z1127⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z5834 u117 117),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨Z3326,Z6900,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z318 71),(R Z4758 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1464,Z5486,Z1464,Z1464⟩,⟨Z2425,Z6100,Z2425,Z2425⟩,⟨Z3591,(R Z7512 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u75 Z575 75),Z4876,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1735,(R (R Z5583 u93 93) u117 117),Z1735,Z1735⟩,⟨Z2772,Z6430,Z2772,Z2772⟩,Z3803⟩,⟨⟨Z877,(R Z5141 u84 84),Z877,Z877⟩,⟨Z1935,Z5696,Z1935,Z1935⟩,⟨(R u57 Z3020 57),(R (R Z6644 u99 99) u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4540 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1203 u23 23),Z5293,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u108 Z2280 108),(R Z5871 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3382,Z6954,Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4801,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1579 u23 23),(R Z5510 u93 93),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u121 Z2547 121),Z6150,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R Z7591 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5058 u84 84),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1760,Z5611,Z1760,Z1760⟩,⟨Z2839,(R Z6494 u28 28),Z2839,Z2839⟩,Z3860⟩,⟨⟨(R Z938 u23 23),(R Z5170 u84 84),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1968,Z5726,Z1968,Z1968⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6726,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨Z164,(R Z4633 u117 117),Z164,Z164⟩,⟨(R u57 Z1248 57),(R Z5421 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2318,Z5998,Z2318,Z2318⟩,⟨Z3498,Z7060,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4822 u93 93) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5531 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2611,Z6292,Z2611,Z2611⟩,⟨Z3703,(R Z7736 u28 28),Z3703,Z3703⟩⟩,⟨⟨(R u7 Z725 7),(R Z5096 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5639 u117 117),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6536 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3882⟩,⟨⟨Z1023,Z5216,Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z5761,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3207 126),Z6801,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4440,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1098 u30 30),Z5250,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 Z2076 120),Z5817,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6885,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z289,(R Z4715 u117 117),Z289,Z289⟩,⟨(R u75 Z1379 75),Z5458,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u126 Z2377 126),(R Z6062 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3550,Z7158,Z3550,Z3550⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4847,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u1 Z1678 1),(R Z5566 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6400,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3763⟩,⟨⟨(R u65 Z843 65),(R Z5125 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,Z5681,Z1902,Z1902⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6602 u99 99),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4499 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1163 71),Z5270,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2187 u105 105),Z5842,(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨Z3335,Z6921,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z324 71),(R Z4763 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1472 u30 30),Z5492,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u16 Z2463 16),Z6120,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3596,(R Z7526 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u108 (R u75 Z582 75) 108),Z4883,(R u108 (R u75 Z582 75) 108),(R u108 (R u75 Z582 75) 108)⟩,⟨Z1743,Z5592,Z1743,Z1743⟩,⟨(R u62 Z2789 62),Z6448,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3809⟩,⟨⟨Z887,(R Z5147 u84 84),Z887,Z887⟩,⟨Z1948,Z5701,Z1948,Z1948⟩,⟨(R u57 Z3033 57),(R Z6664 u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4559,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1210,(R Z5299 u117 117),Z1210,Z1210⟩,⟨(R u108 Z2286 108),Z5974,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3388,(R Z6972 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4806,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1588,(R Z5515 u93 93),Z1588,Z1588⟩,⟨Z2570,Z6240,Z2570,Z2570⟩,⟨Z3649,Z7618,Z3649,Z3649⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z5062 u84 84),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1764,Z5616,Z1764,Z1764⟩,⟨(R (R Z2850 u23 23) u56 56),Z6500,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,Z3864⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5179 u84 84) u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1974,Z5732,Z1974,Z1974⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6736,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,Z4340⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4648,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5429 u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2330,Z6008,Z2330,Z2330⟩,⟨Z3505,Z7083,Z3505,Z3505⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4827,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1643,(R Z5536 u93 93),Z1643,Z1643⟩,⟨Z2632,Z6358,Z2632,Z2632⟩,⟨Z3710,(R Z7747 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),(R (R Z5103 u84 84) u93 93),(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨(R u108 Z1859 108),(R Z5649 u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2920 120),(R Z6548 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R Z3979 u84 84)⟩,⟨⟨(R Z1047 u23 23),(R Z5223 u93 93),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u71 Z2019 71),Z5766,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3211,Z6824,Z3211,Z3211⟩,(R Z4393 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4451,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,(R Z5254 u117 117),Z1105,Z1105⟩,⟨(R u57 Z2100 57),Z5822,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3306 126),Z6890,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z296,Z4731,Z296,Z296⟩,⟨Z1426,Z5466,Z1426,Z1426⟩,⟨(R u126 Z2388 126),Z6072,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3568,(R Z7333 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z4857,(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R (R Z1706 u99 99) u105 105),(R Z5571 u93 93),(R (R Z1706 u99 99) u105 105),(R (R Z1706 u99 99) u105 105)⟩,⟨Z2732,(R Z6412 u28 28),Z2732,Z2732⟩,Z3780⟩,⟨⟨(R u65 Z851 65),(R Z5131 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u117 117),Z5686,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2958 121),(R Z6618 u111 111),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4524,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1171 71),Z5275,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5848 u117 117),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3351,(R Z6925 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z331 71),Z4772,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1554,Z5497,Z1554,Z1554⟩,⟨Z2507,(R Z6131 u28 28),Z2507,Z2507⟩,⟨Z3613,Z7541,Z3613,Z3613⟩⟩,⟨⟨(R u108 Z592 108),Z4888,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1750,Z5597,Z1750,Z1750⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6456 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3825⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5152 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1952,Z5709,Z1952,Z1952⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6688,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4227⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4575 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1223 120),Z5305,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2299,Z5984,Z2299,Z2299⟩,⟨Z3446,(R Z6993 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z364 71),(R Z4813 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1600 u93 93),(R Z5521 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6254 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3670,(R Z7675 u111 111),Z3670,Z3670⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z5067 u84 84),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R Z1789 u43 43),(R Z5628 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u120 Z2859 120),(R Z6508 u99 99),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3874⟩,⟨⟨(R Z969 u67 67),(R (R Z5188 u84 84) u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1981 7),(R Z5739 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3199 126),(R Z6741 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4351⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4668,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,(R Z5439 u117 117),Z1341,Z1341⟩,⟨(R (R Z2347 u105 105) u111 111),(R Z6020 u111 111),(R (R Z2347 u105 105) u111 111),(R (R Z2347 u105 105) u111 111)⟩,⟨Z3517,Z7096,Z3517,Z3517⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4832,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R Z1655 u80 80),(R Z5543 u93 93),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u116 Z2640 116),Z6366,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3733,(R Z7769 u99 99),Z3733,Z3733⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R (R Z5108 u84 84) u93 93),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R u116 Z1863 116),Z5656,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 Z2924 120),(R (R Z6560 u28 28) u111 111),(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z3997⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5228 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2052,(R Z5770 u117 117),Z2052,Z2052⟩,⟨Z3231,(R (R Z6841 u28 28) u99 99),Z3231,Z3231⟩,(R Z4404 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4463,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1123,Z5260,Z1123,Z1123⟩,⟨Z2145,(R Z5828 u117 117),Z2145,Z2145⟩,⟨Z3321,(R Z6894 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4754 u84 84) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5471,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2409,Z6082,Z2409,Z2409⟩,⟨Z3574,(R Z7357 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z546,Z4863,Z546,Z546⟩,⟨Z1724,(R (R Z5577 u93 93) u117 117),Z1724,Z1724⟩,⟨Z2741,Z6420,Z2741,Z2741⟩,Z3786⟩,⟨⟨Z859,(R Z5136 u84 84),Z859,Z859⟩,⟨Z1926,Z5691,Z1926,Z1926⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6632 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4532,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1177,Z5287,Z1177,Z1177⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5859 u117 117),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3359,Z6948,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z335 7),(R Z4780 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1566,(R Z5504 u117 117),Z1566,Z1566⟩,⟨(R u57 Z2518 57),Z6140,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,(R Z7578 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u14 Z609 14),Z4896,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1756,(R Z5604 u117 117),Z1756,Z1756⟩,⟨(R u126 Z2818 126),Z6472,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3837⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5165 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1959,(R Z5713 u117 117),Z1959,Z1959⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6717,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨Z158,Z4623,Z158,Z158⟩,⟨Z1235,Z5312,Z1235,Z1235⟩,⟨Z2308,(R Z5991 u28 28),Z2308,Z2308⟩,⟨Z3456,Z7055,Z3456,Z3456⟩⟩,⟨⟨(R Z386 u80 80),(R Z4818 u93 93),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1604,(R Z5526 u93 93),Z1604,Z1604⟩,⟨(R u116 Z2590 116),(R Z6268 u99 99),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3689,(R Z7696 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5072 u84 84),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1819,Z5633,Z1819,Z1819⟩,⟨(R Z2877 u117 117),(R Z6522 u111 111),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3878⟩,⟨⟨Z982,Z5211,Z982,Z982⟩,⟨(R u7 Z1990 7),Z5745,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3203 126),Z6795,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4687,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5446,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u62 Z2356 62),Z6031,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3525,Z7122,Z3525,Z3525⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4837,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1659,(R Z5549 u93 93),Z1659,Z1659⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6376 u99 99),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3739,(R Z7809 u111 111),Z3739,Z3739⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z5113 u84 84) u93 93),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1879,Z5661,Z1879,Z1879⟩,⟨(R u57 Z2940 57),Z6572,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4019⟩,⟨⟨Z1077,Z5236,Z1077,Z1077⟩,⟨(R u120 Z2059 120),Z5777,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R Z3258 u111 111) u123 123),Z6848,(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩,(R Z4415 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4432,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1086,Z5246,Z1086,Z1086⟩,⟨(R u120 Z2072 120),(R Z5784 u117 117),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6869,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z270,Z4703,Z270,Z270⟩,⟨Z1372,Z5453,Z1372,Z1372⟩,⟨(R u62 Z2365 62),Z6052,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3545,Z7146,Z3545,Z3545⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4843,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u1 Z1674 1),(R (R Z5562 u93 93) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6390 u111 111),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3757⟩,⟨⟨(R u1 Z828 1),(R Z5120 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1895,Z5670,Z1895,Z1895⟩,⟨(R u57 Z2945 57),Z6584,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4043⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4472,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1128,Z5266,Z1128,Z1128⟩,⟨(R u108 Z2173 108),Z5837,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3327,Z6918,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z320 71),(R Z4760 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1469 u30 30),Z5487,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2426 u43 43),Z6108,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3593,(R Z7522 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u108 (R u75 Z576 75) 108),Z4877,(R u108 (R u75 Z576 75) 108),(R u108 (R u75 Z576 75) 108)⟩,⟨Z1736,(R Z5586 u93 93),Z1736,Z1736⟩,⟨(R u62 Z2777 62),Z6432,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3805⟩,⟨⟨(R u26 Z879 26),(R Z5142 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1936,Z5697,Z1936,Z1936⟩,⟨(R u57 Z3022 57),(R Z6652 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4547,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z5294 u117 117),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u108 Z2281 108),Z5956,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3384,Z6958,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z340 7),Z4802,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1584,(R Z5511 u93 93),Z1584,Z1584⟩,⟨(R u121 Z2548 121),Z6152,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z7592 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5059 u84 84) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1761,Z5612,Z1761,Z1761⟩,⟨Z2842,(R Z6495 u28 28),Z2842,Z2842⟩,Z3861⟩,⟨⟨(R Z940 u23 23),(R Z5171 u84 84),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1971,(R Z5728 u117 117),Z1971,Z1971⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6732,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4636 u117 117),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u121 Z1276 121),(R Z5423 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2319,Z6000,Z2319,Z2319⟩,⟨Z3500,(R Z7061 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z405 1),(R Z4824 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1634,(R Z5532 u93 93),Z1634,Z1634⟩,⟨Z2613,Z6352,Z2613,Z2613⟩,⟨Z3706,(R (R Z7741 u28 28) u99 99),Z3706,Z3706⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5097 u84 84),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u108 Z1855 108),Z5641,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2914 120),(R Z6538 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3883⟩,⟨⟨Z1032,(R Z5218 u117 117),Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z5762,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3208 126),(R Z6808 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4384 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4443,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1101 u30 30),Z5251,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2078,Z5818,Z2078,Z2078⟩,⟨(R u126 Z3303 126),Z6887,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z292,(R Z4716 u117 117),Z292,Z292⟩,⟨(R u75 Z1381 75),(R Z5460 u117 117),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u126 Z2380 126),(R Z6064 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3563,Z7308,Z3563,Z3563⟩⟩,⟨⟨(R u75 Z522 75),Z4848,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u65 Z1692 65),(R Z5567 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2722,Z6404,Z2722,Z2722⟩,Z3775⟩,⟨⟨(R u65 Z845 65),(R Z5127 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,Z5682,Z1919,Z1919⟩,⟨(R u121 Z2950 121),(R Z6604 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4500 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1165 71),Z5271,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5843 u117 117),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3337,(R Z6922 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4764 u84 84) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 Z1541 126),Z5493,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u16 Z2469 16),Z6124,(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3609,(R (R Z7528 u28 28) u111 111),Z3609,Z3609⟩⟩,⟨⟨Z586,Z4884,Z586,Z586⟩,⟨Z1744,Z5593,Z1744,Z1744⟩,⟨(R u62 Z2790 62),Z6452,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3821⟩,⟨⟨Z897,(R Z5149 u84 84),Z897,Z897⟩,⟨Z1949,(R Z5703 u117 117),Z1949,Z1949⟩,⟨Z3071,Z6672,Z3071,Z3071⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1212 120),Z5301,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 Z2287 108),Z5976,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3390,Z6976,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z344 7),Z4807,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1589,(R (R Z5517 u93 93) u117 117),Z1589,Z1589⟩,⟨Z2579,Z6244,Z2579,Z2579⟩,⟨Z3651,(R Z7633 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R Z5063 u84 84),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1771,Z5625,Z1771,Z1771⟩,⟨(R u120 Z2856 120),Z6502,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3866⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5181 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1975,(R Z5734 u117 117),Z1975,Z1975⟩,⟨(R u126 Z3195 126),Z6737,(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4343⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4655,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5431,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u105 105) u111 111),Z6010,(R (R Z2342 u105 105) u111 111),(R (R Z2342 u105 105) u111 111)⟩,⟨Z3506,Z7084,Z3506,Z3506⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4828,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1650,(R (R Z5538 u93 93) u117 117),Z1650,Z1650⟩,⟨(R Z2634 u52 52),Z6360,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3712,(R (R Z7749 u28 28) u99 99),Z3712,Z3712⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R (R Z5104 u84 84) u93 93),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R u116 Z1860 116),Z5652,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6550 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,Z3983⟩,⟨⟨(R Z1049 u23 23),(R Z5224 u93 93),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R Z2024 u99 99) u111 111),Z5767,(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,⟨Z3228,(R Z6829 u28 28),Z3228,Z3228⟩,(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4452,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z5256,Z1108,Z1108⟩,⟨(R Z2105 u43 43),(R Z5824 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3317,(R Z6891 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z297 u78 78),Z4732,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1427,Z5467,Z1427,Z1427⟩,⟨(R u126 Z2391 126),(R Z6074 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3569,(R Z7340 u111 111),Z3569,Z3569⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),Z4860,(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1712,(R (R Z5573 u93 93) u117 117),Z1712,Z1712⟩,⟨Z2735,Z6414,Z2735,Z2735⟩,Z3782⟩,⟨⟨(R u65 Z853 65),(R Z5132 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1923 u117 117),Z5687,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2960 121),(R Z6620 u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4527,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),Z5276,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5852,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3352,Z6927,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z332 71),Z4773,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1557,Z5498,Z1557,Z1557⟩,⟨(R u57 Z2509 57),(R Z6132 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,(R Z7547 u99 99),Z3615,Z3615⟩⟩,⟨⟨Z599,(R Z4890 u117 117),Z599,Z599⟩,⟨Z1751,Z5598,Z1751,Z1751⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6460,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3830⟩,⟨⟨(R Z913 u84 84),(R (R Z5153 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1954,Z5710,Z1954,Z1954⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6708 u111 111),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4576 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1224 120),Z5306,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2300,Z5986,Z2300,Z2300⟩,⟨Z3451,(R Z6995 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z366 71),(R Z4814 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1601 u93 93),(R Z5522 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2585 u58 58),(R Z6256 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3672,(R Z7688 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5068 u84 84),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R Z1790 u43 43),Z5630,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 Z2860 120),Z6512,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3875⟩,⟨⟨Z971,(R (R Z5189 u84 84) u117 117),Z971,Z971⟩,⟨(R u7 Z1984 7),Z5741,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3200 126),Z6742,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4671,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1352,Z5441,Z1352,Z1352⟩,⟨Z2348,Z6026,Z2348,Z2348⟩,⟨Z3519,(R Z7097 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4833,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R Z1656 u80 80),(R Z5544 u93 93),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u116 Z2643 116),Z6368,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3735,Z7771,Z3735,Z3735⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R (R Z5109 u84 84) u93 93),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5657,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u120 Z2928 120),(R Z6566 u28 28),(R u120 Z2928 120),(R u120 Z2928 120)⟩,Z3999⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5229 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2053 u56 56),Z5772,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3232 u64 64),(R Z6843 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4464,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1124,Z5261,Z1124,Z1124⟩,⟨(R (R Z2157 u44 44) u58 58),Z5830,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨Z3322,Z6895,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z310 7),(R Z4755 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1445 u84 84),Z5481,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2415,Z6084,Z2415,Z2415⟩,⟨Z3575,(R Z7491 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u16 Z557 16),(R Z4864 u117 117),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1726,(R Z5579 u93 93),Z1726,Z1726⟩,⟨Z2743,(R Z6422 u99 99),Z2743,Z2743⟩,Z3787⟩,⟨⟨Z864,(R Z5137 u84 84),Z864,Z864⟩,⟨Z1928,Z5692,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6634 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4535,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,(R Z5288 u117 117),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5862,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3372,(R Z6949 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4782,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1574 u23 23),(R Z5505 u117 117),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u121 Z2535 121),(R Z6142 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,(R Z7588 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z615,(R Z4899 u117 117),Z615,Z615⟩,⟨Z1757,Z5606,Z1757,Z1757⟩,⟨Z2825,Z6476,Z2825,Z2825⟩,Z3854⟩,⟨⟨Z917,(R Z5166 u84 84),Z917,Z917⟩,⟨Z1961,Z5715,Z1961,Z1961⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6719,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4247⟩⟩,⟨⟨⟨Z161,Z4624,Z161,Z161⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5418 u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2310,(R Z5992 u28 28),Z2310,Z2310⟩,⟨Z3458,Z7056,Z3458,Z3458⟩⟩,⟨⟨Z387,(R Z4819 u93 93),Z387,Z387⟩,⟨(R Z1605 u93 93),(R Z5527 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2596,Z6272,Z2596,Z2596⟩,⟨Z3691,Z7718,Z3691,Z3691⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5090 u84 84),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1822,(R Z5634 u117 117),Z1822,Z1822⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6524 u111 111),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3879⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5212,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R Z5748 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3204 126),(R Z6796 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4688,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1365 u11 11) u28 28),Z5447,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6032,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3527,(R Z7129 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z470,Z4838,Z470,Z470⟩,⟨(R u1 Z1663 1),(R Z5550 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2694 116),Z6378,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3741,(R (R Z7824 u99 99) u111 111),Z3741,Z3741⟩⟩,⟨⟨Z811,(R (R Z5114 u84 84) u93 93),Z811,Z811⟩,⟨Z1885,Z5664,Z1885,Z1885⟩,⟨(R u57 Z2941 57),(R Z6574 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4023⟩,⟨⟨Z1079,Z5237,Z1079,Z1079⟩,⟨(R u120 Z2064 120),Z5778,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R Z3259 u123 123),(R Z6849 u99 99),(R Z3259 u123 123),(R Z3259 u123 123)⟩,(R Z4416 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33673 ok33673)
