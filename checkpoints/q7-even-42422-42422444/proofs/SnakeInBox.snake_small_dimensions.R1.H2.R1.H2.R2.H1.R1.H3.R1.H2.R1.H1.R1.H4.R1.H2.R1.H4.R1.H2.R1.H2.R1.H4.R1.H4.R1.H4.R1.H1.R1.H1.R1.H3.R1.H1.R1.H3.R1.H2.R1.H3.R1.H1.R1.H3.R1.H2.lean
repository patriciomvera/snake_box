import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s37594 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954857688331354156) (lf 104465953521726) (lf 90117)) (node (lf 12013887651) (lf 9371999926323713490988) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 8634103159368411021388) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101313184) (lf 6494019607249497178132) (lf 15101313184) (lf 15101313184))) (node (node (lf 1646729) (lf 1026920779927552054) (lf 114356189331536) (lf 1646729)) (node (lf 1417261) (lf 8634085131775761973300) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 666607517547266056) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211051) (lf 999881586957287446) (lf 7584211051) (lf 7584211051))) (node (node (lf 14026940553) (lf 1026930675532202056) (lf 14026940553) (lf 14026940553)) (node (lf 12148170915) (lf 8634103147273783115830) (lf 12148170915) (lf 12148170915)) (node (lf 62127843434569) (lf 855758701897170952) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114783927) (lf 855785095008075808) (lf 17114783927) (lf 17114783927))) (node (node (lf 3959676955) (lf 1144046256076603504) (lf 3959676955) (lf 3959676955)) (node (lf 12550758555) (lf 981901273039798336) (lf 12550758555) (lf 12550758555)) (node (lf 16577716375) (lf 738667311682322444) (lf 16577716375) (lf 16577716375)) (node (lf 3162407) (lf 7674755353052736733222) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 900818890580885556) (lf 12348883032) (lf 1335431)) (node (lf 12148056197) (lf 7822257255745224917044) (lf 12148056197) (lf 12148056197)) (node (lf 125908377182341) (lf 8855464092651374805076) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139018789) (lf 7674755343157132083220) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552868493) (lf 954865384644313146) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611185293) (lf 7822257256844736544822) (lf 11611185293) (lf 11611185293)) (node (lf 129207314768067) (lf 7305604282303086018568) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773485263) (lf 6494019610548032061466) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013756563) (lf 1144026464867303500) (lf 12013756563) (lf 12013756563)) (node (lf 12416622757) (lf 1080966172667019322) (lf 12416622757) (lf 12416622757)) (node (lf 132506252353743) (lf 8781559980984648679432) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826907979838) (lf 891800694129475616) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 2147696652) (lf 8264961094718503436332) (lf 2147696652) (lf 2147696652)) (node (lf 69823350956079) (lf 1117018059967332416) (lf 69823350956079) (lf 69823350956079)) (node (lf 50033349713947) (lf 855785093665898508) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244351) (lf 909828291207708714) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483200005) (lf 1080962875676033076) (lf 909831585313407038) (lf 2483200005)) (node (lf 11879637129) (lf 1116991671687970868) (lf 11879637129) (lf 11879637129)) (node (lf 927851487757353094) (lf 9372063002007264231514) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 531485236149370950) (lf 7453205264187376533526) (lf 531485236149370950) (lf 531485236149370950))) (node (node (lf 1187979) (lf 112159514787904) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 7822320307239519846454) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082829) (lf 738665111585325064) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129386946608) (lf 7305766421785276301338) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 1237015) (lf 1008926172627337306) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 8265096210403906191418) (lf 101717107957911) (lf 101717107957911)) (node (lf 8855446076609772716176) (lf 7231790286609372577804) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3326211) (lf 792723701350400036) (lf 3326211) (lf 3326211))) (node (node (lf 12819112095) (lf 1144008871808335916) (lf 12819112095) (lf 12819112095)) (node (lf 1144019321196298414) (lf 9150539933640156676168) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825364451407) (lf 7674755338759085572108) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293521) (lf 8781559999676346351658) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1122439) (lf 900819990092513334) (lf 909835982286176326) (lf 1122439)) (node (lf 58827831894059) (lf 9150503893848021368884) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933166948361) (lf 9372063010803357253738) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 7305766419586253045782) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 139647037456448) (lf 1140957193) (lf 1140957193)) (node (lf 16174686383) (lf 8265096208204882935862) (lf 16174686383) (lf 16174686383)) (node (lf 6375989319) (lf 8191120055436793167880) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 84669375381530) (lf 2023603) (lf 2023603))) (node (node (lf 10134659209) (lf 1117015860944044043) (lf 10134659209) (lf 10134659209)) (node (lf 1515703) (lf 9371999934020294885434) (lf 1515703) (lf 1515703)) (node (lf 48933972254741) (lf 7010456379322219577356) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326223) (lf 828755801064947750) (lf 3326223) (lf 3326223))) (node (node (lf 10625756967207516225552) (lf 9371900847131911159852) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161584323) (lf 9371972920119112007752) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612367) (lf 7453178241490100633620) (lf 140202699612367) (lf 140202699612367)) (node (lf 3187075) (lf 7453376415266868084784) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 1080958477897957420) (lf 936857586492899398) (lf 155659)) (node (lf 29140078338083) (lf 819754092523339828) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111747289283) (lf 9150639015030982262860) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 792714904183635988) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 1080963975456096310) (lf 130849266532440) (lf 352267)) (node (lf 26941055082509) (lf 8634103146174271488052) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979623499) (lf 6493929528659879837704) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211023) (lf 828750302701420570) (lf 7584211023) (lf 7584211023))) (node (node (lf 7674638256168252833928) (lf 1117002666804314119) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388627) (lf 8855491097756464660534) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 882780299661443080) (lf 62128917192781) (lf 62128917192781)) (node (lf 66528373178456) (lf 999900283084193824) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 102815008776339) (lf 7379508371979579588652) (lf 102815008776339) (lf 102815008776339)) (node (lf 1532085) (lf 1080980466318344256) (lf 1532085) (lf 1532085)) (node (lf 135254830104726) (lf 6494019602851450667020) (lf 135254830104726) (lf 135254830104726)) (node (lf 3309863) (lf 936839987864404006) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 954862086377865268) (lf 7453367415764194721854) (lf 1597579)) (node (lf 8412526040113556504708) (lf 8633913994989921583156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 9150639019429028773972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57181383196708) (lf 8781559987581718446100) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 918828891648401546) (lf 1008908580441292858) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288719399) (lf 8633913996089433210934) (lf 3288719399) (lf 3288719399)) (node (lf 8634058123378647646346) (lf 6051252706886319079432) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080995317913600174) (lf 765696604954247194) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 3556941843) (lf 1008922874092453972) (lf 3556941843) (lf 3556941843)) (node (lf 828761849185206420) (lf 7822320309438543102010) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 132506252353741) (lf 999873890375893000) (lf 132506252353741) (lf 132506252353741)) (node (lf 140204243271902) (lf 909815092638990368) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2214846491) (lf 9150404810258172526636) (lf 2214846491) (lf 2214846491)) (node (lf 96111964126363120197550110) (lf 1144050653250650176) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 50033282596890) (lf 101164465848332) (lf 50033282596890) (lf 50033282596890)) (node (lf 3178821) (lf 7231979454286396899370) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 1116991672695062580) (lf 936853183077679166) (lf 13221568645)) (node (lf 12416491657) (lf 8043681235024925491252) (lf 12416491657) (lf 12416491657)) (node (lf 57729259987013) (lf 9371972933313251541088) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161893) (lf 7305658333195195957270) (lf 7584161893) (lf 7584161893))) (node (node (lf 1695889) (lf 116557561364544) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 8633977046484216512566) (lf 12819226791) (lf 12819226791)) (node (lf 936861435992506508) (lf 7010510420318724866056) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507124760752) (lf 7305793443383040573466) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1252030385236402182) (lf 1117012562409111559) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 135802102669479) (lf 9371900854828492554298) (lf 135802102669479) (lf 135802102669479)) (node (lf 12470404363979179180050) (lf 666609716570521612) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3260681) (lf 101166076461092) (lf 3260681) (lf 3260681))) (node (node (lf 14966579355) (lf 9150485875051465343020) (lf 14966579355) (lf 14966579355)) (node (lf 9371806279240076607646) (lf 8634058121173113978952) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 12913288357382577569822) (lf 8781559983183671934988) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178841) (lf 1071950177185234986) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1122313) (lf 954863185621057590) (lf 936857581124190278) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 8412670159695316156468) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57729796874249) (lf 5903588682303826657288) (lf 57729796874249) (lf 57729796874249)) (node (lf 60480320782378) (lf 855766399552307222) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 2214731785) (lf 918844280247222283) (lf 2214731785) (lf 2214731785)) (node (lf 16174686353) (lf 9150539923744552026166) (lf 16174686353) (lf 16174686353)) (node (lf 14027448519) (lf 7453277314084833198088) (lf 14027448519) (lf 14027448519)) (node (lf 135255098540210) (lf 7453223284083444187168) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12416376969) (lf 1080989262411497479) (lf 12416376969) (lf 12416376969)) (node (lf 1531963) (lf 918844280247222336) (lf 1531963) (lf 1531963)) (node (lf 48384216432660) (lf 693631314334793740) (lf 48384216432660) (lf 48384216432660)) (node (lf 3277079) (lf 792724799788285990) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 9371927868729675431980) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 9150666034429723279432) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161129118) (lf 828750302298767380) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 810742500255236140) (lf 7674755358550294872112) (lf 810742500255236140) (lf 810742500255236140))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144008872681259052) (lf 936859785516154954) (lf 77978150488493595035746308)) (node (lf 55528357404677) (lf 8264961099116549947444) (lf 55528357404677) (lf 55528357404677)) (node (lf 125907840344261) (lf 9150566961834990714964) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772459235) (lf 7453340371076686266388) (lf 15772459235) (lf 15772459235))) (node (node (lf 1400971) (lf 1144014369970962486) (lf 1400971) (lf 1400971)) (node (lf 26391299260428) (lf 8855491096656953032756) (lf 26391299260428) (lf 26391299260428)) (node (lf 99740291179273090748661770) (lf 675614717875765256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523735119) (lf 720660608680460314) (lf 8523735119) (lf 8523735119))) (node (node (lf 5570207763) (lf 1144024265844047944) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 9372062982216054931510) (lf 1482805) (lf 1482805)) (node (lf 101553901283135817486237712) (lf 891787498916200456) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2040054) (lf 855771896036704288) (lf 2040054) (lf 2040054))) (node (node (lf 981871590588432522) (lf 8633886968994110799916) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1564735) (lf 1026940568519524416) (lf 1564735) (lf 1564735)) (node (lf 53332287332425) (lf 7453250294686092181516) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309867) (lf 828759099868315690) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 1008905279020367883) (lf 8781532989073698357310) (lf 7158066364012550996100)) (node (lf 11745419427) (lf 900818886352961588) (lf 11745419427) (lf 11745419427)) (node (lf 43435608825923) (lf 9372062998708729348180) (lf 43435608825923) (lf 43435608825923)) (node (lf 125909249589412) (lf 1071938082557329428) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 385041) (lf 1116994971229945914) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 900819985864589366) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921869) (lf 7453205256490795139080) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 792718202718519322) (lf 1974385) (lf 1974385))) (node (node (lf 12147925139) (lf 1080980466318344199) (lf 12147925139) (lf 12147925139)) (node (lf 65425170161703) (lf 8633977048683239768122) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709085524113) (lf 5682263784414951669772) (lf 123709085524113) (lf 123709085524113)) (node (lf 1148553160883421374) (lf 828755800930730020) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2080595991) (lf 8855274919476792344620) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 8412634141893413404744) (lf 105015911309487) (lf 105015911309487)) (node (lf 122060489244826) (lf 7453340366678639755276) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227975) (lf 8781505956480817807402) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 1144013270727770164) (lf 1071961172301643838) (lf 11074183301)) (node (lf 96768164659336) (lf 8855337974269622157364) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120453641) (lf 9372026976508780085344) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161865) (lf 765694405930991638) (lf 7584161865) (lf 7584161865))) (node (node (lf 1302663) (lf 125353386082368) (lf 1302663) (lf 1302663)) (node (lf 35737416622125) (lf 7822338321638029361206) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695823) (lf 747672311913824264) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 891797394520850458) (lf 974931) (lf 974931))) (node (node (lf 1237139) (lf 1144034161448697946) (lf 1237139) (lf 1237139)) (node (lf 7010591510958326464662) (lf 8634085135074296856634) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916691) (lf 5682272791614206427148) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 855774096133701668) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627843104918) (lf 8855355984270085161004) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738289045536) (lf 8412724213885960978504) (lf 35738289045536) (lf 35738289045536)) (node (lf 15101321423) (lf 1071933684510818316) (lf 15101321423) (lf 15101321423)) (node (lf 3277151) (lf 936849889374634032) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1188989884648439812) (lf 981884783653765174) (lf 1071965570348023878) (lf 1188989884648439812)) (node (lf 102816082649251) (lf 9371900851529957670964) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912455614601) (lf 6493884492663606050824) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411765419) (lf 8191246163922941165590) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436088337) (lf 954873077803057163) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 8855419040162426601526) (lf 3959857203) (lf 3959857203)) (node (lf 14966972619) (lf 891813890416492552) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 747685504979615776) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458889) (lf 1117018061242564708) (lf 12416458889) (lf 12416458889)) (node (lf 34088820293658) (lf 1026930672914726976) (lf 34088820293658) (lf 34088820293658)) (node (lf 117112082825364) (lf 7010483400919983849484) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195163) (lf 909828290939273254) (lf 3195163) (lf 3195163))) (node (node (lf 2886000675) (lf 9150593961442522431532) (lf 2886000675) (lf 2886000675)) (node (lf 42336097181763) (lf 8412670172889455689804) (lf 42336097181763) (lf 42336097181763)) (node (lf 53332689952801) (lf 720657310145576980) (lf 53332689952801) (lf 53332689952801)) (node (lf 837764098019508268) (lf 999895880608448560) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 1335429) (lf 837768496066019380) (lf 1071967774337515594) (lf 1335429)) (node (lf 12148056227) (lf 9150404814656219037748) (lf 12148056227) (lf 12148056227)) (node (lf 125907571875973) (lf 8855446078252865290324) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442787) (lf 882786896731209748) (lf 15772442787) (lf 15772442787))) (node (node (lf 5167489029) (lf 102263910039610) (lf 5167489029) (lf 5167489029)) (node (lf 11611234445) (lf 9372026952319524274228) (lf 11611234445) (lf 11611234445)) (node (lf 120410282221763) (lf 6272586614173472079880) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192090831) (lf 7010510430214329516058) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013707411) (lf 1026932874555457612) (lf 12013707411) (lf 12013707411)) (node (lf 29140413874196) (lf 981886979388473402) (lf 29140413874196) (lf 29140413874196)) (node (lf 123709085573325) (lf 7674755336560062316552) (lf 123709085573325) (lf 123709085573325)) (node (lf 2089087) (lf 882793493800976416) (lf 2089087) (lf 2089087))) (node (node (lf 2214813709) (lf 819749694476828716) (lf 2214813709) (lf 2214813709)) (node (lf 69823350956091) (lf 1117015860944044096) (lf 69823350956091) (lf 69823350956091)) (node (lf 1549291054346960968) (lf 7453277316283856453644) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3260721) (lf 792726999885283370) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483101701) (lf 1026919680415924276) (lf 891817186803892286) (lf 2483101701)) (node (lf 11879637157) (lf 1008905279020466228) (lf 11879637157) (lf 11879637157)) (node (lf 113812943986883) (lf 9150612001129799385178) (lf 113812943986883) (lf 113812943986883)) (node (lf 7449944135) (lf 7453178242589612261398) (lf 7449944135) (lf 7449944135))) (node (node (lf 385055) (lf 1144016569262653498) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 1026920777310011446) (lf 7449600047) (lf 7449600047)) (node (lf 43985633099788) (lf 6272631650169745866760) (lf 43985633099788) (lf 43985633099788)) (node (lf 62129454063665) (lf 936849887898239002) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295408773) (lf 1117009264881107028) (lf 14295408773) (lf 14295408773)) (node (lf 531454995955236886) (lf 8412634134196832010298) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 8265082710607389065360) (lf 6272559594774731063308) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3252619) (lf 765702102512386084) (lf 3252619) (lf 3252619))) (node (node (lf 6375596055) (lf 954857684640202796) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866527) (lf 8265096218100487585864) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826911) (lf 7453376395475658784780) (lf 1826911) (lf 1826911)) (node (lf 3342667) (lf 891806191687614506) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 837769595577647158) (lf 936856480538820676) (lf 73735)) (node (lf 1400875) (lf 8265060178308352278580) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 9150666049822886068324) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500738633) (lf 8781442895090918227990) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695903) (lf 131950455947328) (lf 1695903) (lf 1695903)) (node (lf 11216124826914795126800) (lf 8855355989767643299894) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449747535) (lf 7010528434717234380808) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 909811794104107034) (lf 679987) (lf 679987))) (node (node (lf 10671546515) (lf 1053965467436007520) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 8855464078357723643962) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569923) (lf 5903651734897633214476) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 909817290588504100) (lf 3211535) (lf 3211535))) (node (node (lf 4362346513) (lf 8412670155297269645356) (lf 4362346513) (lf 4362346513)) (node (lf 5033730115) (lf 9371954905720602493000) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862815) (lf 6272586620770541846548) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162479) (lf 1071957878195994672) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13490004101) (lf 1008906381418037302) (lf 936859780147445834) (lf 13490004101)) (node (lf 8633859947400709554314) (lf 8855419039062914973748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514207752328) (lf 630578721601978376) (lf 110514207752328) (lf 110514207752328)) (node (lf 130857655943338) (lf 909809594007109654) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 11879456909) (lf 1008916277022687304) (lf 11879456909) (lf 11879456909)) (node (lf 3959840803) (lf 8634085132875273601078) (lf 3959840803) (lf 3959840803)) (node (lf 16040845519) (lf 101164197412872) (lf 16040845519) (lf 16040845519)) (node (lf 17114800375) (lf 828759099197227040) (lf 17114800375) (lf 17114800375))) (node (node (lf 101165137297544) (lf 1080992562758418538) (lf 101165137297544) (lf 101165137297544)) (node (lf 12819325099) (lf 1144024264971190336) (lf 12819325099) (lf 12819325099)) (node (lf 14967005335) (lf 828752500785184780) (lf 14967005335) (lf 14967005335)) (node (lf 3244321) (lf 7453367402570055188518) (lf 3244321) (lf 3244321))) (node (node (lf 15235063971) (lf 9150611975841031946284) (lf 15235063971) (lf 15235063971)) (node (lf 46734412161093) (lf 9371900864724097204300) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332622835744) (lf 7305649324896429572116) (lf 53332622835744) (lf 53332622835744)) (node (lf 900814492534374444) (lf 882809992917844030) (lf 900814492534374444) (lf 900814492534374444)))))) (node (node (node (node (node (lf 155653) (lf 981879286095626284) (lf 1071961177267748926) (lf 155653)) (node (lf 15235113123) (lf 9150666019036560490540) (lf 15235113123) (lf 15235113123)) (node (lf 97926681115943860034904068) (lf 8855464088253328293964) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709957996704) (lf 7453250299084138692628) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1138699) (lf 1053942377691824182) (lf 1071971067906162768) (lf 1138699)) (node (lf 26941055131685) (lf 8855446060660679245876) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829174317131) (lf 666607518621007880) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826572574827) (lf 82470352125974) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11879587985) (lf 1053952273296474184) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 8855464076158700388406) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192783) (lf 7305793433487435923464) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023607) (lf 891813892027105312) (lf 2023607) (lf 2023607))) (node (node (lf 6107160603) (lf 1144050653854679160) (lf 6107160603) (lf 6107160603)) (node (lf 105015911276699) (lf 1008922871206674496) (lf 105015911276699) (lf 105015911276699)) (node (lf 16577519767) (lf 7305658327697637818380) (lf 16577519767) (lf 16577519767)) (node (lf 3211559) (lf 909818390100131878) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 900818886352863243) (lf 122058139566174) (lf 1597575)) (node (lf 15369412773) (lf 8043618184630142189620) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172896167502018) (lf 9150611997831264501844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57181383442500) (lf 909808494495481876) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 774698310208405636) (lf 954865384912748602) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 792728653582860428) (lf 8043618185729653817398) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043708269824413548682) (lf 7453178234893030866952) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773485231) (lf 828755800259641370) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161240211) (lf 981901276059746388) (lf 14161240211) (lf 14161240211)) (node (lf 12416622741) (lf 1116994970222854202) (lf 12416622741) (lf 12416622741)) (node (lf 123709085556937) (lf 936823495189987336) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826371108926) (lf 7674755349754201849888) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 1744994316) (lf 8412535047308448284716) (lf 1744994316) (lf 1744994316)) (node (lf 69823350956063) (lf 1144039658134208576) (lf 69823350956063) (lf 69823350956063)) (node (lf 51683154083914) (lf 891813890684928012) (lf 51683154083914) (lf 51683154083914)) (node (lf 3277119) (lf 101166478983210) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630814725) (lf 1080962874132037643) (lf 8781560010671462629438) (lf 4630814725)) (node (lf 12416508041) (lf 1144013269854847028) (lf 12416508041) (lf 12416508041)) (node (lf 1646665) (lf 8634103170363527299168) (lf 1646665) (lf 1646665)) (node (lf 531485236149370918) (lf 720658409657204758) (lf 531485236149370918) (lf 531485236149370918))) (node (node (lf 1187975) (lf 116553870213127) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 8043681236124437119030) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 6272640657369000624136) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507191877809) (lf 7453340374375221149722) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256632915856606773254) (lf 1026940571136852058) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091751) (lf 8412670162993851039802) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 7305577262904345001996) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 8781442902787499622436) (lf 3178761) (lf 3178761))) (node (node (lf 14966595743) (lf 7822320301741961707564) (lf 14966595743) (lf 14966595743)) (node (lf 1144019321196298398) (lf 9371900862525073948744) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 69825364451359) (lf 909804096448970764) (lf 69825364451359) (lf 69825364451359)) (node (lf 3342673) (lf 936842186887659562) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 900819985864507403) (lf 909835983359918150) (lf 1237127)) (node (lf 58827831861283) (lf 9371864822732938641460) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729259970569) (lf 9372063014101892137072) (lf 57729259970569) (lf 57729259970569)) (node (lf 58830516477995) (lf 7453340372176197894166) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731789) (lf 139646432968715) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 8412670160794827784246) (lf 11879686289) (lf 11879686289)) (node (lf 7449731143) (lf 8781415865796572561416) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 1071941381092212762) (lf 1859795) (lf 1859795))) (node (node (lf 12416376981) (lf 1117015862219309152) (lf 12416376981) (lf 12416376981)) (node (lf 1515701) (lf 9150666026733141884986) (lf 1515701) (lf 1515701)) (node (lf 48384216547396) (lf 7231817308207136849932) (lf 48384216547396) (lf 48384216547396)) (node (lf 3162391) (lf 7231889380094826070054) (lf 3162391) (lf 3162391))) (node (node (lf 15100813471) (lf 8634058105779951190060) (lf 15100813471) (lf 15100813471)) (node (lf 15235326147) (lf 8855491107652069310536) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612319) (lf 693635712381304852) (lf 140202699612319) (lf 140202699612319)) (node (lf 3219847) (lf 891809489148756016) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286731) (lf 1116987273641295879) (lf 108863999901766) (lf 286731)) (node (lf 55528357404707) (lf 7379517383576880857140) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907840311491) (lf 9150666036628746534988) (lf 125907840311491) (lf 125907840311491)) (node (lf 827491) (lf 855785094202769428) (lf 827491) (lf 827491))) (node (node (lf 614411) (lf 1116992771199516679) (lf 614411) (lf 614411)) (node (lf 26391299309604) (lf 8855464075059188760628) (lf 26391299309604) (lf 26391299309604)) (node (lf 58829979639883) (lf 7305586267904576503816) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574799) (lf 7010483408616565243930) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1204243) (lf 1117002667811340360) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 9150639002936354357302) (lf 12550824099) (lf 12550824099)) (node (lf 53331750395921) (lf 882780300735184904) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121139304) (lf 7305766425083811184672) (lf 8121139304) (lf 8121139304))) (node (node (lf 120409073901723) (lf 7822230229749414133804) (lf 120409073901723) (lf 120409073901723)) (node (lf 1532077) (lf 1117009263874179136) (lf 1532077) (lf 1532077)) (node (lf 135254024700054) (lf 828755799320117260) (lf 135254024700054) (lf 135254024700054)) (node (lf 3162411) (lf 999890383050309670) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 981883684142137396) (lf 7674728344649111994430) (lf 1335443)) (node (lf 1368103) (lf 8855274923874838855732) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 9371999948313946046548) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 936830092259754004) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 918828891447050372) (lf 1026922978950807610) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228259887) (lf 8855274924974350483510) (lf 4228259887) (lf 4228259887)) (node (lf 8634058124478159274122) (lf 6493974564656153624584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372026984762365821102) (lf 828759098794573850) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5704425491) (lf 1026937272333533268) (lf 5704425491) (lf 5704425491)) (node (lf 1499191) (lf 8043681238323460374586) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 74773770731528) (lf 123709085556881) (lf 123709085556881)) (node (lf 140204243271870) (lf 8781559994178788212768) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214846487) (lf 9371765739143089799212) (lf 2214846487) (lf 2214846487)) (node (lf 96114251527134608856825886) (lf 7822338331533634011208) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245066955) (lf 1071957875780075532) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195205) (lf 7453340383171314171946) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 1116991671687872523) (lf 999903577189843006) (lf 10000375941)) (node (lf 12416589961) (lf 8265042163909842763828) (lf 12416589961) (lf 12416589961)) (node (lf 40136939708425) (lf 9150639026026098540640) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032805) (lf 7453232285785140805654) (lf 8121032805) (lf 8121032805))) (node (node (lf 1302667) (lf 119856096297024) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 8855337975369133785142) (lf 16040452263) (lf 16040452263)) (node (lf 114362968260748) (lf 7305658325498614562824) (lf 114362968260748) (lf 114362968260748)) (node (lf 132507124760752) (lf 7453367395972985421850) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10256632915856606773254) (lf 1117012562409111563) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642841255) (lf 8855419042361449857082) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745107) (lf 8191020978444014092300) (lf 1745107) (lf 1745107)) (node (lf 3293449) (lf 7231979450987862016036) (lf 3293449) (lf 3293449))) (node (node (lf 12819095703) (lf 9371846803936382615596) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 8855419050058031251528) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321435) (lf 936825694213242892) (lf 15101321435) (lf 15101321435)) (node (lf 3277145) (lf 855785096081817648) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1188959098322862084) (lf 954863182198259723) (lf 8781587036667273412678) (lf 1188959098322862084)) (node (lf 90068884532267569981440010) (lf 8634031088580233429044) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57730333745161) (lf 6051162634893771505672) (lf 57730333745161) (lf 57730333745161)) (node (lf 58830449360938) (lf 7453367393773962166294) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 3288473609) (lf 918844284475113544) (lf 3288473609) (lf 3288473609)) (node (lf 1080961229026328720) (lf 9371900852629469298742) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14966989007) (lf 792708307113869320) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 738678305724858400) (lf 2023543) (lf 2023543))) (node (node (lf 10805747849) (lf 1080989262411497483) (lf 10805747849) (lf 10805747849)) (node (lf 34638576050203) (lf 954873077803057216) (lf 34638576050203) (lf 34638576050203)) (node (lf 117112149942421) (lf 693631315408535564) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293463) (lf 8781442903887011250214) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 8412724198492798189612) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 9372026963314640552008) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 7010483405318030360596) (lf 1843297) (lf 1843297)) (node (lf 819749699241558060) (lf 909823887658270768) (lf 819749699241558060) (lf 819749699241558060))))) (node (node (node (node (lf 1106053) (lf 819754097288069172) (lf 111063023157322) (lf 1106053)) (node (lf 10773132750418740527108) (lf 8412535051706494795828) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713432342661) (lf 9371927890719907987540) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789635) (lf 855765298966937620) (lf 15369789635) (lf 15369789635))) (node (node (lf 1663115) (lf 1144014369366392843) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 9150639001836842729524) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813212455107) (lf 5903651732698609958920) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523735087) (lf 828752501724708890) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 954875280517398604) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 900822184887844922) (lf 29140480991253) (lf 29140480991253)) (node (lf 101553901350691461298454544) (lf 8191246156226359771144) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712122552) (lf 8191210140623480274976) (lf 16712122552) (lf 16712122552))) (node (node (lf 981886983952621706) (lf 8855247897879028072492) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 35738356244535) (lf 1117012562409111616) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526963769429) (lf 765688908372852748) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178801) (lf 7010555475006696325162) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 1008905281906409524) (lf 7453376422963449479230) (lf 1089541)) (node (lf 12282290339) (lf 918833285130879028) (lf 12282290339) (lf 12282290339)) (node (lf 4899528771) (lf 9150593986731289870426) (lf 4899528771) (lf 4899528771)) (node (lf 125909249589412) (lf 828747003898052630) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 647185) (lf 1116994970222805003) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 954863182198341686) (lf 7449468971) (lf 7449468971)) (node (lf 42336231399437) (lf 720650713075810312) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 8781442897289941483546) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295408787) (lf 1080980467862077524) (lf 14295408787) (lf 14295408787)) (node (lf 279253416822489110) (lf 8855337977568157040698) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 132505178546321) (lf 5903624713299868942348) (lf 132505178546321) (lf 132505178546321)) (node (lf 3162371) (lf 7010528450110397169700) (lf 3162371) (lf 3162371))) (node (node (lf 4228112411) (lf 9150422824656682041388) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 8633995070778330677320) (lf 105015911309471) (lf 105015911309471)) (node (lf 122060489179290) (lf 855760900920426508) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260743) (lf 7305793452179133595690) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 837769590141796359) (lf 7674737355146901635140) (lf 13221666949)) (node (lf 101166211170440) (lf 9150485879449511854132) (lf 101166211170440) (lf 101166211170440)) (node (lf 57730333745223) (lf 9372063005305799114848) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032777) (lf 765694407004733462) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433735) (lf 125351036977163) (lf 1433735) (lf 1433735)) (node (lf 35737416605713) (lf 8043699250522946633782) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436465227) (lf 8781397851398063046664) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 7674755346455666966554) (lf 974899) (lf 974899))) (node (node (lf 12282224791) (lf 1026943869403299936) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 8855446063959214129210) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794259) (lf 7305586270103599759372) (lf 1794259) (lf 1794259)) (node (lf 3244301) (lf 7453367401470543560740) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 9150503889449974857772) (lf 1318945) (lf 1318945)) (node (lf 4362469408) (lf 8634085142770878251080) (lf 4362469408) (lf 4362469408)) (node (lf 17114603743) (lf 7453160227091591118868) (lf 17114603743) (lf 17114603743)) (node (lf 3318163) (lf 101166881636400) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188989885118226438) (lf 1008906378532012039) (lf 999907975907491910) (lf 1188989885118226438)) (node (lf 129204361715875) (lf 8265123228703135580212) (lf 129204361715875) (lf 129204361715875)) (node (lf 114362699792580) (lf 7305541231908302716936) (lf 114362699792580) (lf 114362699792580)) (node (lf 129207851638955) (lf 891795196571336726) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436219409) (lf 954873081494143048) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 9150566945342316298294) (lf 3557187619) (lf 3557187619)) (node (lf 16040714443) (lf 909828288926007304) (lf 16040714443) (lf 16040714443)) (node (lf 1040503) (lf 7305676353091263610912) (lf 1040503) (lf 1040503))) (node (node (lf 828750302433935496) (lf 1144039658738401380) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 34088820228122) (lf 1053952271081603136) (lf 34088820228122) (lf 34088820228122)) (node (lf 117112082825364) (lf 7305631306099873546252) (lf 117112082825364) (lf 117112082825364)) (node (lf 3277083) (lf 101166210678822) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 9371954890327439704108) (lf 11208532131) (lf 11208532131)) (node (lf 46734412128323) (lf 8634031101774372962380) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332287299617) (lf 8781370836397368541204) (lf 53332287299617) (lf 53332287299617)) (node (lf 94567060209708) (lf 96764003287088) (lf 94567060209708) (lf 94567060209708))))) (node (node (node (node (lf 1597573) (lf 98965106720820) (lf 114361558040656) (lf 1597573)) (node (lf 15369281699) (lf 9371765743541136310324) (lf 15369281699) (lf 15369281699)) (node (lf 125908377247941) (lf 9150593983432754987092) (lf 125908377247941) (lf 125908377247941)) (node (lf 1053967672365564066) (lf 7453376399873705295892) (lf 1053967672365564066) (lf 1053967672365564066))) (node (node (lf 5167751181) (lf 900822189115768890) (lf 5167751181) (lf 5167751181)) (node (lf 11879686309) (lf 9372062981116543303732) (lf 11879686309) (lf 11879686309)) (node (lf 129206375243971) (lf 6493947543058389352456) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090799) (lf 7305658335394219212826) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 1080976070084001868) (lf 14161191059) (lf 14161191059)) (node (lf 3557064724) (lf 1008908577555349562) (lf 3557064724) (lf 3557064724)) (node (lf 132505178595533) (lf 909801897425715208) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438225983) (lf 7453376406470775062560) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812111373) (lf 7379517379178834346028) (lf 1812111373) (lf 1812111373)) (node (lf 35738356211759) (lf 1144037459110920256) (lf 35738356211759) (lf 35738356211759)) (node (lf 1794139) (lf 792710506137124876) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 8781442906086034505770) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 1053941277911760948) (lf 8781541996272953114686) (lf 4630585349)) (node (lf 12416508069) (lf 1026919677798383668) (lf 12416508069) (lf 12416508069)) (node (lf 13490512067) (lf 9371972930014716657754) (lf 13490512067) (lf 13490512067)) (node (lf 7449944103) (lf 693636811892932630) (lf 7449944103) (lf 7449944103))) (node (node (lf 647199) (lf 109960223064128) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 1116992771199598646) (lf 11879702699) (lf 11879702699)) (node (lf 42336164282380) (lf 6493992579054663139336) (lf 42336164282380) (lf 42336164282380)) (node (lf 62129789796432) (lf 101165405241370) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 14295670933) (lf 1117009263874179083) (lf 14295670933) (lf 14295670933)) (node (lf 531458844581478422) (lf 8855355991966666555450) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 8855378520966094717072) (lf 6493920523659648335884) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3260675) (lf 765702103586127908) (lf 3260675) (lf 3260675))) (node (node (lf 6375858207) (lf 1008900880973955116) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833775) (lf 8412670170690432434248) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690034767) (lf 7674737324360576057356) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178833) (lf 7674755355251759988778) (lf 3178833) (lf 3178833)))) (node (node (node (lf 188423) (lf 100064618348598) (lf 936856481612562500) (lf 188423)) (node (lf 58827026571307) (lf 8412634130898297126964) (lf 58827026571307) (lf 58827026571307)) (node (lf 57729796874309) (lf 9372026978707803340900) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 909828289865531414) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695919) (lf 131950724382784) (lf 1695919) (lf 1695919)) (node (lf 11216124835161333678096) (lf 9150503894947532996662) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5302214727) (lf 7305676339897124077576) (lf 5302214727) (lf 5302214727)) (node (lf 64877763379250) (lf 8781559990880253329434) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 12282159251) (lf 1080987064931844192) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 9150611983537613340730) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698569875) (lf 6125012663782550487052) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 909817291662245924) (lf 3244303) (lf 3244303))) (node (node (lf 6509830161) (lf 8634031084182186917932) (lf 6509830161) (lf 6509830161)) (node (lf 5033746499) (lf 8634103157169387765832) (lf 5033746499) (lf 5033746499)) (node (lf 14967070927) (lf 828747003763834900) (lf 14967070927) (lf 14967070927)) (node (lf 3285391) (lf 7453340386469849055280) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13490004101) (lf 1026920777309929479) (lf 999910174259609674) (lf 13490004101)) (node (lf 8633913991695816810634) (lf 9150566944242804670516) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114362699792520) (lf 6124985639985762959368) (lf 114362699792520) (lf 114362699792520)) (node (lf 129207784521898) (lf 909809595080851478) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14026940557) (lf 1026930672914726919) (lf 14026940557) (lf 14026940557)) (node (lf 3959840787) (lf 8855446061760190873654) (lf 3959840787) (lf 3959840787)) (node (lf 1712209) (lf 7231979435594699227144) (lf 1712209) (lf 1712209)) (node (lf 2040055) (lf 7305703374689027883040) (lf 2040055) (lf 2040055))) (node (node (lf 101165808402568) (lf 1117021359777448042) (lf 101165808402568) (lf 101165808402568)) (node (lf 12819325083) (lf 954875276826345536) (lf 12819325083) (lf 12819325083)) (node (lf 14161600663) (lf 7010501415318493364236) (lf 14161600663) (lf 14161600663)) (node (lf 3277089) (lf 7453376409769309945894) (lf 3277089) (lf 3277089))) (node (node (lf 11476983971) (lf 9371972904725949218860) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 9150566957436944203852) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332220182560) (lf 7453223277486374420500) (lf 53332220182560) (lf 53332220182560)) (node (lf 900814492802809900) (lf 891817192172601406) (lf 900814492802809900) (lf 900814492802809900)))))) (node (node (node (node (node (lf 286725) (lf 1008900883859898412) (lf 909834889216999492) (lf 286725)) (node (lf 8338730055520019054755) (lf 9372062976718496792620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853827) (lf 9150611993433217990732) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709957996704) (lf 765693306419363860) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 106507) (lf 1080963975187660854) (lf 122052770775128) (lf 106507)) (node (lf 26941055131661) (lf 9150593965840568942644) (lf 26941055131661) (lf 26941055131661)) (node (lf 50032947060803) (lf 6124994647185017716744) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929871) (lf 1071939182068957206) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14027071633) (lf 1080973870792310856) (lf 14027071633) (lf 14027071633)) (node (lf 12550856883) (lf 9150611981338590085174) (lf 12550856883) (lf 12550856883)) (node (lf 53331750395977) (lf 7453367386077380771848) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 909828290536620064) (lf 2039929) (lf 2039929))) (node (node (lf 6107389979) (lf 1144050654123114616) (lf 6107389979) (lf 6107389979)) (node (lf 105015911211163) (lf 1026937269984591936) (lf 105015911211163) (lf 105015911211163)) (node (lf 135254830104774) (lf 7453232280287582666764) (lf 135254830104774) (lf 135254830104774)) (node (lf 3227943) (lf 909818391173873702) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 918833289358835764) (lf 130854232637544) (lf 1204363)) (node (lf 15369281669) (lf 8264979113515059462196) (lf 15369281669) (lf 15369281669)) (node (lf 7822338331541218279556) (lf 9371972926716181774420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57181383442468) (lf 8191264177221939052564) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 918813498284261508) (lf 981886982677020730) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1433647) (lf 8264979114614571089974) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 693629115311538184) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1144046262788374734) (lf 7305676349792728727578) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 7748434236364146507923) (lf 981901276328181844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 1144016568389730362) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579145) (lf 936823496263729160) (lf 132505178579145) (lf 132505178579145)) (node (lf 140204310388959) (lf 909815091565248544) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2147647500) (lf 8633895976193365557292) (lf 2147647500) (lf 2147647500)) (node (lf 34638576148511) (lf 1117021358502264896) (lf 34638576148511) (lf 34638576148511)) (node (lf 51683154083866) (lf 909828289194442764) (lf 51683154083866) (lf 51683154083866)) (node (lf 3309887) (lf 101166479114282) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9463472261) (lf 1080962875944468532) (lf 936853182003937342) (lf 9463472261)) (node (lf 12416589989) (lf 7527172400960118521908) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453701) (lf 8855464099248444571744) (lf 44535120453701) (lf 44535120453701)) (node (lf 531481937211605030) (lf 7453223278585886048278) (lf 531481937211605030) (lf 531481937211605030))) (node (node (lf 1302673) (lf 116557292929088) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 8265042165009354391606) (lf 12819226795) (lf 12819226795)) (node (lf 114912724033677) (lf 6494001586253917896712) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175186128) (lf 855768597501820954) (lf 16175186128) (lf 16175186128))) (node (node (lf 1252017190627065862) (lf 1053962168901124186) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105015777091735) (lf 8855392020763685584954) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107603027) (lf 7453151215494289850380) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 855785095276511268) (lf 3211529) (lf 3211529))) (node (node (lf 10671579287) (lf 8265042159511796252716) (lf 10671579287) (lf 10671579287)) (node (lf 1144019321196232862) (lf 8265123239698251857992) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12913153249393756454942) (lf 8191264172823892541452) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277139) (lf 999892582073565226) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1368199) (lf 900819990360948790) (lf 8781560015069509140550) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 8043735278220454035508) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333810761) (lf 5460866824533992112136) (lf 57730333810761) (lf 57730333810761)) (node (lf 60480320979018) (lf 855766398478565398) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 3288473613) (lf 139647305891904) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 8634031089679745056822) (lf 16174686381) (lf 16174686381)) (node (lf 7449862223) (lf 7010555456314998652936) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 1071941381092343834) (lf 1859763) (lf 1859763))) (node (node (lf 10805764233) (lf 1144037459715145824) (lf 10805764233) (lf 10805764233)) (node (lf 16711622837) (lf 9372026955618059157562) (lf 16711622837) (lf 16711622837)) (node (lf 48384216547348) (lf 7305604284502109274124) (lf 48384216547348) (lf 48384216547348)) (node (lf 3211543) (lf 7453250308979743342630) (lf 3211543) (lf 3211543))) (node (node (lf 15100813457) (lf 8855419034664868462636) (lf 15100813457) (lf 15100813457)) (node (lf 13624729795) (lf 9150639012831959007304) (lf 13624729795) (lf 13624729795)) (node (lf 17114587343) (lf 8781343814799604269076) (lf 17114587343) (lf 17114587343)) (node (lf 98965375057927) (lf 891809490222497840) (lf 98965375057927) (lf 98965375057927))))) (node (node (node (node (lf 548875) (lf 1116987273641295883) (lf 108864000032838) (lf 548875)) (node (lf 29140078338053) (lf 7822239241346715402292) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377182403) (lf 8265123246295321624660) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 909828289731313684) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155211) (lf 1116992772206690358) (lf 1155211) (lf 1155211)) (node (lf 26391299309580) (lf 9150611980239078457396) (lf 26391299309580) (lf 26391299309580)) (node (lf 58829979607107) (lf 7453160220494521352200) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523735147) (lf 7305631313796454940698) (lf 8523735147) (lf 8523735147))) (node (node (lf 1543675923) (lf 1117002668079775816) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 9150666024534118629430) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192777) (lf 7453376393276635529224) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121139288) (lf 7453340377673756033056) (lf 8121139288) (lf 8121139288))) (node (node (lf 120409073868947) (lf 8264952087519248678956) (lf 120409073868947) (lf 120409073868947)) (node (lf 1482925) (lf 1144030862041055296) (lf 1482925) (lf 1482925)) (node (lf 135254830006422) (lf 7010528436916257636364) (lf 135254830006422) (lf 135254830006422)) (node (lf 3195179) (lf 91266445148198) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 1008905279020367879) (lf 882809986475393086) (lf 1597587)) (node (lf 3691372583) (lf 9150422829054728552500) (lf 3691372583) (lf 3691372583)) (node (lf 8412670172896167501956) (lf 9150666041026793046100) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369781444) (lf 999880487445659668) (lf 15369781444) (lf 15369781444))) (node (node (lf 139275) (lf 1053944576715079738) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 9150422830154240180278) (lf 7449485359) (lf 7449485359)) (node (lf 1679437) (lf 828750301493461000) (lf 1679437) (lf 1679437)) (node (lf 1144046262788145326) (lf 7010555466210603302938) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 3556941829) (lf 1026937272601968724) (lf 3556941829) (lf 3556941829)) (node (lf 30239992635415) (lf 8265042167208377647162) (lf 30239992635415) (lf 30239992635415)) (node (lf 132505178579089) (lf 1071931485487693832) (lf 132505178579089) (lf 132505178579089)) (node (lf 140204243140798) (lf 87967910264864) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 4228128799) (lf 837764092986343468) (lf 4228128799) (lf 4228128799)) (node (lf 96114251527134608588390430) (lf 8043699260418551283784) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245001371) (lf 7231979437793722482700) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227973) (lf 855777393594843178) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 1116991672963498036) (lf 104460584681534) (lf 11074117765)) (node (lf 828759099600830600) (lf 8412616116499787612212) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852103) (lf 9371999954911015813216) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258185) (lf 6494019608349008805910) (lf 7047258185) (lf 7047258185))) (node (node (lf 1433739) (lf 123154362794048) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 9150485880549023481910) (lf 16040583343) (lf 16040583343)) (node (lf 112713499443340) (lf 7453232278088559411208) (lf 112713499443340) (lf 112713499443340)) (node (lf 16174940336) (lf 7453376403172240179226) (lf 16174940336) (lf 16174940336))) (node (node (lf 10671546515) (lf 1117012563684425818) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 9150566947541339553850) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698586323) (lf 666609717644263436) (lf 14698586323) (lf 14698586323)) (node (lf 3326217) (lf 7453340379872779288612) (lf 3326217) (lf 3326217))) (node (node (lf 14966579351) (lf 8412634126500250615852) (lf 14966579351) (lf 14966579351)) (node (lf 4362584112) (lf 9150566955237920948296) (lf 4362584112) (lf 4362584112)) (node (lf 123710025195727) (lf 999876089399148556) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162463) (lf 891813893100847152) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9740205138888510980100) (lf 954863185889493046) (lf 999907975236354118) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 8855392017465150701620) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455614661) (lf 6124949611188743929864) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411962059) (lf 7453376400973216923670) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957257) (lf 954873077803057159) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 8265123229802647207990) (lf 1466419) (lf 1466419)) (node (lf 16040730831) (lf 792708308187611144) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 7305658338692754096160) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416458901) (lf 1080989264223535204) (lf 12416458901) (lf 12416458901)) (node (lf 32439015923739) (lf 981894675969933376) (lf 32439015923739) (lf 32439015923739)) (node (lf 14295908548) (lf 6272613637970259607564) (lf 14295908548) (lf 14295908548)) (node (lf 3326231) (lf 855785095410728998) (lf 3326231) (lf 3326231))) (node (node (lf 2885984291) (lf 8634085127377715462188) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 9372062992111659581512) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018385) (lf 7305631310497920057364) (lf 53332690018385) (lf 53332690018385)) (node (lf 819749693805658123) (lf 909823888732012592) (lf 819749693805658123) (lf 819749693805658123))))) (node (node (node (node (lf 1138821) (lf 819754097556504628) (lf 999910180299456586) (lf 1138821)) (node (lf 10773348923200854310916) (lf 8633895980591412068404) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377215173) (lf 8412724220483030745172) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789603) (lf 855765300040679444) (lf 15369789603) (lf 15369789603))) (node (node (lf 1155085) (lf 1144014370239397942) (lf 1155085) (lf 1155085)) (node (lf 11879686315) (lf 9371999930721760002100) (lf 11879686315) (lf 11879686315)) (node (lf 120410416455883) (lf 6051225685288554807304) (lf 120410416455883) (lf 120410416455883)) (node (lf 110621361578709332567638062) (lf 7305649328194964455450) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10134659219) (lf 981896878281670732) (lf 10134659219) (lf 10134659219)) (node (lf 3557179428) (lf 918836583665762362) (lf 3557179428) (lf 3557179428)) (node (lf 101553901350691461164236816) (lf 891787499989942280) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16712122552) (lf 7305793446681575456800) (lf 16712122552) (lf 16712122552))) (node (node (lf 981886983751221386) (lf 9150395803058917769260) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738356244527) (lf 1144034160575987776) (lf 35738356244527) (lf 35738356244527)) (node (lf 66526426865737) (lf 765688909446594572) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211569) (lf 7453277332776530870314) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 1026919680147488820) (lf 7674737351848366751806) (lf 872488965)) (node (lf 12282355879) (lf 954862082686713908) (lf 12282355879) (lf 12282355879)) (node (lf 5302198343) (lf 8634103167064992415834) (lf 5302198343) (lf 5302198343)) (node (lf 15369535652) (lf 7010456384819777716246) (lf 15369535652) (lf 15369535652))) (node (node (lf 253963) (lf 1116994971498381370) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 981884780365217846) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 720650714149552136) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913457) (lf 855785094605422618) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136283283) (lf 1080980466318344203) (lf 117110136283283) (lf 117110136283283)) (node (lf 531458844581576742) (lf 9150485882748046737466) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 132506252353681) (lf 6051198665889813790732) (lf 132506252353681) (lf 132506252353681)) (node (lf 3195139) (lf 7305676355290286866468) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 9371783753541599313964) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866551) (lf 9150503904843137646664) (lf 140200551866551) (lf 140200551866551)) (node (lf 120410617757850) (lf 855760901994168332) (lf 120410617757850) (lf 120410617757850)) (node (lf 3342663) (lf 7453367404769078444074) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 837769595309211702) (lf 891820484265033796) (lf 13221798021)) (node (lf 101166882275464) (lf 9371846808334429126708) (lf 101166882275464) (lf 101166882275464)) (node (lf 48933166964745) (lf 9150639028225121796196) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642341) (lf 7453277321781414592534) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695879) (lf 125353654517824) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 8265060179407863906358) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465223) (lf 6494019600652427411464) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 909811793030365210) (lf 811091) (lf 811091))) (node (node (lf 1302679) (lf 1026943867054456843) (lf 1302679) (lf 1302679)) (node (lf 9076653869361651925142) (lf 9150593969139103825978) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728707) (lf 7453160222693544607756) (lf 1728707) (lf 1728707)) (node (lf 3293453) (lf 7453376408669798318116) (lf 3293453) (lf 3293453))) (node (node (lf 6509830175) (lf 9371864818334892130348) (lf 6509830175) (lf 6509830175)) (node (lf 1597507) (lf 8855446071655795523656) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 675621313871790100) (lf 15101321375) (lf 15101321375)) (node (lf 3342687) (lf 999900284157935664) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9731907717) (lf 1008906381149601846) (lf 1071965570348154950) (lf 9731907717)) (node (lf 129205167022243) (lf 8412697181293080428596) (lf 129205167022243) (lf 129205167022243)) (node (lf 936859236700815496) (lf 7453115184498247565320) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857656139978) (lf 8781541974282720559126) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 9731940489) (lf 981894679258415176) (lf 9731940489) (lf 9731940489)) (node (lf 3557187603) (lf 9371927874227233570870) (lf 3557187603) (lf 3557187603)) (node (lf 14966972615) (lf 936849886690279432) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 7453250305681208459296) (lf 8523800631) (lf 8523800631))) (node (node (lf 87970997764232) (lf 1144039658134208523) (lf 87970997764232) (lf 87970997764232)) (node (lf 32438948806682) (lf 1080973869248479296) (lf 32438948806682) (lf 32438948806682)) (node (lf 14295793812) (lf 7453205258689818394636) (lf 14295793812) (lf 14295793812)) (node (lf 3293467) (lf 1071957877524906022) (lf 3293467) (lf 3293467))) (node (node (lf 11476967587) (lf 8634103141776224976940) (lf 11476967587) (lf 11476967587)) (node (lf 55530505150531) (lf 8855392030659290234956) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332622901328) (lf 6272631656766815633428) (lf 53332622901328) (lf 53332622901328)) (node (lf 94562295316491) (lf 1071953475720118320) (lf 94562295316491) (lf 94562295316491))))) (node (node (node (node (lf 1138823) (lf 98960341893131) (lf 114361558171728) (lf 1138823)) (node (lf 125905692565667) (lf 837768491032854580) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 9371954912317672259668) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 891794095985967124) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 900822189384204346) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 837769590544482358) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314784459) (lf 828747002958528520) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203907735759) (lf 7453232287984164061210) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403111059) (lf 1117004865827602443) (lf 10403111059) (lf 10403111059)) (node (lf 12148170917) (lf 1026922976333267002) (lf 12148170917) (lf 12148170917)) (node (lf 123709085573321) (lf 8191264170624869285896) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826908110942) (lf 7674737335355692335136) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 2214764557) (lf 7822239236948668891180) (lf 2214764557) (lf 2214764557)) (node (lf 35738356211743) (lf 1053967664244621376) (lf 35738356211743) (lf 35738356211743)) (node (lf 52232909905995) (lf 792710507210866700) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195187) (lf 855785095679164458) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409392645) (lf 1053941278180196404) (lf 7674755366246876266558) (lf 1409392645)) (node (lf 11208532105) (lf 1053941275965259828) (lf 11208532105) (lf 11208532105)) (node (lf 13893181639) (lf 9150639022727563657306) (lf 13893181639) (lf 13893181639)) (node (lf 7047012391) (lf 8191048005539336503318) (lf 7047012391) (lf 7047012391))) (node (node (lf 647215) (lf 109960491499584) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 1144014369366474806) (lf 11879702695) (lf 11879702695)) (node (lf 43985633050636) (lf 7305649318299359805448) (lf 43985633050636) (lf 43985633050636)) (node (lf 62129789796400) (lf 101165405372442) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 117110136283269) (lf 1117009265149542484) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091763) (lf 9150503897146556252218) (lf 105015777091763) (lf 105015777091763)) (node (lf 8855446076609906966672) (lf 828743704692031500) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3293443) (lf 7010555471708161441828) (lf 3293443) (lf 3293443))) (node (node (lf 10805829787) (lf 1053936877918748716) (lf 10805829787) (lf 10805829787)) (node (lf 140200551833759) (lf 8634031099575349706824) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701915) (lf 891789697939456012) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211601) (lf 909820589123387434) (lf 3211601) (lf 3211601)))) (node (node (node (lf 319495) (lf 100059853537291) (lf 999906875724726340) (lf 319495)) (node (lf 58826892337187) (lf 8633995059783214399540) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535120437257) (lf 9372063007504822370404) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860028488) (lf 101165136805910) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 7600842271574581133446) (lf 136348502523968) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702701) (lf 9371864823832450269238) (lf 11879702701) (lf 11879702701)) (node (lf 6375989323) (lf 7453250292487068925960) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 936833390794637338) (lf 2023651) (lf 2023651))) (node (node (lf 12282224791) (lf 1080987065200279648) (lf 12282224791) (lf 12282224791)) (node (lf 12416639157) (lf 9371972912422530613306) (lf 12416639157) (lf 12416639157)) (node (lf 1744981) (lf 6272586616372495335436) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 936838888352776228) (lf 3260687) (lf 3260687))) (node (node (lf 6510092321) (lf 8855392013067104190508) (lf 6510092321) (lf 6510092321)) (node (lf 13356277955) (lf 8855464086054305038408) (lf 13356277955) (lf 13356277955)) (node (lf 17114587355) (lf 7010456383720266088468) (lf 17114587355) (lf 17114587355)) (node (lf 3309935) (lf 7453367408067613327408) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1187977) (lf 1026920779659116598) (lf 111057654448202) (lf 1187977)) (node (lf 8633913990596238000266) (lf 9371927873127721943092) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114362699776136) (lf 7305577260705321746440) (lf 114362699776136) (lf 114362699776136)) (node (lf 1071985919098699946) (lf 8781559988681230073878) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10805715081) (lf 1026930675263766600) (lf 10805715081) (lf 10805715081)) (node (lf 92484965266054652776169490) (lf 9150593966940080570422) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750412365) (lf 7305766411889671651336) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130743) (lf 7453277327278972731424) (lf 16712130743) (lf 16712130743))) (node (node (lf 101165808386184) (lf 1144042957541720170) (lf 101165808386184) (lf 101165808386184)) (node (lf 12550824107) (lf 1053954470104891456) (lf 12550824107) (lf 12550824107)) (node (lf 16577716423) (lf 7453223273088327909388) (lf 16577716423) (lf 16577716423)) (node (lf 3195173) (lf 891803991590617126) (lf 3195173) (lf 3195173))) (node (node (lf 12013854883) (lf 8855491092258906521644) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 8634085144969901506636) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025113761) (lf 738671708655091732) (lf 123710025113761) (lf 123710025113761)) (node (lf 918828891043889196) (lf 909831590682116158) (lf 918828891043889196) (lf 918828891043889196)))))) (node (node (node (node (node (lf 548869) (lf 1026915282369413164) (lf 909835988728627270) (lf 548869)) (node (lf 1351717) (lf 6863008549512073887796) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 9371972922318135263308) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101198496) (lf 7453277320681902964756) (lf 15101198496) (lf 15101198496))) (node (node (lf 221195) (lf 1080963973643681803) (lf 1071978764487606360) (lf 221195)) (node (lf 24741897609229) (lf 9371954894725486215220) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829040083011) (lf 6272568599774962565128) (lf 58829040083011) (lf 58829040083011)) (node (lf 8523751535) (lf 6272613645666841002010) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027202705) (lf 1080973871060746312) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 9371972910223507357750) (lf 12282388643) (lf 12282388643)) (node (lf 62127843418185) (lf 7674728314962298044424) (lf 62127843418185) (lf 62127843418185)) (node (lf 66528440295513) (lf 101165807894560) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 85232590957989897410068490) (lf 810742495222071340) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 1053958868151468096) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122059885166742) (lf 747674509863337996) (lf 122059885166742) (lf 122059885166742)) (node (lf 3260711) (lf 8781559997477323096102) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 954862086109429812) (lf 7305793463174249873470) (lf 1335435)) (node (lf 125905692565637) (lf 8412553066105004310580) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412634141899923931268) (lf 8855491114249139077204) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 55531914428452) (lf 909808495569223700) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 7527046280383705464964) (lf 1008908580172857402) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 8412553067204515938358) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478226456714) (lf 693629116385280008) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1144046262788374702) (lf 7453250302382673575962) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1220629) (lf 1008922873824018516) (lf 1220629) (lf 1220629)) (node (lf 12148056213) (lf 7527172404258653405242) (lf 12148056213) (lf 12148056213)) (node (lf 114912724066449) (lf 8781587002582412951560) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773386943) (lf 8191264183819008819232) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302559) (lf 8855256905078282829868) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 1117024657037197376) (lf 69823216705591) (lf 69823216705591)) (node (lf 51683154018330) (lf 101164465717260) (lf 51683154018330) (lf 51683154018330)) (node (lf 3350935) (lf 1071957877793341482) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 1116991671687872519) (lf 8191291221909447508030) (lf 10000343173)) (node (lf 11879620745) (lf 7822320306140008218676) (lf 11879620745) (lf 11879620745)) (node (lf 48933166964805) (lf 9150612004428334268512) (lf 48933166964805) (lf 48933166964805)) (node (lf 531485235746488358) (lf 738672808166719510) (lf 531485235746488358) (lf 531485235746488358))) (node (node (lf 1433745) (lf 116553870213131) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 8412616117599299239990) (lf 16040452267) (lf 16040452267)) (node (lf 114362968260804) (lf 828753600028393480) (lf 114362968260804) (lf 114362968260804)) (node (lf 16175186096) (lf 8191210137324945391642) (lf 16175186096) (lf 16175186096))) (node (node (lf 1252030384766599174) (lf 1080983766665396314) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 101717107859607) (lf 9150539925943575281722) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107586627) (lf 7674512144379207122956) (lf 6107586627) (lf 6107586627)) (node (lf 3227913) (lf 909828290805055524) (lf 3227913) (lf 3227913))) (node (node (lf 12819095707) (lf 8412616112101741101100) (lf 12819095707) (lf 12819095707)) (node (lf 1144019320927797406) (lf 8412697192288196706376) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 12913288357932668928030) (lf 909804097522712588) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3342675) (lf 93465468403754) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1630343) (lf 918834388870463542) (lf 936857580050448454) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 8265096207105371308084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852041) (lf 5682227753418909384712) (lf 48933703852041) (lf 48933703852041)) (node (lf 60480320978986) (lf 8191210135125922136086) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 5435957261) (lf 918844280247222279) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 8855392018564662329398) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448523) (lf 7305703361494888349704) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 7305649331493499338784) (lf 1728691) (lf 1728691))) (node (node (lf 12416458903) (lf 1053967666459263076) (lf 12416458903) (lf 12416458903)) (node (lf 2039993) (lf 9372062984415078187066) (lf 2039993) (lf 2039993)) (node (lf 46734747664404) (lf 7453178237092054122508) (lf 46734747664404) (lf 46734747664404)) (node (lf 3227927) (lf 7453277330577507614758) (lf 3227927) (lf 3227927))) (node (node (lf 123156108132496) (lf 9150566939844758159404) (lf 123156108132496) (lf 123156108132496)) (node (lf 14161600707) (lf 9371999941716876279880) (lf 14161600707) (lf 14161600707)) (node (lf 17114587295) (lf 6272613642368306118676) (lf 17114587295) (lf 17114587295)) (node (lf 102263909990407) (lf 8781541988576371720240) (lf 102263909990407) (lf 102263909990407))))) (node (node (node (node (lf 286739) (lf 1116987274916986924) (lf 1071965575314260038) (lf 286739)) (node (lf 55528894341157) (lf 8043600170231632674868) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747322053) (lf 8412697198885266473044) (lf 117111747322053) (lf 117111747322053)) (node (lf 876643) (lf 101165002588180) (lf 876643) (lf 876643))) (node (node (lf 1269899) (lf 1116992772475125814) (lf 1269899) (lf 1269899)) (node (lf 24741830492172) (lf 9371972909123995729972) (lf 24741830492172) (lf 24741830492172)) (node (lf 99739700883462732043010058) (lf 675614716802023432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960527) (lf 7453205266386399789082) (lf 7449960527) (lf 7449960527))) (node (node (lf 1812111379) (lf 1144024265575612488) (lf 1812111379) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 9372026953419035902006) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553310987325458780586000) (lf 7674737322161552801800) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121024600) (lf 7674701306558673305632) (lf 8121024600) (lf 8121024600))) (node (node (lf 837756402512576650) (lf 8412526040109193527340) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12483723436) (lf 1008926169741606976) (lf 12483723436) (lf 12483723436)) (node (lf 1108007568218308758) (lf 7305676342096147333132) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3244331) (lf 1071947978161979430) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597603) (lf 1008905281637974068) (lf 882809987549134910) (lf 1597603)) (node (lf 10846928735012479320070) (lf 9371783757939645825076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 9372026969911710318676) (lf 1630279) (lf 1630279)) (node (lf 15369781412) (lf 81370840498196) (lf 15369781412) (lf 15369781412))) (node (node (lf 253969) (lf 1080966174479351866) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 9371783759039157452854) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921925) (lf 7305631303900850290696) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144045712696787118) (lf 7453277323980437848090) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 5704687637) (lf 1053958870366240852) (lf 5704687637) (lf 5704687637)) (node (lf 34638307581975) (lf 8412616119798322495546) (lf 34638307581975) (lf 34638307581975)) (node (lf 132506252353737) (lf 5534689831825006821388) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203706269886) (lf 7453232293481722200100) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6375612447) (lf 7822257251347178405932) (lf 6375612447) (lf 6375612447)) (node (lf 96114251522628260181950494) (lf 8265060189303468556360) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122060489244874) (lf 7305766414088694906892) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162439) (lf 855777394668585002) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 1144013269854748683) (lf 1071961172301512766) (lf 13221601413)) (node (lf 101166882275492) (lf 8633977045384704884788) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729796874311) (lf 9150666047623862812768) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121098345) (lf 7453250300183650320406) (lf 8121098345) (lf 8121098345))) (node (node (lf 1695883) (lf 123154631229504) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 9371846809433940754486) (lf 1450033) (lf 1450033)) (node (lf 114362968211596) (lf 747672310840082440) (lf 114362968211596) (lf 114362968211596)) (node (lf 974947) (lf 7674737332057157451802) (lf 974947) (lf 974947))) (node (node (lf 12282159251) (lf 1144034161180262490) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 8412724206189379584058) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916739) (lf 8781316788803793485836) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 855774095059959844) (lf 3178765) (lf 3178765))) (node (node (lf 14966841503) (lf 8633995055385167888428) (lf 14966841503) (lf 14966841503)) (node (lf 4362584096) (lf 9371927884122838220872) (lf 4362584096) (lf 4362584096)) (node (lf 140202833862875) (lf 76972793987084) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244383) (lf 909828291610361904) (lf 3244383) (lf 3244383)))) (node (node (node (lf 9740205138888510980100) (lf 981884783385329718) (lf 108858631192646) (lf 9740205138888510980100)) (node (lf 129204227498147) (lf 9150539922645040398388) (lf 129204227498147) (lf 129204227498147)) (node (lf 110514274869385) (lf 6272523563778688778248) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411962027) (lf 891795195497594902) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288604689) (lf 954873081225707592) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 8412697182392592056374) (lf 3691421747) (lf 3691421747)) (node (lf 13893198023) (lf 8781442887394336833544) (lf 13893198023) (lf 13893198023)) (node (lf 991351) (lf 7453232291282698944544) (lf 991351) (lf 991351))) (node (node (lf 12416360585) (lf 1117018059967332363) (lf 12416360585) (lf 12416360585)) (node (lf 34088820293674) (lf 1008916274136809536) (lf 34088820293674) (lf 34088820293674)) (node (lf 14295908500) (lf 828750301761896460) (lf 14295908500) (lf 14295908500)) (node (lf 3162395) (lf 891813892429758502) (lf 3162395) (lf 3162395))) (node (node (lf 3422855203) (lf 8855446056262632734764) (lf 3422855203) (lf 3422855203)) (node (lf 1613893) (lf 8265096220299510841420) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 7453205263087864905748) (lf 53332690018337) (lf 53332690018337)) (node (lf 819749699509993516) (lf 8781560002974881234992) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 1204357) (lf 837768495797583924) (lf 111063023288394) (lf 1204357)) (node (lf 10773348927598900822020) (lf 8855256909476329340980) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111478853765) (lf 8634085149367948017748) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772442819) (lf 7453367392674450538516) (lf 15772442819) (lf 15772442819))) (node (node (lf 42334217707533) (lf 102263641604154) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611234469) (lf 9150666023434607001652) (lf 11611234469) (lf 11611234469)) (node (lf 129206509478091) (lf 6125012661583527231496) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203907735787) (lf 7453223280784909303834) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403094675) (lf 1008918476045942860) (lf 10403094675) (lf 10403094675)) (node (lf 3557179412) (lf 954865381221597242) (lf 3557179412) (lf 3557179412)) (node (lf 114912858317001) (lf 8781541966586139164680) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039992) (lf 7453367399271520305184) (lf 2039992) (lf 2039992))) (node (node (lf 2214813717) (lf 6863008545114027376684) (lf 2214813717) (lf 2214813717)) (node (lf 35738356244511) (lf 1026943867054456896) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526963769417) (lf 7010555458514021908492) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244337) (lf 792726998811541546) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 1026919677798285323) (lf 891817185730150462) (lf 1409359877)) (node (lf 819750800901554310) (lf 981883680853590068) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027628456416746422278) (lf 8855464095949909688410) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7986864233) (lf 7305604289999667413014) (lf 7986864233) (lf 7986864233))) (node (node (lf 647179) (lf 1144016568994218042) (lf 647179) (lf 647179)) (node (lf 7449468967) (lf 1008906378532094006) (lf 7449468967) (lf 7449468967)) (node (lf 43985633099844) (lf 6125057697579801018376) (lf 43985633099844) (lf 43985633099844)) (node (lf 62129856716849) (lf 909828290133966874) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12147925125) (lf 1080980468130512980) (lf 12147925125) (lf 12147925125)) (node (lf 531458844581576726) (lf 9371846811632964010042) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 8855446076609906966728) (lf 6124985642184786214924) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3227907) (lf 7453250307880231714852) (lf 3227907) (lf 3227907))) (node (node (lf 4228112407) (lf 900814488306450476) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866543) (lf 8043735289215570313288) (lf 140200551866543) (lf 140200551866543)) (node (lf 999919527894007962) (lf 7453367388276404027404) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195211) (lf 7453376411968333201450) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 837769590141796363) (lf 891820485338775620) (lf 1105927)) (node (lf 101166882259080) (lf 7822338320538517733428) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729259986953) (lf 9371999957110039068772) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227529) (lf 792716003695263766) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1433759) (lf 128652189450304) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 8412634131997808754742) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376005711) (lf 828755799051681800) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 8191264180520473935898) (lf 811059) (lf 811059))) (node (node (lf 1499287) (lf 1026943869671735392) (lf 1499287) (lf 1499287)) (node (lf 9076626847213796245654) (lf 9371954898024021098554) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728659) (lf 675616915825278988) (lf 1728659) (lf 1728659)) (node (lf 3162383) (lf 891802892078989348) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293663) (lf 8265096202707324796972) (lf 53330676293663) (lf 53330676293663)) (node (lf 4765294659) (lf 9150593976835685220424) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862863) (lf 5903651739295679725588) (lf 140202833862863) (lf 140202833862863)) (node (lf 3342697) (lf 101166881767472) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1122437) (lf 1008906378532012043) (lf 936859779073704010) (lf 1122437)) (node (lf 6862972516324592599178) (lf 8634058110177997701172) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 936859236700815496) (lf 630578720528236552) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857656139946) (lf 7674755344256643710998) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10805715085) (lf 1008916276754251848) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 8412724203990356328502) (lf 3959873587) (lf 3959873587)) (node (lf 16040714439) (lf 101164197281800) (lf 16040714439) (lf 16040714439)) (node (lf 974903) (lf 765699903489130528) (lf 974903) (lf 974903))) (node (node (lf 101165808402580) (lf 1144039659006836836) (lf 101165808402580) (lf 101165808402580)) (node (lf 12819325107) (lf 1117002666804314176) (lf 12819325107) (lf 12819325107)) (node (lf 14967005383) (lf 720652912099065868) (lf 14967005383) (lf 14967005383)) (node (lf 3211553) (lf 7453340380972290916390) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 8855464070661142249516) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021443) (lf 9150539935839179931724) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332622901280) (lf 6493992585651732906004) (lf 53332622901280) (lf 53332622901280)) (node (lf 94567328645164) (lf 1071953475720249392) (lf 94567328645164) (lf 94567328645164))))) (node (node (node (node (lf 1204359) (lf 98965375156276) (lf 122058139484248) (lf 1204359)) (node (lf 15369347237) (lf 7379535397975390371892) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311429) (lf 8634103163766457532500) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139264549) (lf 891794097059708948) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 112709673787525) (lf 918836587893719098) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686285) (lf 7379535399074901999670) (lf 11879686285) (lf 11879686285)) (node (lf 129207314800843) (lf 7231817306008113594376) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735727) (lf 747682206444732442) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161207443) (lf 1117004867103031372) (lf 14161207443) (lf 14161207443)) (node (lf 12148170901) (lf 1053944574500143162) (lf 12148170901) (lf 12148170901)) (node (lf 132505178595529) (lf 909801898499457032) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826908110910) (lf 891800693055733792) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 2147696660) (lf 8043600165833586163756) (lf 2147696660) (lf 2147696660)) (node (lf 69823350956087) (lf 1080989262411497536) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909840411) (lf 8781442889593360089100) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211583) (lf 891813892698193962) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483134469) (lf 1080962874132037639) (lf 909831584239665214) (lf 2483134469)) (node (lf 12416589991) (lf 1080962874132135988) (lf 12416589991) (lf 12416589991)) (node (lf 13893165251) (lf 9150666044325327929434) (lf 13893165251) (lf 13893165251)) (node (lf 7449665575) (lf 7305631311597431685142) (lf 7449665575) (lf 7449665575))) (node (node (lf 81605370723245044590002182) (lf 112159246352448) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 7527172402059630149686) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082885) (lf 7453223270889304653832) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129789599792) (lf 7231979445490303877146) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 954862087049461892) (lf 1144030862913814612) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107957927) (lf 8043735281518988918842) (lf 101717107957927) (lf 101717107957927)) (node (lf 8855446076609906933904) (lf 7010429357724455305228) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3318163) (lf 792723700276658212) (lf 3318163) (lf 3318163))) (node (node (lf 10805829783) (lf 1116987273641459756) (lf 10805829783) (lf 10805829783)) (node (lf 860289795624386718) (lf 8855392028460266979400) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825498701903) (lf 891789699013197836) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244369) (lf 909820590197129258) (lf 3244369) (lf 3244369)))) (node (node (node (lf 581639) (lf 100064886784054) (lf 107759119564868) (lf 581639)) (node (lf 58827831877675) (lf 8855355988668131672116) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745221) (lf 9150666053121420951658) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 101165136936982) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 136348770959424) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 8043735279319965663286) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449731147) (lf 765686709349597192) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 999883785980543002) (lf 2023635) (lf 2023635))) (node (node (lf 10805764245) (lf 1117015861950873696) (lf 10805764245) (lf 10805764245)) (node (lf 12416639157) (lf 9150639005135377612858) (lf 12416639157) (lf 12416639157)) (node (lf 48933972369429) (lf 828747003226963980) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293455) (lf 999889283538681892) (lf 3293455) (lf 3293455))) (node (node (lf 53330676293649) (lf 9150539918246993887276) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624713411) (lf 9150611991234194735176) (lf 13624713411) (lf 13624713411)) (node (lf 14967070879) (lf 7305604288900155785236) (lf 14967070879) (lf 14967070879)) (node (lf 3252619) (lf 882802289893998640) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13490069641) (lf 1026920777309929483) (lf 1071967769371279434) (lf 13490069641)) (node (lf 8633913991695749628042) (lf 8412724202890844700724) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 7453151213295266594824) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 936831191771381782) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 1026930672914726923) (lf 11879456905) (lf 11879456905)) (node (lf 12282405043) (lf 9371954895824997842998) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 7453340364479616499720) (lf 53331750412361) (lf 53331750412361)) (node (lf 2089207) (lf 792721501253402656) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 1117024658312331376) (lf 1269787) (lf 1269787)) (node (lf 12550824091) (lf 1117004865827602496) (lf 12550824091) (lf 12550824091)) (node (lf 14966907031) (lf 738667310608580620) (lf 14966907031) (lf 14966907031)) (node (lf 3227941) (lf 891803992664358950) (lf 3227941) (lf 3227941))) (node (node (lf 15235080355) (lf 9150638997438796218412) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 9150593979034708475980) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101313232) (lf 7453232284685629177876) (lf 15101313232) (lf 15101313232)) (node (lf 918828891312324652) (lf 104465953390654) (lf 918828891312324652) (lf 918828891312324652)))))))
set_option maxRecDepth 524288 in
private def p37594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6dc89547398dba19ea1f8c3f10e7247c48bd8e9d1b0a06640cd8eef23eb05b46ff517b865e47d471c473987e245ec1f88087036610c47b38f65199a392c6c282ab06d6016408982850e7209a2218c1b3010e017415a84311f2a39541b581f102261e4613587398e721e3a218c2b500ba021c218836b03e21d56135878f0fbe1e1488f4431856a06cc8fd8e4e87e33ddc7ed8ec31f5633fc7318db100ba0aa404381f101d606c40898035050a099c3c7878d0f221f7c3f187d30e6e1d1c3ac87950eaa004403780bf05b202741f88431206714048149033215a40f28bdce9d1d5e359c753805d056a0214142917aa3f73374075912aa3f317a48fbc5530b6947d6043805d056a0cbc72a8c8d1c9e3554075836b03e200d4135878f0fbe1d1c03551f3a29a1e963e987a4a3570ad402e81b32356447c3c287df0f4147c67b891ef865e396a3dcc7a70f711dbe3f0876ea1bb447c12f90dca3031f7c3f1877f0f2a085432482d88f1300448c08788a3db04340a151eb805a10aa8f4c1170061479e0df80dca3cb00bc21551e3829e04928b4d16904d5428e04890a2a23702fc35b911aa3c3168436d475d8eba02fa8efc10709d203728eec10723b713ac06e5151a2a202728ecc1eb045d475e17080dca3ab14bc36651d3865e447a8e8c7af0e85473e3a18072a30f461c0f051cd855e447a8e5c10723911ede3f187b6a393024415d80dc894f024c25342e785ce0372255c0930955471e03282bd01b9471629486cca2c701cc8b181e0a38306cc04391c0a3870cbc89551c182260cbc3cd51bf806a02728ded1610f1d46ee3dd8510a307016401c81ed230609aa3b0c761017d1d9e3c787df0ece46da8dcc0bf0eae1f843a1806ea36f01640a251a5818a032c8d251b58be242da8d9d1610f7d46c614182d6a35f0db436d51ad8eae02fa88dd11b05b5052e3c487d30ed6052a8d0c059234146ae1b583a8a25b44b43c751a9a2c21e5a8d3c7430fc21d8c0a251a5898a02928d1c05900e5468601c806aa33f03a4154912aa33b016401d846300d9466e1e582daa33317c4289512b80b245343e98789045e003c002912aa29b01643a5876b22991e8e3ed87a2a267004405f91330e69465e3e98790a32b072c1a9519385821aba3d6c7df0f591ed63d387b4a2a3454405f51918eb202fa85bc0bf0a2642dc3ab518f85821b123a9d1610ea54636089814284cb0dac132518b857e0f128c4c08904c9461e8a18778a30b023407c829d22ad460e3c8801123031f4c39e517fa2861e3a3afc75f017d45f61788316a1b71e2c86d82d6a2f707c48aad155223d45e6325870aa2ef0bdc1d38370a2eb03dc89f517385e20dc28b8c4ed01b945be07a914ea22f03140659116a2db0bc418a516b84ce45a605f91330f19459e3f0878aa2cb1f7c3c251638ef245863ef8746a2b701748ad479b80b61e6a8afc36107811ce639c8767029545763c6914905b1456e01b806a8ea31f8c3a8511da23a0b628acc0fb22af0134051515584ce1e0c8a9c7e30f1945463ab87e10e9d453e046804501451d6e3ad80be8f631f7c3d8514d80d6000c0a1514b8ea245263f18794a28f024c8a2c4e701b945068a080be8f371e6c05f51438fbe1d9a8a0c7670fbe1d6a3cdc75d21a6050a39fc73f0f3544fe0469116a27b1f843b1513180b644c288cc06b017e44643a147738fb61dca893c46d084d437686e82d68f03449c3c0513b8362050a89cc2c906ad44de3f087808ee31f8c3b847af8fc21eba89ac0bf0eb61ce43d88436a2671f8c3ac4193811e064a898c113225f02fc3ad912d8e721d9c0a247698ed21f6c3c3512b828601ac894c763224f1f843a1512181224482866c0932199449639f8788a24718343325121858a09ea88fc1f1045d447605f911b8f2644663f08756a22f012c05151158de61c7a889c6ed0e150f0e27a85fe87830f0c06b83c0a223103c2b6510f83fa07fc374510d82ae0d5a885c6ef0ca61c22884c185033d441e3768720a20b0b3c1e65103820a079a880c6fd0e2143fe8678030a1fb15142d250fb8dea1c8287cc14102e943de0938316a1eb07741e750f389f61b12878c08108f543be37490ed805600b430d50eb84060b1c13c50e9858a09da873c2c304f1150620d84c68a6f14dc0648540a1cb005c0168424a1c707d414b8276a1670f9485950e1812613bc1f284aa96772cec324864b18152cee602864f18052ce659c8b3d0caa2cea86fd0df1a46113c68850dfa1b234942298d0ea1bb1e0486dc7e10f254366232844d1a29435e0338440a1ab1ecc869c7db0ed1434606780d50061433e0fb81f90dd1161e2c3806709de1102866c4f10955432e37d8710a1931b1436682c1218f13e406e50c58dba1b8c2c450c38b7a17e23e6c7e10f99430606190bf81a2079a85ec9bf07162c8a85dc0d703cd42e608182eaa16f1f843dd50b585821ab2859c09309de128a2c6c58d0dbe161a858c2230c6942be8568586a14f024c1ef90a6a15b13a4033846d07ba1102855c1c30bfa13ac2f450a980c213a42388440a14f12fc27384a2a14b12242d150a3858e09ea850c1fb04ed427e24485a8a13b147429880dca137048c0c850998de21c3284bc54f0aa200c284ac70d21271b4c18a509185aa1b02847c2f707260dba846c1fb058608da145c2d50515422e283850d17fd) (ReplayFast.packedGroup 6 0x456e10991598efe1e3a8aac1050a7145463c390d30285453e0269154a2771c0c1ad4359809a028a1a8c3510dc20d62875c16d1ee1437602e90dc8a0701642814689854e1a22874c08522a1439e044918284cb022413250e389ae466286cc2ab23351f8e15a91c08fc306ac8f647df80ce477a3eec1ab236d1f6e0d5919e8fb302148df47d788ce4362038c05900e101b602c806c845f0174117409d810a0272133c08904cd061e04381868923022c248443780be10da0a2c05b0289051e02d81468293016c0a4414380b6050a247c08b091d1f5628484b684d702241354269811209a239bc7df0e6d1dfe3ef877e8fa71f848d647338fc21cca3d3c7e10fb115263d385488fa31e9c3eb47cb8f4e1f523e1c7a70f851f1e3e987dc8e831f6c3a047c58fb61f423d5c7db0f951dee3ed877a85fb1f8c17e47358fc61cd23cec7e30f551df63f1877c8a931f1c2a447418f8a152217ec79d05f900463a080108e7b1cf4008473b8e76004239bc73700211cd639a80108e671ccc00850db80ba4732850c11300b644ea84dc04f23491c5637d8714a11b0244875479f8122439a3c6c09121d11e2e04890e28947024c25140ab811a02aa053c08d014d129604984a48953024c254423780ca08da13fc09104fd09de048827684f3024413c427b812209ea3bbc091214109f6048827c814b023405240a3811a028a054c08d01511d1e047909a8323023c0c8418f811e063a0cac08f032910c6032908c80df0b348b8406b80d601bc2188f0d1d86065c70881631ff91a2686d82668863059c7fe40bf8dee1b6a037c06b086202fc34482ab0e8e01bc74e8d671d4e3a3c042828503e2453a037c77700de36440cc8ef48eef3bbc3abc1991b091d1e198815f055602243ab8de11d3a328c6b381f1050a099c3c787df0e8e46023abc08902be0aac1b5875703e209ac3c787df02ce46323accc7f033631d23abcd85033637fa05fc06b017e1a267578fcf02ce3bf42dfc19702c6381a05fc06b017e3a9c1988ef5032e380c0b18fa08a0717cc23391628883185c01843ab898a14ea198c1671f4102fe218806b22f6140c0378ca31d1e11046f081631d6d01be0f8805d01120aac03181b306d601bc135878d0fc61d643bb87950f3e16fc0b190131e0a33cc07483cb03c2466c8d580bf075617bc19886890e3916fe1b581b300ba02241558c7f1bde03ac1e581e1233602fc8d583ab06621a242df871c8a073a7477781971bfe058c7b84441879606b407581f100ba0224155808d22b61d0c3a387e10fbe1d5c3c587790f2e02fc13381e123360a0414185031d2e4564769406f855602240f8836b04d61e343f187590f1e1f7c3a38737036601740878197196203ac01b80bf002201bc26883d50866110c2208f1aa2f70224155843100d645ec0f8816702be46343ef878f04d60dac75b518d8e8e33cc706918181d6456a8bdc06b02ce3dc28aac0f70ecf023415080a2886301ac21881691f9d10c603584310ece05a47d051498f1e46043c64767855602240f881650ece45246b38e8f050a453e133878d0fc61e543aa514982d2447e6d28fdb83323c127bbcf770332065c6a24f779aea066c6f7475585561d523b3c76702d23ada3b3c1f101120aac1b5826b01ea453c14081690ecd1e467828785832e38323b3c78d0fc61e541558f050eab03bc1e582d688633d9474e81651dde0f2c077836b05563dc404482491e5e07b414190db04d5052e8a4878c80d701ac0a58f771fb63eac7318ffd1d86044c0d8808708620a0c1248f4c886307c4154805d0ecd052e0a58eaf1ece3e5472a808703660dac089805d056a07c4197879082970aac218878502960aac04481f10eaa38e46aa836b04d61e3c3c687df0fc61dfc3ca8e5b050a03940f882491c8a00fc16c82150c9239ea3aac32f03e2022402e82ab0eaa359c14291548eab0cbc0f8808900ba0aac1b587548f0b3a746c2819903363bbc0b58dfe88630aac218878502973a9c72781b3065e3e84089805d0296017412491d91e6d1e16155917b1c720cbc0f8808900ba447c3c287df0f1e099c1418e9704923ada8bdc1f101120174155836b04d61e3c3c687df0fc61e143ca917b01de474c72d81711c8145ee02e82ab223e47c419781710492390472283cb2361455e0d9805d065e4632218c4311d3944b6089903380b644b2218ce4b0226016c0d98f6506d603d4155915687e30924797406b87e210c47bb8fdb1d863eac67f8e63022606c407581f1010e0aa402e806a8ec7044c0d887430fc21d8c8db4e7d822601ce0d880eb00ba469c8ad406b9cfa099c3c7878d0fbe1f8c3a387590f2a01ac03980bf05b200ec21a90329cfb03ac02e808d05020a0c7a6804d014603ec81e8145207e1d8c23387e1239d1d9e896826688630fc42188f671eca333474e8e4b06d606cc089917b1dde1d9c075805901120aac1358e7d000a03ec7c0806b1f0a1d1c35c87df0f2e466a8bdc059055603dc8abd12d1cfb0224046826b04d207b414091571e5d1a2e02c806a88630fc4046805d056a10c48f8832f1c7239546468e4f010e06cc075836b03e209ac3c7878d0fbe1f8c3a387590f2a1e7c05f84d122f639041e5919b07560b5c358868b0e320a041418e7d1c8a1ab402680c7014545ee075816d22b6374a218c2b50862328c7578e3901d6)) (q (ReplayFast.packedGroup 6 0x58c72780eb2306468c2358fbc9cf7460c8d040739d4e01cc735c1971de9385e178836e80e73a9c087816700e6393a28ac32b2141140628080fb244a07c4153921b00d60e4490480ef0a2a328c9148de10096058c71c87db03560cb47358281014e1314765803b0d161d0c8b3837104d5145628080fb241248940358f811c2e1452735c0ef01f607c402e82a70112099c8ae878f22a61ac48b0914323221a2c8d184d1000600ec221853b098a1f747354e1782c6012c07d91d903e20a9c13391bd0f1e48cc73d4515a446013407d81f1054e0e4490e91bd0502029c2628e170e8644f489b9167045e09ac37b836d24620cda280c501244a486c035851519463b4c9168ed88a2b140407b851501be4894153806b1f0248ac0b1923501be03140639239243d48d691a8e76a39b11ac8e691a2a457065c06f80c5018e0a9c9158e23246f119c90f522f805e109a916c0df018a031c1538469243f468c8d9d2130e8514561ac8e8e8a0348940f8805d243601ac1c8920901de14046518ed32452378402581631c7206ac9164501a41248947c08501009601349114501a45e058c2808281014e12b4077921f1cee39ec73c92390d7217cc8d191b30a29487e0779237243e48e6234846720f948de0779235a0f241dc3b1846b234514060d480ef03e2017415382670a021e3c73b9233a28648c608987dca45f06a407781f100ba48ac916d1d90a0148ae0cb8e20a413489490d835919463a3c902816d1d2e482402691d8a45307c415391810e8644dc8b3822f04d6489e17b83708a030a9c044826722ba1e3c8a99161232214048d15223a40a065c6fd521f8ec6468a90ec1971c4d486e911921f054e48940f8921b02e23a3c0b781691bc2487471c810d04ce06ac819522587563a72911ceaf02e205bc77e81971c0d488631d863d1fde47ec7f0521f9d4e05c40b78ef5032e380a8ddc7d32375487614182491d2d486e0348f80a3571e141ac4f8186b203bc0d483ab03e20174153808900d63e0406380c501ea03ec68c91ab24361d7c8cb83f104d5486e26b84d91a3a348439383c69f030eac1ac8f81035205bc0b18c8d0226012c8ec920783e20a9c8d84f819f0203d48fe4f819f0247f60cb8c7e9f0307c4153804502d23e0413391d98502028a7c0c1a90f1e450c0cb91fd1ba538962688e2109ae13647128e29039e3e028d5c32b068a40646464e7da3b20efa1acc3ab03e20224035839106b203ac9038e7d235548660b68da4a42b1a2c01a8da4a42707c489b9167237f08bc135832b07e139f6903835901d60eac0f882a71cfa05b46d28285006a46fa8dec0eb03e20a9c133915d0f1e19447bc4e7da40e0d641d591bd02ce48241428d451cfa3552904c1f1054e099c3c79161241146f60f882a71b4a38341429181237a099a903d20706b20eac9098f05240a3ba402680eb054e058c72081b102263c9490a8281243603ec90c8f22a437058c72080a7022606c490c8f23098a3c5c01d918ca433044c0d88467242f460c8d1521583e246c2909d20706b24814774804d01d60eac0f8805d054e02240358def23021d0c89b9167045e099c135832b05020da40c080a30fa6031c06280fb07923c8c26c84d71e561c9c793520786b2481c1d55211a19e08a2907d16100d9483627b920b87ba435a903d14f240d482607591812346385c711846708aa38848568e1aa40f48147a3920502da059c6fd8e7d1c89385e07591810d1600ec70b520581d60a9c14191c0a4030f041df86ff23b30b343944689a0fa18f4830435986b203943448d7518ea03940b88da48d130d6405783ab0d1232c48ec81f1054e0a0c133878f1e0a450c0b781691bde480472046898d12453c1284689a29e1a22901c6ff0e51480608781448d1305c41274359875607c4044806b07220d6434491ab9aea0a148d5468983e20a9c3448c75050a099c3c791430eb2057c64691ff836247f608981448d130e4434482491b4a0a140f88089235547ee166875789ee0372344c39103e20f3c04491ad0d120a146be435986b21d5c658816f1e091d5e0b5816d19e50d661d583590eae32c28fac5250d994576153915d04cd1d5e6f7875722dd476677482491e091d5e0f882a705020a841338ee900824524794435987561d5c6798c7f01ee4764140828306b232fa8f6d0d30289477e33c8b86a3b3043c0f882a704ce1e3c8a18167191a474e0d88144a2c71c9c16683c68eaf1e543ab5019a1b61da48504f81859a03723cac28122dd1d5e03583ab03e20a9c13391530f2a0b640b8806101ee070404690170d721ad4808806f20310fc61b483be8757458c77783f1199a1d5c1d58f709ef345848d143ab832e37fc0b18e4b009603bc1d582810ec61a2c8d1803b1ef2474c7c080fb098a029a8e9c4691f090eae02c80ef03520a9c04491d3000a00ec1338f790f1e454c8b087952322468c16c84d1088614043588f8101f60eaa8e9c0ef239f044c34591cd8e8644f43ee51c183da00e48dfc267236f46f434543f1a2c63bbc7b881a902d2392c08983f1054e0a0c0f691b1a066099a8d6c089050607b434451ab879e1a228d3c3e307c21ba28d2c68b225242828b1cf7122c6333407591f502ce4664725519f877e0f04166919b8dfe174c3945199806e043c0d8918d8d16460e3a1917ba27a05128b1c1711ee1) (q (ReplayFast.packedGroup 6 0x1d0a6e2ce551acd1e763f1818100d601cc10b8d67055e07c421a840384ce0a1c74b82451d6d0e9615781f1226e459c86d83a504d5085e07c82af03e2461474b91c123420a043a280a901461df43ce84ad0096013c6f08ecb1db200e43108463042e04bc2014dc18dfe174c3964d7d9afa06647744db79b92369214ecd550336374a0c0c7e300e60abc0f8806b1b8a05046db81b3053a36c401a868b0e86459c0c0826a853b06cc6e082af03e20a748ba8e11006e40543454db780d601cc3f18dc5055e07c47a9843504d60dac6d8819b1c22057c0cc8f0c886b0abc044805d0f1e454c8b091910d16468c268803b006a110c21a8db7241636e27a9c06b00e61f8c6e28f531ffa3d4c0a08f4d055e07c48d090158e8644dc8b390db04d61bdc1b683369ea70abc0f8808900ba0dac135878f22a646148b0919123421a2c8d184d10076110c21a8f5324163d526e4c19b1c19371615781f11b8a398c1b5826b0f1e45848d0868b1c8a00d46e44dc5855e3714895832f1ffa044c73d8f4d848a3d326e4d1851aa90a76140829d23823d323f1c07300d61f8c6e48e9c9f031a843944edb89ca135c76d86c31da537266e480ff01f2040c7c04e4b857e406419583be9b9337247258c8d19e6058c63f819702ce32c2725ccf31c9631d47ed819919613f6e0b687589c97392c08981b1055e07c468e82812361392e0d882bf03823f840e0808d057e134406e80131c9537266e4901504963f6a863c6110c5940561258fdd833605ac7064dc99fba3722802c1cb057e3fa61a283be9e571a5c33c43ab875613d4795863f1e3537266e48fe89fdb06a40d88e409fbb05947ee4fe1855e07c4044805d0eb61d7c8b29197237d3f760e082bf02e2396c15781f100ba06c46d28061011202348b780dd050213448b547e380d61f8c07f80f90206328c7c0cf8119611f8e03587e31d3b328c1258eb68fc701cc03587e31bfe025415781f103323ddc6588f0d06d609ac3c7914322ae05847204dff812a0abc0f88dff19fe1d641b5826b0f1e450c8ab815f191937fe7f082af03e20dac135878f22ca059412591f121b51f8e03580730fc63a746ff8fdd1fd3092c6d24fdd9b820abc0f8808900ba45bc140826722a646447ee8fe184963ff27eec061011a134406e81f1055e45bc14082670f1e459402280a5230a3f7426282af04963d1c80b90050c42010c7574fdd9fba0734125901509ae40427eed0db049647ba74ec7e300e60abc0f8808900ba3a7467f8c7506d606cc046826b0f1e454c8a1919122ae13446468fcf80c6479a74ec073055e07c40358e9d1b620dac135878f2286455c0b28d549d3b0abc0f8916f0502099c3c7914302ca092c7fe91571cb537160d981b11cc51f8e039806b0fc637146ffcc751b930a7c68e4dc5855e07c46ff8db11eee0dac135878f2286455c0b08d549b8306cc0d48f0c9a43450c8ab4d1da2de028c658804b23f91f8e03582c101ae0abc0f8808900ba079c6e085fd0fc633fc6908d1d06d606cc27291688fc701ac16080d703ce17f40b28dff1b6237246e28d5509ca1f8a6e0c06b058202246e08fcf1bfe33fc74e8d209bff0b748b74dc180d6370414f8dfe9f9f02246d88dc91d3b0dac0d984d922d137fe68c916f1b8101ce74e80731bfe36127c2c60b0c4d3bbe0708e549bff06640cd8eef21d637fa797c5fd03cd01ce0358e9d00e63cbc7774f71839e0efa797c0f9032e37fc0258e4b853e028a039cf7100d63a740398ccd230a3cbc01c81671c9606c408991831f0a11ac7c1407380e63dc27b3c2bf039e477277ec1cf07553abe0f6826722b20852703c54b222136661eb84368ecf1a6406e4073849601ae039806b1f9d01be0e5806300dd1d8e19590da80d701cc0358fa08b7f469c21443ab859a431a1acc6110cf501ae0398eb700d606641ac406b80e63adc0398da506b20eac039806b0b7e33cc3c2876301de0aa472d81cb0ece031c07d9011246e404a3b3d2051e8e012c3b347638ec603ec808922d202d1d8e80981130f0a012c0d480ef240e0a0405387630d16468c01d8467200a13148084795a0fe139483d45bf80e6381c6cc83ab06b21e542df4e0780e646aa6ccc1611cb516fe0d482a903e244b4133407380e616fc7038d991d5e066477e4e079d5e36640cd816d1c0d16fe03983ab055216fc0778fdd1d4e359c0f8828504ce1e3c8b08f6701de3a9c0f882a91ace0a1413382491d2e00fc8a48ed89fbb3f740cc81971a8a058c6e180ef1aaa044c8e68dc69fbb074c7c0816f1eed3e060cc8c748b7f0eac15480730b7e3a9c6b38e8f03e20a1407282670f1e45840b88f679946395601a868a8b7f01cc1ac8d911dea05c466e80e50b7e059c72745bf806a1a2c3a1913d23fd0eae74e83ab1ec901ce035921b00e63d9c7578f9519d23e0477e85bf1fd203a40d48087055e07c41c88e550d161d0c89b916721b609ac17b86f7066e044c8c64e5581f60abc0f8805d006600ec7ee84c5014e0a04133878f22a645848c890ad234610d47f045bf81d206a47f685bf1ca93fb6089917b0e86468c2348fec9f033e540b68e07006e3e028ded0d30e753e067c08feca307460c0384f8181ee0704157808d1f0201c43a1921301a648827c0c46b1fd51406274853880e7486c2808f651d4e33740398e0302c6393c0d881131f7e) (ReplayFast.packedGroup 6 0x16ba73bc6130c5939b61f7856c9cd71c0c0ab85889ccf10543164e638c2a00c272dc08108f93956376870c9c9f0b141e24e4b8aca1b443864e458d9e188a720c6150c2600c271ec54d0b5d38d62a985b085cf174c30142df85be0b9a712c69f01b9386e0e986029c230b541464e0d859a1aa2701c12f034537fe37f872c9bf70e441e74def8c2218ba6e9c5dd0e59372687984b89b8b1a5c3624db785e20dd26bec1f504f135d628484b89acf07740d04d558c1a19aa690c5450b51347604584df0fa5346604680f701b9341602780a499ff129c25583df099d32fe67f81b1197d33fe67f8e3503723b1a67fc1b7036606ec71e4cf3820a3cba65fc1b50366399a658c1c3020a476a1d4c2ab07960ea2646c03b01d6118c0364c7f85560f2c3af87a507511f8e8e8806c8f3b0114052479185821b0c27686a88f03176c3b4c5530b5d1a260e2811d031d110637f872a886b1ba486780310c2608a2219c1b7065e050a1eac5530b9616ba1d5c117074b06f40c74331850607b48ae41818c321102058c2bf05d502be2e985fe815b0fa41f386e880e70224158836b22d101ae0358073030202c405680af19ba03a407680e11dea3eec6c88ea706623cdc1228fa08663023419882bf03821f7c7db863d1f7d0cc60f58fab065a0cc4727432d865e455c3b4822e815f01ac1d280ad830202bc058807300d60cb407480ed01c202b47478ed31ace0eac1ea8de08757023401b83ab057e07043ef92131d9a1d0c03884571db10eae761829d1c72059c75b429d865e04348a890da815b060419680e101d202c4039806b015a35d490c8d45053a36c40e082bf006e484c3a180711b8e11ac6e1429d83e20dac135878f2286455c14e81671b6d02b60c0832d01da03a405780b100e601ac056843307aa3c8c7828163048a3904774811300720eaa219c0ad03020cb4074807303e202c403583d51e1a0dac135878f2286455c72081631e090f5614f9174842f47c47fe40ad83020cb4039806b015a03b407480af0162085c6f78f23006e043c1d5c2bf1e520eac03891830e8639040e592128757023423184571e2e3c6c84d87de842f03b405780b1042e404403481c1057e023406f81e702f2389c28c829f0151085e15f81c124261d0c04682450756043c01b807107aa1f7c10b82bf03821f7c0e082bf06c20efc1b490e70d1210cc235906287ab059c0e082bf03e239dc80c832b0f3a0efa1d5c1c1057e38846fd87df0072386c03884551c4502b60c0832d01da03a403981f1015a02c402e83ab1e1a37bc791836b021e00dc135878f22c21cdc1ea8071088610cc3ac8f1a8757060419680ed015a02c4039806b086a0eac706810f006e3ff40f8805d06d609ac3c791610e6e01c41ea844308661d6480343ab82ce02c40768435015a0eac08780370f02398c7a680af20821e44027902908c6460a3c8c0b101be028c0528281098a3abc31090288f0307c402e836b04d61e3c8b091430e6e01c48ab83d5088610cc736875989d2435a1d5ce110756374a21ac1f1207a0dac135878f2286455c73b816720210cb60358e9d030201cc03584350eb20cb43c08c7501c632c47ed8cf28f03092c0b58cfe8eff152c2b6432d8eb21e44679804b024e058c646816d196203c468c8245197e07c405880df20320cb468e80a5050213141338d050f1e010c3bf87808eb31f8c3ac824b18fe33fe6d280e31e0931fe1258fdd1b491f8e05780b10f2231fc3f18cf30382043c0b38c8d03e2392c3cec369206609aa3c8c29f22dd10d621a8073030202c4035879d19e6058c3c8479d84963ff40f880b106d609ac3c7916521b605848f7443580e601ac0c080b108691e460f88cff191a0dac8ab917f04d510d63ce87910f3a33cc6ff816503e210d46d2916f0502099c3c78ffd1a42396a3cec79d04961f8e63f819719611e760b3824b086b33fc64683ab865e40620c0c06b03020eac21a8fa08f0b1a7439444359d4e10d470181631c9e044c0d882451cf63cda3c0c0a305020c5c10944359d4e466472781671cd5100e0f591a10f0208ba1d5c18100d633741d2c24b1f410606039806b0fc606041d283ab1ace00d415781f10d161d0c8b3840287570e9475b80f9057e0abc1228e9723420eac3a181a724250eae15f82af011201748e091a105021d0c17587d324263b6c0e78ed6874b0eac21a83a5034e0afc1578784875710d41d28d550f3a03e404681b50352069c15f8fed1e4e018c1d58e269aab069c15f82af2366468221ac3a5034e0afc15792130e8646846e291a2874b0e946aa8435223d35561d28435057e0abc0e08785a4261d0c90a443583e20abc21a826b06d240143c2824503e20abc21a82671afa00e41438d55239e35d23c2d005057e0abc0e09213077e09143a1832b2342406472243a5874a0abc6e4874303e2459c13382811c4a3c143c28e2981f244fa713c06303960372712cdc90e8644dc86d832b055e07c48b38267050209ac1b4805d01121f4c89e80f9011a0afc80282eb077e034488b8e25021e065c0a28e409c4b389c712863b0d8638a26e4d1a1234637148c28f469b8b09147ad846b1eb10e9615f82af038246cc8d083a50f3b453c7a343a5a342070407c808d057e3f848d184d101ba019c12282179eaa115c7ad41818fc601cc03581811d86085c3ce8dc5074a)))) (q (q (ReplayFast.packedGroup 6 0x49e602780aaa4ef1bc493ac64f0e1549ce20a8478a4e3165c3864fd79f4a36a41428fd6a4df024c048868d0cf222b239cc09301221ce2936c6f70c1e1b6a935c3910e5549a617b83a706dd499e1448d8aa4cb182c36d52638dc6163a930c093011e16ca92fc20f063149762a585d30dfe162292dc6550e1549662918606a4af02040bd5235812602441ac808d0052005491a525587fe188a929c20f22d94946862867aa48304bc725523f8b261c3291dc0810ff548d626684cb0a4610a27a8c21f05453cf617783169d17120424291329b6b36d41438f509b2f0a1c1418d969af735ec1428f3c9d0f024c0468529099537ae30686249bcf024c04785cf0b65375e0488dd71bd606640cd8de69bd7375c04680911a72065c6b64de98b26392a40ac4890cc9103e049808f0a9a16d21e4cde90792103c06580cd077e37ac40a871505ee0dc40c2894d0126023c2a98d610b6e26142dc90fa9bd7223c38b881582ce058c40a4de98792103c865888f0726237a6ecc25f06e9375e0468091011e3574743819d1bb1219e1c988669ae3183c12f86669ac3024c0478cad8aa617742db4895812602447954815811a023c3f3c7e71bad0f2692483c91029217e709819b1b651f9e3f38deb033635c240ac40f10e21bc417b81412476232a1e4c0cb07923b0c20780cd011a023c1df881510be06146568dc1112a0e646ee8d61033a3a2c0b38eb4995b032c06081e71959205640a923d07260e9c9289234902b061440a81671bd1375e6eb8e8a9e0b061487e4cada482061440ac08d011e378c748819d1ad10f260659249081e03340b1815f195a0e441e48f091e0a48fc09d923d102a06148b9523f824e48fc91e9240a47f48f4914886ca47b0bdc0c283709e0b049c4389245105604ec4a08f04995b32b42078127247a04ec91f52519b822392656c40f02c6057c093923d027632b2927c53f099532b617b9249195a0c5c40f523fa2fa205291ed249249e057c0b18127081e48f4436885f030a15140cf85a503ba16e43008878a47b492465688c90a8a48f491f8564a49f057c0b18871195a232a926c5bd0b49492e7628f11033236ca924c093011e47da923c03500da1d4c3ec524585ee0c5a921c9170b26244a4a0c9250b262502920c86d0b2621e291fc8c90b26233a91ecdc10c0223942dc83a7220d48ee1c98336a47316e491bc399220d48d691a859311920e4c4365235919e0e4c43c523387260f3a918c2ef21ed48b62c99098a457024c04684caa45315142b24f098ba61802782c08d011e3c0675d8da71c1706647834de9811a023c912440f9bd2103c1b388b4881f0d8c40c885905de0504378840f066d375e6ee819d1ac11f9e0cb81991a7d16860cd8d76881f226406580cd077e009442c839f1172370445481dd0dfe0e741cd8de906ce22d4378816302d2059c3f38093011a020c013808f061e206417785a11ab23a447478dd71926165c2c9803d01c2227403888a30e863d6c78d840f0fa62294240889e8b43024c0468f771c1634cc09788a31eb6152c45286e90b42182436d4e0b83360c5a6f4cde90e2a22d26f4c89910b2032c06683bf012602340478e0b245232b46f485530b6e0e7c2ee88b89c17226442c80cb019a0efc060808d011e057c0f38dc111720e7c75a8da10336382a656c08d245237a41c98cad114937a66d081991e0132b691481830fce024c046808307360e7c45c8dc1115207746b78f050336167c6f48f0902c215fc6568f071e0603842cb83db09b644d2914c08f1d123ad40ee8393073e22a46e088b8a44b383c75d819b1b4d488e8948142a4431a3488a436f84be0dba90fc20104061ba23afc089054e1d7a90ec1070a79486e71a84aaa433022c26e87d2a42b0ad40dd875aa41303940778c68a40f17b42e34f279e4e41ec2f88f249e4f17b42f98f26a40b071c1c2818ea3fb040c8f8c1c101b947be08191e7838603728edc2bb052647660fa8276a3a33c7c81b8fe3038245d28e7c64d0c51473632786530c962f728e0c6550c5146fe2aa857d07d21ba28c6c063231946ce3068626a36312c42578d40a3570b541e651998de61c828c6c0670b1939d627b87289c93041407b8d46867739cc73a863b1c910cce19986d3067545fe1419188a2f719841985117807e445a8bac2bf077d45ae2a290a4a2d3198434a515981220b1406e515781d61a2a8a8c10d022634c28a5c3d90e6a1d12897c05b225d4526142914183e2462289fc055006144b60f682872311447e06480c70e4e1aaa0a5c2a705ae052c8c44267854e07b41418266a22f12c4144809d22960b62875c6b705b540162779004a1cf06ac8a08148a137071c1c29041858a0efa81ec60b0c4940ce08b818ea0531a0c38f5015882218b2808c54d0ad9401e163878aa00b0f9486b442d8b2215a2211c423003610b27fec0fb014d3fb602784c31fbb0f7c2124fdb8dba18ba7d5c2ef06293e8637286329eb715342b74f558a9a15ca7a9c085011238427a6c67f0e393d1e11183289e6f055c797c7030b1d3ca638183549e37152c2b84f178446095a786c4150ae93ba6040817c9db714bc3034ed98b721c7276bc2ef073e0cda765c6e30c5e18b402a83e108493b1e10d80309d87152c2b74eb785fe0ca2757c5b9220d3a9e20d86329d3b1c0c0ab83549d2f184433a4e7b893a) (ReplayFast.packedGroup 6 0x432c493859712713fce068801f1fe5402e030806700c6322c068801f036e06c467e8ca11fe70dec0c74f578dc615ca6e7c2a91b9d3cb622792f09c3f11146854dcf855e33523edc32f0fb534b6829846920ad347e2e28ced8f961db2675c7610f961712674c25f211d33463438640998b019c03186e30dba163a10ac215196b16e48c64c8381d60aa463dc7d3225e1d0c001868a8fd7019c0308c830fd51f5e3eb905508d6415a3ebc4611c3d0c8e225845708aa417a10acc7b0fae0c8c10a845108ae1154668908108aa115c65a80d301a2030c0328f2d1f1a33a417586c3198933a61c5829f2066373c0cc8ee099a30c8c10a845508a231ec3eb8cd1203605b43034cd198f61f5c191821508aa32d4300845700ca018c7968f8d1d063fcc07481ab0fb60aa48e1832b209a4b643938cc58c7e422265ac5fd02da407a657c20f0635320e22a845708a2420210ac32300ce31f43eb832319060344033806500c617f4657900b1cde3df478f80e9035641bc10a8fe305521f6c8e1832b206e458c65a421580ce09147ab803900ce01947be80d301861a2c3a2877d042a0bac3618cb58c7641c210ac1eb0502193410a4caf8646019c810832308d611843eb8c830bfa019c0318f211ce6415c07481ab06c232d481c92d9195e173c8539062996b018c0338e73035603a403292e11efd32be03280671efe034c06883bf22c60de483a8fb909be19847f04c8380ce41b4235907298f306dc8e1432380ce018419190df1a2a019c03087eba1be34ac033806121be113469243238fae463403180610bfa05ec3eb918d08860354061806700ca01840118013064614ec6418c7908a6117c6658d0312a6109c63987eb0d8618ec68b4c9b8716063a3f5c06100ce17f465780651996018c64580d1003e326c648821f033232840c7838106f6336c1b08cfd050a0cbc3f54c9180ca4baa63ccc9100c2254c63c4c9180ca01846688c8300ce01846628d150886030c06a853b00c23244361863f1a59324603085fd196a038c068801f19da172c0c890a719213396144911c998b019c0308cab9a2a111c6854c8380c234ac0328061199e019c31e8d1092a7030c00980a48647019c03083231906254c6884c838646019c0308c831a06117c68a4c8380c2111c2298d0a86471f5c63d918d0bfa034400f8013004212fc26283231906091464d813f083608a41c5903300c248246728c9119d1320e63d87d7231a12fc26285290bfa03446558c83206601846728cc519d332cc63b8199194933960338061195e31cc0cc8ca0998b01842298cb518f206646534c9b80ce018464d4c8381a6030c1c582eb190532ae032806125893246032806300c2114c6488cd1196a347c65382a90356022c26d9130993733b4673845319d532260d581e09907019c032806300c2015c6738cc5195632246748c710356022c26d80e325ce33941bd83791936335415791308faf1f5c97190cb12be194c64149539a12112469547d7a5c6432c4af89270b2a254c3eb806500c2333c31e8d2a92a74b8c865895f124e16543eb84570e1d1f5e97190cb12be019c03087d712a6249c2ca8d1120aa387e231906e92a71dfc3ebd2e32196257c3eb89270b2a432c4af80670ca641ba3ebd2e32196257c3eb841b12a619646414c938da60c5a641d2e32196257c649911312c91f5e22180d50186019c030853919061f5c63e8d0e9907110c06a80c30a72019c0308c7d1a211f5e03380610fad31f663e846708d241ba63ed06708d641a263dcc7b00c2019c63e8e1f08d6387263dcc7b08ae11547174c7b80c2019463d863d19054b8e7e690cb25de165c97185f8a5e3112468352ef9f9a17d2976c6e30dba162a975c06104a14b8e0ee88dca5c30ad48e15021a04211ac22a900ca043402c22b90209f9b019c03092e125c633c4234900c9d1b3e7c1428fcc9acb3594746819b1ae535960ce81971ac94ba689e8142a5cb1bb438e52e3a5c611a423392e125c94b9e19782b521cd4b96033906ea5c74b84865806700c24b8c2cb85910be624e4657816d1d854b8e970806100ce3442970c44f08a201842268d2aa5bf06c489852dd81a2007c0c852db8a8a158a96cc0d301a20f1a649c6ff259d31a696c8c690336324a96cc19d032e319a314c20f0c514b5e3058622a5ab46843a1822d0fa54b4e37d92cea5930354068806700c64b242f452d187220d6a967c06700c64b362a5858aa5971bcc343871ca593154c2c552c7873e43ea962c2cf04a14b0e24484b8a5831be438952bf8e921ecc2288007886e001c03643a9835a0ea295ed12902910f5e1eb8447086d4aee287920fa41e1efa95cd0d121ad4ade27b90d6a4df19fc93752b587be128a959c7010e554ac62cf8186a55f15541f686e8a55b16b485952ab836e050a954c4950f014a9e2ff918d21393836706919aa54b38d40bf8370a4bb3b0c784815f24b94a8e2948426a5431be4388529f8dde1c2294ec54b25371c0c374529987fa4a5e3068622a52b1c0c2c452938da21592948c5530b5e40142c7528f8c4a1b3c385528d8a9a17f42d883ab1eb54a2e0e09158a5131bb438450078c220d648038674a50f12742664fdd8c5e18b402a8fdca50b026c25e45a38b7a168a941c6812503183c332527f880e1064018527d86c602040bc51eb802e47aa93dc39f079d)) (q (ReplayFast.packedGroup 6 0x45f2990c4f3058e4c827f1cfe30cd54c5e1f69316a1b30aec86c532184fe00bc255531f8b2616545e9531d8dc61b742c2411d838a04740c8531b873e285298ccf3d15f14c5e1ef862ca62b148c2ff53138caa1c3a988cc930e154c3e279930da55e12aa985c12f261307740d253078c16192431153058a8a159a981c2ef017d4c0611b82529fab07742fc4fd187660d5277ccfd11df217c47ea50e981ce43a297fc5450b454bf6018830d25f7155c37452f98aae056c79752f78cb2444a97ac1dd0bed46ee07991baa5e714a467f52f189e61b2a977c39916b52f8e3438be2a5d713ec36552e3825e159296cc12f1e794afe292841108ed4aee36b8316a56304bc61652158d0e4452904c1bd01b9481e103831aa3fb04bc18b50e780b6439a8e8c12f0635208602b8820a36f087c31a51638b22164c5ef51578b22164c5f25149843e18ba898c2c70d9143ae097856891df015c47750e38a1a17ea86fc1dd033d436616386c6a17f02040ba50b783f60b0c13f508d8df21cb2844c1dd174d41d617286cca0e71594838c6d9062d1aae16386aaa0df16442c98a52a0db07742fd506781da4aea039c1b300e5140e07685029c7f13cc71f50638c9634b2668c6f319a1365e07692be9af7365c6bd50618aa639aa82bc0f321d5415602e92149e5b135c903432d856a0cb2752c4fb1d491f5e22b8f2c86470c8c3eb5053836a4ac2810c2bf23f909961588264a03703c4871500b81de43626ddc1c91b753fce324903c9fdb0b2c11b4fe9839e458a679c1c319e51f8602d87e08fb303843ec4c7d858a31f27f2c66f21191dde16187769fc71b542d44fcd858e03727dcc60f0cd53dfe107828e9efb0c141a94f218b9617fa78ec0f701453c5637383569e1703ec0544f0385061d5277dc6ff0aa617742c24eed8bba38d2773c051027d3b3e80b90250cc23e92766c3ff23653b264ff8c0918aa217e1ff92848b43217c7624215842a16847484ea588a210ca74dc6870d022f9a74aca4d025e2eea739d1cd17bd1e760f582b5045d03d607a879c9ce315342d84e6f839240ca730c5930e1138fe338921a8f3f07ec3cf4e37838e0e141628fe89b9f1bfc2c24dbf8086116c31084009b7713c42d685e89b5f185c24d86749b1f00dc8ab46a783e608da352c6a501b61a9a6c1c6b9216d35ce02780a29aa7021c08981b1226534b6377870a9a230bbc36d4ce7824e3c6a64dc1271d8531f61bc878a8fd706ac3f549538656426a453c0d301860baa10ac19d032e35a202bc215024e018c030805702e91fae077912e80af015c3f580c3114e42fa1d7c1ab053b04340a240a78372051202bc3af00ce408405383af042a019c14e80571fc611ac7f2405792a6029c10a83af193603ac093844301a2019c032805718fa3444696846b1efe418c15491810e8633cc67390729a5b03ac068806700ca015c7be9061055246043a18cf319ce41b2688c023002612fc8538f5b0849339e0dc92189937019c0318e6f08d639ca63cc1b90285254e1d780670fad249e16a83d2914f17f48c64735855231e2219cd2d08ba118c834429d80ce049c221802300260a743eb8425084e15bc371833b848a18ba14ec33b059e074c03380d301a2030c0328063003e31f40f38cf30a5242e414a838b06c2063c1df8433197e11ac7bf8e731f720a7481c443380ce01940318e6f1b7a47447be80e112450cee033895318fa13143eb40a7875e0854033833b1e0610cc77d88a7053e019c0618013014e1cd479048a780ce35cc07080631c7e019477680371aca229c7858923836e4b82453c01f01a2063c1b48067240a3bcc4538287048a3b9a453c06500ce3bb40f882af01c246dc8c44433842a019c031833b1c7e04340328eed075e034400f918105521d0c8b3913d08663c2c4538d731aca48140c78ef306d24522453c215075e0cec03380631c7e04340328eed23021d0c89e84330e961cfc15480eb0186004c0518281079e0b5a39ac46908c63c742628f1486770cec303833b124e1cd410a80671246229c0cb8ece914f0ebc10a806700c63f341b1882f114e065c71b48a781d200dc3458743227a030c0338065002604340cb80a31d360e2c2199173114d248e19d8735042a019c6b24735875e019c39a89231b7611a46df4927842a049c031806102e5248e0ce82148e6b0344061801f0026326c051433b81a60344033806500c61cd40d581a9035a06bc71b8e611ce20dec1e2872706751cd61d7821501a2019c0328063003e067439a8d831aca354c0c7837b070236bc14e8d8e8e6b030c00980a5098a130406180130146065c074803701a2019c032806300ae007c14c82a10716063c7668e951d4a3b2474d8e3707b2468408687350e890ebe1d782148e6b02240f88734875f019c0308d1100c2019c22189230aba1584681806100ce018c645810d00ca332c06a80d301a2007c80581450eca1dac8a987a5124e32840c78ff306d20e0467e8cdb056a0cbc1d781f104d61c64346865f0d5e345a493c06100ce018c6458023002610940328ccb0186021c0cd8c731fda13140518d0d1a1e0a6414f84d319ce373c079913092470184033812701a2007c493892303223282491c06100ce049c493901b18e6030c00980a31d86248c0c2838b1141406e030806725ba066c650492780ce018c7ad858d0b96) (q (ReplayFast.packedGroup 6 0x83c6f5865916d614945c2820f224646cc33f83ef276a1b229f3c47f071602641bf8dc9146a4f868968c1703ba154c735927b15c94f6e1f78e5a980f301c5354dc994e230ac4f08c25183a083c6f591230cfe46cc9e58dc917862e3427d845f20d94f5e0ee83d2a31f463c36653718daa28521bfc09926660dfa662c23506a1269619d871286ff02644d293d727c24dc49ed847f27ce04bc9b784990126154c37d8e3506fe1ba430a8cc50062107c9038634a7cf44b45d253dba1962ea29b8d3e1025e0e2c9eb847f26e24f9c9f58f3d1c6a0dfc9ed910115f14fae79e906115f94f9e86589f0a6e304bc9b853e188fe4f84521912d14794f861c5809901264dbc4d293d5092a11fc9f393e1225a2a029f0d3e120de154c9f4c6fb200a16129f0c1dd092a4f829f3ca8714aa07742c893e18bf613ec8c9c6c523261b329ebc093071602649b789a527aa4f5c09793e11bd22dbc2ca85650ad21b641f7939106314f869eb812f01260e2c04c936f134a4f5423f93871c96165498f89c527b60dfc71a53d781260e2c04c936f134a4f549eb935f149616543299288a7af2a1c52a859322154f562088525099e18b48b786e5257e019c9ea4ec7883e3b1a9eac411099e18b431a86e30dba013421a53b5899e0b3c04a8290a6330f4c16786cc9b93183450acdc90d89269604c838b142a4f5498c93d7025e4ed49f28f3d13494f5e9eb93e127cb083c8e853e1a20227fa9ebd10118a94c668309333270e04bc98c53d58716026450a812f08fe4f549eb93e1195e4f8e0978f3d225a26aa9f0d3d7025e11fc79e912d160d4f7e2948602a7af04bc23f93d727be32bc88089bea7bf448c33f8305025e4f6c9eed101279627241fe85690b221b1429489f0a7af4f5c8808ba0a7af0c1423f93d727b704bc18d83170dae19ac12c82870506380c1e6817f27b30e441c353d7a20227e29b8d37121bd4f561c58099142a04bc23f906127aa448c33f8f3d278a32bc9e5899aa7ab4ccc9ce53c386360c5c36c86d30ace1884385539d825e392c2c98d559e7a2bda50acd55152a4f0c50a8a3d26364e7499753c395124f0c8808a92a7874f0c527852523ea0b3c51e935f1502180c9e7c1d307a54f0e2ca93609aab4f0c6aa847f224619fc9e5868d279d355623f8a3b1aaa448c33f93c727994f4e3738386a79b19fc36382cf07a60f340ee93cca79f295432692989aab2a3c509839f265e19fc9e38d54a3af0ba48eb53cd94220e7c54353c388fe4f0c51d93cf27994f463468a42a79f11fc891867f279628c49e2c65925314f0e23f93c3278a4f3689193c98d1a4f229e5c5250d894f268808a9aa78b448c33f90f3278a4f1e29486c4a78b1a3454350f38b26077487985faa78711fc9e0d12d151d4efe1f78a4b277b196494b53bb8dee45e29dcc20f1f094ede2af8316a76b3cf4580409981324d7477d5389896e4e2433253b39e7a2ae29bdca8d0c1e1be43948dc98cfe199204cd15b01312fce1f7870d08e6444c22f8bbc81330e2c04c8dc913b62fcc04d8a6b08fe307c1078291275e12e26e4d15b01320e2c23f8dc926f64ec623f912c9b93262c52b8a690136448c33f8dc8a6f72fe44f08c250136083c89184b905224bae33f92ea980f4e045344c018dde48fa4eac20f1f5502668ad838b013227549ae812f139e4ec44faccaf1801273e09789cf13ea0ffc79e89a50ace298e2a18f3693ab11fc8ad93a68133456c04c838b13aa04bc531809b1c0605fc2d883eb26f5298e23f912d180d275623f89d514c644b44fd49d588fe44b44ea53b181364dc47015383a70e3122603ccaf180d026604c915ba62e4dea896c60f0d1a1992531c3ff224619fc5314d55947643d453f4a63a1e612da04cc38b013119a629786c4813311fc33483691aaa298c1ff9123056612ec766809b013207b48ad912c94c711fc9c18a629aab11fc51d8a5b131e026c25c84fb26e2359c0d08e1b14fd19a66aa866914b6263c33f809b051a12e4975c2cf25d54ebe167936aa75b13cc06e53ab824e392a86cd0d904f14ea604d828ea74f26445448a5d274b0ffc9d1c09b09754e864c88a5d013606829cfc2ef26e94e761e6867f059e1b1a9cdc1dd24f54e6633f9202a72f284c9cac64b253d4e4e27385fea723081c31a538f8d1a4cba9c6c12f20e14e2e72a8a94a71319fc8795387825e37a29c2d09914354e0e52d93818d1a448a9bfc3ed0c354df627d85fea6f712949bcc4e709e61b129bbc39107994dd61038314a6e74c5c2524df39bca37cc0cc8d4ea6e305fc71a52f189ce4bc29b7c55b031a16c29b6c4e709494dae27d86cca6d30ed49b3c7010e5941c68388566a6cb07749b1c5050bf54d8632c9288a6bf164c72a531ba6362a529aec3e509de12929adca8d1aaa2a4a9accadf073e304a9abc39f220d4d5616686caa6a702546b3535194864a24520534f897e139c2b6854f0a9a12aa9a6c15f0b194d2e37f86e8a693032425553478956139c26751e9812615b42b783df23d14d162b684bf0c094d0e1d58600a683015c48548bb80ae22ea99fc1c707894cf6093917ca677164c38753398a4e0372995c02326554cde0e983cea66b155401853338a5217fa998c1570b194cbe37a839f0e3d4cb6378870aa65703542555325876a4c92994c2df0d954c9e37d8584a64b1c043985323825e) (ReplayFast.packedGroup 6 0x4e4a2d1c3df07d615b221ac435097611fc4f185a327e64e6454649e3897610d42d1838b27e611fc9b48c0f13f2311c5d08b0503ba183c33583d305063eaa4e7caf317260e7c62045a3813212ec2d1847f224619fc4e7854f279212aa4e7c47f224619fc2b684bf0d89168e21a84bb21c211fc9f98c3918ba311c5d085bd258e168c5318b04886b12ec9fa89e30976026423f93a7139e4da49f98435181f448c33f8c0e886b29fc21a85971c0e29324e7c9e309764e9c870847f27e64a0453a8a8f147629fc2d18a63139d4a06891867f250202624f1c4bb13c64e4e25483df07d615b404c49e38132278c23f91230cfe4a069a786c493c712ec9fa838b08fe278c901867f2501301e329870a93c702644f1847f27e644b4603535b860a4a72603cba313f631240ee83d30a96381c6038be1060a4a742cb8609212a0a0c335534586324ec431349db8c2a086c31744bb897602644ed854d2657106c2b64bff99261c324edd15b0975261e30a821d0c5d12ee04c838b0a9a16c44c3934526b612ec2a689db17fe26fa4edc54d0b624ccc0bf932b13e2083c2a689da97ff083c73691b2897702642a6838b130e11fc5ff8b7f097626fa5ffc0990a9a16c48f4838b130e11fc9c989f117fe12ee04d8e6d09754d6e04c838b0a9a16c44c389f926b64ccc5d0854d0b6205fc9958c46a6b72e840bf91e9180a3b1c623534582fe11fc4ca934526662a345208a8526b607740cf81a1024e0a1c2b983ef23654d16520817f23d229845428ec78136359a4edd1b327620c6a4c3c38b0132261c763854d2222276c9a2854d0ada0fbc94b91b30cb2083c4db534596e24d149998b96a68b165c88549db8a9a16c40bf847f13b615b47ad83ef024e4a5c8d990df033e196410781d3268a27124edd3330a9a16c40bf89db0346437c18d831713d61b5c143866aa6a31bac3864ec781324d742a6856d1eb60f7c02984a5084e139c8784987871602642a685b108fe261c9df911114623b1c9998a389d8f28ec32c91230cfe3b1c2cb9350a77f4e4c9f793330a9a15b488893bea72715342d8817f2655261e0bf847f23d24f149958a332782261a8f4d393094a00bc011801b23d14f164c68a592783026c25d81a327630fbc0938572a657276c86f4c2b824e3d6a603cb0717e73cf44edc1270add273e9cd8a12939715341bbc05500a215ca04cc09927e6272c1bb8a6b0132307c5f9838b13b6083c9bc84ab07d60fb49d889ce97e7272c1bb8c1f071629ac61493c501322fcc615936927d92fce4ed820f21c21bb418a870b0dae19643138bbd0a4a2fca4e7cfab15c91be61cf83cc86ef02649f98c0707164f144e789cb01324de425583eb07da4ec423f932b0cfe4f0437c837721194f068918c25170a4e3c571532ba6f24cac9e5847f225a30944f08bc3041e4e063268dea980f272c4e793c501324de4534870508fe4e04603932aa70311fc9c08a70a7630c1437e86e8a6c3165c9b049cf939e02649e08c0f0cfe4f82607d3792655273e04c93f30132303c4e785fe981f272c607847f20c644b46184dcf860a0e1a607c099139643846078c2518462e1460a85bd0dda1c841cf933115c50dde1bb86e8939702644e590e1276212ac1f58dcea65712ac1ef932b01261cbc1db83b901ba14b436580f9099d4f1e9168a12a783129c9d8c6ff0f094e9e1c589e2a74b16441fe8562939f139c4e7538380aa10a2879c6ef0e1937e63468c358de61c72500c59125b527d62c98bc4939702649f989ca93c74de44f189cf8a52129a4e5c9cb01320e2c4e790f293c74de46fc84a6939f04bc500847f139e27d429489e3186927d650089f50bfe278e65789e325fe27b24fac5ff1869273e09790e108fe12a44e789f51e7a4e9458083050e064aba500cc57195e2802879c47f14ee2a549d392ff21e62a0261acc3525fe310a979c3ff0acd4a662c98af6939702649f993b1139543ce2948df98c064de425593c125e5272e9c193c5071643cc04c93c7025e438423f91230cfe4f34255802f005a006c09f822913964a6410786391bf14a6609793dd27c5272e6f59299041e4f2c4e553cd88fe448c33f93c98a361b129e3d0e118ba4de425583eb264d4e0e9e290f3025e026423f93c3279213cc2559317225a4e0c29493c6a7930264879812f278a4f0c9f9847f0d8a14a48969382a78f17fc9c153c581324fd2879c09921e64fd423f93f327e2448c33f86c50a524f249e693d0a783006c78e50f3813211fc9e093f5224619fc9e290f3279628c2879d0f327964f1c52553f5a6f2129a9e0c09908fe4f049f893f3a62e4de425553f194ea2a3c97f93efa66629fa9e0c4a907be0fb423f862d27814fb660f8ae5277630a2975c29109724bac3325399a732448a9f5c52f0c094f9e36c8318a7c311fc94053d583160ee42d886df0e59026604c86ff1dda4ed61bd872ca72f074c6fd537b9e7a2c12763c72f0e521b7c1bd85b0980f19fc891937a886b42649cb437f8dda45e204ccc0706fe024c1c5809926de4f5447784991cc63b1c25f862d0dc61b9436e822508693b1e4778e630d9a461476384ce9cc718d4317841f1cc537263769270980f0264999837f01320e2c23f8dc9276a301c89689db183e083c7d5910115c94c6627d9318a76b11fc1c5809906fe37249f093e713722e2c23f8b87170a))))) (q (q (q (ReplayFast.packedGroup 6 0x537e0478093019647e493054dd829e0d5aa6dc15729b339aca6bc6e71e51535616586c6a9a71b7c3708124a9a3107c9e454cf8c26103431654cda93616d2a65c6350c5e184c21254c988424f22a63c615043608cc1838204a98b0d4411c862f29871b9436e8354a983194c45e54bf86ae0d5411a83c4a97b16e430054bb839e0f129dfc3dd28bd4e4e0aa817aa1d34e4c9df403f807e43a2a43d487175152e60a88124a96f0c1488653f38e064fcaa5aca6725b629caa59c25f1b6d52c647780570b2623daa57c69b0ced52b62e58e349e933d246d482871f4952ae244912ca953194c52a5267881a153c2b94f918da61c8270bc2831c2d3cc67c892671e61529ea3186c89e6735ec7c98d8d05123ccaa4dc09329353ce679c8f971b360a1c79f4f399e720a0c1448d929e7335fc1428f38932f0e7c1cc8996a94b0e641b854a3a8be4a6aa50c39314354a6e2a9929aa7f30aec16086769f9703149fc4f459f9636841448f44a93f0154316549d83ea09f2872d0e50c59526e1ef8030a8f751ec5968595168151ee2c9947aa933051400487d2a92f4c5c2515473a8e62652a4ac3eb0945524e3718632a7274e4c2cb9460a923018c018548f87223ca2a46c2cd0d5d522e75883cb1d21522627a90d6a8e351c45024ed78dea3b5aa43cb6707262c42a42c399079d520e12f828ea9031d6495b86c8a8ff05440ba546195822b142c98acca8a71b34a3086c6a8935124a29547d87322a7aa3dc597165151e65c58399168d51de1ab811f0dd151d606380c5078951ce516825f152551c6630825f16cd51be227846919e14bee38192faa8db19ec34d8276a8d727142c989c2a8d30c041818030a8bf0c1ca2f543d80ca034ca1e5467939227c42c889dea8cb05440b95463818e0324357546189da14e2a2fc309006151762758538a8b73f1c826836b1dc1320e02e8c82a8a72c8c1d38abaa8a31c0c2ab83090dd14f06a299451278151660ab8e6b0b1a155486b510d8e064432a2bc15706a14efe9df8ae8a8ab164c5505399a7322ddc5c5859117314e669cc85950b262dbaa29cbed1862164462954518b2a164c5ec544f9ffe3f4c1e58f06a89b0c3c374544b962e0e9c5595449873e0e645564f2f82ba3cbaa23cb930b7a2e62a22c11902361ba2a21c1c10789510617882ef154950fe3089148a42b0e6490a543d80c603441e28350a877165453852578026008c0308067085611e267fc15706c2495a249c4cb19fe124c8665439887611eaa1bc6ed0de22c3aa1ac127063550ce06380c5078d50c6297847aa85f0ed46e0542987fe50a2a16ca03041e2a5aa15c39f242950a61fe8bb4a84b0ffca125427876e1a7c395542587fa2eb2a11c6490d025042295c52b0a320372a10c54b17e5507e30786668f731ee4248541da1ee15baa0dc64b20795016107831b062a049c36b94050ae5506610c822100611cce3818732a82f149426752c5866a0f3411592c4a82b1c343678624a827179439454119bd61af41419402a81f0ba429986c8a81b0fbc304862698a31a343408c50a81716e439046d18da21692a04c5090bf5501e1c891aaa80b0fbc3134b01873e2c02649cc930e41500e3068666a673179421e858c8a2f145c99c475780ce1d5aa00c20f06294ffe326903ca7fb0d9496053fb8b12162c27a85e8a7f3036429c53f78aaa4d2a9fac4f1094d4fce2aa86e88d7f0b5435f53f1a4fe18b29f7c2d50d794fb616982d10eb94fa62c985f6a7c713c425253b78d3a147c36247a9a76e49b2399c3612219100639987a9080144ee0ab913aa7c3151484f53dd803200bc21253d18af21ba27f1c4891fc54f3624484b6a49b151492653c9844a18d29e2c54524d94f0660e859717854efe57e859115994ed617786f106694e9e0af90aea7334e645c153a198624884614506fa0de294c542859114dd41be9d0906f0b2e291a9d0ca4b0b2a299a9ccc59716d54e4e57085951589493e04680930182033c92750478c1e1a043334f138a964d2a787cf0f208e17cc7894f0f8bde17b478753799e2241142f8904aa6c30c2c1868030a68f14348485327a68e133297bc2ed062d4a061ef84a4a3d30c2c30a86e8a39f185495c515b824e481a888c6870c9e1aea5fec6d7062927b609790de93c70b549eb44bb85120c6a21ac5bd0e41026604c8435097526f61078c9b063510d604c84350a9a16c499991e8886b02641c5854d13c616c40bf843508fe456c4de8a3d150207749d049bd8a9a16c40bf89bd13d9278e4f180990a9a16c41bd908d092a4d3c8c949bd96fa15345ce8c2b137a083c18c86d71cda189a5becc2b21bd278e1c5847f013210d42a685b102fe278c4f68f5b024e437c0d18b7d013626f24f6cbfd278227b2607c4e726e5278e04c854d0b62278c37f93b497a7106c31649e393c610d404c854d222212546078bd325020e2c8e78a9515122a4c9b08a4ea39f0fbc2a685b102fe4bdc8e78f5b024e4c9c86f8ba4a64f165c8318bdaa39f395462a89ff17ca083c8e752f798c2315c5f386590b2e1c3a940d01101312f4e2a69111189a312c62192f717a5303e2a6841b071615cc267804b0146031c07c8a638d5e1b224f1d34f0131168e30a862c886b10d404c84bba6f2168c25544358132153421a84bb26ba4c9a25dc099086a153488893e8886b12ec9d384bb086a) (ReplayFast.packedGroup 6 0x54e23d9c0cd004e08dc0478c970362044c0498ccd199e110c3d99256999f34342298cce9a1b4a8448648838dfe1b7437080cd004e08dc0658091011e0f1c1c38d0d2b6656c444155b38126024433d55b192fa22b431e83a7199134360668027046e033c048865f0d5e343431e91ed998619846694d0d819a009c11b80931ef51ece8f687b299af024466b4cd591be25fc06680c1002a009c175880f045254e416a8cba997320244bc825f115d31be6378cb90512335239cc36b19f91bf639c83670df91ce60468c73012634344b8864d0c9224344bf94310e7222544bd95ad1a0611dc2598525123d56b6049808d2b5a56be29284caab5b00a400a891f085656ae24495a9881e253239cc0cf0196024c04791f9011e328404987389a27154c2db47398b66344c4a646fda5821c4c06780cd004e1ce437e86af046e332e68b863b1995569e2928411099e18d48c291f4ab4b04ccad1c15102f13d5e20d8f571d4d568601685592a5b16d4a9685ae8b9b12542e685aeab3f02440498358843b185410e8ea6ab3b1774901559b85ea04a418b47538ea61f62accc20704ad565e27b8fceab2b192c3278a8aab2710f42c5559187ba10aa682c2e523e915262a48010977304bc5dc44c5898a3412ac7c237049956360db829caa0303b4a80558b88da1612ac4c1e30baa1802ac3ce25233556162f28784ab0704bc60d55819846458c623557d8b2a55f2abfcbd122c62eeaabec597182955ee6118649185955e617786f5073e3eac10392c4aaef1a7c36354ed86c253b2abac20722d955ce3258c20aae30b8411a8254aadf53c4362556d8a661b32ab5c1e50c0d446e079911aaad31bd41d3871eaacf3dcc72f832f2001559633f9402aac70e4c1e643eb87d616ac25555618b6a39bc2d7555fa43e09e2935c67f24d54a3e107928ea45f0064917555d81d64682055c04b01554bee97d8030a9e313e4a78555b8dfe179c396555981020942aabc5532929322e02c8c8aaaab0bcc18b4c8b80b6017c645537981d61ae49bc555380b203ac153875ca35346a48d055518a96553e38181570b1555360b18ec2aa97152c73555498b264b6aa9dcec300a615b27fdc6830ccd35be7fd953b1add551e04882c729ed3fee0ce8d6e9ab706740cb8d5a9edb3fec31e8f6caa8b19c413c554381c201b2aa0c6a50d5213e4396553f858e09fa368c5bd0da21c72832c3fb0c453e1e2ff81050c013dee8328f7b0c723e1a832c63d0c7641926efcddf1a8554f6451812f103137b66a48de3033237c26efcded0332377a6b7cd6f032e357aa9dc19b1d1154e64b8880f041e2132a9bc77b0f3154d690f82769a27344c2cf8d0caa6713c495a442787c6109aa98d21f0f1946a68d482d6aa5f54bc22a8453194d54be65284571dc14a0627392809363264c8be89b0aa5b07240c7552b8e7e402aa94c089010e3572a93c62b1399446e156911a829707b4141814aa35b34ec69a91ad1a710c3e017802d061e469a8c3c1ab230e050a9bcc2a705b53c3e7879378aa4b016c02e83388c8b192c3225523a2860a72a90c49d0b69547e2e785b0aa3b055c0bd551b85961a9a8f2c05523ca08a2a8cc4d30a21273602a82288ffb1ff44e987ff86ca1c523fec7fd0ffe192c4e682230c5e1b94a89c3632a25545e2dc85aea82b1954a0a55158a5e11f2a89c22313b642c4317832907c6014c098803087db1b8c2d885b507da4f8aa88c2590cf1543e37f87290bba543627884a2aa171b9c3708588a5e34bc434c8674aa13193c88955078aae162aa82c0552935540e2fa86b30e391da62ee8768a92318fc31d900ca28b06f4047810522891cee1ec80430e7546e602c91b89b7f12bc6df43d789c20f5aa3bc4d507ad4d4604882c301b9495e26d83db086d09ee13d8277040619d2355c6710d55130607d84e70982029400d84a2a1ef184433b49658d2e1b1a4afc6970ced216e075806c905f1d2403640d58df6257c00e89650b26035440d88c50e063b0c918885a81ab430400e895f12ca165c06a80d10e061bfc8c685e9231a16e40318061003e004c0ba813f202243dc9638861082a20ba87bc90f082a25ce831897292cb256c37f8983231a16e438192c71119257e9a8895b196a432c38186ff111a4b1c4c1495b8df6237247bc39322e523361b0835090fb112c82d4875a1ee3b0a417d06310f90076865895f003a256c192c64f1a59007619288750e06019c03280630026007401092ed0b161b9c1b09476864b019c032806100ae23dc4b2847b119a1494128939f105e088c1928ec324ad2596032806104aa233646682cf00ae23dc0338061231a11ec2dc86c3258e259437f93770e554c8634b8e968f1307ac3c4879c9b2f13546cb5057855a415a973c67126414b5602e92d49d17022c745521380ba4b9a63fc1ad18fd4376157921284c3098486e54778e0651dc1ab93f32921540622e803b00d94b7e04392de897712ec1e94da1879a0a146d054ff840e096415154fd8c5a276c93f54fb80a61092a7cc5d90c0553de0829170a9eb0b541e84e258d3a3892a79c4950b5d53c616091eea9df173c30154ed8102055c0bc4c17a63e2ef42cb8c16a9d716f487d4e9f994a3b1474f92e11c7553a604680930999539e04780930b6953968028759098d538e0ad858b29121622a70c35504760d6a97dd45f25f5)) (q (ReplayFast.packedGroup 6 0xe2c1728ca311691f463e890cb18ce31c404980150122009c04789712a7208a4650897b112a261433c867f192a22d46e7839122293286865880f18e2024464288b504be3cd431c9402990b02440478c848fa3432c638959f194225ea32ec0350cba550c3e8874c98d30d8412b4c6798e217248658059019e03340608093011a0244047897f18d2203c17582d50c9225c4acf897b0d521a047f78fe71f363acc6cf8c6709b60f6c12f825b04ba038401a8d53116a39641a68dce98d3432c4bf8c7118d2321e6368cce98e3321c86588df18e225fc426888f011a024465b8cbd079a0b54407939f054532f606680930122023c1c8839f070e261437086e50cf632eeaa0872a996f03340608ccc990f432c46f8c7112fe223c06680cb116a0efc1c99105072621340478c87196e3ab2643c08d01220b54651880e98e3432c42688df18e2321c45a888f05ca203c847825f12f6567c4ea8970996f21340c2894d081e4b6449e4c87a19631c4172880f11be03340658093011a024465d8cbd078e3cac4bd8c871d0e379c48f894d013612246d28db9047e32da65ec80f01260234048808f070e1b9c37294e70cf625344bd8c871d0e247c04d84891b6132ee172880f111e0334049808d0122009c0478391073e0e1c4c286e70dc23caca73872b046e25ec4a687910996247c04d84891b7232de31e8d8498e31724865884d111e01a40668027046e31c2651d5750545321e87a896298df0e641cf88588e733b0431e8e988867115c21945c98e7244042e4497d9172097c4be4883a49e1044a7447ef914a097c4a245c98b92220c66787392b3e02444bd880f11be31bc64388b504be0d843f74c878b92567c4bd88830e72033c048808f1b9e1bf4a4689850d1a280463382d512fd31be46f85c91106333c407959f12f6033c066808d012231bc354897f0d020b547cd8d9f19de0a1c11e8f4298df17244418ccf101e567c4bd8739140222d412f8c8718de08ec66b4c87811a02441218c869403033c048808f1b9e1bf4a4686c69107220c2e48739220231b4172880f2b3e25ec06780930122023c11c82471986097c45a8dcf0dfa52344c28f7b0d1a47b431e8d169107172439c910118da0b94407959f12f618bc31a86e329ce2534500891f0912220c12f88b507123282500c3ef1d0e104420d8963121a280449e48838126024466e824111053286048808f071e32166e786fd072248844c24c6da202567c4bd80cf019a03040128015011e1aa4175897f071a45241c5821f0ca21a0442688b50c6a2434208841507da04fc49e894d025e06146f249a5a862079a3f7cf610c7a3e7a39ccca10b9203340468091004e08dc6518c85134a32a465d824518da330c65b82870fde1fc439c87f6996f32f431e8cb69987336c31e8cc2934b17246508ca30122023c6638ccb070e1b8437289a4998f432c2e48ca1071232ec12283911946223c42688df0dee0bbc9624cbb8b92328465180cd004e08dc663863d19e132162e48ca11946567c06780cd0196452417286dd0d520e2c1df872b1909328e123824b059e18bc37286dd19461c4c06680cb077e009c11b888f11be22d41c98f6c994703340658091011e0e1c1c883c725820f3446f4ca19942328c654838b0712033406583c7254203340138237111e2134407939f1975334e7468da299770234048808f2ab2093c486816f02e23ce42298d651bbd328e6508ca907120334013823704a2081c8658c7399a6223a636cc730c7a31b2638c2ef26ea0942637c08d012231bc635cca318d60a0c6384ca3850a0a1c65d4ca18b92328c6508ccb8b92237c44780cd0122009c04782370e7222d41c48387109a1b94664d39f0c5d1ce639c83930c7a3322650d2a10b92328c642c0cd0b92567c06786af004e08dc6428cca8e7302440478cdb0e72328266ac23704a1328e86580cd004e08dc44788df0122023c66a8ca3072622d41c386e50c5d3356103822319a73eac4264ccf811a02447a84c679ed618f47f345c998ce1722651c08d01223db41248ca2999b0e2c1754ca9819a032c1df4c67a196319a651c2a31e66203a64fcd350c42350264cc64912fd325e76684892b5224f2643c23d1e6131a6324897098cf25c4326808112191ece4b8864912fe193448687b3123e1494ab286c48f67220cad587b29107024c0488fb70c7a3d923d9c4ad12e200a400a8091127a10ac1ff8fb30c7a3d8a37ec091011e1bf22e4c091011e1ecc44185c90dfb0ed46e745c991061ecc37e80910c7a18e48808971116a1934324890d12fe50c444a897b18ce325c63485c9198531a606580c1011a0244047836d04be203c17282a3071a081c42681e718d20c622e4c7190656024c0488cdd19b2338c26d834d0e4e321c67081130362167c2e48ced18f1319e049808d0122023c64c8c671946097cad6880f193e3414259891e992f0daca01488391061ecc37e86392202261445a88df192b0e6488a48838f660e241c58883220225c2441c015004e08a43d980cb01820234047864d22023354a9c890d192a31aca18819903ce32a23d9c6fd11061ecc642c63d019a009c11b80cf019602440478cc3192e321435795b30dca0f1c664838706d6226442c839f117132160668027046e18e466947b38c7a033401382370f6632141e48389002a0e2c1148cb70e22) (q (ReplayFast.packedGroup 6 0x236c3fd486791b622f2241c25f012602340418091011e0b5424188671f2526061c488db113925b6acf890311b702041b18f168907097c7ca8ea11c9a36247c984830362044c04b839507261e6a444c8db115e22244bc8ce9101125761c6959f07120234048835f1232246c65c88090136362a48cc64f042d140666589190712260410b89850a0225742c98093011e16cc2da85b90a8617d42b1850907fe25b2280c2170126023c6f38501128748e42d948f58126023c47a91f719b523d69248ce111ea250a670d24919c2085a4aec95d042d172610b85c90ca624024a2cce3002a009409f894499c7085c2078c85081e2514093882b240e335e20782170c6a105466b4945a49225124aec95d0caa255a4a2c21719b6251447a894319c331c466b48f5842e024c04686592b5e23d24a2cec3128933762dc954a928b24544a2882b03a6249466e8cd910053376097917d0716229266dc947042d336604d812f034925169248217128a32163258942928b49244158ec32b3e2514642892499af194c47a4c85825e3212667c2e5199d3336ad986e329cd251e32789469943202465c8ca11235332e10b89370caa24b2663c2170b92193c4b64cb78712226465b959f071a235c12f87f69987235c46588c1113232f612f8ca0996f085c32588d499470e24643c217012602447958679190e19fc376871f042e192c455839911a93286049808d0122023c04d8d911aba12240c288ac98e314946384215842a37b264cc21712b2567c3258956990f085c3258976990b32146eb959f019e0334046808f0cc237cc18b86d905e20bbc18d82070c6a1abc1f7856710db228c37e886c990b024c046808f1eee3782637c41b29d1246610b891b0caa2462633c31705e20c6c10788aa930b085c46a865511b5260610b88ab0caa22ba2e4c64b042d140610b89810caa25da10bc2170b92432c6338c850a02247c207894d12c6024c64385b90b7a261437f854b1d8631bc2c4815f12f612247938f230bde41da643d0cb18ce085c2e48c850a02247c207894d12c632844bf8c99190e12244c28c6f12f53286650897b112a321c4c24ca1881e25342449371214932663ea83ef0efd325620a877e990f024c0488df912f619e43798f4c8a030304280846d0efd32169158217019e00a486b846d29d1319e8658c6718de3214643922b042e32540678c978052435a64ac6ff18de033c06685250d521ca2643c97b123e480c33f8d610c1e20544a64c85a196319c637897b127a16e46b0894d0a8a3214852891e990b1724865893d18ce085c0148d61129a15146428015004e009495c93cb12fe19244418970990b432c10b80cf005235844a68c6f12f600540138025257216e40668093011a1aa485295af123d31c6049808d08221322637d0cb2b3e225464c897098cf172406780cb0126023c63391f9019a032c048808f18de56cc37286dd0b12055c1e483c7070d31be37195b298cf432c10b85c918ce31b606794de98cf25ec49e894d0a8a258c4c285bd01260234852891f099653a423683ef121a16442b147d184760a8a3d9c287050a37da2e4d0cb0b9119760978d448c8f501c6e045c9819e03342e4864712fe19244b8959f12f61aa4340919b130a197444746478b92223c10b8029002a009c01292b90126024432388950cf2261433f865da65e237a323ce87123e14bc447808f295a253406780cd0196024c4bd848911be02bc4c283c70d5e0e7c34690428b9317240478217005200540138025257210bc04980910cba3a1c297891f20ea203c3d9865f2b3e2254ad9867912e254e44c2860923aa19fc37982cf0c8e0a44313822b096601aa3d9c52f20ea203c04794ad129a3a1c48f897b0912321445a825f1f7119762e4808f019e52b44a680cd12fe19244b8959f12f61aa4340919b130a1bcc32e8c87101d1976307884d0cba321445a465d81260244178825f1bb247847e045c9842e033c0148015004e009495c80cd018202441c488b511be0e3440785c912fe0bac16a864912e2567c4bd86a904be1a047cd45c985fe0e344078389116a023ca56894d01260244743852f0b92197444a8679130a19fc64a465d923e024c0468029002a0244013897b0c36122412f8d911f764a7425a842b1f69172629780cf2b3e02bc8c94217842e440446f87d1042e0d741c683890b9201a406680cb0126024488088b5101e319c1c883c518de258c32e89710c9219344bf890d1e5625ec12f87b318da081c11c91f5123e325c7dc4c6d84ae0b3c0ee83d08cbb17243e88217220231bc4b18389116a0d741c6880f00d2032c06080910c3a567c111897b04ae097c1678c6d03ce0a3435881dd0cba115c7794c6f8fa20e242e48217220222d41ae838d101e01a4637959f044625ec12b825f059e31b41468e870136247a637c5c900d225c4324864d12fe50c44864c678fa2085c3ffc35d05fe3a7239cc0930122023c77a836b1d1d0d960468091011e35641b58d6c842f1f441c480cd0196009c11b83bf042e22d444c8365258222e46378f6c842f1f4410b87ff11bd085e0668027046e1f441c480cb011e0efc3ff888f05ee0e4c39c8363111e1bdc06680cb0fa20e241df8027046e0f242e480690126023c1298217044625c430591e1129a1b6c2a185b48fa3432c46f90cb109a02340488c670fa2) (ReplayFast.packedGroup 6 0x154c27b82cb2ab61abc73d90050d8608e412088cf1fda006443c847c919f154c25ac15d252912ce25a8e210966351a25ac4b5095e3512457c36b04d522a6076920f100901ce26b8072914b0b2c27b955b0d5e19ec37281ff046e057444fc3611e512226869873a90f300bc0ff862f085521b62eb878490cb1d948a9826490530154215482581c2491a408c04b027d2026029813e900b12bca8c42b3856645a2401c1e30c0920060f186008fd30e641cf8aa48fcb03ac19847398bd231b406e468f8242063a280c39f28f9120e5758b4907262e321b9d3f906cb1a6c36342fda8320ca2147c4511c3d096e7ee8422842f086c6f740838a02120c041852f06ca0dcc2e9860503a637041c886c50cfe47541678c71051e567c1e888d71182025e3078814810714041b98217199e120c0418805012e30044004097999e105431a90b1040e1fa4a1a8f1a81070dcc2418083012e325446440978106233c10b8593051e15141b98501090631c4460959f11ae12243078365019a0234013808f0cca19ac33f863b04be1b1444c84fb0dfa17ec2b282371ab5020e10b850106e6120c638828f01020d94acf88030106256449489170c1e12242a2866b0cca429412f867f0c7616e445486c7264a0e2416788790e7220ca041cc712b3e020c1c490b107de025c96d892f122632f4451408398e2020c1f790f3012f567c9218593125e183c2449388810731c4acf862d0c6a1824103808321e645b47d5859310d9020e3778083107a1f94412882909123ee42a2859327c21994975825f04ba096c85285650db6426408781b50d1e025c17e919090070dcc64a84828ff7077488444838a020d941b98ccf2b3e0a3c10b80cf0182120c3fd8903100623e43078c0111e631bc475853909122852401c28f0a020dccacf8903019a024c0148025002a009c74388eb09124ae43078fb90cca097c33f889d1ef61bf411b436586e6140410b83652b3e033c06688090d5e200c36382cf079a20441cf865310c9204610b86531221202610b83730a020d94acf80cf019a024404786af0d8e0b3c40183cd0722373c329891107322272401d4c1042d0d961b98025002a0d9464a8803027e53b2401c3730a0231c466780cf051e0d9464a83612b3e088c8588eb707de049c8c984fb260a2004942891286cb0a3c28083732b3e166c06780cd0196200c1e4836523aa17a435786c90b1a4314236862c86cb0204147859b0a020dcc4018027019a204416782e5192a0a3c2cd83732b3e1404638836507922022408c22306c64c02404c025002a04fc9e781749007033406583c70102567c06780c1004a0054048808f07120e1c37386e10dca18b43178415027e200c12291930a5e079c0be4803a3aa1b342f4958a8ffb033c06686ae8fef0fbca8a47f18c4e17261f78f1a86e7085c3258501011a02441b988390b920b94151838b040e45b445545c986e620e446a85010126005404880270452201c3fb8f2b0cf2172433f80810fe225dc46a932f11011fde4038015004e0dcc114883911aa085c1478091011e259c2e480810fe2220437882ef258a0e441c988ab070e49b4373854517e624b23f8c36104ae0b3c048808f07a60f340e983911b9e05f40938c6686e70e244558501071a201c1b1828f019a032c046809111aa1fc41b98881077e0e4c6d08f9c86e70e24455838d100e0d8c17f81850fee2254380896706a6097c1c883728fe30e344038363071222ac14781850fe11fde06680cb078a3a723f8c08d0122023c6af8ea3050e0a1474982391d5514062808cc68e730bbc37883d3062e074c09390f90671197630f86da8a030a3cacf87390a021fc4256891912f212246508809126e024c0468025002a0e24422813f013619723f8d59f051e166c04680291232246c241890708224c9a3f7c545025e159a280c7392b3e085c1c68501043e452431a860907160fbc20887f10fde193c48d47f1842e193c4bc47ef851e122433284b70d66211449b9323115d1ce664a8501842e120c32789068907194c10b436599861fda147c28f081e085c642828f128a088c66b428f928a0e344a2838911ea085c06580c1051e0b3c24188010ffa1fdc3f8880303ce20142c981dd20da0f441b284b10e71120e924894511ea0e24241828f059e245404d88890fde0a32147c9450712085c280889f051e200e049808f10061fc46f389431021227e04794ad11950a3e241850111ea25141c48217019a032c049808f11120a3c6f383c50b6616e444f809b114a25f488392e5073249ba452c08d012236346c483cb1149227e44f92371241229604680911ada33cc366428f91ea245404d828e9113567c643428f928a0e244528483011a024444487ef211e0a3c4388207128d1406280820711ea25141c4808d0122250446d88cf193222a412f908f10f2251e1af8f3091b7251447a8483042e14041038941011a024446d81dd1192164c79c4941842e20043fe87f7100a164c0ee836304ae4d8c91d45018906085c28088010fee20142c9886783ba4dac2fd4501928a23d42418389042e219c28088dba6d6024c04785f90bf616e468989409113567c6514867922e3264454809b290514060ee88c1196e4ea2241c8f5128a085c4a38389042e033406580c10a02567c1c682eb12ba0efc1e488890cb625b44c088670906)))) (q (q (ReplayFast.packedGroup 6 0x35c69d82ab079633bc1958cdb229a1c6439f82db0d621ab2677cc651a7e0f2c15580e9122634d48d4828319db10c469c4ce398ca03a469f8ce11a761ad48058797122645848d08d3499c308fc69e4cdb81d20f2c8f983ac99af1ad416d4ca380ce020c06e82c9194634da665c50903c20e6c1e64cc782063f3a661c2cb2b2d32e61218d3c996f02b486b4ca3810618f431d8d4323f6353a650c6b723750d36697834d1a7d24a60838d4709aa135c4948d429933135426b8d4302ba352a643cd331a9205d42f9857f1a96135c0d785c687e30a9c14183f1231126ae0dc81af1a5e34cc0b289ab18c9321601582c912ba08da635c95d0861319e23580eb126d2e8e26b91b4954f0e140e790408f0734f411d8d348efb18ec6a6421380c21e0c3c391530efa434c0a48145065e000c08991511a7a34fc0478249038e456469a80dd1a720afc1098d3a942b1efc3dd9143293103fe03080ff01b927861b4818e93830224158875a93770aa41578d3b239634e24dad1a7227d26be69e83471a5d26b631e8d4c9357113469d80f3007201b43a187af11e6353c27992571a89266626c8d4e932f03b4036498582e234f24c0cd3b12fb092c69e497981e61ae4289444d889a35224bbc28305b125b61a38d3c87d713c41f54967837a34ca4aec3431a79256669c909b1a61251e25f9280928b018408089439dfa25060418d4c926f1d0c8d1492f849234f2496cd2f125315fc6a549219a6604240d68efd1a7d246e2bf8d2e9233470c6974917879634fa489c23b1a7923ce31c8d4c8f63319422a8d48800f001c0b38d32800f069c0d481af035a34c46a58d3f02d215fc6328d491a86115447987b122c2001a479ce371a721e3c4798d37059208ec11f8d351a760efc0f6828306d24622479c57f1a8618fc7f48d4e914b05a469e421383da0a0c10991732311027606e8e250f0a13ac365407b85d21b340808256807b01ec01e82cb09ee401486b802f07d208dc33d83bd0d5d01ee01e80cb059613dc032843b013a0ef435788a50dc6154c2ab867b216601ec119803080f71494209807b08f9229601e809d039e0d3c0e58588813b00f40e781cb013a1bfc45288cf8a961622452c03d0396070445288cf047e09040bd48cf8d9a0b2c2388363007d229601e8fed005600640e581c1010212d609f8174813b13dc1658fed03fe00f40e381cf0d5e19ec04e85251c6a42ca04ec03d1fda07fc27b82cb0d5e19ec01580190d9a08fc12083c1071212d404e47e5a5de2e823d9cb0717460e4c5ae47518c8a2ae41d38b1c8c8b0e7c1cc8aa6885f10bc4cc89ad074e2702217c99713560e4c4da415d8aee15f4887403f8d4e095a01ec8a5096a0b2c45283e5200a13dcaad86af0cda1d4401e803f003208dc1ae815d05fe3ca201fc2cb114a0f9480284f72ab61abc3368751007a0e2432f90cb088611fc0d380c5019619fc2178065045651a43d98fed0d4e07a43f2838d0652028c0938155010205ec12b81d3038606f40f182cf0d8638d423e90b307de12b401f8645119e3d3c7d682871b65233e46788dba892521a467c8cf0ad2120a467c8cf0ad2512a467d09907321fa455092ff15451916467864511ab512446a83990fd20e7ca2a48d5a896164c55b83a7163519161e98abd17462ea4378860b0c89233e88a83d1104b2e345cd8593175100fe01f88d500e6265c1e84073940a27cc2c989e0807f01cc6918cc11a02337c6948c8f18ee0ac426b805b007d1f9616584f7114a556c357866d07ca40143a8836300791ece1f280cb28d205741af8f288ea3032c032862f0c5a1064353823b0ea112d68028e070a9642cc80885df08de42b42d886cd037a071411f817a80e701644128dcd1b9636cc6c98d6901da01ca01ec8a5200a0f940658065007a07342ef85770afa42cc29291f5047e090423e84130e8a233a01ec8a509ee0b2caad86af0cbe401486580c50cfe00f43f291d50d9a47d423890b32aae12d47f686a7003200ac0fe813f014a1ecc0e285b08f670a8c25a817503a606f41c388db11e61ecc47a8913122b164c0978a3892272e3447ccab32ad22c5a47acb8b025e2902479c8f311ea23e4481cc3125b22c4247cd485265e2ab247aca19265e2a6a479c8f50b2623cc5439485144923d647a8483184a35ec3258fae91eb52149978aa091e7164c475d44123f9236e46a88eb11b623cc2c9812f131923ce4d489952af2281246dc8db0b2626a479e899491d72784a4289ae91b7263479e89a091ab26e44dd8593137d1ece3d98e011a720a246fa47b38f6631ac69d80eb23591f9611f87e502ba53623f2c241047e3fb400c802b013b04fc04e403d914a0f9416590050d621f94859852523ea08e411f82410079233e8878fec807b12b422180cb00ca11f42618413007a08dc3a8c15d0e8b517c794403d805604fc6d38fa3007a383a04ec15502f100f601e8cf701c2550c3a2874d0ea21f0c04e82871eba3d7c26b85108fcb13dc165955b0d5e03142a98e7b0fca0b9425a8fed0d4e006405282a28fcb22942a984f70596556c3578e7b0cbe401406286b10152233c3668471096a3fb43538019005607a479c813f02aa05d40de88d511b6364c63b8d9b0fca35fa46dc8db03363aa246dc8db0336329246dc0e122ba066c75848d59c0a32046fe8e091a92038419848cf914a) (q (ReplayFast.packedGroup 6 0x351a1bcc02b054a0de411b837919c234ec155895c914b00ac7f6866d28a11f761c28d308f7b050c86a92568f5b0ba4354479f87161e7c1c343799a6e0ad41578d3f1a720de469b8071054a0ad469f82af1a720adc6a7802b04fe19bca2883be8f3326b46a1476f856e353c03884ed13751ace39486dd0ce9001e05c81bb000e0d1469f45b7835e2e8a289c4d909c6137c6a38d431a8a024c3ef42b989b20ae43ad450f8f961ed46a083e728ee350a1f3c4430be60a4c0848d4b09ae06bc28784ad07ce42ca084c4430be635344bc84d90212353a259c29309f6351425984d30a1d04260e984fb00ce0b3c6a680830a26248408445139a9a020c03385131a7e01fc77e45138d7217cc14983cb20161e643bd8c89123504260e984fb059e31940848efd122e140a27fc4f700e20b044a080fe87cf166c2e2432d858245c216dc10109d6069c6a1806100e2353404180dd05b60b2c45742db9a9a350c124c6391a9d08b60b48d2e834f3534a4483e507ba35040d384c90966351c22d89851a6635242f98607175d069e0d381c5914a34ba0d3d48907ba35046a4845f07d22614699814102ee09241258c9f0c6234ec5b883cb1a7e25146a782430c7634da053c4d90356016c14985f30d66119450a851280e3069c0538d3700e2351c149822d0b6e31944c28d33038a352c0e681cf039234bc69f8d3122a20ad419780870f3613fc16d41c580e2351c2db8c65130a34cc2f884d70526029c69b805d034e0cb469781cb038a34fc69882b5010e1d743bd83e6865b01c46a384d70b6e31944c28d33045a110c149832d1a86029c69b876f038e34fc15a832f200a351404590e68edf16dc63280a71a6e1dbc15489808edf34c40388d4709ae0a4c96f45b7845a01c46a3853f88d23532116c0711a8e0a4c11684d71a9614fc6a98c648a7f35240538d3700e2351c11684d71a96073c69f81cd1a5e0cbc0e18d330392454414985f305b70b6c8c3422d80e2351c149822c87cf078416dc3cb13010a4e07680f105b508b61968d4300e2351c0538d3701b2035c1168c65130a34cc1f3846f1a9a35046a4863b0be6353c29f832d1a8601c46a380a71a6e01740d382930b6e1d743e987c50f76143c25690b30b36177c2e28d4a8b6f0cb46a183e5014e34dc15a82af1a7e34e40e381cf1c7d0a4e0388d47014e34dc02e81a701ae351425983d90a1e1efc3de87bb0f5a1edc3e98dbf09220abc1548d350cbe34e469d81f5052609e21f3c9851a660cb46a180711a8e029c69b80d921ae40141ee83e71a8a132404591b102aa34bc9098d3f038e073c69885b71a96167c5d6422d8ede029c69b82b5045a34fc3ee8d168edf35246a68d59000224da29fc0890116021c69c8d451a6219c40e3955b0d5d0cb60538213935a34da038c2131a7601c44be8c64842735340388c65014e34dc109847119e1084e0388c65014e34dc06c80c5065a14fc109876f1a7e34f412481691a6a34bc197879c8edf073c4c286008427029c69b82a9034e03640628d3d02d2084c697432d8d62029c69b807118ca35344978d3503d60b3c12789851a6603bc154805d034e05a4697832d0f2e402c69f81c7039e34c46a580870eb6338c26e8d43200a3512196c0a71a6e0aa48a19165045e0cbc69f81c71a1901c66a680a71a6e1dbc0748d33037e06f40e08d2f1a6234fc1978cdb065a434c002874900e11dbe0538d370ede33c631e8d428fbb44a48d1476f9ab633c46a280a71a6e354c6a587dd0c76353c3b7919d1abb42b46a0476f8116029c69b805d034e036406287430e92458489e876f24321dec82a82af055234fc69d81c10396071c68b86c31a6634bc698853f22a2167c2f58187211e07826acc0a71a6e354c6a5846b1ab1356e6788d450116029c69b8d531a961f742218d59a3461d0c8b0913d20aa356469f4d0d9a6245448e94cf1814e34dc3ee900508da350401d863b1a9e24dc15782a91a7234ec3388790926f029c69b805d034e44640438d31038a071c67847dd8166354c6a584e109ba350c6a287dd088640123eecd0d1a9e02cc6a98d4b09c2350c3ee89369aa7029c69b81a7039a073c69792e11a7d343605980bd014e34dc0d384e51a9607340e78cf1923234fa671c0a7115f18f469b47dda27a459c05980a71a6e069c3ee8d3f115e352c0e692e11a5d1f760e081cb038e34cc69791510fb922be05980bd014e34dc0d380d90b7213746a283e512320714698921b1c7e197c69c81f1115d259e2348d0c814f338c053875581de03ac16dcd33130a3192053cd53034e035c69e8243047631946a68d3500b2259c678874b1a961cfc6ad8d3f055648646a280a71a5e06fc69983cb1e061d5466b8d390502353c0fd9544814f34f41218d5b1a9a33c46a58d53227a0b6c69981bd22a2029a6adcd53227a35660d381cb038e34bc8a881449aa71d0c4b38cee99af0ab466b496799c6259c06b80eb23421a9c69a49679226259a038c68b00e203b423184571a8e35048568d4292cf34d44b38ce299b706fc0de8cda92cf32e46328039065603ac3458743227a345c69e83471a9a34bc8d282db12ce34c268bc1cb038e336e66d8d2e92bb257469f4d0d89ae46e2678c1cd039e070c69782db1a6533be65c8c6499c7338469d42db99c20b6a66dd0a11a610b6e6718d4f18ca03a469f81a701b2) (ReplayFast.packedGroup 6 0x19c64b80dc8213229404180710c7618f46a78d4305821d5a053c03107ba0f946a08d4508b6201202ec98100ba353c3be80a680bb3534041806100ba351c0808071021213a406e8755059e261469982cb058e0b3469b8d391a7e0f2c4978d35049e46b40a58261065e08b20d3c347031d042602e8d471a8604046a6808300c201c431e86391a6e353c165917080bb029c0e28d4d19e20a4c6a483a9130a34cc0d582a900ba353435c8755010601842328ba31a96069c03f844d09b2353c77e81091a7e54ac3e0444d855201746c143a9930a34cc0d582a900ba1d546a680b71a92119450a89788527261469985f31a91017e1678d4f09e6351427c8d4b089a0f6c045805f052613440f981fb1a6a34e415389ab22690b6e69d86b90eaa13dc2778d4f1a8a0b6c0f981fb1a6a45ec69c42db89de351427a8d4b09ee353c3aa8005046e0d34677846905b50d360dc81bb06990b6e02c808b055a134465091b9236200cc1ee90d082bb33846a4846709ea019402c80711a7615fc0ae8d2f10b61d0c8b0913d07521454698808f05b603721d4c29305920b0c1658d3f1a72353c0db808905710d1e1b483a885b7138c69d8d3d03d308ec69a874b0e7e1d0c8b381e91a7e1444697834702ce0b6c0d68d328a231d0c8b381e91a7e08ec69a874b0e7e44f40db82db0a1f0cac0a442db81be031c16d82370862326469c8e491e0634ca0f4c0c7047634d40388343046e10c40f483f11a71138e3c1803901be01b2270c7551ef111c64bc8d4c87cf34bc0db891886f31844319432da40a34c216dc05908621a9c69c8d3501120ac401c911884ff01c403293511a721d2c39f87430f4e016404180dd238e0b2c1648d3b1a9e34fc3aa86b509be347466b83a30565051e0d792188167059c69985ef07960782006c0711a9a020c03384e51a9e003469d84dd1a8a02cc2368d410076110c03687490ef61d0c05d8d4929ee145c699935d0bde197c33881e11a720f2c86e8d3e801b041c196400580e2009400f802d02a234bc0028d43028e34c40908123001a134427184e109b613546a78d4b1a8a351c2d684ab094619b43748725215636ec699852b0a460b2c16082cd1a6e34ec69f82db0fb63192006c0051a86084c00682bd1a761d540a88d2f059234fc0db82c31a720224238400d801a352c0a88d2f06f2042c01583e70a1e353c13f823706561e6c0db8c851a7d143e002843791e6350a1f3c01f004a01c406f829301ba13ac6a3400d801a10dc195802b07ce34dc259c2c9046d11c61bc810b225d10de1f38d37001a0b240a88d2f0372051c698812302420de4085802b086e1e6c044808b1a7235141c290b7046e19cc1a786e8886f00146a188af086d00360028d43003e0094038800d01be0a4c3aa8d471a760cb421bc8f31a9d003669f800d0216054469784b318f2450c1f38d370372051c698812100b600ac4e08d3905863ca411b400d896600146a1810b02a234bc63c876d0f6a0f9c69b81b906f208fc2388d3b086e1d54006879a89670f9c69b81511a5e06e40028d430656338469d8d3d0eaa090c11d847118ca34d401c850e88e3090c3d8427f828e34c4016802b0112022c69c827f1a890f9e002879884ff13cc338827f031a12aa0a3c15102fe534c0029506814f32e469b400582a234bc085802d028e435c0538d4708e2319400280bb0166051489487ac800b00b40a390d7014e351c2388c6508da350401d8151088634bc08580051a9606e48c14005814e351c0a3800502a234bc00f802500e20f9c69d8f67020e34fc8e3832f1a6d0f9e016814721ae029c6a3847118ca35340a88d2f00e21d5441781ab036e34cc69f8e491945029e016814721ae001419581511a5e007c01289451a96029c1f381ab036e06c46998d3f1a62408469d8aa7096634e227fc03b052622a42888d45095a4ab2259cc650526110c6a691a30e961cfc1e7937887cf00b40a38151014e319414990d7088634bc0859216814f00b40a38d4921ae110c0a88d2f06f2042c4c2846f1a6635346a081ab0be6029c0a28d4f0eda13fc3e187cb1a760f9c2594945852613ec016814721ae110c2ab81511a5e016c1bc810b0b7206e426b882f18ca26146998d4d1a921624302912f142a406c2f786fb0c9e2582417c02d028e435c22181511a5e0de40858145225e434c000882e8a270e1469c450f86f210c469c80892371051e0a88d2f06f2042c26884f509de13a46a58d451a8e06e40458293225d00160a88d2f06f2042c00284d109ea13bc2748d4b1a8a351c0dc808b05261e6a002c02d21ae110c0a390d30e92143c63280051a6e144c69d885b8eaa468a3d6c46d1a9a46746a04513804a01c44a282bd238e1f7c28987ad1a8d00162878c65028e434c3a4876b224a110c1bc885b000a34ec05989448a1f051c3b687c308862614238846f1a66351c6a08d490be612cc2878d3b128a13fc4cc400588860de4002806c90b7216c002c005045d051e0a88d2f0216051a4a2c94505820af46a7895d8efa34da4a2c1511a5e0de4085801f004a01c406e87df01fe037c0818d4718ca34cc0d581430f36434c00087490a7e01b2452cce11a6d1eb62698d4f1a8a22943d6493789ea13bc6a5859f1a89145628a823692430cbc117491b8b6212aa48bc7250dd122be00f802500e2037c14980dd09da))) (q (ReplayFast.packedGroup 6 0x6ac895832b001e02240438958801f00346978007020634cc0d580df00ba319402c8c7a8017001c06f805d18ca01640068d2f1a7e06dc005875b22ca450c02f8d37065e248400792aa80bf017c02e8c6500da00e469a814383e6001c084c0c7046d01b60068d2f1a7e06dc02e8c6500b2001c06f9119001734fc0068d2f0002002c0368d3502121d0c89b8921122634da084c00701be01743458c6480db00240068d2f1a7e01b469b832f0f3a1e1c86992aa80db017c0448cec80bf00346978d3f036e001c06f80c300ba3194002832b00be34dc08480890116002469c8d4503f601b46a095051a6a050c89491a080db042400480010656003469781b7000e037c02e8c65028e34ec0838d4708ba488c03641478212021c69880090656003469781b7000e001403881471c9234cc0a1876b0f4a069a0a3c32b001a34bc974805d18ca1d0ca8041098656003469781b7000e037c02e8c6500b21f4c3ad87432286051c08495011a81051e0068d2f000e037c02e8c6500b200140388d471c92041c6998d3b214231fc4f08d308213003469781b700ba319400380df018603040028d3d067e0d240598d35007214fc8dc40b383e626d202fc00d1a5e34fc0db800701be01749708c64801b017c89b8007001a02cc1958703021234dc17190db028e34e418281e9056e353c7f286e9135a15ec6a141e9821234dc02f913701660cac86d8d39000e00340a3870303d2040c69980df00ba319402c8403045e34d400582450fa63df40d487dc83d3001c494800c828f042469b805f226e02cc19590db1a721f34003800d020634cc0838d4701be017463291db1a6a100c3ce892901720adc69f8d4f28ea1c9c38c8d4b0be2171a084c96d01670034452807100be1f34003800d020634cc0838d4701be031c02e8c65135a350c2bf8d4902fa352c0d78f2d0e3209141e385031a6a34fc1d0839f0805017e3a18007001a041c6a3803381be01746328d4908ce468a006c05d18ca34ec6a4800d18ce3532006cd4900ba3194006846b1a99003602f8d430afe352c6a4805d18ca34ec27087790f7e00346a384d70bda11c2006c7cd00be350c2bf8d4b1a9234ec0198d3705520174632800701be031c02c81051a6606bc2f7814703c2351469e83cb1a7e0d14a1987190b8e0034802405f8066084a01dd10f046d00ce69d800701be01746328d3d047634d40f491a0800f04243aa805f1a8602cc019803b09ea001c6a5403b807634fc02f822d1a8500ee019805f04fe350a019c2931a8e02cc02f8d4300ce04240198d3705520174632875500e207c469c80910492350401d845d2a0246e43a1874b0116002c89b87cd0e7e351411784ef22b2037469f82c7065e353c69e8d2f20ae059c1cf8c86849307c469c80910166017c6a18067021200cc69b82a900ba31943aa805900e20f74135875b0116351427780dd058e0922135c05f1a860b6c86b916500ba319402c81090eaa02cc0198d370552017c6a184ef1a8a022c8c8877101b607c469c8071066234fc1358719078e393c1958369070a08bc698800f126e061a135c109006634dc154875500ba319402c80b300be350c2778d4501161d843e582931a8e13d41358d4a866304240198d3705521d5402e8c6500b202cc02f8d4309de351404587610f9613d46a582931a8e13dc6a7871b04d73cb46a441f18526351c059805f1a8604240198d3705520174632875500b201c404481f10ebe1d6c8cb87c722c254046a083dd05b6401495b90d71a8a353c06d86610d6e446c135869507323f8469f42db80ba3194084844309c10a4e059805f1a86019c08480331a6e0aa402e8c650eaa016403884e90492353404180dd058e34e404482930eb645846468d5c8527092402f8d4300ce13a40388d4d010603741668292858706ac69942939a7e09fe0db81bb125909266a7803312b908b60388ca31a9902ce0198d3701661df46a740b3845a352c08480331a6e0aa43aa805d18ca02cc1f38d3f00be350c0338942845b04240198d3705521d5402e8c6501660f9c69f805f1a86019c03884d709ca13746a38d4f1a8a0b348a340b38176017c6a1805d18ca04243aa857f1a92352c26b84e51a8e353c6a6894108d601bc2708d3f0ef202cc69e405f842600ce02f82cb1a9e10dc019805f0596353c08482491a8e0b2469f82c31a720a943aa805d18ca3534234827f1a6a4014116403380be0b2c6a781090492351c35b84d9058634e404482c91a7e0a9406680650eaa0174632844304fe34d40f988f31a86353401980a782ba352a019c05d18ca016400281bb12ce1f4c01987bb014d09fe044805900720a0c0f6806d0e861d2c8b3873f04ce462413082d7072e1a143e9424980be0b0c69c82cb1a9e04243aa805d18ca353435a89131a6a0cc4130865f0cc21e5c6a29161128e32346a0422d83e6042402e8c6500be0b2c6a782a501b6033403280051a8a09fc6468d4100aa00c41ee86391a85017e02f822d1a85017e02f8d4700ca01c4274894101b908b602f8d4700ca3534038808301ba13b41244007800e34f202fc06502120b3c02e8c6500e23534041846901ba0b6c6a186391a9e017c27c84f3046e352c6a2832b069a26bc3de925700061ed43a6822c84c30a9c4bb4007800e06e46974109821234ea116c451132d04260848d4c838b) (q (ReplayFast.packedGroup 6 0x432c54980bd15021bbc3b0923f14d51d863c990cb152620ec41e8653149e192c3b08a888f27432c6968a928f13177477d935d1c791e1e2cb90e28f0b1a2494847838bc21e1220bc139082e15c23b0cf0d082a04cc09c8e410c5902f605e87608eab10142b6474d830a169205ec7710e9a1d5405e91128ef740444a38e3c8ee328f49be87710c02074c1e7875515222a5498d910122222a4a3b8ca3d0bfe13ec3aa877b0ee11df6276800e8ef74e5c3004771952242343978a930cfe02f435d475f9b82003c8cd47558eaa1d7c41d883d1f0e18046e081c12b0d1d7e8658a930ebe293c3aa938b0b2a29ac3b7cec30a9617b42b647678c9a182c8324761a1962a4a3afc52f0eaa17fa3abc2cb04a91d563aa85cb14ed1d563aa852914ba14bc527875f14d60fe43ab92da8ebf172c2e985d51d86152c54a856d07de432c54987550a52297453b87570bfa148427d85b9107620f4198928513220e2c16f8a29030a3ac47489107079628f23abc7550a5e293c2948a5d09f6432c54985b90b2a29ac2e9854b152a15b41f7928513220e2c5149107073228f23aac6c50cfe432c54985b90ba64b9454a474f8142124a3a6c5d3152914ee7c3853b0bfd1d2e3738305060e063ca664743825e067a392d48514562d1496c8aaa8d2b0614620468b9f4e36ac1428fd88d0b1a1c3468c5e8ce7318c3408c608c7f04bc5c6463181360a42312c2a3071654fa2f9c67b0cea0b1c35645f1aade1b322f6c5ff274e18022bec2f1063115de30592548a271a1c289453f8bba4182289c5130d75145e2ee85531cf5144e2f692ca8a23441c72a850f8bde0f3a281c6c7155644043258b6289ff2ff4312407180e21b8ca9044ef85e25072271c3fd0ad113860c0867a89af195c32a8bec89ab1b94184830727e11346208863488e302541428f30889b0b247b84437805600bc9ee8e630851109e07b80a8809f013c2df44039cfa1cb21f8d0b3075211d21f3c393074e2de20a5c0ef07960dac0a543a989ce128a1a7c7e324ad0d360e081e7018e0efa1a4c0c10196079a1a3c2332219046e08d9334868b174430284e90b190bf61b1813b0ade1b9c2a7855105f90cfe21d87030a96105c237945f2b4a443488780308663045c0c8432f80960292196c6590e1d0b6e34b8440858751245884005800a194c328864d18b10ade017827704fa0b1c6d742b58c3201c2157ce410c610a4e34b872a84ff0b84abb426ba9fa276c720927f2791054e0a983051fa1099e34d876684930bfc1af8137065108be17f835f221908b68008fa506d63af2109c2a307164b9c26541f184a2081c6f541eb899e132c1ef84aa83d313ec30241b99b820ef42e992a6836f079430241ab940627c428489d2834f024c03282cb2759057604984f123cd002e0058d9d1b020a0c6ca41478a46133a0a1ce97084e19d205ec64f152102ee3a787430f261f64aa1850705b102e62a5932a81670bbc9ba8dee814f09d493f90c680e3127433d406d898e017e266805d81f6028a019c6e50dba0d4a007c2cd23e1003619787888017002c7cc82871e81002e14482851e75001e16086c305d50016739864b0c922fa2001c6a50d5a13cc33d4001800234dc6708002800334f400082af1a720ad469f82b71a9e001c061876f1a8e0aa40068d2f00ba31940028d33017a02e406f800b1a6a00e48d087490e9a1dec3e18d4d08d2003c7f4909b1a9634c42f8901b234a332c833400f80020034697805d18ca001c06f800b1a6a46843a1913d0172143a005c0010552091469d4005800e040c001cd3b00020aac69f82a71a720aa46358d368003003400380df00ba319400080050016392426b84d90006352c6a78d3707ce3fa469f400b801a34bc02e90f8800b000419580051a6e02ec0068d2f000e037c02e912b18c9001619580bb001a34bc00380df00ba31944898d35257a4682001c0031a86017463284d7014d000e0068d2f000e017426a8e4921f100060068d2f00060b0c00180330e961cfc3a187af22ce003469781b91a9606c4698800b000234dc02f800f1a76001c0028e4900da0d2c1a780711a8602cc69a8143240a34e20a1c00701be099c130865f0d621adc88f8d4e8167001c72480c30182017463280050166350422e8d9880e3001c724800d1a5e06e46a5805d02ba3192036c007000600cc3a19167001a34bc0d88d310016000469b805f001e34ec063800500e2481469c878303da0fc2001c00b000234dc02f800d1a5e001c06f805d18ca016488c800300721e6c69a832b0285017e0028089010e0cb469c400180ba319403881a71a6a07ac00380df018e002c0008743226e08bc195916700be34ec1f88d39001a34bc036909b25aa06c46984001800e037c02e8c650d1600cc0008146834f017c69d800b001a34bc00380c700e201b40a381b1037234c46a580330e861d3489b87c3034e350c31f8d4f1fd21c9c19583c521b6144a0d3c007001a34bc0d58d331c9206e46a581b11a62030c060805d18ca00142bb81a7036e350427f86b91a9906de02a83dd006215f486741a7800e003469781ab1a66392402e853f18c900ce003800d1a5e06ac69980331c91051e02f8d3b001a34bc02e8c8318c901b60068d2f000e037c02e8c650112021c05a8d391a62254c895405f80160034697800701be017463281031a66) (ReplayFast.packedGroup 6 0xe343cd91f70aa616c40c385df0bb625b47618133027219142b6812729360d0490f90cf09de290c8be8b2489df0e341c584ef150e28bc50d857d83ba48ca277c38b09de510418b44ef83ba069404a8958830f154c3cd85b123ee432c1c5896d071a0a040c3857d0eea19141a083df143213bc55643df8b724b1a1a0d5510afe3d6c2a9856d00a60f7ca73945f2946177c4b6895312c218647038341297d1dd685e8a410e734cf47ad457d8aa616c4865838d050215f454090bc8afb0e2c1c6855329ce432c4b685b9050219142ef85db0afa29dc27d8c350d0e19fc9948b628afb0e648cc41878aa61e6c2d885df0bb616e4a73838d0dda061c39c877525ca19fc3ea92890bea1ecca8184fb0d8a2e2451f812f0ad215f41f782070c4218d45cf47d58aa61e6c2d885b9071625b40c3877525ca19fc39c85df0bb6539c1c685930c8a1a1c4d78b888eeb061c2a9879b0b6216e48fb838b29ce0e343ba8a1d112e441c5f98391153a3d6c2b6955107be014c2bf945f0fa91ece1c592e50cfe225c37692892a0626bc590477598561ce40c385530f3616c48fb838b12da0e343ba85970c8a3d6c2b683df00a645f42a985b10bb616e48fb94e71462254c7039107094a0e9c30c94a314111dd639c81870dda154c3cd85b10bbe176c2dc94e7071a45f440d92892a064b9451f867f135d1d2e99e8ec28e730e340c38a3907162c6c178873923fa2e0a39ccb1b1eb6049c8be8a38830f154c3cd85b10b720e2c4b6838d030e24a40c385530f3616c42ef85b923ee0e2c4b6838d246e154ca73881703ba441c2fb8391073e164c5038a931442554409981390efe0f943a580310a07443c89d41878aa61e6c2d885df0bb616e41c5896d29ce0e34883911307324b94322867f135e061c5a986830caa2d44a1f8b4e830f154ca73838d071625b43cd85b11caa19142ed91130bbe16e486592e50cfe26bc88383a307320e7c37691f708fe0a046e4923f0a061ce41f28a950afe16e488383910aa6166c7ad8127062e555436b82ed05ea1ba40c38775232e099433587b30fab0d6c88789528f672aa430c89528e730e641cf85530b161ce43d98e070ada3254aa883ef16721f5455545038f36432c2a9838b0a06162c5be87b382ae235239cc39916525544280450387320e7c8fb90050aa6539c1c6838b12da16c432285db0bbe26bc54a8f5b192a049c32787b30e72140a3cdc38b0aa6539c0bf8a6b0b72176c2ef8e6f031e007c548879b25ca19fc4718a891caa444c7ad89af152a164c3278b52952b193c5a24a9392524bd42c98f5b1441238e548838b12da1e6c53585b91cde0e3447189291caa164c7ad8a3491c70e2c5358e6f15221e6c0bf85b90b5a238c97286ed1eb61c3433f8593162e26b4a888db691c72c6c17891fd1eb62e0a3cdc38b14d639bc865896d071a1e6c5178b571eb625f23cdca91071629ac2ef818f021616b473785b90d1205fc865896d071a2a4c5218db722e60ac44718b9b1eb62e34412863f0e8642646ea85f51c4606b40ed879a95272a441c5896d14d639bc2dc838d15262a1c97a85931eb629c2549c38b12da45b4103817f1b6e09641788a6b1cde3d6c8fe898503420f4c04a82cf05452a461c58a6b1cde05fc865896d071a2a446298a9b175207747ad874318612a461c58a6b1cde16e40bf90cb071a0a047ad8a9116aa42f451689ed168d2a465408a8987323e44a524a8191ea45f45204a7796aa3f5485e4a6b87161a2452ec5530b1123de54d8b67264630c2161c8f7155a0b0c8b948f794ba45dc47b8ba894bb2d9c9cd90bc949f395484c8aae947b0e4c91345fb87f214142c885690bf6067425e4a29a90a120c1e74a158dca52fa2c3c5530b0d2786372830927e126ee14a82df216a19e21a0c70327c64d7495783410b1526be16f86c6935b1a345c349ab83ba52124cccc4b1bf2314a4cbca7f03ba28ea4c8c63f1caa23d24c2c1dd1839260660e92c715c125f65a4938716cd25e65a2812f1455161e2c385ae915322a41ea85cb0bfe148c2c349778b964cca3cdc4d30f3525b62a985dd1dda1bfc344858892cf393c85b835092c3154c7619551200a55824aecb730a022f9a4acc2a30e730b74171873892a7154ca738ec3126e22bc4a2c0d5259d250e8448c4e8b0f154c71a86890b0d25060cb94849253289451c9237150d1ece86f8c448ea31d443d9464581aa4b221d5c38b071a24dc49485531c6a1a2481983ab20c242bc0e38f0f0c8a41d45cf492992522d3c5cb8a7f0b720bc471a817f294924dea5685cb26851e162ee8eed0dfe1e12497c6972b3924b61cc917292532d3c5cb90cb0732441c6234921944e2d0c5a7938716b524662f28e74922704840ca48f3874e43ea457c133027200c23bec1050ef90ace26f82b2851f113c14748a989325682452c0892aa5216e07591a28a6314c40db4007820e001a41ec1f92a4d20ee01a9542905f0afca2146ab89e61aaa402c06526a11f8e37f95848fbb0214a9447db8a9654ea262c0fb09891f6607291168fa7184c8e747cd8bc64f523e1cd1f05391f0633a867b09ee3f323dfc0c702061ef601f82548f77152c2d781908f63014487f47af857a47ba3d6c0e519c91e9e2d690cc8f4b1b7c78a479d8a461044263479987ba449a3c9c70b0d9e1b4c31193b1062d1d8609d8ec2817b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x450c45291ff1a0205947324037801a18042f58187006e412c0da80451cca16348ff81190eda40fc3e580698b3e13742e2404582ce3ffa01bc00d100218047c3817f006e03940228069022603a472e411385564b7c26e901e80d30114006860102fe01a4074c15f244901a600681870b1a0464809404581ca0aac0d9800d100218047c385eb030e059c0b8858d09d201a40748045022604661f290b3262a1d62089ce791a36248c7c140e99d0234a439a8f8a80d30b3c40287d0808b021c2cf84dd19d64b7c02c8c8e806f0aac6e68da702da059c0b880011aae31dc8ff80eb21a64b7c3a484dd09ca46046e18dd1034e361a006c7b3001a369c1a785fd001a3c1c0d485d10ba617542f58187071a0e2c140808d09820a64150829f098a03ec01b8061008a03741528069102205dc0ab83c1289e00e40cb8e0880d30a940d4802d021605440bb81190eea0f04a2780391cae016c0b4403981de0b5ca9b81e0806f05ec0be8151102100363d985fd0ba2174c2ea8087069e061c1c6800d00b200dc0348d771be2130414c82a1053e20442628f251dee3bac77f810b1e3207b401c914b2ab901a62f585d50ba617442fe87b3001a00dc0d480e9022601a46ab91ff0ed6450c86991250ef21d240f0814b1b360a6c8d08d7e82970e2caae83cb1afe36cc14b823b0782364c3b18d8680d317f400680690ba61ecc2f585d50ba200dc089817500b20d3c0c3838d07160a0404684c105320a8414f8811098a03ec00f810b01ba0a940b4814b22be01640438e65207e3eb47a7902d23fe0f640f68039237905a60438f971e7e3fac7ef8e5703da22248ff414b81d206a41e581e123521de4723914323fd044e1c5815702c60f040008e1305320a8414f814a806f01a40c3838b024e043c01b817500c6055c2bf83c90782065c0438f1f1e2206cc6bb805909820a64150829f098a03ec06e82a51e4a3bdc7758eff1e320f6426d81ed01d644ca006c5fd0f66044c0068197196605a4721400d824e17f42e9818702fe0854093814102ea0e2c26082a1098a0d8412183c10019044e0c387d523fe434c08987e902de31dc14c82a119be07b466047e980020a641508e0503da37f2089c7d50226016c043882d02de1fa2416cc7709820a842628d1b19821cec68447e9810e05fc10a84c1054213147118dfd0e7638623d9c5fd1c1606643d947d58faa058c0b78c8e8fab37540b48c808f6717f404a817f0f6647fc721816304291ece04a817f0f6605bc10a47758e0644e43a2434f830e0e2c761876f0efe39bc2fe84c5069e5534780434f8efe429c3b785fd1d8639bc92e834f02de3aec3bf8ec30ede49742fe90a7069e05bc2628da71d8605bc3b785fd1c150d3e262834f215a55441e087750f6647fc0cc8e428f67434c3a481991dde32ca3bac775191635dc6ab8dc318ee36cc6de91ff01d2136c8a189231382361c2188d92869f13147378e911daa35a465280e3006a42b46528ed12a5e0d3a3bac1b303623992006c087032e043c7218f111e4a3bac78c8ef100b60f64020800c829737f4702814b1c111ce699b86068e4b152c857856c8dd71bfc2e987290afb1cb41d5c0af0efa3c221a0c1d32979063e2448a32830f0e2c1c690cb030e0eac0d794ad0d1205fc2e583d512da154c40088a9252a17fc7c38601231a43142c6818f26ba42bc8a281d3002e09b49fc80a50cee0a8c316867f040e0d045c5874314810d061a088f922261d0c3258a3a87570e2c0c381af295a1a242e583d512da432c2a9838d11524a542ff8f870c024634862858d26ba13ec857914503a60e94802826d27f2005c2978677014a18b433f82a3040e0eac47b94850e4a1aec3248b5a87570d04a8487248683418c547916d16b906be49b8ec2830f0e2c4b690cb071a0a040c386eb0e0606bc1a0857d0eea0eac93890f5222614043258c950ea10eae3ba857d05020e2c1c690cb030e1c0c0d783410dd6154c39c8a1d141249c41d395090e42444c5188f5b0ada16e43258c9507551ce62a9873917e62a723bac38b030e1c0c0d7877505020e2c1c690cb030e1c0c0d783410dba45243cdd06314fd1dd62a9873917e62a922bec38b071a06bc4b6857d150e1ce45ab457d830e1c0c1c5896d071a154c86581af05020d042be80d51d8615b4ab081330272526c83189870ea1176ea508a2e8afb15f487a8a428afb43d45f98abc868325b41a08c5317522d9c2be8b10868351241a08a8516aa2e6457e9441258e16e49524341a8920b0c87a874b21790b0e87a8a40835f061c38186eb21960e2c1c68281035e25b41a085db12da1e6c3ba87210b7238d40bf82c322e643cc2c98b168f3743d44d5944911aa293a2edc5db21ea1dd6a2488d51ca9176e5208e550b2628d20d7c38b071a432c4b681870dd61c0c1a082810bb62a1451c8a25105a20c450887e92a121c84ab483cf079a139415681af03b244722edc1870e060e2ca2085db23fa2d022edc1870e060e2ca2091fd030e1c0c1c690cb071625b41a08b830fd226042dc8e3502fe45ca1a0c341150e23ac60e434191ee0d04521938717190d060ee90f3079e164c2414187a1960e2c4b68553071a1e6c2d885b9030e0d0447b896d0bb62a1c5218a7103ba4fa22edc5db16ae4c8c60e45dba70e2e345a4898525ea45f451493c109df049ca7643418716) (ReplayFast.packedGroup 6 0x2c4c291909d162a03cc8528b1f006e09b41c880a481d7061c1c585d30b72038407588f3156a3c1455940eb871a0e2c08640e1964a2e547828b8c80b7174c0c3838d0716181c0e980e100b6181c0e98187071a0a0407590cb217a29045c98b8b022706143a140eb87160e342dc80eb021b2a7450e92d9162d03ae883944b074e4c8c50440e980ce11ec45d405b86c2016a070cb2514862e5431f9108814b19ec33c86e5059644ea02dc38b0baa174c07381570c0e07942e885b9030e016c1e28d1901ba0574a6184cb0122232c46488c10cf6151485288d680b7175430385d30ba20794070815702f244041c580e70e06061c2dc828101d6162c03c91bf05da08d41a88391006e0dc40c28b95220e2e4a01bd0bd220e2c92006c38d07160a04ac4800d0bfe181c05785d103ca00dc88080e700b603a405290bd143a038c9208b1681c703340ab87db1d861dfcaa8816d07ba038a052c38b2b120034057803701ce0292079d0b3292a162a074c0dd0106237c94488e481cf055c381806500ce034c2c583c50dce44ea02dc03700b602961b09589001a17fc30380af0ba2079401b838b030e064c07480e102ae1c0c0bc80e7014a03b62c580eba9ae0b243d240a5819a055c880832b0716061c0c9807900360f941ee843b07d21f042638967014a08d416e835105460b3410f86cb000a3e347708e8320323f1a03cc15701ca01e4a4440e783ca039a074c1570e0607943ed8ec30efe4b3caa8816d07ba0394073c3c501ba0244041945a80b700dc0ab8703001a181c0f285ff0ba202bcac4838d0716016c093816d287a03843ed877f2aa20f7407283c501ba0d5497b881881cb0334071d45f0ee903861c5816d287a0e34070882f078a393c164910d0612204477382a281c305b40ab838d2986515ca288805027e204477380150f5e0a8a02dc03702ae440419581870716003405786070bfe16e4ac48193071a0a04761805b00b20384072867f01c639fc76e904523fe066c1d087651b96454c14c82a11f8603a47ae40e580b24b94516812f168d038e14080e3052a0a7c14d87dd01ca136407380eb0336355a075d1ff03361d942d08d931afe454c1d080e983da4622073cec51c7635a41d183a1021a039c89740e59ba2066c77140e3871a0e2c365897901c61a1c7fa40e38d6e1ae4827928928f204bc51640e1905e0f1472782a505920b34365897901c23b7475886b71dc5038608780e11cfe3f0c80c8f8881c3038472b86b71d09038604381b123fe1d948a980e109b244bc0798f6922823e5a070cfc922823e3a02dc1571bc637547158087036247fc8a190d300b620bc1e28e09054a0b3407992df09b238c202dc1571baa016c70980e1190205c470740e18e9203b46cb82b91c3a38c40338e2f010611a4a78885b1c1100de006838b030e0e3414090cb006d01be02c92c700d7281c0978aa080b328bc0978b488073286c0978aea806f56248cf86070bfe16e40578193006e00e485e8e55164900e601c8aaf1caa2ab201cd2c721322d9a01bc03700720e4c84c8ec5258e1a5201cc03703a600e457a8a1b030a3b1475d819f02da04bc7618482807339541cc8af3030a3b1201bc037157a395455d4037806e05b47618039074e426447a8e1280732e545218b8d0c7e48a201bcebb1ffe0e9c0c28b94801b0e2c0c395890326003475d83610716061cac48193001a00dc14f8d69233e3b1401c8e91035a038c10a816302de08fc74f4039801a0e2c0c39589032600dc14a8ea91d8a0ac414f87dd1ad233cc0b6816702e23b7c6f18e3b0b1a32fc652958d00b60464070914300723b52022c13f02f100de1c581872b12064c006803706c23aea01bc38b030e56240c9800d1d6217ac8cf8ec505563aec01b948b19e605b40b381711dbe163465f8de31c76329408c829d00b603ac76a9143011600e626e875a806f0a0415580371d2205b40b381711bc638ec6528d8f2252563201bc1ad007100360068601006e01140b38fd3001a1804022816702be05fc14f9224808b016401b800d10023e1c0bf834f0bd6061c1c6858d197e046402282dd0b1a13a48c685eb01ba00540128083027e42147178e8320fa167c26e87c280b300dc006918d0c023e1c2f58187071601a42c690c509d20464945867b008a20bc3c8919a808b3fc47f580451cad00de0068801231a18047c3817f069e17ac0c3838b006e01a42c6805909d2046483d8e79251606d48ff876d0f9601bc1e282c9059a01ac3ca907f0d1a171a037c4e90ebe020c83e406982ae0f24037919b078101668c6858d09d24a2c02c80e51d0206d426e80690f8a229408940e5a31a1634274928b00b20a9c0c3838d050206c48ff87650eda434c8a987cb00d2039407488a51a5205c480f40e98916061413440e581ca137c843877d002a0094492882b027e04bc71640e5a3fe1d943db90d303620a9c96f88a501ca34a46e680f5098a12b482e83d9091d01667e28e51008b06d40b44037801a18042f58187050200dc2608299054201140d9805901d206a40a58fc502d239420d4cf5f1c8e05a62cf84dd1a3e47fa0a5c1ed04ca1e3c8b091432aba47fc089cc8f02e23972074cfbd1eb239e40f6886523fd01660b3816520260aac0d98cf700b203ac80f80870b3e13746754045a09640fc7d681b50b3e13742e287cf0f8a)) (q (ReplayFast.packedGroup 6 0x11401b8187071a0e2c01c8079024e3b0c0354079806e01e430081d3079e061c1c58045071a00dc8658039154603ac5578aad00f204642e185c10c02074c1e9838b155e0e841c68a07155a215c42981a50636444c32787ac82334b9430081d30cfe0f4c88982cf0d6a1b1c5554079806e0e34022838b030e03848658039155a03ac55785b90baa1744972867f07162abc42c9113135e193c555403981d600e41cc80790b72046491b8af3030a24b208cd107143103ce99b860081d71bfc2e9872d1e120704201403981d6049c761803881d745f450d40e1808a00dc0c3838d0716004c00f80d125ba46348cf85d301c24b4c09f80eb02322154409886f10d20e64079411987be4632075c8b71122253c073c3932479038e031806102f103868c685d30b720e2c022806300c2007c0098037071a015c0708175027e038c9a0890f246e226a071cc9501c625cc4c140e3a58e215491b888c81c301148c685d30b72019c030803719e611ec023c05710c24b1c487404582ae1c0c022877f259a42b4075404581c2011407185210a5e5164ac4838b071a0194679804681c70114303817105ca038c16586ca81c3562402287030716039c0b880e10ba633cc08c88cc82e301142c68cf320e9039eac4838d07163c24073804682330f1415f935481d741d402240e38e06011407085d500d20b9436685350a5e0712070c5ff0b1214bc2aa875880d313a41e14045808a1c0c00685eb030e0e2cac48157032601a42ae8ec324ba1dfc967876f2aa20f742e890ad21ae181c2218e0708de038c0f2816d0b320cbc1e280dd06a21f243d580270122020c89e874901c235ac41d8ca681c31454734836b1ca501a6ac481570e0601a42e9872d233602bc78483bb1f0e46342c690c52a8e13dc8a380ea80d356240228037071a0e2c0738069290a074c023407980f21802034c38b2b12039c08c8127071a061c0c98157008a05a40c2836102ee05e40e9818f01c2542c0348ebc82d3304c0978a7c82330e2cac481190ba6039c1c6804702320e340c380450ba605a40e98170831f24fc4a8811310a105a61c595890232174c073838d02d2011e1b08046821b04343164047808e009418480e082d3011401b807983a65212034c1e5071656242e980e70ba2055c880808301ba038403486e500f20f7421d862d000904661c581872b12055c0228037071a17fc7c38601231a39ac2c6950b218a074c2ab84e90232063c0b8839902d200540668083027e0f1470a418f8e061cb48cd83bb22b203aa0b8d17d221229f20b4c36101c10116880838d0716011445a88190106444c45c870b24ba1b4ca9e8316808b0d84022415f9442165450f415d805a006c09f40ed8dca1b8c8f140698e0603b2022c037071a0e2cac4815702ba01a402280e10612542c02385d103a6037411a8dfb28ad0116009801f00c20112023c15702ee5474023813e82bb079430381012a39038674e910d05920f141d5919a80d3055c38187db24ba1dfc9678a15029500de0708069006e0e2c0ae815f05da0bbc94e8a9c82bf00dc7618127062e01a20aec0371d86049c8be806881c301a41c580371d860384093917d113103860ae8611006e1b74967877f00d20e2c86583ef1d86049c14080e102be45f4590864f2179057e8be92d71639057601b86dd259e1dfc1f1838b030e497476187db0a9605740b4861b243e433c0ff95890ede05c4966815f0c0e131415182dd23b905c63b7877f07c63b0c85694890c0e11bc0b6825282d31b74967854b192a390408a858902c75224976415d811e033406780831132232c47288d70d5e06143468ee480d30e341c58a1d006e432c520881f10364974521877f00d228fc070881f1036497452187db0ede16e488383a71412052eaa893bf253903863bf8ec30fb60f8c070815f022a181c76d8e412545038636e877f0a96162497685d50ba242b4052c2df0d9901a6889865b0caa28c464a8a3a806f432c1c580a5162e061c5c08185071a28d401b86011f0e17fcac4819301c216340ab815f02ce01a475a8ddb1b82512c31f40e1814a0e2c01b85ff1f0e18048c6818717020e3451a80e1162e061446484e90ebe2e34a2c944b22e503865c588c909f61474297875f171244445c640a5a1960e2c1c68187001a00dc052860103a60a04070814b217a23d4884414b8b2a2c4c0898a3081e706140978ddc81c356241c5838d030e00dc052860105024c54079815702ce05440b285ff0a5e4634300851d1f0e0e2c140838d030e029407983c90ebe03840a590a7216611e20a5c38b07923f3c136918d0be626ec33c931d19860952070c5ff231a180428e8f870ebe0e2c1c68187014a129c07086e30dca1b7498e80ad08da043430d90cf03fe094a086ce41044e18d2070c5ff0a5e14741c6838b05020382079c5ff0a5e14748c68f870b1a431485980e10dfe1cb48cd9159059a03ae33d86a881c318040e985ff09f617cc075818501c103ae59290bd22222c82070c7431a42063c3b840a581d62c6201bc5d30b72061c1c580e1030e0e3401b80a5170203ae9918a36814b00dc1c680eb220216e40528545171628d40c285a708fe36dc12c92e50cfe19848ef40a5806e016e2dc874c806f03ac880838b001a17542e980e702ae1c0c02d85d10b72061c14090bd11322c6458b85950a8a) (q (ReplayFast.packedGroup 6 0x48c0b493110ca62cb464a9063169d05a6077838b001a048c01b81691681075620890c682d30c6c9c693c3040e0fbc31a8b4e82470e2c077803702462ffc2c981691e7a2a820b4c1690716048c01b80ef001a2ffc0ee947b0e0a0e34831892106c2020410f819f04ad05a6091838b006e37a458b4123871600dc077812302d22ffa0dac54b1d86554445783dd0ad905a62cb8b13192a418c58e412381de00dc5ff81dd01de165c091819f02d1048e0ee8123033f0b3c1e94123871a165c006894503ba048c87a4169871602440468083113a0a8c64a820709fe22aa091c3910a9615b4761838b006e06b40d2809502461bfc0a58c9520c61d420a5c501166d048e099838d07160c3c3d888af243e0a8a077c037001a061c1c6838b01de289450e8a23024628842a58ec30ada052c2cb8a1f192a418c513414b83ba0f3c40c8817072206b484c8a0681df0e340c3800d01de28e40a58a7314ce15140c285a5147a16e4508819f1cd6155c0b4419f8e0a292c837910a82d320cc00e906304d629fa0a5c00d030e0e340778a73030a20cc51c801d0a963b0c099856d027205a40cf814b244e28420cfc833003a39043cd4169906600741c88393035a2842077c187071a05a40cf81b51492165c07741b5992a418c53a419f830e0e340b480371bd229920b4c38d006e44240ee8169024628d20b4c38b071a00dc884816903ba207c40d854b1d8615b40cf8391035a28241d38a430a961bfc1c6881f1d86206c2b68391035a0e2c18788af130e418c51d41ad8272152c381955102960f743728503115d067e2a5856d1d8604e41c6881f103606148838a430dfe067c2c583dd115e443c91e8a0928be1cca0cfc157244e28220b4c1dd0b7217bc2de8a430dfe1cb49148a350a96552c2c481552401048e2c99228814b554419f877e80df152caa8954b09ea482c2b6405983ce00e60e0955a806f029401b838b030e01bc0068705071a326c02c906f00720d8475d818501df03bc387406f832a048c016806e81df194c52440e19226064c0e38e9c814b13bc01bc059006e0e3464d8a0d001a3004508406f832603640e490d71e5d01aea2f80310c324a7202cc1271d86003402c8037024e1c140978ab300d653b49cc406b80720164006818700d604bc5c18b81025a04a403780e1006e2acc381818522e60e4405285a681c3151c0c288c3118e0bc41c5847f0b3a03845c3848b22e60dd413185f70e6e07540ed89c081c3401c6f7406f80b204bc01b8ab302ae1c0c01c8187170200345c1806b05e20e2c03794510c5a06540708719030a230c46382f122e60dd41c882b1014a17d42fb80f103aa06741d687a10f46450c3ae87e109fa134c6a88b7b098638e2070c705071a2642052c5b90b7a1cb45c6406f8c121bbc36d406b825e049c761805920c62e1202cc039006e049c006818700d63b0c097805929da2b8202cc059030a53b456f406ba1e601ac0938ec3001a2ee42ca8039006e1c14874815700de074c1b0817680df061c0068c0d030a068404a83d3001a061c6068185059e45b4a7f8db680d7049c76181870072164c2cb8bb7030a01669eb916d1b6e0b3c103825926a60a8a022c39105b500e60938ec300720e2c1c68187008a288c510854500b20fbc2b14059871a0e2c006870500b20e2c1c680451442061c5118545001a289403593a5143d01ae1c5838d006e13bc0354045825e011202cd1b7124101161c5838d006e01ac01c812729da442c594403987160e340068037024e3b0c03594ed28f500de006838d071600dc01c90990b2604bc512403987160e3401b80390de20cac093800d030e3b0c4508b4111462cfc0ee909928f61c2c0228155217e0d34aad806f0b7a0162022c03706560e341c580450b7216f49008dff00b101161c5838d006e00e4195806f0dfe100c2f285f9071a0e2c27d80a512f21ae41e94039824e28740978ec3162d00de93b800d030e00dc378832b024e1c141c6838b21323b0c9cc891517062e245c08039104a1c2c3258b8505ca020413f821f130e335201cd44b0b7a441a01bc28107260bdc3788335066e0f3c1e6870b075e03bc154876b0e7e193c16c400d830e0e341c5800d006e0114865803901c20e4c0cf81ad031e05a20b8c3df0bfd05a60d680eb024e3b0c0b886f107260f0409781692b1228a40c293b5079a1c2c0c981d322da08ac16786070fce081caac84c51786117c75f4171872605c20d6c1271d8603ac0d681b1025e30c20d8d48503a60f7c300419f8072038417b838b008a03ac8658187071a067c18b81ad953629ec0d4c18522ed067e01c803701c20e4c0c3838b008a03ac1c6924502e305c40c7c3cf068248da0b8c393247a29f208cc21f05ca18d436389871bde1b34079c4c50c49038601c838b008a03ac8658037071a046407980e103523b0c2a5877f0bda16e49ab40e1871a0e2c01b90cb008a03ac01c811901e6063c07040f39e7a28b2070c171071a0e2c08c8037008a03ac01c80e12b1203cc2dc85d1033e444c0d4cf3d145d067e33f838b010626bc0cf86b50799067e9638b6481e703cc01b4171871a0e2c01b804501d600e40c781710b7203ca0c7c39f0bb64b642414171871a0e2c02280eb00721c8c51792d9169104661c58037008a03ac01c838d024e3b0c02c8079873e0f7c0794039a196) (ReplayFast.packedGroup 6 0xd9c031806102ea049c0cf932d01d1067e093806700c211e42b5819f17e621020cfcf3d1092195441a40d383a6034c0328061033e09421c1d32d127104fe1c18047003e004c1b1813f01850e0e033806108f6030c297838282db4e7c64840e99e7a2122071c0d500ce018c964858c81a3011c1b1855d0026007c09f806100c605d403380e881870344061806700c601844d28174803b32d400e80e31122019c03092cb2862221200ec16d003a018c03081752196049c44683831bd221a21c1c13b128905b600e804702da3b0c43490cb18022232023c06100c6011c0bd806700c60184074c58d19e611ea071c5d32319011e38b934100c6018407188ef008e52c49d58178808f03a402340e380ae0e5c430838301c50e5e0339550808f018c030817b01a643048c685b90ba6011a1c1c12702763cf441040e980c601943d28067296e3cdc2e9943c81a70e0c46c80e901a6030c0328061072e095410382eb043e3fcc468439781d20194030825287070e0c074806500c20e5c325825304aa234410382cf05ca1fcc45d806700c24afc31888be872f03a41cb806700ca098a1cbc8bb01d2019c032806104aa1b0c23d438391ba03a44ad871281d30d8c074801d1176019c03080d50e222374377847920c6234420a923f118903a645d838301d223621c1c38311c2463486588dd0c9e1bfc2e9839700390eae20a90c6872f4b3c99d88c487070e0c8c685b925950e0e46c8719219623743768383003a4634322870d0b261d844624383917603a6030852f01d10dd62a68746851f0a3c692887d20d10dc60a4905086ab19d433d82c72a690a3e752828f1a290d3e10384d0868b47a497e4341a88a15ac3d8433f8dfe05a42c54335861203ba197c69f0881090e1de955a84831bfca1384410d8a1b1c39483b923b908b61da829283fb023c90440f584ca519a01dc24301ea11bc1ee90d70b0615ec06d8157007503d6237804907ba08f4030832f048210c4a4490d7215240149069481019e036c06c8237005607f40ff84370f7619f42a5934b0b120f1c37d879f1d8605ac1a280f508360014116902320024094767871b16c103d691780f5130e0cd419f89f113e654244f7433f9e8a3d243458c510292194c4ae43359e1e3be421784711e620a0c6bc432f809211bc11983dd2572155ca448e6a861f16ac278949485c7032c1c483c485bb1c0c2c592ed0dce0b5a16cd0970ae50b5e9f992fa858722bc2b842b98dd20aa62ad855900610a965868ba707262d8a151c1c103cd0a8630885f2853f08cc126426f8c3209bc33b429d886219da14dc191070d0a663bb912106a50a5e0e383830d1d0a56257866484db192c94b4269813238f20b1c163218909962ca85931389098e81294911ee508ae9e090fb21d1085626c8ca0835b318c3248c5c830f1caca78872c82931a14339410d8a5203f636684cb01f202ea06fc10d130e49fa05dc4cb1ae6131a050c52f1db617c42ff4059a6561b8c75340358612478a006c00d006e432c050838b006a2d54991874b183500d601b818721960164050838b169a0bc48fe803480b3432c01b838b0176061401a8545014204bc2ae821503ba003491485670b220fbc59a91b716b6182c1ff8b3d1a0a2d8c324851312fa4c0c0d28aad012a0d8426781230a4e016205dc0a1006a27b410a4035842a077401b818721960e2c0d68c11168e06141c58187006e432c10a8b4704560d840708157065600341409485079e3a247198c31072e0e5401c81e701fa03dc082814901be0b8c64e8d5f1d7244f47558035017508ae51e8ae8835b02843a5838b219600dc45a88b10a9608540508ec30ada08ac1778aad035a08fe1c890f4845721d40504215806e003410a90cb1731085610a8187006e089e8658b92842b00dc8658227174e046486580371742432c01b8227174e08545c5854b050242f40c288dd11be08ac5bb877f05ca41d4363853308da19fc11f86d1175108fe37f827f013a179c2c2422b806e432c1138ba7042a0a0485e81851716193401b860b0a96028414090bd05e236dc9a282590c46081c1f7857305ca049c15180950345089e01b821521962e2c2a582271742192473692d6844f00dc10a8281219642f40c28b8b014232545bb86510a1a36dc35d82590cfe1a0487b8ba4842b089c86580a1006e00340c38281217a06148b9839104561c0c10a422b806e0a0485e80a1030a15748b98391001a061c1c59449104a1bfc10a4227806e0e3414082270e2a157485e88f503c1089e2ae922906ce23d2050d0cb006e0e340c3800d14820e2c5168a8503ba29ec113822b152e08fc05e860f109a21242fc8df909f62a6c37f87e304c60e44395955b0cfe389440a8a61014207aa131c037071a0e2c0c3800d044e08ac54b8a41145a2a140ee8a7b030a08fc05e8df915361f8c2fc84fb0c1e0f4416786cb0cfe2054530935303d508fe542823f07a217e416784fb0d9619fc34b9115153508fe1c8839905b62a6a115ca2d14f606145208a8503ba17e4286850914a6298470390fd14dd089e1c6800d0b7200dc0c38a7b150a16f454d86ff0e5a0e441614215a1fa16e4a23872d175107862a2818521fa15942f7910883b70bc4277831682d31bfc1ee891921ad048e040951c81df055c44f403781de048c01b917c824703bc01b800d0716)))) (q (q (ReplayFast.packedGroup 6 0x29a157c013055d135600984d4886f004c21b411b8026046a133c01304cd15ee00991468aef004c4da457180265412007c013001d15ae0098744813b004c04e4569802639022b2c01325f9157600995868a8f004ca7b453b80264512295c0132a25149e0098e2484d7004c13545158026526a289c0132945140e009852a89ff004ca2f44ef80265062276c01326c113a60098e6289bf004c93f44d980264722264c01323dd131600991588987004c81042df80260b7a260c0131a3112d60098cb0894f004c77e448f80263d9a245c0132191037600980dc88e3004c84e4031802600c21e5c013212d030e1c180bf00b611c45eb8a530916030c0ee906d21be13ec0bf8f3d0795122e06980c30ad111c61c180bf272a2f449c38a4c817f4a8405f805b08e224340dbc013036d11c68318013017e016c48081b78ba637048cd83b91c4a14d40db40bf817e432c17d40bfa19602fa1e5c1a5012a17dc2b48565245216e41f7854326d21324561849d092a126448d43838712016a0cfc61727ed02fe1e58383033e2dd405f8b76833f0f2c02d819f17d22f5c0ee8927085f0e2c4e4419f8796016c0cf8bd5270e0e24528419f87060f2c0cf805a87072dc45ef83cb17a24e1c52681dd17ba249c1c1419f8caa4c4c0cf932d20de43a41da87fe8797004c37f85d323360f2c45e857c8797004c1e5805b1b820ee41db83910ba6466c37f842f121a14ac99b8602885f004c33f805b26d210bc23889070af911c632a93ef265a0e2c4cd442f802624042be43df860a0ed407743cba336174c05784ed0a750f1e8d589c880b71e1402d43ad858a0a4a1c1c38d138d0db60098e870a52176416f86cb0d2e1d3c712405ba196016a17cd47b166905d637086e506020a4c3c6895e80b70bec02d817507060eb400682f927320f0c1b689f517990db637f85450e9a16e4394869706d90be617c8bc7272a2f3217cc2f9138e061487e85b90dfe1ca433f86971ae22f6a1e1d16317a10db63f1854506da06142d285b9147a5164566436d8fc6151498f860d0e9a0db42dc945921d10be62a2939516ee2f5c0c2906d25b613ec1f785a905f2359a1d7c0bb075e028a07bc5292666181c24980f71e3a02ec1d7c01b21990e0e5978b3507060eb60ba805b072f14a40574383a8f64e5202dd0cb00b50c3e10784fe80b7016c17dc3cb17750be604a847f0991084e00689c8833f067c722870a833f4c442b0931280b70be402d8bcb179a1bbc92d405b800a016a0c0cb750caa2dda02dc17500b60be205fd3992625016e0c080bf0a8a40f4103906317d22ddc0cf870100b61ca20cfc67f27de1aec35e89c909f60b3c1098095071a06147018a52817f1514305819f05ee02fa0cfcacd0dde39840758ac483032ccc59a86550026227437793bb153e1c04384947b033e060217ccbdd17be473437782f9075a1c2217ccbdf0dde19fc73086bb17a213ec057426d858a09ec187953082eb432c0ba40639e56018c4af417582ea09b45d58bad164e2ed42a28bb111d2239c305864b0dde0ebc5d98deb252e49941c1839700860fdc17d82f90cfe00442d486410f6a495a1d7cbb517621bbc325869707050e164b283af0d890db617b86f10db509b60ba836d178e2edc5e69425070a09b45e443858d2e466c5e2859327290db61c283c3078e0f2c2a285770c962f9430684890cd6448c84f836d0c6e1b6a1e8c48922450f1e1e183c70797418c5e043c787860ffc0ba86970d8a13ec1e2847f096d0f1600986970d8a259444a86b30cea3d9c36e829287870e140ba8bbb17be2dc42a283c317b6122484f86ef0c1e46bc7dc43ada2c60eb21e1c6971202259436282cf075e558c56343af80261c049598f670e510eb68cd8bd0870b05d45978b3516562ca41ff83ad1662122496d838522450eb65958b290d2e060496d43978c1a0e0c36d867f06da500a1c2c67f030105d686581748303466ca3d4175800a05d40c0419f8ba615f20bac005033e05d2187c6df292a0c3c7c0419f800a15dc0cf43839cc2466c5d7419f802600144808bbb17be1bbc73086eb17a106066968bb482eb34b45e0416d87fe4c1a09fc0130c22127433d8275027e0aa420f90c6827f1274308867b07025482074c0132a42063473d849d070a138433c8efd0a5a038e04f84ca81ab3b2c2d740d3978250a45ef40d180260602033c0130b9e379c2be8066818704bc5e040678b9e1ca2032c0130432506430b82b880c7185ca86406184b20a3202bc5dd0b11011e204856c8047142c899402182fe28f200fc6e70ae500761118dee8027011c1b0804700ae004c00e8367121500760238013003e004c02b886102da011c009805710c20074010806700c60914976862e8043015c47e805700ca01847d58207041e094417287f8803f0d8c410401d80ae004c43086f10e16015c32789048027004c00e80d101a603a4023836706c6081c033806108f20fbc00f8fab1091007e7d58841238220d2009c013008e0d8c0698021003a03440748229048a081c03380610046007c8ea80d501c6259430d813f08f2030c2b5838b289903a60238363040e03a409fcfab104d03a6033806124e5034e023806500c6018400f8013027e034c074836304a2229c8db8415096903a6069813f01a20074023836701d224cc49589390caa0e0a074c04706c6) (q (ReplayFast.packedGroup 6 0xd463298bbb05be02940748a4d1d2a0d8404191d1062e081c17682f100f63a7459783910762148439c42df8ca62dc204ec653013903a6074865300b60d4405280e90ca60b7c02d43858d2e0e12312c27f010617de12187e30bb7161406e852d0d99027602d80a50e02020c12187e30b0a020c366827f0a6602722ecd0ed28a10b7e1b080812ae2020c12187e30a3e161472d82df04ae47d40ca91e481d303a41a8806e81d31764329864b014a03a45f087052afe39522ecc6530c96029438290f32afe0d8404095710b8d170e1a885c281d30c141b080812ae2020c381815706a253b4a5b8e9d02a608cc28f90f11cb610f421d8053076210ac08d940f28c603a49fd45c781020d84041835129da5474a2187ff066a536c25a88091cb5170e381862485bf020c16f86cc8b5309ec33c455b830a427a28fc51f0a6603722acc3bb01b90ec61d883b301b90e962ac855b094a0e942d94135827a04d22bac41d0ade15b420485a6883b153c1e585a7083a15d2027c4c7009e132a2b9d1c501f2124a264c0830a524ccc2ce84ae88e314d436643a78b5215ca1cac2cf2389076e2a681da8373020c0dc40a58c9602921a8c54b01060d8404095512a96569420b951d087a10ec01885c1099208cc12a419586ba020c0ab808104920e9c1ca843b05b9045e08b8194814b1c1404180a5000a06e60dc815706c20204a8e81e503c611c411a8351296e462c12a4471810611c406e843d21e106e66e083bb0371161e0ad92d08a03174c2be43a786c202041ca824901060e9c018813124f904d609a803089af176423885f689a70c24a6e41db93964842052c43503b60e241b0864f0e0a001404180a505f512362e090b883b7076c21ac64f1889076e38280050c9e1bbc0ed870d0b26308409d94ec874f020c0408249072a053c0184395846608641294249844209221bfc4ff05ad076e5ac81db15150bee610938715150aae9918a7e83630e9ca754021831e06c45eb805b17da2ddc59a8acd074e1bd421a8721179a16e40108e348363063c02d8bed166a2ddc0d88acc8353172c52e418f80b6052c155818f05f606a41ca848d06fe2dc2246c6f128160f3c0ee917702fe06147388bc4872b2c4c87a8b2c8353063c378805b02960e542468eaf0c0217fc94681a916d91236378835e872b2c4c1afc35f079d0bee02d8b3716f20bec87a8bd885f70bec5bc418f80b6052c5678a9f1562063c87a8ac486bf074c1f342ab891a0aac1af90632afd0d7e02d814b06fe2dc41e781d307290aae155848d00b62cdc5bc93c105f728f40bf8185295a2f3a155c48d00b6052c1e082fb159e2b1c54f8ac128c20aac88385b92666108c55f83ff06be3fe41b18a0a891b426424644af8a52181a246c05b1caa2b3a1f3d40b0c010e56757860086bf0bc456086ed15861514889865d22d90bee02d82fb050b0014889805b159e0a1499642fb97da2fa45668b350d0e55a2155d0e9295a172c1ea85870d120f942c6428580b62f8426b8bea8297052c558814b07ce2c4a0a5c14b07261404567426da43e09f212ec305039a07243cf835a83071a5c136829280b7432c02d4063858a018a0c0c54d280902fe107941a80b709740c18bdf16ee060402d828514a649745eb81dd0716272405f89d5159a1c041da936925660a4c2dc867f17ca17e489191b309f611fc1f784af098e2ed2142c38904bb060c5ef818105f609745298b77166a2f5c0ee86b10b864f5c8b690f50e020e441ca829325661cb45f2867f0b72182c89186670bf20dac3ec8d6684bb0bec0c18bdf00b604ec48685c30e020d7c2ed41838c6e418c17d85c7030223ec47f8bd1071229341c589c703ba43d41e9839105560b4c16d84410dfe566c5ed867f0e5a183c33386650b721774142825d0bf22f1c6b381a509a612340c1812d226517662ec88008b8f171c31bd06316e1171e83185c68be30fbc673436d8bae0db22edc2ff1d6e081c110821907960b64a0686e8891f1bfc6e943838e52123c362426d84da018a0c0d0cb0bb617c40c0805b000a0e0c38083050c4b552caa880ad29110e0e312854b07051896529932d141517deab580dc8be3176c5268bdf000a016c2f6cc9b2621176e1c48181a196176c5b8805b16ee06043b08a310a961e4a2edd2a100b60bec2ed806f0b85176e2e382fb00b6176c59985ed12da2f2a2f6c05b030a28f40378aca8bb7152c32a87930e161b3c31183ef1e364044093813b1496287c3fd8a488b8f2cbc2e38ac7147a05fc0c28eed178d171e037805a8afb15f439445c396ee2f5c87a8b3516ee0e4c56645c1818e42ea2d5c5e501b90f0e2ec872c870715bc3c981271e7a2b321a0d0a322421cc205fc0bf14a50bee92e805a81eb0b043ab40c3849e03fc12940bf841e272202dd2a100b60bea054c0f90151016e86580bf00b62dbc5bb8383270e28c202dd0cb017e016c1c180c3078641bc9f2838b01e9004e009834085b3004c16c41fd802607f216ec01305b90ae600982b88553004c1544241802609022bec0130af90b5e00982d68587004c161434580260d120dac0130369029600980a480d7004c03545a980261ec20c3c013030d169e00988ae81bf004c06f40a180260282072c01301c9168600989e08b3f004c3be459d802617c22c2c01323ad138600984e085fb004c17e40a78026) (ReplayFast.packedGroup 6 0x5e40df81e68a8f2b749af8ad48a57147c364435fa70e2bda18ccfcb0a8d019e033835f00ce0274329870506310e9e111862f0dca14aa1afc2230c5e1b94041852a83870c0c295415f8b961dba033c0670ca6057c36794210d69057e0af86530c9629340e1806682bf057c08c835e82bf0d7c033815f06272fcc3718cc88587150c2b7415f8ca6057c1af809d1336276c04e8653157e2b2403394cf0106169c7ad82c306262b0a0afc15f06bf192c3298067013a2f6c563833985de49b42a18bf28627122417cc3ef2745070e1d394cf0106276c2ae415f8172019e32980670d161ad2033c65300ce046433e4067a1e6194c0af809d0e0a020c03380bd0d6a282c8378a31036e4e3ca5440678ca61a2c17c865321e61c1c04e84c90386270c5608bbd17560d7c3258207177618d431783ef0dba532c5b593a3009255e42448bc300ce2eda0e1c31325b2070a17cc65321e61c1c04e870528d643a460b89d505de183cabf926d062e47f4088812d11da23c47d58207041218bc31b814102a20ce4274863b175619940c7c489090e15220afc2f90ca643cc0c780bd0d6a26240af84c904be29147dc847f09120f54524418f831e1a2e36782ef23fa1a2a0c7c707013a1c140c784c91d960c4c4e18b2915822ef4a5992690d710c4e8e882070c6a18bc1f7860920e2157c18986da8d9f02743278aca8d7305fc0c28bc32a3e2eda17cc7050ca643cca3582f9182e1c14837809d21d20bbc1b7839327311a2e3278bbe8d0b09fc11b467d813a1c141c5818e8cd718c49d792848a1f4b1c1cf850e8c4b173c14b872c8bd317543b7443388661f5c681845b1a1d115ea378cf508ae40222ebc5a71d85168655c90f515ed00064d3800115b115ae84c8a1689af04bc9f392e28003026c097800086bf2b047d58a4686330e240c742a3873e0d7a0e1ca0b158e2b049f2899a832b135c2eb857c820b146c366409d8386027418c8105054617a42d084151e1a381c8db90b10ad61e243168127017a0ed40ca86090cd6193c4d8825f145516862d085e9813a070c082854b0106090c3f186b729921614a6789db01ba00c4ab6868485bf00c42b493f2832b193c1bf410585be065404e82df020a070a16fc2df0b43027418c867d0d690b7e04e831903861c1404182430fc61adc2c2862505be0374366956d09f61ae43458ecb07de05a48378f370b7217742fa94b48af315e41ad4319813a0c642f483190622070c082809c8687095c1a182508ad7020c2b5815b04d515ae38080830c6a086c2d094e0820b020c1b08157010253b40bd9339020a1064203856b09860d4440485778c565142082c15701020d840bd81b908fa04142bb83bd03cd1086174956c86330c642a5809d0d9e1084041840d09fe4a7434285688633070c36783190ba605a499842df81061f8c16f45c78aae1a1218cc3190d9e0fbc0e1853f0b8d0c660e187e30486020c35b80dd013a189476586cf02d23cdc2c286c70e4e1b348aa810106c2055c0b9807b1d3a049c10382ed06311b3e04e862d0c6a020c30985c30dc61a1235cc7010106090c3f186350c5a4f242c286e50c2615a4363948102b64be439394e08d6f0eec34f92b28d6b193c3298a508bd31054786915b0c6915462b686350a9e15442e1457786c2020c316826b029e530a25ac14102f50f8615485ae86ff297c05e848914f10a8e38180830c2237bc86382bb2292276c2e185710aee0f8418283548387055c1b08703013a020c151822504360dfc0dc808129da05ec08d82dd0b12564c21d81c309fe03942f4929b096a18ac23e437f813a0a8c10d822502ae020c31b82dd0c5a0f741bf45c78c9e194c5e58bd52a922efa151c15706c20a8c35a81b901020d44129817b046a42e41c585c68d6b055c04e86458c6e18ba2e1c9db044a00c22aec3cb0ab911ce20885230f3a431c8708472826b184c30a813489ab031c06d853c8547027415184d5010609ac29785570576056c94a85d1232515762d3856e874f005c21083a70c891356037855c874f533c041862d0dc61b741d340f3930e18d46f780f286a3020463442bb8c225142151c5c3013a020c135801713b61354151861105ad0a8e15185c3013a020c13584d5029e0d8438187330246155c2c4823906a233cc36442a3813a170c1b08081010609ac0a782570546048a13cc279057644c2359c69925691a5620a82c28d1f028c8c294a68d17276c041835d05fe088c858862f0652184c09a94fa8d0b1c0ca7145c3813a020c2ae94cf299213fc2e1455d813a157476581571cd6553c31b948907ba18b233ec08305fe14aa339d3e301310d462e0946306a21aba32ecfcb22050b0ea6780830c5a1b8c30a82c28c8b020c31a862f084215a2320c0310ad218fe205862c89d3020c31a840b09d10a8ea6282e9054518de30981628abb027438180830aba102c20f84ff13b61ccc1b08031046a3a742ab86371e6e52ec0e7851b0d8a13e4a468611068918de85692b70d8915760ab8703013a020c31a862d218e1b8c37286130e66538411a823929023cdc0e7851b0d9213e4a46451b8a5a146c06e43c381920d4606c81e6814b1c041de83c2813b027405242df8aba03a62c28470814b03a405281b900dd029605280e905be14bc0418edb0b3a17fa16fc64b05be03a432986ef17c20d443ff839106bd))) (q (ReplayFast.packedGroup 6 0x4ce423d816505cd06ee29181ba83b3019c041810b8446042c1b18329026209aa0c7c64b18b505063258b9e8003193c03380370282003c00090f1013a285c51f81d9087a168454c41418c9e00dc0a0800f00ce1a5426b808105de027400780670d2a1bbc5f985431f561b6c30f925d09ed0506327814125b205040338001006e003c8788081171255e4617843d0b41050603380011cb60fbc04e800f271a2b9a01bc64f00ce0bec01b84150002396a01bc00f02820d3c04e800f21e60dfc7d582ef062e019c0008e5b07de47f4094812d17ea24c4613893524da00dc4ee93a30412063a1bfcafb0b262b9a17dc00f0d160dfc17d451d8c9631121bfc00f0a962fcc26b414194da2a0c2c9859880030504000925d06fd05060a0864f001e0dfc03386950d150506327837f006e13ec0078067013a050420a9011017205744d38ad9161214745784141801e43cc383837f0002019c26b8e070dfe152c17784d5062e049c65d8f1b072211b419b81410b1512e60938f5486ff003c03384b90a460dfc2e4864f0a9117261bf864f0b33003c2b5c09d0ad50dfe03384b90a46193c1a7c00f00ce02741bf834f05f5147604d92c28973193c000800f00ce12e426ec51d0b4112e6007809d09721ae450b44b9801e00dc27d809d06fe172437882ef2a4a0bbc96c959b17ea2774613893501360824942926d09720f6424487410e75135e04e864b1605000603380011c0e1374033800109a2003c29184fb013a193c103837f14da2a0c2c9906d147d0dfe7d58afb15ce164c26b400180ce137464a800082bb0bbc9c883148003193c033809d001e00dc33084fb000205744c98a5f013612e423f83d506fd05762f59437088642641778fab2a4a4b64acd89dd126a2fd42cc8209250a026c3d5873b0971000678584fb134e285c5738ad91612000404d815d09724db424483d515e11986330867d0d7329b49168a828cfb426496c8c2f1832143c5c44661942e172657d938715cd137632785c90cfa13722e4c4dd013a003ca1b803709f617244c980bd14be2a2c54c92850136188425c93a906fe198476c877a8b93003c01b84dd013a50dc27d86b91e7a049c7ad85c90d9227544fe89d1279a2792364c6c918051ae627d89a716062b645848b0f041e026c9d484b90cc2122438e8af10b721dea26ec00f006e13ec03384dd0a460bea26ec4dd0d72264c52f8a8b10be29b235cc2ef1f561ae41078621271a277226ec09d160602744d384dd10be2b62364d28513ed1ae68fe8c208d17192c54542fb801e192c17d467d9c0e019a2d0ce0d1b811526541859314d90bee17d8c448a8f05f408a817a89ef2e7c581957918b5137604e8ae70caa2b8a243c4150c6911361e5856f0eaa169a0e6c1cd03961cb2220c5e724050cbe87895911cb50aae53f859314d105660c585b4801f00dc0074073813216ca007c00f00e6019c041925d0556399c21093b704fe1b8c0ac803e85570aac033800f0842070a155c067065e1084155432f8fc601ca155c00f00e6019c041803f0a961bfc20b921102b20b84164955882b31bfc06e8e270bce1622007c0670842003c033808304d601cc9db827f0aae1bfc06e85e702b21622106d2630c59062618683b903120e1a01fd55b0a4e1102007c07300ce00fc29780830ba61f8c8cd8dc11f0e003c302403f80e6019c04e820d06c60e2404080830dfe1f8c01c858508060954226832f007d00e601c9392841b01cc03382ab041a020404e80830dfe1f8ca1383390a3e16143648e5b28724794215955900323fb219cc3b92ab50836041852523ea4edc106858485570274377870d0672192c24385930555121e5718c1f13b233a45c243398e0a192c490420d8dfe00e42f381551cb6162485f8557101106ee2088e5a82171b94180830309be18b2039c06700e614bc334919309ee14bc878407380e6019c34a806700e6042c0e181bb041a01cc3258c5706722a3a106c09d0c962c1a0ddc06700e61a54033810b00e606ec0e1c3630a9106ee03380731c0e39540dd809d0c96076436f8339147506ee04e864b0dbe268c57b8ad70b4221fc43d8a13157244b46fc89ab03ba3b1c1d1959b09ba414c1e9877327d9042ea31940e80e7019c04e87050106070c879868b02161ae403988250dd609ac1868389037629c45fc8c1d1e7a3b1c2ab812702fe52e20ddc59325b22a1a085c1c30712019c879868b0e2a070c041826b005a0274339810b03b2155c0dd8b7b135a2e1ca5592e52a2e2e020ddc593037507661cf932f0d1a18ec9da80bc83774b6451c410b821619f40dd8ae115ca2b442888df9295616e49b793588377164c2a3887715f2284443989a11bf244b48e89221041a082466c81bb09ba121c1d081d922651c5687981c3013a192c36f8df907121c5438dcc1515ee4b6453f47158b2617bc571927b17091bae3258c250b263122345c0670a4a1a2a36fc6df16022e72345c6cd0d8a464c17484f30175070e04e870521e6070c35c8073104a1a2c87a8c4d19d22d5a0e1d0f30e0a027437780670106235438f864b0d1a18ec36f826b0dd64ed40e180bc8dd719f487a8af88dbf1684621850f17391a3e267804d0d1d1b4612b825529aa1a9a35ccaff0b262baa35ac1cf03961632345c3930906164c5ab467d957a2adc9af8ab28a93020409d817d037f) (q (ReplayFast.packedGroup 6 0x7ec2f980030d7208c43bb82732aae093485c86e9243a05ec2c18474887f120c46d843f0b2623543d1444b8bf61c8a21fc4830e9e198446d43718c3217ea102c2e7140a0b9c6308b67175233a4588401f8e2e0dc41c4801f071a0084111820505ce2f9421989c91ae22cd21b8c71706e10fe619486e506021c8a1b8c389003e42c4010401f8712007c11183710e2e0fe21b8c371003e0c74110822307120e3421f84470e2e115a13ec27d08c2112a22bc207078219640028778888f16fc3b9842287f31a9417383c10e7d0dc6384801f8e2e007a13ed02719f6115481642318cee1ddc365824c800719b4001866e803f0e241e0801f0e9608166f7827c80071aac0018231040909f613e838d0712108c14e8329093e115a13ec29d02760ca200fc38907820e3400f84e305ce1a940a488db20620dc431985a30c2609f47d8847d28e20fe4223903b29ca2dfc605942b15b5111e223904e89c7007c1c683890f4a001414e8329087e138a14ec38d07121b9418086eb018e4fe4398829d049d138e1e0812709c61de68179039088e413200fc13b003d1c261938ec2803f007c194446188c2111c67e46598ea2236c3bc86590e111eae5ad825f13f11dce21486dd056d1c8e33786eb0cee4fe4391432d91b61d443bc832c8d974fe4365473f91b60dc2365ce2905d6041c26745fb81a217ec04886b8887f40142d483e9087e17ca0fdc0db01921b2c17581fb0499135626a8b3c8e733ea47a582871b591cc63a08fed049d19be33787410e620b2c12646b580fe1cfa26acb7f15b6274c6748c0888fb30a435a8b4688b711f439c84d50fbe1ef2224c47b09aa1dcc3de4445888a1124813845b2069111681c844520911e961118378893f185c15bc2b7093d1e8e5ab8b9b07262bfa356c5f301b61baa337c0c701921ab22fdc6a501a219bc06685fa8e77185c39d474185820baa07ac0f50e821ab23d0d57f2afa56023cecbed0c9610da3cac07d03ca05ea3b9c10705d510e660d8c2d0a122fda1f2c3e5087217ca1b8c00506e1138e3a884830ef2138a3b8c7710ee6308a3c9c52f065d1e36173875d91b61d723c2cb5b18b22e8490a8c5c8f0355cc616477d86020af23bcc8db0b2a120e241944b07320e7c5504775947a061460842bd84ae0af4129475d96b62c1462a82f70eb91b2633d86c90ce91c26a0a94370e111dce1fc83fd18091dc61fd83fd17ed1d8e407825f11691d7e32d932c8ebb2d6c1b789f88a83422c2a0475b86f214541aa41ad80fa514a0c7c18f03591d5e3a8906311b51d5606b80c50e611d3e3a8864b11b5113ead982670d711116222902e8893113c224902a8e73035c39c87bc8e971a943a4c2e711b605248014745a3b609523a0c0c905d61ef22d4d0d7256e401406d85a88e7f0ba43de473ba8da19d239cc0d7018a0baa225cd01089640da39ac0d726011cc6175958e8e471ddc12646a18dfe1a84a09472198be37ac62c418f8c9e063a38ac4d508e91bae13b86ca8dbf2c3461f923d16c518f6ad982d68bf7185c35c90d10d59127e24d867a88d7127c3c0446987fe30b2232c0ad0b15117e1fd83fd17dd11762fd8c4e88b3116422e846b08be11946834467a00a4adc74b445988ba119c23084591a49119e685846720b5118e2639005051d1176234846308b6117469544639a46118c840454197d22ed42848bd6886710cc2a046398c7218ec31e900e8c733dbc31c8f748dab0de428a83588d97000c33b46c9858e09da35cc6770cf2024c0684469a0be41642348d0888af014c21444339d361ae2147c433051d0c8e1918caa88a3115c67c901d08a2403235cc68d17d51ad612f89de8d531414605468b85821aa22a8c3fd0ac61b54311454197c62f9a0d4c70302ae06a216cc5850d99087620a855081f73d5c637841b24ce4c9c02682d9043a028c06480fb0956150233ec185186d198694987088c7f24b44a0917c8c4b1654920461f85961caa0a3c329026e051c78e9258892714bc72d43f584463e842f543afa5322b8a173c0011a59015e2a986ff00ad008e1fa8022836f12bc2948977266607941d784928197174c17380cb100614bc0db42e78dfe174c1c48402836f1bfc4368dc10ba606dc90082e7196e1ad22f5c3631e8d0db61b693328bcf1614365410b84460d8c040810b04ae0e3406080cd05d51076637821d083a4caa2e7c41b1ea915ce2b9848a8b93433404c45aba1da4d2a2ccc42b019e168228ec5e70b55140611184d0857b0af411b44f78a3e1b3209acea718de04d47ab425d87660972142c705050910ae37f850086db173c1b6437f804e10aa0f9c1f306fd0b8e37082e289bb14a426744d78baa200a25ac6ff123110de02d8be0855b184c31f4215855a0852053c091014d10ae00c843686ff006443c434fa8ce0996a3582650b2e275a173cdc10ba6467c0e5950a85c71b9c312951e83b3014c21541c3819a0b8a033c001222500de3258b588003193c000400f86c63ba2000c00f0002135c0ec80670106042c01b400180020764033809d01020d8c173813b03861efc0be42e785ce003c0ec851d245a55ca173c08300ce042c00041d980020b9c00781d909ad0b9e173800085f70bbc9e242e7801e07640a0836300ce003c04082e705f60e7c93d932f069e074c25a434f8c760cca17dd06318b50b9e2d084dd087a) (ReplayFast.packedGroup 6 0x8ac1b18eb705d61c0c2ec80e1063b08cc11a81c38e060bfc12487ff02ae070ca5d82d7023600c41f4858e8553070c154829885d708ac1b18265006e1adc3f1824300f6037400a82eb0ba61e4ca2c42eb813a079c091805b0e0a4a7c60b87a10b2e117c9de42dd8442086417f87030c7a0d5c1a9861702b6070c277426584ca0494115429d84ce19da092c2ff0ffe08bc0ab829d046a04c42ab812507124cfa070c2ff06ae465407042b78052024c06094e90176149421440d181a20adc018429d84920bfc3ff822f038608cc06882d685334cfca5d85b0851b00c425084e084cb00dc11583890e021adc34b889505260ef4362851b030508ae01b822b031d0766102818e82f3186c94e40378ec200da070c2ff06a63adc1c4918b053900de01b824901c20bfc1b187030ffe08bc0ab8179038608cc16e80ad006103861c48363006e076438082ff04da038404e8299051a023406080cf05d608bc2d083492a3a020411e800b04c90a3601b836305fe0d1c01b836303b21c040bc824905fe027401891a7015a0a34191910c851b00dc38082ff06c605e41248031015a3adc08d954e82f30bfc0988179065109b638083bb046a0d4a070c38904da00dc146836301c109b601b826d051b00dc1b18249063a0864193828c864708f4191847900b50a3638082ff02f20a3404880930d7219ec37187ff0e4e39aa0bcc14f09a608f40bc431d84921c0417f8eb702621ffc117815704661ddc14686b901261c9c928429d86ae0584126428d81a200c495786750cf61a8c13b427d88124abc03642738d0e4fba003c0070d91038612482ff045e0384119863d0bf61b8c09891e284db1ffc117823529764cfc71a41d9806e027438740378712063c07583890ec2063c01b81d88283193c581403785ce145c87986ef0e1600dc0a0864b075e193c33e8a3c83b31c143b083630dde1c2c04180050102112422d843b23d6076427781468283193c0a040378c9e00da0c1c6970dfe24bc0c1872884570b9c102c697112a1f8c220858512c907ce34b919a838b09144b241bf98aa301462e94ab187106b65d290df1895063e1b1800282fb2f945da8489179905de954849d0be505365d29423137d02860c7870a80d305b45bf403d81360a32003c02b2a59000e03480810006088c1a7400380d21d840018007014200547438792800f01a4001838d000e14948fa86c505d202ec04984f30b0a464c3388177000601a4362808104a600f48784007829a1d841c6871700060e2400382e7274209cc33f86c5040a13ec3468ec8800f000c03480810da20ba41c68761000e05de193816b810206fc774400785d202040a382bd04a604c409b8619086207cc35c844f000e00f423b414d8e2e0e243ab406980061d840a6806904460e9c00a8e87299501a61c4838d00061d840a68717035a00841e0958902d6108c034807d07f20f94222852102ee1b1c13383c925da56ca0bbc2e109b21b0c2bd867880d3108c010827d08b21b44034853505c207120b5c1b71d0e14a4303933303ca174413385e6829b432c3b0838d071205ac0fd8021035a0a741c4838d00061d840b581fb035a00840be83c107ca074410c8221063a111ca74844500ba14b4266849b006208ac12386c704ce05340bb8cf30b1908ae0a8855728ca04942e0853a83a30ca437386e10dca0c0418182b72b660d54018849700ee1cd42c2824d086252bc11b41ad865a00820b5c327026204dc136816102d618bc3e992ec82d70e241c68761024e0c9c0d68021053a1d841c4802104da01f40b58161071a45bc0018127064e06b409b8131063e05f41e083e5088e1114a7484cd250e034408b83730af607442dc822b249509b6193826d069f276c15e426d87120e340018761024e0c9c0d68137063e0f04010826d053b0b9c3ae93a104f70ff41f8426d87ca111c13e41ad91b60b9c6f7843e82fb1d84001838907820e3422581fb08460084196817d22de06b419486e70dc209ec13682e706e21dc41a7427b8896000c0be81ad06520c0c03e807707120e340fd876100420cb421183c104f505f61c4838d0006112c0fd876100420cb421183c1053a05f40bc827d0786170432e8cc707ca298a225c76100060e241e0838d024e0c9c09881372996108c010844b00fa10fc1fc827b87ca111429c80cf01b6139c34c827b09c10d3e39c834e88970e34093876100060e241e08423004210fc13e83e507f30b9c3c6877107e3193496b43e5a00a16a4017873a86e30b9c3c693a10c9a154214ec3c9069205ca0d6c247035907ee111862f0dca0ca20a3c77d065103d6267916f08c5007e6da8fae8007007c040800307120e3438b81fb01ea0c9c10c82212b46051a07ac389071a007c040871703f6000c14e8053026203d20fdc2e7029209ca07ac37101e9051e2b883710d59000e38b800281eb03d433b87770e8a094a001c0030d4a0e241e087488007007c040801f00060c9c0bc83890792088410c815109de17ec1f2847880070a7400f8081063e000c00f838d071224dc0988137028e112c017861903f60fc42f9400387120f04001874a84e70b9c46d91150409000e00f8081000609cc1108219003e0e341c4800f02f20d242e0815101a21baa14ec29d065109ce1c6838907f1000e00f8081026e0c9c18f801f071a0e24098844b0c32))))) (q (q (q (ReplayFast.packedGroup 6 0x1f406680d1127a22d44a681e112c5034616b803101a24dfc1f1806c819b1664052d235085501f6117823304920bfc00182230daa099430993f680d31ffc1de8157049208bc17f80030ec21bfc75b94ed0bd608f402d85bf29d205cc23180a52205012e4b6803700061d84075836300d20334093813700fa081c15280d9065a0fa4983864907de012c4d480e713cd036601b8b2316b626cc30586490c460fbc02540cd826204dc093876101d6042c18f8223006e220c2b4863326960fbc2a180cd0ace2ba43ba8b8a819b2d1c5aa842d166901a601b8363019a01a4103896d00f9029617e80a504920bfc1368701000617ac0ca850300b616fc07a407d854a01f47f98ba080fb3fcc1c9406986520c043708237028e093c03e8068819b000c11185eb07ea1b9c37086e506020c0c205841f0eb60332058d10f046d012e00193ef212219fc27d84c7099e45bc714804b0146093401781ff019208c4255404ba2de38a4025824d0212028a034c74101621caa032c34f075a0a3a007d19b1b82174c34f83bf03824f7a001c38900d20d8c007800305fe019406c80e10bb20c7488640e180060bfc94d85530e06088c070823507da0a643448f2881b30d8c00781250005019600182ff2536154c75b8219044601942ec937f2a59019600192491d6e088410c870305fe0b74032823502b60aa4794406986c6003c03480ab80060bfc88681230ffe08d4a21406986c6003c001806905fe02ac886406986c6003c001910106c6003c0018eb70ec2036401b812500d103661b1800f0006034e38182ff04460ca4065c0e1015708cc11a81c280d3081c034807b8ee2034a034cf85037d014e3f28c5c801f0e344b6800f03061f8c9fe8363006e0dcc03482ff04da090c2c284f7001e1f8c01b818327fa0dcc03482430b0a0d8c17f826d01ba014c1e4807d2b3202aa034c0690ec2003c01b818327fa0dcc02987e306c601ec02d8081026e00e419785850a66147c12a82c9007d01a601b800f03064ff41b9805307921f8c1b1806905fe09b41218eb70b0a081c27b80aba7fe016a034c069001e00dc0c193fd06e6014c1b1807b00b63ba40b585c10d6901ee1a983c880d3003c01b818327fa0dcc8cd87e300d20294074832280d3032c00740538dfe0d8c11181fb216218bc02983e300f609fc4ed851d053d003e1b192c1001e1bfc1b180370ec203641f2816d040e01a417f85d91d6e44341248157046600c408d846480d300dc00780d90ec20f040a6835709aa0ffc03481270ace15144b69307187d01a601b800f0ec203641f2820701560d8c1948301010201a206cc10b01571d8406c803701560a4c02d40ab801e0d8c01b822301560bfc75b896d06e64434124813104660b7a055c96d0156088c01b800f0ec20d8c1b98137026215a407682af005e155437f83dd0b16058415e40ed8446109431940ab86c607ea034c6ff046e1d5412684030bca1a2c8ba872a803b3fcc390400f81b20d8c00782ff003a067c21193fd0ec201a409b8131221a048c1198349006101a617f819f06c609b437f80371d6e0864110878b12da1a840c984a302da19ec0768030801f03641b180370ec2007421193fd010225b41f4800f026e02ac08b80690c920fe419784490f320fc2034c0370ec2108c9fe8363003a03644b683e900d2020496b83ef085206ac33f834d02f6055437f87290e5615fc38a83be869b1bfc1a6872a801f020400785c121721ef2211c3630ec2007406c803700b64b04149c4230a6e00143b8905b211610e422e8c0a81b3174c14980d90b4212d49984293a4ba00dc1b18717003a05b4215428f8d2e0a3c149442988d2302a1fccb3b0c9211a21f8cc3f1816280c5b1809b030a358a1f4cba107272d6c5828c39247a2d6c1c98b0487cb0f047f98c5f18163b3461643c198aa31641e090468793301462a8b5b18720f040c28fe287872e8462a8b5b160a33a44fc43c18f5631520b6c93d123e25c40b6897e875f19ec33a86a323b10dce4bd88b5101e247c65e894c86e3155c2d5406980d22e9a1abcae91852277c6748b46846f08dc259861e86ab0e4c4d9401f8726007a066c031019a32a465d43538ece13520a6cba7029a2e821a7d0a322421caa06cc5a11b82174c06c9200865b2e4c5c581e1173106ae35d93ef035501a65d0806917150a9615286de8327064c0e382eb83921cb201bc38d006d0a7e018811b022a1622147cf710e510996111835d1d6e04c41178233006243442d08882806f00dc111822b9bde0b9a01bc3890ec200da056c70305fe1adc3f1824312da176498680dd0b0a146c26584c722de027c204803109de0a7a01bc03704ca0bac0db80ac809f1c0c17f86b70fc6090c4b6930d0456013c28d8015056d08ae29291f505d202ea056c26504560d8c1178233046a02b41968eb7038704c40e140ad84560bfc13282eb045e1ffc1248703006e0d8c3f182430bb20d3c2df805b056e08d4119824905fe00c406e851b015a01f4147434f8fc6048c8fa834909850c8e052852685d71d84115826506460bac1b1832d84321ffc1178157046a08f4a2181730bb2070a191c22b006e0bac1b183230fc60cb42e99458865b08bc11e823902ae0c9c0b9865d0d990c8e11582eb006e090c35b822106c60c8a057c52f015d0c8e3c981230692147c19742eb84ca) (ReplayFast.packedGroup 6 0x2a5a157c4bb034903aea6480ea8557150c2ad428d831a0a32003c611093a154c09b800685534aec33342a58dee1bcc58842a3aace223a150c12f15d10a6600180bc85273f545204195832a2a32147d017096236a2142c1ab132909f613e90cb17d2027414280011bde081c56580031f56294213ed0cb1a5a2fa213dc20704ef424c385426d97da2ddc1cc8b3484d726dc3188b6884cb13b41c3425fa3b61b1a126c6e9219e04842b8424983ea1494124822f0826013426742498a4a40543088278847b1a643624233a56e1d64362423183ea09dc8ed8365293908be0fa80030451011634b88950089036e1ac80db23b108b61ff938c82a3081c31340578c22431ca1f826b1bde101c2088151075e015c0b5415f8a96000c542856d07de02e46238e07001a27c40af862884471d8c4bd42219d9e25ea10cc2cd0d8d082638184d281d715741e580ea83ff0dd4198856e83f7431c6f782bb080e170a0f3c9db29a219020ecc62d0c5e015416b41d184ce1b120e1c12f185106ae09789de833f061453d40c98192125c28c80ba832b192454b405d809a01720c1c541189e1aa45f4416ba1660ea4878415f8c9a2f5a028c0510451051e183834681af33e406b8da8828715342f094f2828336bc33b82750061046e02d80e18d2e4f2a00ec0030456418c00e8a5b02360274070931082370074115906314b62b5c79e80e1824e04bc7618bf0807311fc12c867a803b000c1738039003a046c070809d0bd90386006819520c608ac0a181470282201c4d1932d01c2193c4fb4147a0c608ac0ee895715ee4cb407084348283026c0d28127025a04a40a3808301c20504493809b188a25a44b58f5b1e3630dc1f793a3097a43d424284810a160e741cd8fab041244ca0a3c3cf124e0e4416d932d1605050e0a189eb13464e6c4fd41438136050c0a38c488287026c0a1814783ba326c0d24143ab36255457b927b0df23b5c963932f05a205aa08dc01d032a00e408d809d20c608ac53f88390e1e165c0cf8a4c8237418c11589971072284c006927b151e4cb4aca80e18d2e01161208182803b00e492e8195008a3b0c093906304564c4400e854b17e6050200ec0831d86049c3ed877f24ba08ac0af876f0b7254cc00e8bff1db61c1c09e8f4d028501161159063151e444c04e81d880730b9c1159063032a1c140f38039013a03840229311024e04bc60a81dd21ea0e4416d811b281253b43d04045932e07ec02283ce8073079c1159063032a06ac04181c303a207fc0a381d105de47f4612892f0d2e090401c41ff85de39548fe850f182906ae0f3822b20c606aa0fdca7f132e0aaca048a8a83cf08ac831819502f234b404181d903ce050496c864f1841079e0f981e705de47f40b88c2483cf2b8c920812f0b2a2b1c297866923aa41c426b918f0d3203fc3fb41d9942656540f98171151d03868898c2501c22a3a0e8c35f15c5070e53f81bfa78e29a20d5c1ab273a4cb457141ab85561c3a0cac0030329067eaa8854b29da105c21d813300d5065611590631476067c76181270329067e001822b20c62e1451d812f032b08ac8319311013a4eca0c9c00d071d063e1de858482f71c041164179813a34b20baca35251e26e20b8c6f1054505b64b282cf27ad05ae27287ea829b026c2448dc6828302740a041478c9e046a09fc09d222504f638286530f3904deacf813e826b00b42e340478a9e011a092c003242103c607885b681b7036c150411b82363112091d3871849046e9c38c20822f14bc790410b8a2a0f82084c6b70486037207dd4930ad903d6308867b0d6643da076c30501dd03ae206856c81d3055c31b40e78e064f4479440e1825e4c4206cc69721ed035e3a98eee81a7072406e40d183c6079413340cd8e16032e6f78000815b14bc0b840ab8ad20ae2040c70101ae0ef465d407d877a1562034c4271e16181a032cc051872122462a406396fe2e942448b92809f097c025c36f24d6199a01cc6970dfe0b6c14780630e5100de2e780fa803f311c0ee8ba0803b33cc2ce400fa18e0002001c00f031e4404001400fa7fa000e1c48002800b154c9a540038006003c0c7838d05fe00143b0801f003a00dc10c82210bb20adc0684037831e1c0c1ae80cb1d6d00760c7835d01a50016007818f06ba00dc00f8039040e088c3c2801d0156001201cc039001e063c381835d019500e60078037003e05240c782ff06ba0e340018eb70432088c11085d901a2020c407897112fe50444bd401f801e04940c7400f871a000c0258363001e0bfc136801f04861f8c01c8065009e003c00182230a0218bc85886e302d2553a032c00305fe09b412187e300721c0494e813d064e09f409a861b004e02b201cc697112a146c2f3401f86c6003c17f826d0006012c75b81fb04320884121801f0bb203440148179056d007e34b88950a361b12007c00300960d8c01b86ff001e01943b0896d00fa0764098801f00d247d4292808100720ba423d81e7080615fc0bd401f806e088c1d384e9011a32a4447880f116a007c46f407d80960d8c0fd87610006003c37f8037032601f403491f505d205aa034c3c300d209ec02d407d8dfe019400181d1112a05d40cf895f09de1b8ca5c4069968e2ba45c5847d211d012e1c68363000600dc3b0804b05fe14fc117824904661ddc03481270262)) (q (ReplayFast.packedGroup 6 0x15c17340a380e2432c02b8119011a1b3478593f501a9023602b8071219604642e885d527ea161405480d480e3018c294807129de53e49ef8e8700ae15ca038c52900ae01c407c800d29a2028a039c2a1143101c6031852927be015c26584f12325018e865807100ae018c2fe859d0d9a023404980831d0e0914173891f051e4072031c057266617fc2978c0f0176018c039859f00e2453c8658057001a03561738083101e25ec48f814d129901ce2ff933300ae303c031807118fa148486586c70986020c12282e70441018e9998f8700ae17fc2978521017601cc031800313b6046486c838f1b9e07f408e8cc480c7078c02b85ff0a42432c038820705ce018c363800318e61612031c07100ae432c7c393330bfe14bc05d807300061b0c173951b04aa059403180830545018e0b290cb00ae0b9c0f193330a4e01dc0318191005a42a42c6407380e20c8402b93330bfe14bc05d81e302ce00340c9950b218a1c9408690e5053501c6865800300e60354038805701b61ff42ce40db80e21b1206ac5d300e717fc038c1e303ca17f40398fdb0456148402b872d0e5215f4262879101e60234038407380ae14a42fe852f00e602ee3bd8c0f01a901ce03981e30a5214bc0ff8191002e532a039c0570a5208ac039806300ef298454d833114f501ce2fe85210a5201cc1d285b080c717f4290852f0a52018ca2c8b1125b21dbc61840638bfa018c03b9459161501de79e81271d86070a031c5fd0c1e1a3403b80630cc901de346807728b24cbc56d40778d1a183c37994ab0e3e199c1c88399139e09646e78b4c80e3020c17f405780ae14a436682e500e2040c02b86110a52567c001862d29a21b1420581d101fa0e3c0e081bd00ed01c630880570a52567c9ef807100060b9431694d10d8a0ba420581d1094e072407e838f00ef19c41324071a38a015eacf807100ae3a5c34c86c309ae161202bc07100ae567c03b94ad031611ac2c24077a92e148411e407180ae1844978807108e2525c308959f295a062c1c0829c80e34754308959f1d2e11c413385e90d9a18b476585d502aa42ba02bc6110c5a1844317807103e6184403b85cb035e154c02b40778c2203d48a4823080e318446f791d50c5a045c8ed80f480ab097c87b404d8c72098a024c04907120e2c026849d00e204dc11782490036272c085404d81c6036c1f5804907160e2403b801b0f4e1254086824d03b60494026805505ce1c4405d41598762373a05dc4950176069c26e84cf09f6505c2dc8184821b07d486c40db81c616e41c58077017601241c4801b040e043407e84fb01b615344e5806d03b616d41f7883d02fe144c37d82e71d86057c09381ad052646cc9bd410b81b64e0c26340e380920e2c1c480770036026413480fd01b714949c1805d099901de03b926126de079a03bc38b0092086c86c8553055a012411294e709da079c0c685b5070e12540e785850432176a024c38b009204dc317863529a21b8c37286dd0c2a4364a7380ab031a4dbc2da8387092a251c0e782d88093036c0248071893a333403882b50cf20a340c5869b04ce146c0714049871601dc024827f0f9a03f428d80bb802a103c15b404980ee0e2c0868c6d00920ba417080bb0a36062c8fb40498716036c03b810d18da47d436386cd09f608040ac91f70a360634165824f04a205bc8b784cd00920d9c1738f5b06fe06142dc810a82b3062c9e98158840314b425382cd0b66062c28d40f981f2529a0c2c999030a17d46fc93c080ef036c1c48093092a126404c85ad049a01dc00c820104c9093604c80930dc20e1c100c1cf0b0a0b743634077a6fe0e2404c83eb0932024c374807709d9069e2f1827f0bb501de2d6849501263bb42ef91930b0a14b436381a700ee09420c2cc29174a455c97a40db8716036c24e90d904e2080c1008091030a0fac12685e30a36245c362424d81b6127424a91930716036c24e818521b209c404885df0a3506161c4809881b70e048fb40578b5e18b47ee84bf0b9a39ec8c9400581e20b9c0028329065e29b4422831f0b2a015c13e40059532019c19480f1001a08ac06d847f01e228ac0028a79065e29b40c28d2081e30e2c0784177840e18c2078c24d02ee02f4194832f14da211418f859504fa08ac0788dc10ba61a841dc83b70a620372078ca990dda28fc1978a6d063e165412682070e1609f44c98005065220fc421809d001e11cc50b83ef14be0e7c94293a90c6249ec88382a701e10936197832282ef197c173400585ce001454c832f14da05dc52f8329107e210c51f824d1326444c72a809d001e16542a48a1707de0f5493d86f9258e11fc16880f1096d093615e8328800b0ca4126861105c600121a3c3ef001d0936194824d001e0cbc2a4870e849b0ca4308822b0aa61bfc776824d0ed105de173851705ce0ca43088176866352ac05e432f8dde0ca464a8c0714a10cb6007870a86531c1437781950e150c9e99380a3269201b2191c549063f15ac387431d876a0c1414d402f8dde190a00dc02f003608a20cad59503290c0e181800d13ad0c1eaba822a8607432c0018a670606306c1738ae113aa02cc60a4303a20205e460d43018122020c4bd891f1ac2253437e800d0912088c7df42ff8016203a17ec6ef05490b7627c872729190b269a68604857b087c11542b9a562) (q (ReplayFast.packedGroup 6 0x164c43183ab10d50206004888700ae21dc87a807e80130224031807f001202dc05a86f121321c2c040839f265e4b1c33f85b90c76021c9da8333001e3a5c0a2876d0f9649ec0e985ef0b8a02442cd90a70c090246031800302cd021e03186f10e16418c31d93b5010d020603186f10e1602248318653012202044ba811b012725941728044810304dc1c58093011202040018dc5008a1494411409382b2018a048c06320c604dc001896b02b203c2045c057005102261738062810f000c41b4085a62e038a03fc07f02f2018a03fc07f10ba018c00687f513aa05644694063a196018a040c003109d018e0318087010a252c0d1812701023b0c49d4081810e022c690407f80062072031c0630006212a031c087010a01fc4068e031276068c03184b880ff021c044838b1b6e22ca031c3ef011602140448f7f12de4e8c20d891c806700cc529403b81e60592017cacd16ee4b1c5f6402d833e28b2012c38b13f1005e09a83090e66005c2bb815b004a00ac00b87032a0e4404237846d0aae564c2c4802f005a169c0988127139a20a411d833519fe08d414084ad039e130406b859d0636065200bc361002d00be1b08207002f0c240ad8f29041200b400b80e5005600943819507053e13d401d81cf0a8e03740818256805301fc38087e3048600a42c2814d0d8e2594017862d0c6a018c372815b01025382017c7e300fe0534aa8815700fe00bc765833e81030b74106402f80521adc2fb4029999e07d425686fd2b3e020c0498029004a00540488027011e1ac403f87190656440495c815706c2397c75e8fa5202e4034850822320320f6c26d87650ed61edc3e384910566198c017407f80fe07ec44190cb00fe07ec6b086fd019e0304049808f000614f40fe8081109a258c4a688b512fe247c17884890a120c5c769819b1ae907f6acf80bd115a0c1c4bd41fb80fe31c403f81f5a196567c04983010103020c696407f810201fc31a408181020ed409b40df813a09da040c0810dca1c040ab94e0818f45b45a340818c5a01fe0638419080e01fc06f86150a26020206fc419080e13fc38084df02b6155c1ad8589046a1472040c02b0102037c3808419080e13fc30a86e900fe0674a6390b70af20d02040c02b0832101c27f807f03ea06740fd8081053507ee38082711975031e03f81f5033a1c040638cba83eb108401f407f8832101c27f83b500fe514416b94c701be0674890407f87760e4486584150832104438086e30ad21844315815b045616242dc85dd0a3a01fc1a182cf079a2e2c5c98ba522d62dfa0c3c4c3030d07b620e8047006e106c09c9011064d074600082768383000c0c941bd8f02193cabd41af854e07b48bf41098fc604220d6c59126c9038e0718672833b567c0fd414786c2051a0c9c005152d008e27e8022830b1554232414f85124c22066d0f704b20a2a02fcfab040e0332019c14b02d20614880819300660fbc02f841b029e02748899311025e2f0a0a7d38d1781017e1f7805f0456086c033822b0c560c1448881d880bf0e2c5f689c9176a2f949d1847f02fa4e345e08e3d0b7237e2019c1690296017c3168193030a18540d686130dba1b8c18286350232081c18d8127006628042e1814f006a0deca704033840e0b3c122823904d64ddc019405f82d2052c0c981850622067430981af0c6a534407191b700be4614266405f80be1b320d7c169029606742d181ad8c6a064c35284330c261b748808185060a087c11281ad035e40947ec80830472082401841af848a08ec7fb8083013a00c45f686f30b0e1c7a0d6c27d02f2069e5bb82d51391067631681688327061415d959f0c220c149f985c30c5d06168808193033a2fb40c28b34833b0b9c0c9c179032609f45bb826d287e0f1a0c9c11906220e3a0c2c06702df18fc5bb414b82d205bc13e8119159e06140c98ac902962a7a0c9ca9f031755d46f74185830a37bc30890c7040e087c1f7899b00722afc0248bd315861fbc560418580ce432c566414b93360bc40a5836e82df432c0b78acd0d621b3a0b7cacf156205bc31f838b153d05be5588acf04e6266a0b4c43716e205a4563839f0dea0f3c87a81d307ce2f420b4c16922022f7a0b4c13f086d015602a8dee82cf001c327864b1506046453f4165801a001e00390cb1509001e3cd82e7000e1bbc1c7816702ca184434b80d902f640546d7843108ce18bc0e2804c82cf0b9c377870b000e193c0228a8282cb49d454140078dde001c8bc8a7e800f001c8638164800f001c0b2c067150d001e1f7898d0c22001c52c822b040e00e2003c3ef0e0a104420d906f000e52d201cd3a900724e8a0afc20f05aa0a4418d819d124d05669cf822a829b435c0b48e76826f000c0c941179bce10aa085c9a906aa26fa07ec64f0ca609f207cc5452b3a29ea079cf3d15f9038e02485c881b7105400740d5800250fc02240bb8c222f4a054c505097901de32d911280af01dc1ea931700ad01c64ca89df050a41c2031c6350c5a184c2e1405780e2018c02b93e326da180a051c00314a50236a4f862e80ef01dc031860080ef015c03b866923aa13e416085d30d5d01de4ed800300ae17542e8811921b202343668535014601dc09a819102b2064a03bc08d00e21b1c051867f00ae432c2e989db000616e405482a501d61c7448180768153) (ReplayFast.packedGroup 6 0x57c4f18bd700422b34188942f00650086004827d071627240d3939f001209f45bb89e317ae0bbc8fe8bc102be05a402c80fb176a0fbc9d186f91bde05f408b8bec8013000c529800900ae05a405589c9041e4f9418d8bc1024e0c5436b87f0801300841c5802f0012022c02d400993922ddc5eb8095179a00bc0018a53065624245f685bd0066077410790f50bf20c6c18a83a3074204b409486d70da60bcc1e986270e3a0024084402f805e02ae1c58020805f2b3401781691392000c4ea8a52805f02545e68acd005e000c063801314a62f9417d8bc0805f015c5eb8095179a2fb42de802e8043084c0018a53166a02540a68acd0042053c063801317ca1bfc0558bc0829f015c5eb8095029e2f320a6c32b029a294c9298168829b18740a6414f83622fb204ac0950145052e307804e812b052c56682ef062e47f404a414b82961874188832b029b022c019414b801a27240b493e503022f0204ac1271eb62f02046d06302d102260448015219630a2044d2a1000602f400a8c4b174a070c0ee808925b22c2a044c003017a005437f938d22fa1d0c1e783ef07fe2d7c0d2817f0722302404a838b1b9e13349b4872b07d6022200ac2e7011a005437f800302f202940a590630e35052e382814b1a5a4e1c0de414ba0c606fa046c137042e184437f959f02960d6404693170ac9052e30886ff2b3e0234316856506fa469a052c697112a047202ec59500b9005600a80a505cd051683182e7003a081c001898f1476296c31882cf05aa259400240158006003400e82e70856009c00a959f045104d6305860f18a904c639684f90e55047e0a7831a810f021c0e4848a823b1b1c1c1872a8237178c9b3410d8296282a07cc17f0e85020606c808102f22e2a06cc0d921962e2a06cc0d91566000c0ac8a3481b32e148658b8b01822e2432a932d156503060608b850102418c5c54081a5420202060c08101824a845c540c1818e0b9a040d0cb1716003404080c1000637bc51a827b013a056455940c1a1962e2c0338b8c8103000c5c2864b02e900a6063808b05ce015c009861d00522c2c30782e715762bf458580031352223c4458a1915d21bfc0278aad048219fc1508665019e0202014c0c705ce015c060802907de18b436e958501b20fbc0ae40d98006059405e8995148221346748a2d0672161443340c18026031c173804d13bd00a68758003018e0b9c05e899514824b6c2b18a7b01f233a434e8a2d010a00a2055c2ef0c1e49b40278545169901d6ac280dd0a4e1b1c15f872a807f07241c3402980ae1bfc01485531ac2123cace8cad0d3e071c14b83bf23d2063405580dd044a161403a80d88027031c05c87e326e61da4063805705ce02e486587e326e6325400980c1010624344a6897b12c6247c29c84890a0a41e2009cc9500ae00a437f801313b609fc01f82e90d9a040466a401381721bfc02b827f299e170c01f82e90d8e1b3418c8101002651fa01fc7e3007e147406e81cb119d0366317861506863352009d4cf0b4e185431680130c5d031e308862d26424c5c34b80d90c22567c02b86ff05b600a4220950f058a0efc20f82750ac9024613d822a80bb165c181404d9716013418181dd0dfe278c1e78c2d07220f4c39682cf0b724dac2fc404d927a10aa011c05d00ae0c0c10f80031716008c5fb80c7264237144b281c50c22431c048804c818f081c53789df22da2d1c08690f507223b1c18a817f05da0e1a02ec00314de081c02e831b1f56049ca768ae880bb015c6188b8b0606077400182250436081c537893d1f5652145748b47060a04d416f402380ae000c1568303127a079c10f820714de569c13f8bc10466008c28d805d038a04340c480c680bb017427d8b8b13be01344b2810d1fae334c229906c809b08e4361804c80471b34123824508a1002600480228213002410a40e580121faa008c0090021035e004873c81ab002439b40cd8a121afc6f7867f040e0332049d25d016d011605b80d7008a024c9508c3e812702dc06b80450126016c86580d51871038e61993d7172503564a6800314f609fc06a8af313aa038600689e681ab042412182e909ed024e04990cb1799024e02b8003012604648658a7b1866279c5c9821d1822569c0678bfa809f0bc402740cf81364c2a049d2a11299011602280cf0126000c5a58a7922da081c11580e48127024c17340cf819e0382022c04501aa038602d80e501c20b9a06ac045019f033c13e86ef08220cb2067d5a70006015c5248bc5270e02e45db404580060034022827d1492016c115820701aa09da022c0e3045601141da80cf25650116173804501c6040e1158207000629e4079cfab15e1038e07180e5a0c630da071c04505cd035e00680b725420c945c989e70c8e279c069c9e31865033e3808305076a5384067811d070d033e7f282c70dd235f408f80a6817f081c11540b7819e02dc05f8c3b1a5a02740ac8af4817f003405f89e8819f432c62040b7800629f205ad34f09490246236825a81130b1c338955e810f13ac0694081801241c418d91fd07b2010c36c81ef05ea4b8c2c8840080ab1a5c02a407f94c2026c4ca4063a8762952004c06302f2018c0049277001204dc03f838b1ea61fb2004c06300120204831887e81030024443808900c6015c43b808107220b6c4498e551b92)))) (q (q (ReplayFast.packedGroup 6 0x5fc8b980aa8173385c8b640b7988e02dc004854b0ade00344fc8e07180a026c0939309174102de22180b7160a152c3b0856f24622a3205bc54b060a552caa7815726b646fc0b140b3824e04bc7ad8c228157000c54640a79742029c4f1800d13f1029e0018a8d188e49746e08c23072246ac4fc80a3a6460e2c5ad40a1803e44245ad405d801201b402b80a100ba43ca050c06d013f0b9cacf89db01d501b6831806c81270ddc092406d80b601b4004800314263b0c0938653262101b6004800300b6284c3128ae280ab19440044045872203b201bc5070ca21b02018c031006e432c022806d013e2bcc17791fd182230fc02a942b0125027e0228037219630fc4a4806d00aa027c38c80a117f618fcacd80a3182204bc9c691fd23a208b4aaa83ef00860fcc36b86d3040e30e406b8379232e30f40a48ffb052a40a415886bf2311028e865803700aa027c0368045014218fc5a68c3f17f6028c61c80a7187a0e2c4f382d502ee37ba053d0cb006e028c61c8055013e01b402280a10c7e2d345fd8c3f0d060e2c4f393ef0d7e1a5428380088147432c01b805500da011461f815f01c1028601b90cb129a02840a385748143027c0228037219630fc03680550c7e2d340508c3902be0392050c037219601b460891d1040e4e341f78031037603a4319409f806e432c4a68031085602da036c003006e432c53d4045806e000c8658a7b0062015c01b90cb187225340228147036a3044097907107de0ff42498008808b432c02a8045016e00c402b8037187200845794045806e4a84579803100ae00dc9508c390e3201144ea89e70ece0db45fd402b805615d202ac227006f05e402a80bb006e056455a40378176015401b806d013e2b7c05f91d0813f00dc00a942b016d01b601880bb00ae040a02ac037002a02dc018800320c629d402b950914f100de831800300621bbc01b8a7500ae02ac53c4037819a02e400e820701be02e400e82070062015c07980a304ed00ae1c580f7095e03440154035a40e0072018d0cb013e00c45c78b9305ce00d48318b90806b000c51b93870182031c1d580d88063000c0188c3302ca0334115820702f23eac57640318006027c02a806d14f62d3405080310c2200d4608812f1e7a2bcc15d8037001218b480a80a701e900de608894d035a079c5fd4035813e028401880c70c2201b402a8b4d21ea4d6c4e74031813e028403681dd00aa2d344a6800314f60e2c4f383cf01c6047c093812f13b63044a678037002653245fd89cf079600c4763817f006902860368c3901c201b402a8b4d0142000c4de8a7a8143000c53d8c1107164f944f3406d819a0b9c0598055013e031c05b806d270e2cfc1d58dc9001101b604f82e7018e02dc308806d075600242cb909907162f4c04f935b014101b604f82e70166031c9c3817926b243d201bc38b010a106c01b813900d902ce173800303ba027c0bc80bb141e031c93d80b680ab000c04f80b314f6077417380cd06d20154a4280b6816755d48b680b301b630e410780e081b7027c31f80b7018e30f430786ff009e04644f340b3803a033405984d1002a03660048dc9016d03360bc80bb80b6418c57740b3a67a3d5a04fc1372196000c059809f15e230fc05d80f0813f000c04f8a3717262ad45c7938700b60c4c06c409f819a027c1cf80db21ea30ca06dc00300b64e6c0ac8164813f2bb44f1809e819b01140668aed15e607743c340cd808a036c066805b187230cc32b850d0d820b54072c38b13cd036e001875f14f5034e32d870a819b02dc06683130029033661981dd0716249c4f340bb82b2016a059c179016602ec1c5910113cd02ee88080d3172502ce0bc9101187d02ae38580a38cb6028a050c05710e22bb44cf8ad30142165c10e80088143028494480a381b60022050c505250a0d1c944409f8716267a04ac4d10a4a405420886110d1d0126380817b076a4d9c12e86fd2566149c34e86b7060a012428d81eb261e027c26384090dfa0c141b8935b063a080c018407780ee0022015c619005600641378141071d016e831805b012a020400192d914750256a1080031475016e378805b012a1c2c00a86531c0e002204ac00d00b600741038fab0289016e02d9063012a016c37880a120c61bc4385813d0992000c7038c4902462a3a050c7050141025600e820700063eac547408d80062a3a02dc17120c64cb4329800900b60074103927b00063eac4cb405b9c0e000c9cd816525b20c0a019c00314250086379860b1a224cbc79e839f1dae0f3c37c81110d261a440724009a19600241738021011a0022010c00902f2000c30e80090042031c086803302b204644c440338012000c30e8021018e043402b803302b20024837909880671874063810d0c2208ac103862d17a60fbc0ac866b148900860018009004200cc37880fd0e1500ce30e810d005f497400a4021805e09f40108ac50066278c4cd4033857a0022010c02f001209f400180210456087c01980b3131100ce004800302b205940668a448043002400180bb0de20084386402f8012000c5588159146100860ac906e8013028c010800902de2fb2004c00917ca016c0c5802080132ddc004827d005e2f5c4f18212805f008417891fd1782197c02d8317024e00dc5da81170ade0aac5e64021966a10bc5bb800904fa) (q (ReplayFast.packedGroup 6 0x1960178f3d007100de0f992a1001e015c00f80af00124e040078003022e466c018867f001a0e5c1e880d7041e0362015c3b90dfe01d200dc43d2661003e00680c7012a003c05b801b003e057c14c401b8056034c04a80c7001e02dc16a801b006e18c41038486806f00ac0698095018e003c05b82d5006e0022015c0030036003c05b8095018e02f40af81ed003d003e0638095018202ac0ee800f005602e487a927b00ca0e4407680ac8183006c02b801f137a0a6200dc003017a006c04a800f0056031c31f811e8037030400180bd00364e349f2820707de18d400f40b9801e031c0158399079a000c05c80bc8247077405d411f87160192000c0012b05007e000801e8167000405940238002008a08dc00102690136000804c80ff000403f4073800201ca01dc001007500b6000802c821700040854071800201c208cc0010571044e000947282230004a16410d800206aa084c0012561040e000818280f7000403d40fd8002250a07dc001029103de00088f481eb000448f40f380022132078c001108d03be000888e81d7000440540e98002258a072c0011279038e000897e81c3000446f40df80022e9a06dc00115b5036600089d281af000453040d380023022068c0011481033e0008a2c819b000450c40cb800229ba063c001174903060008c28816f000462f40ad80022c2a055c001189502a60008aba814f000457440a38002277a050c0011405027e00089f0813b00044df4095800227fa048c00114090236000880e81130004627407d80022bf203cc001175101de0008c6280db0004629406980022c42033c001186101960008b5e80c7000459e405f800226ca02ec0011559016e0008b468097000445a404980022a6a01cc001135100d60008b0c805f00044ca402b8002318200ec0011859006e00091d11851003e000800f174900563268008801f0034000800f18be006c62589e313fd003e000801b1896003c00a83b50e0225eca139367026209741c589ff0116007c04480491812161427b809b00120fec054401b802a50bc00740158002000c05e8b0b002a4b64614401580022c2c92e8c4b001a000400180bd13fe0054000801b13fd005600082ef2802007a007c00116be003c0008015003600344ff401b8002077400180bd0176278c0e1801318bd00560008003017a2d7c178801f001a50044ff400f989649740008003017a4c8c61440078002280c4ff868314090006000800702f2006a003c09f0001001618286e880030034003800102b20012000c0070056032c1038005003a4254015809d000e032c103899d001e0fbc00a80010c221c1487481d500690076003801d005700ac003401d800a032c10391d0802b001c00a801c805702440024015800e005486383ef271a001200ec22b040e07440024015800a005400e800702f208ac9cf8aea803b019c003861100ae0074015800904560754863820707de00bc4ce803580722b42017c0070456081c06f800480571bb40bc80d315cd007600286ed00bd001e00a9063000e27646128b85003a01b4571839f005602b48d58c208057001c8318b85002a309400e8ae3073e1444181401da0c6001c00a813f1849001e00e80071c9500760978004800f00140978005006a16540048593000a418c003802b19fe3552003c5950012001429193db20e1001600280070006418c02d813f1425001615e8005027e001a002c00300960594002801d040e01743088007218e0fbc9af802e8097001c02b86ed00060192002c05d000e0054001804b03aa01dc002405d80ce001e1738007002a05e402e4007802a418c046800314e2018c2c9819d057a001c50d80570de2019693a800480bb000c9c2405380fa046c06e404b812a0172023cd13006101162d78030806739c4018402f94ae00e44c5402b82f200cc01781d30066078c0f2906300b6220455c82e700da00ac4d1804504ce19a2022c927160500ae831805b03a62ae401583ce8067011400dc06d001a381c00e854b082e08bc103906300660c44114801b03f207dc789805b00da381c5838067063619ec0938f5b02d500ce831805b00650116831805b15c62bdc9c3803280570e2c3a8402585ee012a00fcba1015600940e9801f0056308c02284af016500960158c23025e0094032401f8056308c097800d13f2311c00f80ba8057019405b804718ba00ac03c8b0480573374006804700a6019462e8361060a00ac03480ef07220ecc1e78c9303fe074c6b74045808e317400689f900ca3164a158045235500ae0238c5d00a601941888971005615d462c942b028e2c12032cb5b008e18fc62e40478142007c0518047180a311c5d08003151a029c006878913f2019405d85f12745029e0508c471742029c0b68c588147000c5468c230146000c5468047180a02846238ba1019e27e2059d38d07de124c03d40a192e210aa023c971085602840598e070286011c86b8efa8167308c00f8003151a03e477640a180062a345d08c47003e02cc611812f017627e41c580a0817712ec98440b3803e000c5468ba1001a3b0c4fc8127055d02860188003151a2d6c00f80a10226049c7618c2280a7317402980bb00062a340598f3d03522c12012c1a50976009205dc0bb073e01160228b04817f0e4407740bba1ea311a029c05316b631744d58c47295a) (ReplayFast.packedGroup 6 0xac27980fb0592040c8358d270012420a012d0cb001e001409b877f081a04e40b0813b00b2045409380170a96009c18591e907163c4c2c0858324f200cc025803f0082009406b40418912026c6e18c75001236e201fd0cb012252ac06c40278efe1034865854b0bae145407a803f09120be4006808c802f325400b800b000a432c00182fd004e432c006801f000a1dfc76183ef024e4ee4032402780920344020940b0025008e657801e802f32542a5856d07de432c00f860b0c4e00341f790cb003e000c9838110800b01bc64a80032202001476181330efe55441ee8139001a005c1f7802300d6003c00f8027003e1dfc30583ef0a9654ec3118083008d0016022877f003e0fbc2a580050c1201bc0dc8622808b01bc00b87030a9600340498351091a33fa00bc00d003e3b0c2a5800b00de1dfca9d83ef080a005caa585b9008a4ee40468047828e1132022c0f3009201ac6fc800e808303341cf80d0807b37bc00f403b80aa1af2018c0390136036a016c12f0091009e3068627252e013c0884015802a007a002c7030009004e013801303a61802009c013005a064a009c00d006201fc06b8027005e03c400580570092007c01d81a1034a0f3c0bf810f072206cc1cc839f0742033c0668dcf07a6096416782d327524754020820b00264e8c23f8e8b008d00ee006802700ae007c018807f01ae074c9f5801303d212f2018c0270062064c9ef81d3072a0f4a018c027001a00bc01d80310cfe501c397403b801a00bc01380490d0e00c635f84fb1c36249a016c00d124e00ba013c165004e033c018803d21be049c02881c10016012401685bd249a169416180ca805b00ec0168044807700ec04c405182ca00344f1802e807b0594006802f1d8e035a018c17f007a00b4018403d801a00bc0b281dd007a249c0c9403d83ba002c02493192185009e0b281dd001a00bc01394850091009e1b4816503ba002c013819301ae53d416a803d06d63b1a004c4550011013e32b80088097166c25440318b6200c201fc5b5006100ee24e8030806f172c018402d8aa600c2015c4e70169009e013802b0a2e00c2015c19302ca00ac0048651268e0342015c027005607540ca402b804e00ac0ea801e8057381c06580cf004e064c0b28ff325ae084410583f7005615840f0402b9c0e032c2a280cf0b36197c25680f1245200b43a6812b1a4216ec3dc8010804f064c00786810502044ca0f800e800300ec0008164804b3cf406d401983ba0272009c3fb0011002e00580192202002c00c8037003e003401280270d6e004c01582430209004e0058019040a003c01b801f001a004c0188025004e1adc3b38097001219fc121852a806f002c01b402780160064045800b00324404172800b00320094013402b80060364031925301ad009e3f182430b09004e00580190e021e0c009840f004e031401b8585005500de04580188057002c00c8013081e009c06286b7020a0034247800b00321c04001801303b600ac2078027018a0e143c186b70e4e38f425292af06960cf4061402b8016004c00c8701081e0472013c7010f061adc02940258006008e00f808d0096494c07940138016006404580130016006438080a50d6e56741218d61091e1b0c28d851f00ea04048808343003e046c03d81508027002c00c87010f061b346b080130bc61612009c00b00321c043c186cd1ac2063c9b3400b8026002c83a40138dfe008c0058003284e009437295850d9a004c12582470e2618bc02d833901fd004e01b800b2b0a1b340098349030d004e00586cd05d2008c01286e701620c341858003004e1c4c129801302e6073403a804f00b5004e001805100263b9a013c00b00061b3417480250dca509c011833b2196016c02e40258056002c6e2802704f2008c00195850d9a0094388805a804b0ba42c28025077200fa015c00b1b8a009c13c942700461b34174804f004a00ac0438386804f002c3668027284e0ba402ec51d004b1ca439683b90a4d008e0058dc50e021bf41da93690262097416c400b8046002c380808b0dfa0ed4182838526d21e7c12e848f0049002e1c58023015a1bfca1382370616002c1dc82eb0f3d002e11b8027023a1b0c04a86a7086201d428d90cb0015008e19c80230dfe509a011c05d0716008a02ec965078a041c2bd4023a196008a012c1910e8e04848774023800600dc055805d0a3e0024007805f020e02bc009802504a241bc01192d9011643a2057c01f0c9a07c202fc05d0a3600dc28f805e815700dc02e851b0a3e040402fc52728ba480a02ec38b0dfa000c02790cb00b7007c04680f313aa03ba027c0032196004c07980ef25b20392014c0f31f5603ba012d0cb005100668658019040a003a00cc00d00b6009400f801905e2013ca008038809f016c00c8003001a00dc358805f0216027404f86f705e201948b695632466077c0eb8337211e0984a9187968033000c0068018804b016c006860f0cbe000c37f804f019a00bc0898024809f004c307800305e2013c37b805f00ba00a202fc6ff0295013e37f804f0071017605180650abe1b6a02dc00d0006033c02e805f05de02ac00f801300521ea402d40ad8862257c36e8619046d02ae4ea805c80330334067802f19d20342005c0190d9a3ff400f860b0a660024326800b20ca036204ac9db0d09))) (q (ReplayFast.packedGroup 5 0x48c01c40098002002c0018311000a0bbc004810d01ee005c1cf9401003e4e7c6f79221001d002679e8002800300040038035000a000c0848f3c800f0c140008003062200140038127021a0464a76800b028e0d8474e8017072248840078011003e00541874007860a001c04e83610012027c11f8e9c8013001400180010e06001c1b080a301420234182805702ae1ccc05981530f2a08d40db80c901b9001e00383050002000c004801300ae008a009c00501c6007403b93e5003e0c14381815706c21e54794818507620e442e8922100364cc4233800e8013055c1b08f290722051c004815706c23ca41c88147000a004c007812301024f94008801e8027488487a807880231844acf81d880130014036830301d248849f2800f003e18440ec40078002000c005942f0142037c04480fd0175000600083df000e000418280030622002400880030636001c00980028023001c00083050d62000c188800f001203ec18d83170da60aa41438259050600441c89029079a01e2008cdcf02fe068a004c00501ee055c1b0948f2355001e00280a30002000c003942f013e006407c8001076a0c146e7936925663f941b080e6800f0014001810d014603ac1888091000e01c418b831b20e60fbc02186d705e60bd41038379003e18841fb80110f6a4b2c1eb8cd0800300240008039012250ac04e40018012000c18880050002005c79e8068800300140018311004a00040148073015200ac01380311c22068c12c817f062e46ac17693d88057001405393e5003d009e05482d5004d00a61888005285603dc79e402783761a1c01d4025804e0c4479e89e301ed00260018025001200e403e802793c602a2004c003000a002400182ef000a47f402640259b820e440128039235602a2012cdc10722001401291ab00110096070842a8027081c107803c800f1ac40038012802f00b40334013801e000c00280a3021a03ac1b491fd20e20c6ca0f82f305ea010c94183d9013a03543c79189035e0ac41e64009821a3cf2001c003005e034400980090016174c0c989e302c9002600280d1002616e4065802f00924b1c06683050012064c4f182d52356249c0b28391006e43f40bf819900c2373a004c005002616e4065800903a607740b28057006e007c25790fd0a8a035c0cb92f2801302fc1e74005800a005c86580150efe0fbc865800525ae007a002cec30efe103486581330276002410380050052170a004c009002e1912004cdef0272016408a90cb001e002430a8569011e009a004c1370efe10340aa813902c204ec02c8115002e432c2a58025011e13b41a28f130b02160c3dd8085094a) (q (ReplayFast.packedGroup 1 0x240078057003e002c008809127ca019a008c2ef0622008404e80f724bd003e02b801f000a00e49f280a6801300140018311000e0024039807d0152) (ReplayFast.packedGroup 0 0x865800d026e001400180070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37594 : (runProg 6 (evenMask 217) (s37594,get4 s37594 0) p37594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3910 := (m.poolC true [25] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h51 h54 h58 h61 h64 h76 h78 h84 h94 h96 h107 h108 h115 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37594 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4216,(R (R Z7739 u28 28) u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z5309,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,Z5739,Z1735,Z1735⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7107,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4348,(R (R Z7844 u108 108) u116 116),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1076,Z5399,Z1076,Z1076⟩,⟨Z1873,(R Z6744 u108 108),Z1873,Z1873⟩,⟨(R u51 Z2826 51),(R Z7287 u108 108),(R u51 Z2826 51),(R u51 Z2826 51)⟩⟩,⟨⟨(R u71 Z367 71),Z4492,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1270 121),Z5495,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2036,(R Z6852 u108 108),Z2036,Z2036⟩,⟨(R u121 Z3057 121),(R Z7444 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u14 Z602 14),Z4728,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u94 Z1481 94),(R Z5609 u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u107 Z2234 107),(R Z6957 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3498,Z7618,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4266,(R (R (R Z7764 u28 28) u108 108) u116 116),(R u65 Z26 65)⟩,⟨(R u84 Z904 84),Z5330,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1758,Z5776,Z1758,Z1758⟩,⟨Z2576,Z7158,Z2576,Z2576⟩⟩,⟨⟨Z289,Z4382,Z289,Z289⟩,⟨(R u94 Z1119 94),Z5421,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1914,Z6772,Z1914,Z1914⟩,⟨Z2865,Z7332,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z430 65),Z4552,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u94 Z1325 94),(R Z5518 u96 96),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2064,Z6873,Z2064,Z2064⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7472 u116 116),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u30 30) u46 46) u142 142),Z5215,(R (R (R (R u14 Z676 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z676 14) u30 30) u46 46) u142 142)⟩,⟨Z1562,(R Z5641 u96 96),Z1562,Z1562⟩,⟨Z2313,(R Z6992 u28 28),Z2313,Z2313⟩,⟨Z3609,(R Z7646 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4302,(R Z7785 u116 116),(R u1 Z43 1)⟩,⟨(R u84 Z1002 84),(R Z5350 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1814 u115 115),Z5837,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R (R u51 Z2634 51) u179 179),Z7196,(R (R u51 Z2634 51) u179 179),(R (R u51 Z2634 51) u179 179)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4428 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z5444,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1954,(R Z6802 u108 108),Z1954,Z1954⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7363,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z493,Z4624,Z493,Z493⟩,⟨Z1370,Z5544,Z1370,Z1370⟩,⟨Z2082,Z6893,Z2082,Z2082⟩,⟨Z3327,(R Z7520 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z739 71),(R Z5246 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1601 u96 96),Z5670,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2415,Z7022,Z2415,Z2415⟩,⟨Z3694,Z7677,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4322,(R Z7819 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1038,Z5371,Z1038,Z1038⟩,⟨Z1833,Z5871,Z1833,Z1833⟩,⟨Z2735,Z7258,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),(R Z4466 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1215 84),Z5466,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1995 7),Z6826,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R (R Z7393 u108 108) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4667,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5583,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2151,Z6923,Z2151,Z2151⟩,⟨Z3390,(R Z7568 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z783 u12 12),Z5276,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1694 65),Z5697,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2441,Z7062,Z2441,Z2441⟩,⟨Z3866,Z7712,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4244,(R Z7749 u28 28),(R u1 Z12 1)⟩,⟨Z869,(R Z5314 u96 96),Z869,Z869⟩,⟨Z1743,Z5748,Z1743,Z1743⟩,⟨Z2507,(R Z7124 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4360,(R (R Z7851 u108 108) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5404,Z1088,Z1088⟩,⟨Z1879,Z6753,Z1879,Z1879⟩,⟨(R u51 Z2831 51),(R Z7297 u28 28),(R u51 Z2831 51),(R u51 Z2831 51)⟩⟩,⟨⟨Z386,Z4505,Z386,Z386⟩,⟨(R u121 Z1277 121),Z5503,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2044,(R Z6859 u108 108),Z2044,Z2044⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7450 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z637,Z5196,Z637,Z637⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5614 u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6971,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3505,(R Z7623 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4276,Z7770,(R u65 Z30 65)⟩,⟨Z915,Z5336,Z915,Z915⟩,⟨Z1762,Z5784,Z1762,Z1762⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7162,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z297 u78 78),Z4396,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1135 7),Z5427,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1922,Z6779,Z1922,Z1922⟩,⟨(R Z2874 u115 115),(R Z7339 u108 108),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u14 Z446 14),Z4564,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R Z1338 u122 122),Z5522,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2070,(R Z6878 u108 108),Z2070,Z2070⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7477 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z5220,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1574,(R Z5652 u96 96),Z1574,Z1574⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6999 u28 28) u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3632,Z7652,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4306,(R Z7789 u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),Z5355,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1821,Z5842,Z1821,Z1821⟩,⟨(R u51 Z2667 51),Z7220,(R u51 Z2667 51),(R u51 Z2667 51)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4432 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z5450,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1973 u118 118),Z6809,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7370,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4641,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1376,Z5550,Z1376,Z1376⟩,⟨(R Z2105 u43 43),(R Z6897 u108 108),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3355,(R (R Z7529 u28 28) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z746 71),Z5256,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1605,Z5683,Z1605,Z1605⟩,⟨(R Z2427 u43 43),Z7026,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3725,(R Z7684 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z141,Z4330,(R Z7825 u116 116),Z141⟩,⟨Z1047,Z5376,Z1047,Z1047⟩,⟨Z1837,Z6716,Z1837,Z1837⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7263 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z339 7),Z4471,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1227 84),Z5471,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2010 71),Z6833,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7405,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z580 76),Z4681,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1447,(R Z5587 u96 96),Z1447,Z1447⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6928 u108 108),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3427,(R Z7584 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z811,Z5291,Z811,Z811⟩,⟨(R u65 Z1701 65),Z5705,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2451,(R Z7072 u28 28),Z2451,Z2451⟩,⟨Z4192,Z7718,Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4252,(R Z7754 u28 28),(R u1 Z18 1)⟩,⟨Z883,Z5320,Z883,Z883⟩,⟨Z1750,Z5766,Z1750,Z1750⟩,⟨(R u121 Z2538 121),Z7139,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4366,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5412,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1894,(R Z6762 u116 116),Z1894,Z1894⟩,⟨(R u51 Z2842 51),(R Z7303 u108 108),(R u51 Z2842 51),(R u51 Z2842 51)⟩⟩,⟨⟨(R u1 Z396 1),Z4512,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1288,Z5508,Z1288,Z1288⟩,⟨Z2053,(R Z6865 u108 108),Z2053,Z2053⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z7457 u108 108),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z647 u78 78),Z5204,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1553,(R Z5626 u96 96),Z1553,Z1553⟩,⟨Z2253,Z6976,Z2253,Z2253⟩,⟨Z3524,(R Z7633 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4287,Z7775,(R u65 Z34 65)⟩,⟨(R u84 Z944 84),(R Z5340 u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1766,Z5788,Z1766,Z1766⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7169 u108 108),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z4414,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R Z5431 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1928,Z6787,Z1928,Z1928⟩,⟨Z2878,(R Z7349 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z469 76),Z4577,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1359,Z5528,Z1359,Z1359⟩,⟨Z2074,Z6885,Z2074,Z2074⟩,⟨(R Z3263 u125 125),(R Z7502 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z716 7),Z5232,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,Z5657,Z1590,Z1590⟩,⟨(R (R Z2344 u110 110) u125 125),Z7003,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3645,Z7659,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4312,(R Z7796 u116 116),(R u65 Z69 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5360,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1825,Z5851,Z1825,Z1825⟩,⟨(R u51 Z2672 51),(R Z7234 u108 108),(R u51 Z2672 51),(R u51 Z2672 51)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4446 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1184,Z5454,Z1184,Z1184⟩,⟨Z1977,(R Z6816 u116 116),Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R Z7379 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4648,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1388,Z5568,Z1388,Z1388⟩,⟨(R u121 Z2119 121),Z6901,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,(R Z7537 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z754,Z5265,Z754,Z754⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5687,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2432 107),(R Z7033 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3754,(R Z7692 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4340,(R Z7829 u108 108),(R (R Z165 u12 12) u20 20)⟩,⟨Z1060,Z5381,Z1060,Z1060⟩,⟨Z1851,Z6720,Z1851,Z1851⟩,⟨Z2761,Z7275,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z343 7),Z4475,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),Z5485,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2018 71),(R Z6841 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R Z7419 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4688,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5592 u96 96),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6937,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3443,(R Z7591 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z823 1),Z5296,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1713,Z5711,Z1713,Z1713⟩,⟨Z2463,(R Z7078 u108 108),Z2463,Z2463⟩,⟨Z4200,(R Z7727 u108 108),Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4260,(R Z7758 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z892 84),Z5325,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1754,Z5771,Z1754,Z1754⟩,⟨(R u121 Z2551 121),(R Z7148 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4372 u96 96),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u94 Z1110 94),Z5416,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1902,Z6767,Z1902,Z1902⟩,⟨Z2854,Z7323,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z421 65),Z4532,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5513 u96 96),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2058,Z6869,Z2058,Z2058⟩,⟨Z3211,(R Z7464 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u14 Z654 14),(R Z5209 u96 96),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1557,(R Z5636 u96 96),Z1557,Z1557⟩,⟨(R (R Z2264 u12 12) u43 43),Z6986,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3548,(R Z7641 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4292,(R Z7780 u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z997 84),(R Z5345 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1792,Z5826,Z1792,Z1792⟩,⟨(R u51 Z2619 51),Z7182,(R u51 Z2619 51),(R u51 Z2619 51)⟩⟩,⟨⟨(R u7 Z314 7),Z4420,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R Z5437 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6794,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2897,(R Z7357 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u76 Z481 76),Z4582,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5536,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2078,Z6889,Z2078,Z2078⟩,⟨Z3322,(R Z7508 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z723 7),(R Z5237 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1595,Z5665,Z1595,Z1595⟩,⟨Z2401,Z7016,Z2401,Z2401⟩,⟨Z3670,(R Z7671 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4316,(R Z7808 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z5366,Z1023,Z1023⟩,⟨Z1829,Z5860,Z1829,Z1829⟩,⟨Z2680,Z7247,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z331 71),(R Z4458 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1205 u20 20),Z5461,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1987 7),Z6820,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R Z7386 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u107 Z532 107),Z4660,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1392,Z5574,Z1392,Z1392⟩,⟨(R u121 Z2126 121),Z6917,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,(R Z7553 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u14 Z772 14),Z5271,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R u1 Z1666 1),Z5692,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2437,Z7056,Z2437,Z2437⟩,⟨Z3818,(R Z7696 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4344,(R Z7835 u116 116),(R u76 Z182 76)⟩,⟨Z1072,Z5394,Z1072,Z1072⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6729 u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7279 u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4488,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1253 57),Z5490,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2023 71),(R (R Z6846 u28 28) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3045 121),(R Z7434 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4712,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u94 Z1475 94),(R Z5597 u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u107 Z2228 107),(R Z6949 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3471,Z7606,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z847 65),Z5301,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1723,Z5716,Z1723,Z1723⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7088,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z4206,(R Z7733 u28 28),Z4206,Z4206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4224,(R Z7740 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z5310,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1738,Z5740,Z1738,Z1738⟩,⟨(R (R Z2504 u110 110) u128 128),Z7112,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z194,Z4356,(R Z7845 u108 108),Z194⟩,⟨Z1077,Z5400,Z1077,Z1077⟩,⟨Z1874,(R Z6746 u116 116),Z1874,Z1874⟩,⟨Z2827,(R (R Z7288 u108 108) u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z368 71),Z4500,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1271 121),Z5496,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2038,Z6856,Z2038,Z2038⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7446 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u14 Z603 14),Z4730,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1485,(R Z5610 u96 96),Z1485,Z1485⟩,⟨(R u107 Z2235 107),Z6964,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3500,(R Z7619 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4267,(R (R Z7766 u28 28) u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z905 84),Z5332,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1759,Z5777,Z1759,Z1759⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7159 u108 108),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z294 u78 78),Z4384,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1125 u118 118),Z5423,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1919,Z6773,Z1919,Z1919⟩,⟨Z2866,(R Z7333 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z431 65),Z4558,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u94 Z1326 94),(R Z5519 u96 96),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2067,(R Z6874 u108 108),Z2067,Z2067⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7474,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R (R u14 Z677 14) u30 30) u46 46) u142 142),Z5216,(R (R (R (R u14 Z677 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z677 14) u30 30) u46 46) u142 142)⟩,⟨Z1563,(R Z5642 u96 96),Z1563,Z1563⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6994 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3610,(R (R Z7648 u28 28) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4303,Z7786,(R u1 Z45 1)⟩,⟨(R u84 Z1004 84),(R Z5351 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1818,Z5839,Z1818,Z1818⟩,⟨(R (R u51 Z2635 51) u179 179),(R Z7198 u108 108),(R (R u51 Z2635 51) u179 179),(R (R u51 Z2635 51) u179 179)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4429 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z5446,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1957,Z6806,Z1957,Z1957⟩,⟨Z2914,Z7364,Z2914,Z2914⟩⟩,⟨⟨(R Z514 u12 12),Z4628,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1372,Z5545,Z1372,Z1372⟩,⟨Z2083,Z6894,Z2083,Z2083⟩,⟨Z3351,Z7521,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z740 71),Z5248,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1602 u96 96),Z5671,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2417,(R Z7023 u108 108),Z2417,Z2417⟩,⟨Z3696,(R Z7678 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4323,(R Z7821 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,Z5372,Z1041,Z1041⟩,⟨Z1834,Z5872,Z1834,Z1834⟩,⟨Z2738,Z7259,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z336 7),(R Z4467 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1220 84),Z5467,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1996 7),Z6828,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),(R Z7394 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4668,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5584,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6924,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3422,Z7570,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z791 76),Z5288,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1695 65),Z5702,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2443,(R Z7064 u108 108),Z2443,Z2443⟩,⟨Z3868,(R Z7714 u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4245,(R (R Z7750 u28 28) u108 108),(R u1 Z13 1)⟩,⟨Z871,Z5315,Z871,Z871⟩,⟨Z1744,Z5750,Z1744,Z1744⟩,⟨(R u57 (R u51 Z2509 51) 57),(R Z7128 u28 28),(R u57 (R u51 Z2509 51) 57),(R u57 (R u51 Z2509 51) 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4361,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5405,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1885,Z6757,Z1885,Z1885⟩,⟨Z2833,Z7298,Z2833,Z2833⟩⟩,⟨⟨Z387,Z4506,Z387,Z387⟩,⟨(R u121 Z1279 121),Z5504,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2045,(R Z6861 u116 116),Z2045,Z2045⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7454,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z641,Z5198,Z641,Z641⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5615 u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6972 u28 28),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3517,(R Z7627 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4284,Z7771,(R u65 Z31 65)⟩,⟨Z917,Z5337,Z917,Z917⟩,⟨Z1763,Z5785,Z1763,Z1763⟩,⟨Z2596,(R Z7163 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R Z298 u78 78),Z4400,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1137 7),Z5428,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1923,Z6782,Z1923,Z1923⟩,⟨Z2875,(R Z7343 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u14 Z447 14),Z4566,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1341,Z5524,Z1341,Z1341⟩,⟨Z2071,(R (R Z6879 u108 108) u116 116),Z2071,Z2071⟩,⟨(R (R Z3259 u125 125) u128 128),Z7478,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z5221,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1577,Z5653,Z1577,Z1577⟩,⟨Z2332,(R Z7000 u28 28),Z2332,Z2332⟩,⟨Z3633,Z7654,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4307,(R Z7791 u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z1013 84),Z5356,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1822,Z5848,Z1822,Z1822⟩,⟨(R u51 Z2668 51),Z7221,(R u51 Z2668 51),(R u51 Z2668 51)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4440 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z5451,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6811,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7371,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R Z519 u43 43),Z4643,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1378,Z5563,Z1378,Z1378⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6898,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3357,Z7531,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z748 71),Z5257,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,Z5684,Z1614,Z1614⟩,⟨(R u107 Z2428 107),(R Z7027 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3729,(R Z7688 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4331,Z7826,(R (R Z162 u12 12) u20 20)⟩,⟨Z1049,Z5378,Z1049,Z1049⟩,⟨Z1838,Z6717,Z1838,Z1838⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7266,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z340 7),Z4472,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1232 u96 96),Z5472,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u71 Z2012 71),(R Z6835 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,(R Z7407 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z583 76),Z4683,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1461,(R Z5588 u96 96),Z1461,Z1461⟩,⟨Z2171,(R Z6930 u116 116),Z2171,Z2171⟩,⟨Z3428,Z7587,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),Z5292,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z5706,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z7073,Z2454,Z2454⟩,⟨Z4194,(R Z7719 u108 108),Z4194,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4254,(R (R Z7755 u28 28) u108 108),(R u65 Z19 65)⟩,⟨(R Z885 u20 20),Z5321,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1751,Z5767,Z1751,Z1751⟩,⟨(R u121 Z2541 121),(R Z7141 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4367,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,Z5413,Z1103,Z1103⟩,⟨Z1898,Z6764,Z1898,Z1898⟩,⟨(R u51 Z2843 51),(R Z7310 u28 28),(R u51 Z2843 51),(R u51 Z2843 51)⟩⟩,⟨⟨(R u1 Z398 1),Z4516,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,(R Z5509 u96 96),Z1296,Z1296⟩,⟨Z2055,Z6866,Z2055,Z2055⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7458,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z649 u78 78),Z5205,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1554,(R Z5630 u96 96),Z1554,Z1554⟩,⟨Z2254,(R Z6978 u108 108),Z2254,Z2254⟩,⟨Z3545,Z7634,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z4288,Z7776,Z35⟩,⟨(R u84 Z945 84),(R Z5341 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u51 Z1768 51),Z5821,(R u51 Z1768 51),(R u51 Z1768 51)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7178 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z4415,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R Z5433 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1931,(R Z6789 u108 108),Z1931,Z1931⟩,⟨Z2884,Z7352,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z470 76),Z4578,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1362 u28 28) u155 155),Z5529,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨Z2075,Z6886,Z2075,Z2075⟩,⟨Z3317,Z7503,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z719 7),Z5233,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,Z5659,Z1591,Z1591⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7005 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3647,Z7660,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4313,Z7798,(R u65 Z70 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5361,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1826,Z5852,Z1826,Z1826⟩,⟨(R u51 Z2674 51),(R Z7236 u116 116),(R u51 Z2674 51),(R u51 Z2674 51)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4447 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1196,Z5456,Z1196,Z1196⟩,⟨(R u7 Z1981 7),Z6817,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z7383,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4650,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1389,Z5569,Z1389,Z1389⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6910,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3375,Z7540,Z3375,Z3375⟩⟩,⟨⟨Z758,Z5266,Z758,Z758⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5689,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2433 107),Z7047,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3756,(R (R Z7693 u28 28) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4341,(R Z7830 u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨Z1062,Z5390,Z1062,Z1062⟩,⟨(R (R Z1865 u108 108) u116 116),Z6724,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2764,(R Z7276 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z344 7),Z4476,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1244 57),Z5486,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2019 71),(R Z6842 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 (R u51 Z3029 51) 57),Z7427,(R u57 (R u51 Z3029 51) 57),(R u57 (R u51 Z3029 51) 57)⟩⟩,⟨⟨(R u76 Z593 76),Z4690,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5594 u96 96),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6939,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3446,(R (R Z7595 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z840 65),Z5297,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1717,Z5713,Z1717,Z1717⟩,⟨Z2472,Z7081,Z2472,Z2472⟩,⟨(R Z4202 u96 96),(R (R Z7728 u108 108) u116 116),(R Z4202 u96 96),(R Z4202 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4262 u96 96),(R (R Z7759 u28 28) u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),Z5326,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1755,Z5772,Z1755,Z1755⟩,⟨(R Z2556 u115 115),Z7152,(R Z2556 u115 115),(R Z2556 u115 115)⟩⟩,⟨⟨(R u14 Z267 14),Z4374,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u94 Z1113 94),Z5417,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1903,Z6768,Z1903,Z1903⟩,⟨Z2855,Z7325,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z422 65),Z4544,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5514 u96 96),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2059,(R Z6870 u108 108),Z2059,Z2059⟩,⟨Z3231,Z7468,Z3231,Z3231⟩⟩,⟨⟨(R u14 Z657 14),Z5210,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1558,(R Z5637 u96 96),Z1558,Z1558⟩,⟨Z2295,(R Z6988 u108 108),Z2295,Z2295⟩,⟨Z3550,Z7642,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4298,Z7781,(R u1 Z39 1)⟩,⟨(R u84 Z998 84),(R Z5346 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u107 Z1793 107),Z5827,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u51 Z2620 51),(R Z7184 u108 108),(R u51 Z2620 51),(R u51 Z2620 51)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4422 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R Z5441 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6795,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z7358 u28 28) u108 108),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z482 76),Z4583,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1366 u28 28) u155 155),Z5539,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨Z2079,Z6890,Z2079,Z2079⟩,⟨Z3323,(R Z7510 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z725 7),(R Z5240 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1597,Z5666,Z1597,Z1597⟩,⟨Z2403,Z7017,Z2403,Z2403⟩,⟨Z3689,Z7673,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4318 u96 96),(R Z7810 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1027,Z5367,Z1027,Z1027⟩,⟨Z1830,Z5861,Z1830,Z1830⟩,⟨Z2683,(R Z7251 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z332 71),(R Z4460 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u20 20),Z5462,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1990 7),Z6822,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7387,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u107 Z535 107),Z4662,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1393,Z5575,Z1393,Z1393⟩,⟨(R u121 Z2128 121),Z6919,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,(R Z7555 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u14 Z773 14),Z5273,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u1 Z1672 1),Z5694,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2438 107),(R Z7058 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3823,Z7699,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4345,(R Z7837 u108 108),(R u84 Z183 84)⟩,⟨Z1073,Z5395,Z1073,Z1073⟩,⟨(R (R Z1869 u108 108) u116 116),Z6735,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7281 u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4489,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1254 57),Z5491,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2030,Z6848,Z2030,Z2030⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7437,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4716,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u94 Z1476 94),(R Z5598 u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u107 Z2230 107),Z6950,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3472,Z7612,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z849 65),Z5302,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,Z5730,Z1724,Z1724⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7089,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z4208,(R Z7734 u28 28),Z4208,Z4208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4228,(R Z7742 u28 28),(R u1 Z6 1)⟩,⟨Z859,Z5312,Z859,Z859⟩,⟨Z1740,Z5741,Z1740,Z1740⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z7114 u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4358,(R (R Z7849 u108 108) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5401,Z1079,Z1079⟩,⟨Z1876,Z6751,Z1876,Z1876⟩,⟨Z2828,(R Z7289 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z369 71),Z4502,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1274 121),Z5497,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2041,Z6857,Z2041,Z2041⟩,⟨Z3071,(R Z7447 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u14 Z609 14),Z4732,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1487,(R Z5611 u96 96),Z1487,Z1487⟩,⟨(R (R u107 Z2236 107) u108 108),Z6965,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3501,(R Z7621 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4272,(R (R Z7768 u28 28) u116 116),(R u65 Z28 65)⟩,⟨(R u84 Z906 84),Z5333,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1760,Z5778,Z1760,Z1760⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7160,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z295 u78 78),Z4392,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1129,Z5424,Z1129,Z1129⟩,⟨Z1920,(R Z6775 u108 108),Z1920,Z1920⟩,⟨(R Z2872 u115 115),Z7336,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨Z436,Z4560,Z436,Z436⟩,⟨Z1328,(R Z5520 u96 96),Z1328,Z1328⟩,⟨Z2068,(R Z6876 u116 116),Z2068,Z2068⟩,⟨Z3254,(R Z7475 u108 108),Z3254,Z3254⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u30 30) u46 46) u142 142),Z5218,(R (R (R (R u14 Z678 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z678 14) u30 30) u46 46) u142 142)⟩,⟨Z1565,(R Z5648 u96 96),Z1565,Z1565⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6995 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3611,(R (R Z7650 u28 28) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4304,(R Z7787 u108 108),(R u65 Z62 65)⟩,⟨(R u84 Z1007 84),Z5352,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1819,Z5840,Z1819,Z1819⟩,⟨(R (R u51 Z2637 51) u179 179),Z7209,(R (R u51 Z2637 51) u179 179),(R (R u51 Z2637 51) u179 179)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4430 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z5447,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1963,Z6807,Z1963,Z1963⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7366 u108 108),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4636,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1373,Z5548,Z1373,Z1373⟩,⟨(R u57 Z2089 57),Z6895,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,(R Z7522 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z742 71),Z5251,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1603 u96 96),Z5680,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2423 u43 43),Z7024,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3703,(R Z7682 u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4324,Z7822,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z5374,Z1044,Z1044⟩,⟨Z1835,Z6713,Z1835,Z1835⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7261 u108 108),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4468 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1221 84),Z5469,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1997 7),Z6830,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z7397 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4670,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 Z1435 84),Z5585,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6925,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3424,Z7572,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z802 76),Z5289,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1698 65),Z5703,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2444 107),Z7067,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3910,(R Z7716 u116 116),Z3910,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4247,(R (R Z7752 u28 28) u116 116),(R u1 Z14 1)⟩,⟨Z881,Z5317,Z881,Z881⟩,⟨Z1746,Z5761,Z1746,Z1746⟩,⟨(R u57 Z2512 57),(R Z7131 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4362,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5406,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1888,Z6758,Z1888,Z1888⟩,⟨(R u51 Z2836 51),Z7300,(R u51 Z2836 51),(R u51 Z2836 51)⟩⟩,⟨⟨(R u1 Z389 1),Z4508,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5506,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2047,Z6863,Z2047,Z2047⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7455,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z644,Z5201,Z644,Z644⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5616 u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6973,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3519,(R (R Z7628 u108 108) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4285,(R Z7772 u108 108),(R u65 Z32 65)⟩,⟨(R u51 Z935 51),Z5338,(R u51 Z935 51),(R u51 Z935 51)⟩,⟨Z1764,Z5786,Z1764,Z1764⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7167 u108 108),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z302 7),Z4408,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),Z5429,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1924,(R Z6783 u28 28),Z1924,Z1924⟩,⟨(R Z2876 u115 115),Z7344,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u14 Z457 14),Z4568,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1355,Z5525,Z1355,Z1355⟩,⟨Z2072,(R Z6883 u116 116),Z2072,Z2072⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7484 u108 108) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z5222 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1578,Z5655,Z1578,Z1578⟩,⟨Z2336,Z7001,Z2336,Z2336⟩,⟨Z3635,(R Z7656 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4308,(R (R Z7792 u108 108) u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),Z5357,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1823,Z5849,Z1823,Z1823⟩,⟨(R u51 Z2669 51),Z7227,(R u51 Z2669 51),(R u51 Z2669 51)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4442 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z5452,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6812,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7377,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z520 76),Z4644,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1384,Z5564,Z1384,Z1384⟩,⟨(R u121 Z2115 121),(R Z6899 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3359,Z7533,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z749 71),Z5262,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5685,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2429,(R Z7031 u108 108),Z2429,Z2429⟩,⟨Z3750,(R Z7690 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4332,(R Z7827 u108 108),(R Z163 u12 12)⟩,⟨Z1053,Z5379,Z1053,Z1053⟩,⟨Z1845,Z6718,Z1845,Z1845⟩,⟨Z2757,Z7272,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z341 7),Z4473,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,Z5481,Z1235,Z1235⟩,⟨(R u71 Z2013 71),(R Z6837 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),Z7416,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4684,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1464,(R Z5590 u96 96),Z1464,Z1464⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6934,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3430,(R Z7588 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z817 1),Z5294,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z5707,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2459,Z7075,Z2459,Z2459⟩,⟨Z4195,(R Z7721 u116 116),Z4195,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4256,(R Z7756 u28 28),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),Z5323,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1752,Z5768,Z1752,Z1752⟩,⟨(R u121 Z2542 121),(R Z7143 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z247,Z4368,Z247,Z247⟩,⟨(R u94 Z1104 94),Z5414,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1899,Z6765,Z1899,Z1899⟩,⟨Z2849,Z7313,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z415 65),Z4524,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5510 u96 96),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2056,(R Z6867 u116 116),Z2056,Z2056⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7461,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R Z650 u78 78),Z5206,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1555,(R Z5631 u96 96),Z1555,Z1555⟩,⟨Z2256,(R Z6980 u116 116),Z2256,Z2256⟩,⟨Z3546,Z7637,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4290,Z7777,(R u1 Z36 1)⟩,⟨(R u84 Z948 84),(R Z5342 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u51 Z1771 51),Z5824,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7179,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z308 7),Z4416,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R Z5435 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1937,(R Z6791 u116 116),Z1937,Z1937⟩,⟨Z2885,(R Z7353 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z476,Z4579,Z476,Z476⟩,⟨(R (R Z1363 u28 28) u155 155),Z5530,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2076,Z6887,Z2076,Z2076⟩,⟨Z3319,Z7505,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z720 7),Z5234,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1592,Z5661,Z1592,Z1592⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7007 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3651,Z7661,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4314,(R Z7799 u108 108),(R u65 Z71 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5362,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1827,Z5858,Z1827,Z1827⟩,⟨Z2677,Z7242,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z329 71),(R Z4448 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1197,Z5457,Z1197,Z1197⟩,⟨(R u7 Z1984 7),Z6818,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),(R Z7384 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4651,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1390,Z5570,Z1390,Z1390⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6911,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3378,Z7546,Z3378,Z3378⟩⟩,⟨⟨(R u14 Z762 14),Z5267,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1659,Z5690,Z1659,Z1659⟩,⟨(R u107 Z2434 107),(R Z7049 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3757,(R Z7694 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4342,(R Z7832 u116 116),(R u84 Z179 84)⟩,⟨Z1067,Z5391,Z1067,Z1067⟩,⟨(R Z1866 u108 108),Z6725,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7277,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4484,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),Z5487,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2021 71),(R Z6843 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z7428,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4691,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5595 u96 96),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6940,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3447,(R Z7596 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z843 65),Z5299,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1718,Z5714,Z1718,Z1718⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7083,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨(R Z4203 u96 96),(R Z7729 u108 108),(R Z4203 u96 96),(R Z4203 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4263 u96 96),(R (R Z7761 u28 28) u116 116),(R u65 Z24 65)⟩,⟨Z897,(R Z5327 u96 96),Z897,Z897⟩,⟨Z1756,Z5773,Z1756,Z1756⟩,⟨Z2560,(R Z7154 u108 108),Z2560,Z2560⟩⟩,⟨⟨Z270,Z4376,Z270,Z270⟩,⟨Z1114,(R Z5418 u96 96),Z1114,Z1114⟩,⟨Z1905,(R Z6769 u28 28),Z1905,Z1905⟩,⟨Z2859,Z7326,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),Z4547,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u94 Z1319 94),(R Z5515 u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2061,Z6871,Z2061,Z2061⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7469,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u14 Z663 14),Z5212,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1559,(R Z5639 u96 96),Z1559,Z1559⟩,⟨Z2306,(R Z6990 u116 116),Z2306,Z2306⟩,⟨Z3555,(R Z7643 u28 28),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4300,Z7782,(R u1 Z40 1)⟩,⟨(R u84 Z999 84),(R Z5348 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u107 Z1796 107),Z5833,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u51 Z2623 51),Z7185,(R u51 Z2623 51),(R u51 Z2623 51)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4424 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R Z5442 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6799,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7360 u28 28) u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z486,Z4584,Z486,Z486⟩,⟨Z1368,Z5540,Z1368,Z1368⟩,⟨Z2080,(R Z6891 u28 28),Z2080,Z2080⟩,⟨Z3325,Z7513,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z733 71),(R Z5243 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1598,Z5668,Z1598,Z1598⟩,⟨Z2404,(R Z7018 u108 108),Z2404,Z2404⟩,⟨Z3690,(R Z7674 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4319 u96 96),(R Z7812 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1030,Z5369,Z1030,Z1030⟩,⟨Z1831,Z5862,Z1831,Z1831⟩,⟨(R Z2692 u20 20),(R (R Z7253 u28 28) u108 108),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4462 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1209 84),Z5463,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1992 7),Z6823,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z7388 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4664,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u84 Z1422 84),Z5576,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2136,Z6920,Z2136,Z2136⟩,⟨Z3386,(R Z7557 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u14 Z774 14),Z5274,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u65 Z1689 65),Z5695,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2439 107),Z7059,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3824,Z7706,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4346,(R (R Z7838 u108 108) u116 116),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1074,Z5396,Z1074,Z1074⟩,⟨(R (R Z1870 u108 108) u116 116),Z6741,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2771 u125 125),Z7282,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4490,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1256,Z5492,Z1256,Z1256⟩,⟨Z2032,Z6849,Z2032,Z2032⟩,⟨(R u121 Z3048 121),Z7438,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4720,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u94 Z1478 94),(R Z5604 u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u107 Z2232 107),Z6953,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3489,(R Z7614 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z851 65),Z5307,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,Z5734,Z1726,Z1726⟩,⟨Z2489,(R Z7091 u108 108),Z2489,Z2489⟩,⟨Z4210,(R Z7735 u28 28),Z4210,Z4210⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4232,(R Z7748 u28 28),(R u1 Z7 1)⟩,⟨Z864,Z5313,Z864,Z864⟩,⟨Z1741,Z5742,Z1741,Z1741⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z7122,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4359,(R Z7850 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z5402,Z1082,Z1082⟩,⟨Z1877,Z6752,Z1877,Z1877⟩,⟨(R u51 Z2830 51),Z7295,(R u51 Z2830 51),(R u51 Z2830 51)⟩⟩,⟨⟨(R u71 Z370 71),Z4504,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),Z5498,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2042,Z6858,Z2042,Z2042⟩,⟨Z3079,(R (R Z7449 u28 28) u108 108),Z3079,Z3079⟩⟩,⟨⟨Z625,(R Z5195 u96 96),Z625,Z625⟩,⟨(R Z1499 u125 125),(R Z5613 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6967 u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3503,Z7622,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4274,Z7769,(R u65 Z29 65)⟩,⟨Z909,Z5334,Z909,Z909⟩,⟨Z1761,Z5783,Z1761,Z1761⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7161 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z296,Z4394,Z296,Z296⟩,⟨(R u7 Z1132 7),Z5425,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1921,(R Z6777 u116 116),Z1921,Z1921⟩,⟨(R Z2873 u115 115),Z7337,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨Z440,Z4562,Z440,Z440⟩,⟨(R u94 Z1331 94),Z5521,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2069,Z6877,Z2069,Z2069⟩,⟨Z3257,Z7476,Z3257,Z3257⟩⟩,⟨⟨Z705,Z5219,Z705,Z705⟩,⟨Z1566,(R Z5650 u96 96),Z1566,Z1566⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z6997 u28 28) u108 108),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3613,(R Z7651 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4305,Z7788,(R u65 Z63 65)⟩,⟨(R u84 Z1008 84),Z5353,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1820,Z5841,Z1820,Z1820⟩,⟨(R (R u51 Z2639 51) u179 179),(R Z7211 u108 108),(R (R u51 Z2639 51) u179 179),(R (R u51 Z2639 51) u179 179)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4431 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5448,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6808 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7367,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4640,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1375,Z5549,Z1375,Z1375⟩,⟨(R u57 Z2100 57),Z6896,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3353,(R Z7525 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z745 71),Z5252,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1604 u96 96),Z5681,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2426 u43 43),(R Z7025 u116 116),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3706,(R (R Z7683 u108 108) u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4328,(R Z7823 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z5375,Z1046,Z1046⟩,⟨Z1836,Z6715,Z1836,Z1836⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7262,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z338 7),Z4469,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1224,Z5470,Z1224,Z1224⟩,⟨(R u71 Z2007 71),Z6832,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z7404,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z578 76),Z4680,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5586,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6926,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3425,Z7582,Z3425,Z3425⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z5290,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u65 Z1700 65),Z5704,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2446 107),Z7070,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3918,Z7717,Z3918,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4248,(R Z7753 u28 28),(R u1 Z15 1)⟩,⟨Z882,Z5319,Z882,Z882⟩,⟨Z1749,Z5762,Z1749,Z1749⟩,⟨(R u57 (R u51 Z2518 51) 57),(R (R Z7133 u28 28) u108 108),(R u57 (R u51 Z2518 51) 57),(R u57 (R u51 Z2518 51) 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4364,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5407,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1893,(R Z6760 u108 108),Z1893,Z1893⟩,⟨(R u51 Z2837 51),Z7301,(R u51 Z2837 51),(R u51 Z2837 51)⟩⟩,⟨⟨(R u1 Z392 1),Z4510,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1282,Z5507,Z1282,Z1282⟩,⟨Z2052,Z6864,Z2052,Z2052⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7456,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z646 u78 78),Z5202,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R u94 (R Z1547 u78 78) 94) u96 96),(R Z5625 u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96)⟩,⟨(R u107 Z2241 107),Z6975,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3521,(R Z7629 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4286,(R Z7774 u116 116),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z5339,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1765,Z5787,Z1765,Z1765⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z7168 u108 108) u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z4412,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),Z5430,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1925,Z6786,Z1925,Z1925⟩,⟨(R Z2877 u115 115),Z7347,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u14 Z459 14),Z4576,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1358,Z5526,Z1358,Z1358⟩,⟨Z2073,Z6884,Z2073,Z2073⟩,⟨(R (R Z3261 u125 125) u128 128),Z7495,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z5225,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1579,Z5656,Z1579,Z1579⟩,⟨(R (R Z2342 u110 110) u125 125),Z7002,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3642,(R Z7658 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4311,(R Z7793 u108 108),(R u65 Z68 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5359,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1824,Z5850,Z1824,Z1824⟩,⟨(R u51 Z2671 51),Z7232,(R u51 Z2671 51),(R u51 Z2671 51)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4444 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,Z5453,Z1182,Z1182⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6814 u108 108),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2939 57),Z7378,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4646,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1385,Z5566,Z1385,Z1385⟩,⟨(R u121 Z2117 121),Z6900,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,(R Z7535 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z751 71),Z5264,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5686,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2430,(R (R Z7032 u108 108) u116 116),Z2430,Z2430⟩,⟨Z3753,(R Z7691 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4338,(R (R Z7828 u108 108) u116 116),(R Z164 u20 20)⟩,⟨Z1056,Z5380,Z1056,Z1056⟩,⟨Z1848,Z6719,Z1848,Z1848⟩,⟨Z2758,(R Z7274 u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z342 7),Z4474,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),Z5482,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2016 71),Z6838,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 (R u51 Z3020 51) 57),Z7417,(R u57 (R u51 Z3020 51) 57),(R u57 (R u51 Z3020 51) 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4687,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5591 u96 96),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z6936 u28 28),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3441,(R Z7590 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z819 1),Z5295,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1712,Z5710,Z1712,Z1712⟩,⟨Z2461,Z7076,Z2461,Z2461⟩,⟨Z4196,Z7722,Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4258,(R (R Z7757 u28 28) u116 116),(R u65 Z21 65)⟩,⟨(R Z888 u20 20),Z5324,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1753,Z5770,Z1753,Z1753⟩,⟨(R u121 Z2550 121),Z7146,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z263,(R Z4370 u96 96),Z263,Z263⟩,⟨(R u94 Z1107 94),Z5415,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1900,Z6766,Z1900,Z1900⟩,⟨Z2853,Z7314,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z418 65),Z4528,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5511 u96 96),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2057,Z6868,Z2057,Z2057⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z7462,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u14 Z653 14),Z5208,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1556,(R Z5632 u96 96),Z1556,Z1556⟩,⟨Z2259,Z6983,Z2259,Z2259⟩,⟨Z3547,(R Z7639 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4291,(R Z7778 u108 108),(R u1 Z37 1)⟩,⟨(R Z969 u115 115),(R Z5344 u96 96),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1787 u43 43),Z5825,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u51 Z2618 51),Z7181,(R u51 Z2618 51),(R u51 Z2618 51)⟩⟩,⟨⟨(R u7 Z310 7),Z4418,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1148 7),(R Z5436 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6793,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2888,(R Z7356 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z480 76),Z4580,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5531,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2077,Z6888,Z2077,Z2077⟩,⟨Z3321,Z7506,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z722 7),(R Z5235 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1594,Z5664,Z1594,Z1594⟩,⟨(R Z2347 u125 125),Z7010,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3663,Z7667,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,Z4315,(R Z7801 u116 116),Z88⟩,⟨(R (R u84 Z1022 84) u116 116),Z5363,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1828,Z5859,Z1828,Z1828⟩,⟨Z2678,(R Z7244 u108 108),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z330 71),(R Z4456 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1203 u20 20),Z5458,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1986 7),(R Z6819 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z7385,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4652,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1391,Z5571,Z1391,Z1391⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6913 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3382,(R Z7548 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z768,Z5270,Z768,Z768⟩,⟨(R u1 Z1663 1),Z5691,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2435,Z7053,Z2435,Z2435⟩,⟨Z3800,(R (R Z7695 u28 28) u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4343,(R Z7833 u108 108),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1070,Z5393,Z1070,Z1070⟩,⟨(R Z1867 u116 116),(R Z6727 u108 108),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7278,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4486,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),Z5488,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2022 71),(R (R Z6844 u28 28) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 (R u51 Z3033 51) 57),(R Z7430 u108 108),(R u57 (R u51 Z3033 51) 57),(R u57 (R u51 Z3033 51) 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4692,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u94 Z1474 94),(R Z5596 u96 96),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u107 Z2226 107),(R Z6942 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3470,Z7599,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),Z5300,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1720,Z5715,Z1720,Z1720⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7084,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R Z4204 u96 96),(R Z7732 u116 116),(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4264 u96 96),(R (R Z7763 u28 28) u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z903 84),Z5328,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1757,Z5775,Z1757,Z1757⟩,⟨Z2564,(R Z7156 u116 116),Z2564,Z2564⟩⟩,⟨⟨Z286,Z4380,Z286,Z286⟩,⟨(R u94 Z1116 94),Z5419,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1911,Z6771,Z1911,Z1911⟩,⟨Z2860,(R Z7328 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z428 65),Z4548,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u94 Z1320 94),(R Z5517 u96 96),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2062,(R Z6872 u116 116),Z2062,Z2062⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7470 u108 108),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u30 30) u46 46) u142 142),Z5214,(R (R (R (R u14 Z675 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z675 14) u30 30) u46 46) u142 142)⟩,⟨Z1560,(R Z5640 u96 96),Z1560,Z1560⟩,⟨Z2310,Z6991,Z2310,Z2310⟩,⟨Z3608,(R Z7645 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4301,(R Z7783 u108 108),(R u1 Z41 1)⟩,⟨(R u84 Z1001 84),(R Z5349 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u107 Z1802 107),Z5835,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u51 Z2632 51),Z7195,(R u51 Z2632 51),(R u51 Z2632 51)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4426 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z5443,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1951,Z6800,Z1951,Z1951⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7362,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z491 u78 78),Z4588,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1369,Z5543,Z1369,Z1369⟩,⟨Z2081,Z6892,Z2081,Z2081⟩,⟨Z3326,(R Z7518 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z736 71),(R Z5245 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1600 u96 96),Z5669,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2409,(R Z7020 u116 116),Z2409,Z2409⟩,⟨Z3691,(R Z7676 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4320 u96 96),(R (R Z7813 u108 108) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z5370,Z1032,Z1032⟩,⟨Z1832,Z5869,Z1832,Z1832⟩,⟨Z2719,(R (R Z7255 u28 28) u116 116),Z2719,Z2719⟩⟩,⟨⟨Z334,(R Z4464 u96 96),Z334,Z334⟩,⟨Z1212,Z5465,Z1212,Z1212⟩,⟨(R u7 Z1993 7),(R Z6825 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R Z7392 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4666,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1423 76),Z5582,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2140,(R Z6922 u28 28),Z2140,Z2140⟩,⟨Z3388,(R Z7561 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z778,Z5275,Z778,Z778⟩,⟨(R u65 Z1692 65),Z5696,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2440 107),Z7061,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3854,(R Z7708 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4347,(R Z7839 u108 108),(R u84 Z186 84)⟩,⟨Z1075,Z5397,Z1075,Z1075⟩,⟨Z1871,Z6742,Z1871,Z1871⟩,⟨Z2825,(R Z7283 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),Z4491,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),Z5493,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2035,Z6850,Z2035,Z2035⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7440 u108 108),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z599,Z4724,Z599,Z599⟩,⟨(R u94 Z1479 94),(R Z5606 u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u107 Z2233 107),(R Z6955 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3491,(R Z7616 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z853 65),Z5308,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,Z5736,Z1729,Z1729⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7101,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z4212,(R (R Z7737 u28 28) u108 108),Z4212,Z4212⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37594 ok37594)
