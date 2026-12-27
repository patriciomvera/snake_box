import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s37520 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008892084880637959) (lf 882780299661443080) (lf 57349)) (node (lf 55528357404707) (lf 117657945341976) (lf 55528357404707) (lf 55528357404707)) (node (lf 127008023060679) (lf 8855337974269622157364) (lf 127008023060679) (lf 127008023060679)) (node (lf 202317723713584) (lf 1117015860944044108) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 13490135177) (lf 1080963975456096310) (lf 7453277321781414592534) (lf 13490135177)) (node (lf 26941055082509) (lf 8486322014807327686684) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 900819988146356278) (lf 7449731143) (lf 7449731143)) (node (lf 17248952513) (lf 1080987064327864416) (lf 17248952513) (lf 17248952513))) (node (node (lf 1204243) (lf 125353654517836) (lf 104465416306736) (lf 1204243)) (node (lf 12953460881) (lf 1026906485403975708) (lf 12953460881) (lf 12953460881)) (node (lf 6376087627) (lf 7114162234) (lf 6376087627) (lf 6376087627)) (node (lf 3244331) (lf 16845553686) (lf 3244331) (lf 3244331))) (node (node (lf 84122707067016) (lf 126452293746699) (lf 84122707067016) (lf 84122707067016)) (node (lf 35738356211743) (lf 94566456328236) (lf 35738356211743) (lf 35738356211743)) (node (lf 61029808136231) (lf 1035933475868033088) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408231) (lf 16846028880) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1204359) (lf 94563100622859) (lf 693631314334793740) (lf 1204359)) (node (lf 15369347237) (lf 1008889885857890328) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852101) (lf 1080981570393604148) (lf 48933703852101) (lf 48933703852101)) (node (lf 679987) (lf 131955757547610) (lf 679987) (lf 679987))) (node (node (lf 81000834017446539126980612) (lf 9329000506) (lf 10335485978) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 7379562406379015110684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 1035945574254034998) (lf 53331750395977) (lf 53331750395977)) (node (lf 3514795) (lf 131949851967594) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 125358687969380) (lf 111063828348996) (lf 14161240211)) (node (lf 169328347856932) (lf 8412526040109193527340) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825364451407) (lf 123152416636986) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359031) (lf 1130512368456482842) (lf 3359031) (lf 3359031))) (node (node (lf 15944730714125) (lf 702645113209454616) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 1008900882987483180) (lf 175926223028272) (lf 175926223028272)) (node (lf 1974503) (lf 117661166813256) (lf 1974503) (lf 1974503)) (node (lf 3359091) (lf 1130517868967493702) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483134469) (lf 900818890580885556) (lf 9395961868) (lf 2483134469)) (node (lf 12282355879) (lf 774704901707366428) (lf 12282355879) (lf 12282355879)) (node (lf 936859236700815496) (lf 1026919679543509044) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121147447) (lf 131955757547626) (lf 8121147447) (lf 8121147447))) (node (node (lf 253959) (lf 105562176995392) (lf 7453340379872779288612) (lf 253959)) (node (lf 11879702695) (lf 9150485866255372320796) (lf 11879702695) (lf 11879702695)) (node (lf 8855446076609906933904) (lf 1026920777712959542) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3244303) (lf 1130525561388253192) (lf 3244303) (lf 3244303))) (node (node (lf 99516071190661) (lf 7114276871) (lf 15972810840) (lf 99516071190661)) (node (lf 11437512780695877238806) (lf 900814488306401324) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321425) (lf 8412616123096857378880) (lf 15101321425) (lf 15101321425)) (node (lf 3195205) (lf 1130496976098770982) (lf 3195205) (lf 3195205))) (node (node (lf 6375596055) (lf 7084369463003828371480) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 819754093328646196) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098538) (lf 8486529204579442917448) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408255) (lf 81372987424776) (lf 3408255) (lf 3408255)))) (node (node (node (lf 188423) (lf 1116991672695062580) (lf 111060607123476) (lf 188423)) (node (lf 58827831877675) (lf 810733699934355484) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 100064014319670) (lf 44535388921925) (lf 44535388921925)) (node (lf 17181909238) (lf 1080990361923141722) (lf 17181909238) (lf 17181909238))) (node (node (lf 1140957193) (lf 1080973870792310856) (lf 909818390100131878) (lf 1140957193)) (node (lf 62126769446929) (lf 1080981568782991388) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804653068487) (lf 1035933474257109050) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195163) (lf 1130488178797658132) (lf 3195163) (lf 3195163))) (node (node (lf 819738705199775878) (lf 123153758814219) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1414164371814629402) (lf 864785694911365164) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1035953273856082082) (lf 1026938375670366272) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342673) (lf 1130517867088445482) (lf 3342673) (lf 3342673))) (node (node (lf 2617548835) (lf 1026904284635545624) (lf 2617548835) (lf 2617548835)) (node (lf 15369576645) (lf 7379562419573154644020) (lf 15369576645) (lf 15369576645)) (node (lf 61030076833871) (lf 126458199326796) (lf 61030076833871) (lf 61030076833871)) (node (lf 1035911486239457304) (lf 7453250292487068925960) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 286727) (lf 1035913685262712860) (lf 999873890375893000) (lf 286727)) (node (lf 55528894275589) (lf 83569997873176) (lf 55528894275589) (lf 55528894275589)) (node (lf 7896134315035445444742) (lf 98962086920244) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194289) (lf 126450951569484) (lf 16175194289) (lf 16175194289))) (node (node (lf 221195) (lf 109960223064122) (lf 114359276273686) (lf 221195)) (node (lf 103915728511147) (lf 864776894657544220) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966989007) (lf 117659958607926) (lf 14966989007) (lf 14966989007)) (node (lf 3187075) (lf 1035953267077333092) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 131948912148491) (lf 11811881008) (lf 1812127763)) (node (lf 3691421747) (lf 1080949679992946716) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 125358687682618) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391789) (lf 1130514567211335702) (lf 3391789) (lf 3391789))) (node (node (lf 50031738724379) (lf 8456585227) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705591) (lf 117659287765036) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007367) (lf 109957203198024) (lf 15504007367) (lf 15504007367)) (node (lf 3391851) (lf 1130511271360757822) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335435) (lf 94567328858156) (lf 91268860657676) (lf 1335435)) (node (lf 99517413499013) (lf 1116976278525394968) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101460473106039095364) (lf 1035926877187555380) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2023635) (lf 1035951073959657568) (lf 2023635) (lf 2023635))) (node (node (lf 6346382602072256233604) (lf 136348770959418) (lf 909811793030365210) (lf 6346382602072256233604)) (node (lf 1433647) (lf 8265006121918684200988) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 1008906378532306998) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227913) (lf 1130484879457419272) (lf 3227913) (lf 3227913))) (node (node (lf 29138736029715) (lf 131955757736048) (lf 114362497499206) (lf 29138736029715)) (node (lf 103915996995733) (lf 819749694074175532) (lf 103915996995733) (lf 103915996995733)) (node (lf 12913288357932668928030) (lf 126450951569466) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3473723) (lf 1130525562596212762) (lf 3473723) (lf 3473723))) (node (node (lf 1279038238836817932) (lf 8264916047727113371672) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575613) (lf 1026915281496997932) (lf 12953575613) (lf 12953575613)) (node (lf 16175112393) (lf 1008916274136957000) (lf 16175112393) (lf 16175112393)) (node (lf 3375481) (lf 1130517869235929162) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630814725) (lf 117659824873524) (lf 7453376395475658784780) (lf 4630814725)) (node (lf 11208532105) (lf 774704903854850076) (lf 11208532105) (lf 11208532105)) (node (lf 58829979623499) (lf 9150666023434607001652) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712130791) (lf 136353804173432) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 117661166534663) (lf 7453250308979743342630) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 1008892084881031196) (lf 12819226795) (lf 12819226795)) (node (lf 1761491) (lf 8855473083357955145782) (lf 1761491) (lf 1761491)) (node (lf 3178773) (lf 1130493675819008012) (lf 3178773) (lf 3178773))) (node (node (lf 12147990677) (lf 131948912263175) (lf 7674737351848366751806) (lf 12147990677)) (node (lf 105015642742935) (lf 1008900880973905964) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859683) (lf 9150485886046581620800) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 1130512369261789222) (lf 3227975) (lf 3227975))) (node (node (lf 12953297041) (lf 819738701105381400) (lf 12953297041) (lf 12953297041)) (node (lf 14161600707) (lf 8412535051706494795828) (lf 14161600707) (lf 14161600707)) (node (lf 16175177901) (lf 1035937872572366920) (lf 16175177901) (lf 16175177901)) (node (lf 774702707851493400) (lf 666607517547266056) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 1237127) (lf 100064618299446) (lf 7453340371076686266388) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 8412526031313100505116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 864791190053584950) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105581) (lf 136347495776346) (lf 2105581) (lf 2105581))) (node (node (lf 5435957257) (lf 109960491941960) (lf 7453277332776530870314) (lf 5435957257)) (node (lf 91882494649641645491191824) (lf 1035913683048022044) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 999917328870719638) (lf 117661166534714) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3440925) (lf 16845537300) (lf 3440925) (lf 3440925))) (node (node (lf 963870385950048390) (lf 1080989262411497483) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559213) (lf 8265042159511796252716) (lf 12953559213) (lf 12953559213)) (node (lf 1603336999258325028) (lf 117660630106176) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342681) (lf 16845766704) (lf 3342681) (lf 3342681))) (node (node (lf 11208532131) (lf 8265006119719660945432) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 14362329164) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 83571944439832) (lf 107761266884616) (lf 83571944439832) (lf 83571944439832))))) (node (node (node (node (lf 548883) (lf 1116978478555529244) (lf 82472767504396) (lf 548883)) (node (lf 11611185315) (lf 117657945456664) (lf 11611185315) (lf 11611185315)) (node (lf 8486466157489704943750) (lf 98963160662068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057660081) (lf 8456585292) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269899) (lf 14361772043) (lf 7453340372176197894166) (lf 1269899)) (node (lf 103915728511141) (lf 85767947239452) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 1035927976699068470) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 1080989263351119972) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 136348770959436) (lf 107764890763326) (lf 10134659219)) (node (lf 3959840787) (lf 1116978477951549468) (lf 3959840787) (lf 3959840787)) (node (lf 745501) (lf 123151745499194) (lf 745501) (lf 745501)) (node (lf 3211569) (lf 1130534358420930582) (lf 3211569) (lf 3211569))) (node (node (lf 85231410240267290920763402) (lf 136348502573176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96114251522628260181950494) (lf 1035922479141044268) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 131407143297191) (lf 109958276939848) (lf 131407143297191) (lf 131407143297191)) (node (lf 3285391) (lf 138001460691006) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 1116987274648551468) (lf 765688908372852748) (lf 1597603)) (node (lf 8412526040113556504708) (lf 9150611964845915668504) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 98964502954036) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056371) (lf 123159664640096) (lf 2056371) (lf 2056371))) (node (node (lf 774704907278172292) (lf 105562445021248) (lf 765702102512386084) (lf 774704907278172292)) (node (lf 7449485359) (lf 864776898818342940) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573321) (lf 1080963973643976758) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178765) (lf 1130494775062216712) (lf 3178765) (lf 3178765))) (node (node (lf 83417800140907063963435012) (lf 14362435710) (lf 114362765934666) (lf 83417800140907063963435012)) (node (lf 103366241173652) (lf 963870387358580780) (lf 103366241173652) (lf 103366241173652)) (node (lf 15034212566) (lf 8456585274) (lf 15034212566) (lf 15034212566)) (node (lf 3350935) (lf 1130500274499485732) (lf 3350935) (lf 3350935))) (node (node (lf 10537312397) (lf 7084360455804573614104) (lf 10537312397) (lf 10537312397)) (node (lf 17248559281) (lf 1080958476085968940) (lf 17248559281) (lf 17248559281)) (node (lf 1876169) (lf 1080973869248626760) (lf 1876169) (lf 1876169)) (node (lf 3473785) (lf 138002668650576) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221568645) (lf 1008905281637974068) (lf 6493992585651732906004) (lf 13221568645)) (node (lf 11879620745) (lf 774704904928591900) (lf 11879620745) (lf 11879620745)) (node (lf 99740291179273090748661770) (lf 100060658876470) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781943) (lf 1080987063388209242) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695889) (lf 109960491647048) (lf 107763280150566) (lf 1695889)) (node (lf 16040583343) (lf 1080949679992700956) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 1080963974583681078) (lf 14430134419) (lf 14430134419)) (node (lf 3162391) (lf 16845471756) (lf 3162391) (lf 3162391))) (node (node (lf 10256524826167014998022) (lf 8456454151) (lf 8191264200311683235902) (lf 10256524826167014998022)) (node (lf 1107989974220161190) (lf 1116987273641410604) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6778806307) (lf 1008911876090331200) (lf 6778806307) (lf 6778806307)) (node (lf 3408201) (lf 1130525563401519142) (lf 3408201) (lf 3408201))) (node (node (lf 15101075609) (lf 9150404799263056248856) (lf 15101075609) (lf 15101075609)) (node (lf 42336097181763) (lf 900818886352912436) (lf 42336097181763) (lf 42336097181763)) (node (lf 62129856929895) (lf 1117002666804592712) (lf 62129856929895) (lf 62129856929895)) (node (lf 83571944030232) (lf 7453160220494521352200) (lf 83571944030232) (lf 83571944030232)))) (node (node (node (lf 9739988966106397196292) (lf 100064886882358) (lf 8191246162823429537812) (lf 9739988966106397196292)) (node (lf 783720904639398026) (lf 819740897981153308) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 8855301946572114755638) (lf 5436465227) (lf 5436465227)) (node (lf 69826438225983) (lf 136347898544218) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456909) (lf 6040420363) (lf 111062083518506) (lf 11879456909)) (node (lf 132503030849709) (lf 8412724189696705167388) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798001593970114710) (lf 1080973869248479290) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260709) (lf 1130517865612050452) (lf 3260709) (lf 3260709))) (node (node (lf 48929945346057) (lf 125352782102539) (lf 48929945346057) (lf 48929945346057)) (node (lf 12684992669) (lf 900814491930394668) (lf 12684992669) (lf 12684992669)) (node (lf 125909316706469) (lf 105560230543424) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 1130514568956166192) (lf 3318163) (lf 3318163))) (node (node (lf 11476983971) (lf 900803493458673688) (lf 11476983971) (lf 11476983971)) (node (lf 56630151012419) (lf 9150449850652492824628) (lf 56630151012419) (lf 56630151012419)) (node (lf 131957436235950) (lf 7114276940) (lf 131957436235950) (lf 131957436235950)) (node (lf 900805696709787676) (lf 9127526408) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 1138821) (lf 819749693805658123) (lf 84671790792716) (lf 1138821)) (node (lf 125905692565667) (lf 117657945587736) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 117659824504884) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445818464107209818288) (lf 123159664394330) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 24740152582149) (lf 125351036928011) (lf 7453250302382673575962) (lf 24740152582149)) (node (lf 103915460010125) (lf 85769020981276) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 100064014467126) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3350935) (lf 9150666050922397696102) (lf 3350935) (lf 3350935))) (node (node (lf 10403111059) (lf 14362402906) (lf 12751405118) (lf 10403111059)) (node (lf 12282388643) (lf 7379508371979579588652) (lf 12282388643) (lf 12282388643)) (node (lf 1567305452923486236) (lf 131948912263226) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3391797) (lf 1130500273828397082) (lf 3391797) (lf 3391797))) (node (node (lf 10470252682) (lf 702645109854011416) (lf 10470252682) (lf 10470252682)) (node (lf 12886466734) (lf 94566456442924) (lf 12886466734) (lf 12886466734)) (node (lf 15504023753) (lf 117661166682184) (lf 15504023753) (lf 15504023753)) (node (lf 3441009) (lf 138001863344196) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1409359877) (lf 94567329153068) (lf 107761535320076) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 83571340296216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027399365) (lf 9150593965840568942644) (lf 14027399365) (lf 14027399365)) (node (lf 1126035161941164210) (lf 125358687895652) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 385041) (lf 1080969472745799744) (lf 111061680865316) (lf 385041)) (node (lf 4228243495) (lf 8265042150715703230492) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670280) (lf 1008906379203444790) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3293453) (lf 1130507969201946632) (lf 3293453) (lf 3293453))) (node (node (lf 10537312403) (lf 125353654517850) (lf 13959364688) (lf 10537312403)) (node (lf 1499191) (lf 8855256905078282829868) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 900825483691229248) (lf 1843297) (lf 1843297)) (node (lf 3473729) (lf 1130514568150859812) (lf 3473729) (lf 3473729))) (node (node (lf 2080595991) (lf 810731501850624024) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1116987274044571692) (lf 5033730115) (lf 5033730115)) (node (lf 1117024664420122824) (lf 8486511190180933402696) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3219847) (lf 138004682096728) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 1026919677798285323) (lf 7453250299084138692628) (lf 11074183301)) (node (lf 96768164659336) (lf 6715425576528734748700) (lf 96768164659336) (lf 96768164659336)) (node (lf 113263322349706) (lf 1035927976698921014) (lf 113263322349706) (lf 113263322349706)) (node (lf 206716307161176) (lf 1080989262411497562) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695879) (lf 1026930675532202056) (lf 11140792358) (lf 1695879)) (node (lf 62126769446959) (lf 1008923974744932380) (lf 62126769446959) (lf 62126769446959)) (node (lf 14094467220) (lf 117660629598266) (lf 14094467220) (lf 14094467220)) (node (lf 3293463) (lf 1130517865075179532) (lf 3293463) (lf 3293463))) (node (node (lf 100615582834835) (lf 1080987064931844192) (lf 8191291226307494019142) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 963875884916801580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 1080969471202000960) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 1130507971483648042) (lf 3244363) (lf 3244363))) (node (node (lf 123158188490904) (lf 83567984459800) (lf 123158188490904) (lf 123158188490904)) (node (lf 11953832472922519257092) (lf 1008905279020417076) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129856897103) (lf 1117002667207360584) (lf 62129856897103) (lf 62129856897103)) (node (lf 1008889888475185176) (lf 693629115311538184) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 9740205143287027277830) (lf 1008906381418037302) (lf 7453223278585886048278) (lf 9740205143287027277830)) (node (lf 1417261) (lf 963870386284838940) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 963880283634466870) (lf 5302214727) (lf 5302214727)) (node (lf 17249018097) (lf 1035951066711900256) (lf 17249018097) (lf 17249018097))) (node (node (lf 14026940553) (lf 123151745384459) (lf 7453340383171314171946) (lf 14026940553)) (node (lf 16174686381) (lf 9150593952646429409308) (lf 16174686381) (lf 16174686381)) (node (lf 66526426767385) (lf 6040420410) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260711) (lf 1130493676490096662) (lf 3260711) (lf 3260711))) (node (node (lf 10268893333) (lf 126453166194790) (lf 10268893333) (lf 10268893333)) (node (lf 35738356244527) (lf 1026915279751970860) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892455) (lf 1026926275271098432) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 1130534360165761072) (lf 3424613) (lf 3424613))) (node (node (lf 15235113123) (lf 8486403077401597247512) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 900818887560986676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407076245678) (lf 1026943867054456908) (lf 131407076245678) (lf 131407076245678)) (node (lf 117658214293532) (lf 7453340364479616499720) (lf 117658214293532) (lf 117658214293532)))))) (node (node (node (node (node (lf 155653) (lf 1008892084880637963) (lf 909801897425715208) (lf 155653)) (node (lf 55528894275619) (lf 83568924131352) (lf 55528894275619) (lf 55528894275619)) (node (lf 118211393151171) (lf 9150485879449511854132) (lf 118211393151171) (lf 118211393151171)) (node (lf 202317723467824) (lf 123153758814284) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 7379382255801213173892) (lf 1116992772206690358) (lf 104463671476246) (lf 7379382255801213173892)) (node (lf 1351106279510458380) (lf 819740901202378780) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449862223) (lf 8855337975369133785142) (lf 7449862223) (lf 7449862223)) (node (lf 17248821441) (lf 1117015861346893920) (lf 17248821441) (lf 17248821441))) (node (node (lf 1543675923) (lf 126450682920971) (lf 108863462883376) (lf 1543675923)) (node (lf 16174817457) (lf 1035913683316555804) (lf 16174817457) (lf 16174817457)) (node (lf 6376087579) (lf 131948912148538) (lf 6376087579) (lf 6376087579)) (node (lf 3260715) (lf 1130507970141470742) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 131948912394247) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 117659287633964) (lf 69823350956087) (lf 69823350956087)) (node (lf 65427854647335) (lf 105561572851776) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424615) (lf 2056280) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335431) (lf 94567328743468) (lf 8781343810401557757964) (lf 1335431)) (node (lf 12148056197) (lf 1026904284635807768) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 117659824799796) (lf 44535120437257) (lf 44535120437257)) (node (lf 1666396739890462770) (lf 136353804124250) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81000834017453136196747268) (lf 131948912001035) (lf 122056126218266) (lf 81000834017453136196747268)) (node (lf 8707709976289488486540) (lf 864776895462899740) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 117659958853686) (lf 62127843418185) (lf 62127843418185)) (node (lf 3383707) (lf 136347898544234) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 126458199597158) (lf 114362363281476) (lf 7748434236364146507923)) (node (lf 169328347856916) (lf 8486313016404165951532) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825364451359) (lf 1080987063388209210) (lf 69825364451359) (lf 69825364451359)) (node (lf 3359035) (lf 1130514567479771162) (lf 3359035) (lf 3359035))) (node (node (lf 1946378261) (lf 6641602569237720039448) (lf 1946378261) (lf 1946378261)) (node (lf 21475369022) (lf 1026915280154820652) (lf 21475369022) (lf 21475369022)) (node (lf 2040039) (lf 1080981571735781448) (lf 2040039) (lf 2040039)) (node (lf 3391859) (lf 138001997561926) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630618117) (lf 900818886352863243) (lf 122055186694156) (lf 4630618117)) (node (lf 15503581351) (lf 7379472334386467536924) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 8855473082258443518004) (lf 1663051) (lf 1663051)) (node (lf 8523800679) (lf 136353804124266) (lf 8523800679) (lf 8523800679))) (node (node (lf 385055) (lf 105561572507659) (lf 7453367401470543560740) (lf 385055)) (node (lf 12819243183) (lf 900805695837372444) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898621072) (lf 8855464076158700388406) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3260687) (lf 1130534357481406472) (lf 3260687) (lf 3260687))) (node (node (lf 10268876933) (lf 9060565082) (lf 130856782774366) (lf 10268876933)) (node (lf 105015642841255) (lf 94563100737580) (lf 105015642841255) (lf 105015642841255)) (node (lf 17248821471) (lf 8486403099391829803072) (lf 17248821471) (lf 17248821471)) (node (lf 3342661) (lf 1130500274633703462) (lf 3342661) (lf 3342661))) (node (node (lf 6375858207) (lf 7379517368183718068248) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 963870387895451700) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545428901930) (lf 1026930673317609544) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3441023) (lf 7305577260705321746440) (lf 3441023) (lf 3441023)))) (node (node (node (lf 319495) (lf 98964502642695) (lf 114359142055956) (lf 319495)) (node (lf 58827831894059) (lf 963869286773194780) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436448843) (lf 7379562420672666271798) (lf 5436448843) (lf 5436448843)) (node (lf 2105595) (lf 1117019159478976602) (lf 2105595) (lf 2105595))) (node (node (lf 3288473613) (lf 1117002667811340360) (lf 936839987864404006) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 117658214187036) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122609976533143) (lf 105560230330426) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244315) (lf 1130494775867523092) (lf 3244315) (lf 3244315))) (node (node (lf 963853893275631750) (lf 1035953267681312868) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1414164371814563866) (lf 900814488574951468) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1876069) (lf 1035945574925123648) (lf 1876069) (lf 1876069)) (node (lf 3277139) (lf 138000118513706) (lf 3277139) (lf 3277139))) (node (node (lf 2885984291) (lf 83571339903000) (lf 2885984291) (lf 2885984291)) (node (lf 13490495621) (lf 864790089602433076) (lf 13490495621) (lf 13490495621)) (node (lf 61030076833839) (lf 14362165324) (lf 61030076833839) (lf 61030076833839)) (node (lf 83572212711448) (lf 765686709349597192) (lf 83572212711448) (lf 83572212711448))))) (node (node (node (node (lf 548871) (lf 1035913685531148316) (lf 1071931485487562760) (lf 548871)) (node (lf 10773132750418740527108) (lf 1080947480969445400) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486430125394151096454) (lf 1008905279020564532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507191877809) (lf 1117019159478976588) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 352267) (lf 109955995090955) (lf 10067050518) (lf 352267)) (node (lf 97318390292621) (lf 900805692213379100) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 100061598548022) (lf 16040730831) (lf 16040730831)) (node (lf 3195139) (lf 1080989262411546724) (lf 3195139) (lf 3195139))) (node (node (lf 3422740499) (lf 131950724382796) (lf 122057602613296) (lf 3422740499)) (node (lf 3959857203) (lf 1116978477548781596) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 126458199326778) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440941) (lf 1130517865746268182) (lf 3440941) (lf 3440941))) (node (node (lf 32437673615379) (lf 1117024658043895920) (lf 32437673615379) (lf 32437673615379)) (node (lf 69823216705583) (lf 117659287928876) (lf 69823216705583) (lf 69823216705583)) (node (lf 16040911047) (lf 1008916274136842312) (lf 16040911047) (lf 16040911047)) (node (lf 3441003) (lf 1130512370872401982) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597579) (lf 1035922481624170540) (lf 7453232280287582666764) (lf 1597579)) (node (lf 125906229502117) (lf 83571340165144) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101424440460528091144) (lf 98963160776756) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2023603) (lf 123159664476256) (lf 2023603) (lf 2023603))) (node (node (lf 702640716170477700) (lf 9060728890) (lf 8191264180520473935898) (lf 702640716170477700)) (node (lf 3288719403) (lf 8412580074508629049372) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 1026920777310224438) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260681) (lf 1130485978969063432) (lf 3260681) (lf 3260681))) (node (node (lf 29139004465171) (lf 136353804247160) (lf 13288276038) (lf 29139004465171)) (node (lf 99517816152213) (lf 7084369473998944649260) (lf 99517816152213) (lf 99517816152213)) (node (lf 12913288357382577569822) (lf 1080990361923141690) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522875) (lf 1130534358689366042) (lf 3522875) (lf 3522875))) (node (node (lf 10537361557) (lf 8412490000317058220056) (lf 10537361557) (lf 10537361557)) (node (lf 12953575601) (lf 1035922479409578028) (lf 12953575601) (lf 12953575601)) (node (lf 1974501) (lf 1026930672914874440) (lf 1974501) (lf 1974501)) (node (lf 3408249) (lf 138002265997386) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9463472261) (lf 117659824906292) (lf 82473304375316) (lf 9463472261)) (node (lf 1368229) (lf 8264916049926136627228) (lf 1368229) (lf 1368229)) (node (lf 58829979639883) (lf 1080962875072053300) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130775) (lf 1026943867054456922) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187979) (lf 117661167050824) (lf 96768163708966) (lf 1187979)) (node (lf 16040452267) (lf 1026906483658948636) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 1035927978309894198) (lf 1728707) (lf 1728707)) (node (lf 3195157) (lf 1130494775330652172) (lf 3195157) (lf 3195157))) (node (node (lf 12147925125) (lf 131950724382810) (lf 891817185730150462) (lf 12147925125)) (node (lf 135802505322663) (lf 1035922479140782124) (lf 135802505322663) (lf 135802505322663)) (node (lf 6913040483) (lf 900825487046672448) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 1130514568285077542) (lf 3260743) (lf 3260743))) (node (node (lf 15100780689) (lf 8412535036313332006936) (lf 15100780689) (lf 15100780689)) (node (lf 15235342531) (lf 9150404814656219037748) (lf 15235342531) (lf 15235342531)) (node (lf 15906676909) (lf 8855473093253559795784) (lf 15906676909) (lf 15906676909)) (node (lf 810731504870522904) (lf 8191020976244990836744) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 1368199) (lf 100064886734902) (lf 7453376399873705295892) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 8855247889082935050268) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388872717) (lf 8412580088802280210486) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105533) (lf 8456585306) (lf 2105533) (lf 2105533))) (node (node (lf 5436219409) (lf 14362402892) (lf 792726998811541546) (lf 5436219409)) (node (lf 11216124835161333678096) (lf 85769021243420) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1108007568553951382) (lf 1008916274136809530) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178789) (lf 1130507970007253012) (lf 3178789) (lf 3178789))) (node (node (lf 1253401) (lf 1117018060974129252) (lf 1253401) (lf 1253401)) (node (lf 12953559197) (lf 8412616112101741101100) (lf 12953559197) (lf 12953559197)) (node (lf 1603336999258325028) (lf 1008911876090445888) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178845) (lf 1130507971886301232) (lf 3178845) (lf 3178845))) (node (node (lf 11476967587) (lf 8412580072309605793816) (lf 11476967587) (lf 11476967587)) (node (lf 43435608825923) (lf 8412580087702768582708) (lf 43435608825923) (lf 43435608825923)) (node (lf 110621361578709332299202606) (lf 123151745499212) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 819740903148535836) (lf 108860778528776) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 548899) (lf 1116978478823964700) (lf 7453160222693544607756) (lf 548899)) (node (lf 12148056227) (lf 1008923974476496920) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 1080962874132234292) (lf 1646665) (lf 1646665)) (node (lf 17248952529) (lf 1117024657037197388) (lf 17248952529) (lf 17248952529))) (node (node (lf 1400971) (lf 9060433978) (lf 91269800181786) (lf 1400971)) (node (lf 97318390243469) (lf 1008892084880883740) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 100062672289846) (lf 14966972615) (lf 14966972615)) (node (lf 3260675) (lf 1080990361923174502) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 8456339467) (lf 108864402407486) (lf 10403094675)) (node (lf 12282405043) (lf 6715425585324827770924) (lf 12282405043) (lf 12282405043)) (node (lf 794701) (lf 125351037190202) (lf 794701) (lf 794701)) (node (lf 3244337) (lf 1130493676758532122) (lf 3244337) (lf 3244337))) (node (node (lf 85232590831888008332066826) (lf 136348771008632) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691372719) (lf 94565114265644) (lf 106115691372719) (lf 106115691372719)) (node (lf 9076870067985174806694) (lf 1080973869248512072) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309935) (lf 1130525565012131902) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7158066364012550996100) (lf 1116987274916986924) (lf 96766418878476) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1035911484293300248) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 8412724202890844700724) (lf 14027399367) (lf 14027399367)) (node (lf 1859795) (lf 1035953272982913124) (lf 1859795) (lf 1859795))) (node (node (lf 139275) (lf 117660630179904) (lf 792723700276658212) (lf 139275)) (node (lf 3154468903) (lf 900805692481929244) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 1116992771199811638) (lf 132506252353743) (lf 132506252353743)) (node (lf 3195149) (lf 1130496974085505032) (lf 3195149) (lf 3195149))) (node (node (lf 10182728842672787832836) (lf 123151745499147) (lf 13556711498) (lf 10182728842672787832836)) (node (lf 99517749035156) (lf 819749696221659180) (lf 99517749035156) (lf 99517749035156)) (node (lf 15034212558) (lf 1117024657037197370) (lf 15034212558) (lf 15034212558)) (node (lf 3375425) (lf 16845668388) (lf 3375425) (lf 3375425))) (node (node (lf 12684861589) (lf 7379508360984463310872) (lf 12684861589) (lf 12684861589)) (node (lf 1153027620231151792) (lf 94566456573996) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 2040049) (lf 1117002666804461640) (lf 2040049) (lf 2040049)) (node (lf 3506553) (lf 1130525566220091472) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 1008905279020367883) (lf 91269397528596) (lf 10000375941)) (node (lf 1450149) (lf 8855211860285916020764) (lf 1450149) (lf 1450149)) (node (lf 99740291233317385855918090) (lf 117659958460470) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16577650871) (lf 1117015860944044122) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433739) (lf 1008916276754251848) (lf 108862791794726) (lf 1433739)) (node (lf 8781505959783715651750) (lf 1116978477548535836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14161584277) (lf 1116992771602710582) (lf 14161584277) (lf 14161584277)) (node (lf 3211543) (lf 1130507969470382092) (lf 3211543) (lf 3211543))) (node (node (lf 10256632912558071889926) (lf 9060728922) (lf 8781560010671462629438) (lf 10256632912558071889926)) (node (lf 1107989974220161174) (lf 94566456180780) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7181492323) (lf 1026926274868248640) (lf 7181492323) (lf 7181492323)) (node (lf 3490121) (lf 1130534359494672422) (lf 3490121) (lf 3490121))) (node (node (lf 15101075601) (lf 819738703521300504) (lf 15101075601) (lf 15101075601)) (node (lf 55530236715075) (lf 98961147248692) (lf 55530236715075) (lf 55530236715075)) (node (lf 69826572574827) (lf 109959619362888) (lf 69826572574827) (lf 69826572574827)) (node (lf 117657945825304) (lf 675614716802023432) (lf 117657945825304) (lf 117657945825304)))) (node (node (node (lf 79791760533807327459983364) (lf 117659959091254) (lf 999880487445659668) (lf 79791760533807327459983364)) (node (lf 95669055742090) (lf 7084369465202851627036) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436465223) (lf 9150449851752004452406) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563640414) (lf 1026943867457142880) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14026940557) (lf 9328869452) (lf 114360618450986) (lf 14026940557)) (node (lf 12953460911) (lf 8486511165991677591580) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769417) (lf 1117002666804314170) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162407) (lf 1130525562193559572) (lf 3162407) (lf 3162407))) (node (node (lf 48929945329673) (lf 125353654730852) (lf 48929945329673) (lf 48929945329673)) (node (lf 864795044384964764) (lf 117659287519276) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15906676901) (lf 1080969471202115648) (lf 15906676901) (lf 15906676901)) (node (lf 3514795) (lf 1130517867491098672) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 963880281621200920) (lf 12013854883) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 864790092957876276) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1080995317645164718) (lf 131948912263244) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 85771235721244) (lf 122054918258696) (lf 85771235721244) (lf 85771235721244))))) (node (node (node (node (lf 1204357) (lf 819749699509993516) (lf 7231817308207136849932) (lf 1204357)) (node (lf 125906229436579) (lf 1080981568514555928) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852103) (lf 1008923976355545140) (lf 48933703852103) (lf 48933703852103)) (node (lf 974947) (lf 125358687682650) (lf 974947) (lf 974947))) (node (node (lf 42334217805837) (lf 125353654517818) (lf 7453277323980437848090) (lf 42334217805837)) (node (lf 130303739076749) (lf 1080949679992553500) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 117659958722614) (lf 1712209) (lf 1712209)) (node (lf 3416479) (lf 1080990362862747750) (lf 3416479) (lf 3416479))) (node (node (lf 12013723795) (lf 14362435674) (lf 122058542137406) (lf 12013723795)) (node (lf 12282388627) (lf 810742496027377708) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 136347495645242) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 16845586458) (lf 3424565) (lf 3424565))) (node (node (lf 85772310036618) (lf 963856092365029400) (lf 85772310036618) (lf 85772310036618)) (node (lf 105565935550638) (lf 8412724198492798189612) (lf 105565935550638) (lf 105565935550638)) (node (lf 1892581) (lf 1008923977697722440) (lf 1892581) (lf 1892581)) (node (lf 3457393) (lf 1130525565414785092) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483101701) (lf 819754097288069172) (lf 108861046964236) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 9150666008041444212760) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455598217) (lf 1008905281033994292) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023543) (lf 126458199359590) (lf 2023543) (lf 2023543))) (node (node (lf 647185) (lf 1080969471201902603) (lf 114360215797796) (lf 647185)) (node (lf 7449468967) (lf 8412616103305648078876) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322158224) (lf 8855446061760190873654) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3326221) (lf 1130512367248523272) (lf 3326221) (lf 3326221))) (node (node (lf 12147925139) (lf 126452897726554) (lf 122059750096976) (lf 12147925139)) (node (lf 34638307581975) (lf 9150404810258172526636) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338137) (lf 963880284305555520) (lf 6510338137) (lf 6510338137)) (node (lf 3522881) (lf 1130517866685792292) (lf 3522881) (lf 3522881))) (node (node (lf 4228112411) (lf 8264952076524132401176) (lf 4228112411) (lf 4228112411)) (node (lf 5570601027) (lf 819754092120686644) (lf 5570601027) (lf 5570601027)) (node (lf 61030076604459) (lf 1008916274808094792) (lf 61030076604459) (lf 61030076604459)) (node (lf 3416479) (lf 1130534363252768862) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 1026919680415924276) (lf 104463537258516) (lf 13221666949)) (node (lf 1400875) (lf 810733698726395932) (lf 1400875) (lf 1400875)) (node (lf 13826089098) (lf 100062672142390) (lf 13826089098) (lf 13826089098)) (node (lf 25233924214) (lf 1117018059967332442) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695919) (lf 1035937874518523976) (lf 122056931524646) (lf 1695919)) (node (lf 35737416605713) (lf 1026938373254447132) (lf 35737416605713) (lf 35737416605713)) (node (lf 1605780) (lf 105559156588602) (lf 1605780) (lf 1605780)) (node (lf 3326231) (lf 1130525561656688652) (lf 3326231) (lf 3326231))) (node (node (lf 118207768879251) (lf 1117015861950873696) (lf 999907975236354118) (lf 118207768879251)) (node (lf 34638576050203) (lf 864785692495446060) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 105561572606016) (lf 15369789603) (lf 15369789603)) (node (lf 3178833) (lf 1130511270018580522) (lf 3178833) (lf 3178833))) (node (node (lf 123158188490896) (lf 117657945194520) (lf 123158188490896) (lf 123158188490896)) (node (lf 11953940559313576148996) (lf 1026919677798334516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 69826572574799) (lf 14362034252) (lf 69826572574799) (lf 69826572574799)) (node (lf 1008889888743620632) (lf 91268592222216) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 9731907717) (lf 1026920779659116598) (lf 91269531746326) (lf 9731907717)) (node (lf 26941055131685) (lf 819740900128636956) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 8265042165009354391606) (lf 6375989323) (lf 6375989323)) (node (lf 17249018081) (lf 1080987063388291168) (lf 17249018081) (lf 17249018081))) (node (node (lf 1450129) (lf 123154631229516) (lf 8781505956480817807402) (lf 1450129)) (node (lf 106114751766673) (lf 1008892086894460956) (lf 106114751766673) (lf 106114751766673)) (node (lf 1549304248956297288) (lf 123151745384506) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3309863) (lf 1130494776001740822) (lf 3309863) (lf 3309863))) (node (node (lf 84122774184073) (lf 1117019160485757030) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356244511) (lf 1035922479140929580) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029808365639) (lf 8855464081656258527296) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457381) (lf 16845881406) (lf 3457381) (lf 3457381))) (node (node (lf 8338730055520019054755) (lf 8855337958876459368472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118210990497987) (lf 8265042163909842763828) (lf 118210990497987) (lf 118210990497987)) (node (lf 1974385) (lf 1035951066443415628) (lf 1974385) (lf 1974385)) (node (lf 85770967400476) (lf 7674701293364533772296) (lf 85770967400476) (lf 85770967400476)))))) (node (node (node (node (node (lf 286725) (lf 1026906486007955484) (lf 8781559980984648679432) (lf 286725)) (node (lf 55528894341157) (lf 1008889885857775640) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 900818889976905780) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175194349) (lf 1117018059967332428) (lf 16175194349) (lf 16175194349))) (node (node (lf 1138699) (lf 100064618856502) (lf 108861718052886) (lf 1138699)) (node (lf 1351104630041640972) (lf 8855256896282189807644) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448523) (lf 9150485880549023481910) (lf 14027448523) (lf 14027448523)) (node (lf 1157561459784024256) (lf 1035953265735155812) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1812111379) (lf 7114162187) (lf 111062486171696) (lf 1812111379)) (node (lf 8855301943827497320592) (lf 8855473069064303984668) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107586635) (lf 8456339514) (lf 6107586635) (lf 6107586635)) (node (lf 3309867) (lf 1130511268676403222) (lf 3309867) (lf 3309867))) (node (node (lf 32437673631771) (lf 131950724382826) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823350956063) (lf 1026938374328188972) (lf 69823350956063) (lf 69823350956063)) (node (lf 13208400242012121219142) (lf 1116998269160849472) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457383) (lf 16846143582) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597575) (lf 117659287257099) (lf 7453223273088327909388) (lf 1597575)) (node (lf 15369412773) (lf 83569997987864) (lf 15369412773) (lf 15369412773)) (node (lf 48933166948361) (lf 1008905279020679220) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056439) (lf 14362329178) (lf 2056439) (lf 2056439))) (node (node (lf 95118293082253) (lf 131950724382778) (lf 7453340374375221149722) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 963875883843059740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 1080981570527821878) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178761) (lf 1117024657439916144) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 126458199326731) (lf 13154058308) (lf 1220629)) (node (lf 1387137825643986964) (lf 9150395803058917769260) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12913153249393756454942) (lf 1080989262411497530) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391803) (lf 1130517866014703642) (lf 3391803) (lf 3391803))) (node (node (lf 1946378253) (lf 963864888458182680) (lf 1946378253) (lf 1946378253)) (node (lf 175926223028272) (lf 8855464070661142249516) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892553) (lf 1117010368754810952) (lf 1892553) (lf 1892553)) (node (lf 3424627) (lf 1130525565549002822) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483200005) (lf 98961147199499) (lf 7453340366678639755276) (lf 2483200005)) (node (lf 15503646887) (lf 774704902915325980) (lf 15503646887) (lf 15503646887)) (node (lf 50033081294923) (lf 1035926878798266420) (lf 50033081294923) (lf 50033081294923)) (node (lf 8523800631) (lf 14362329194) (lf 8523800631) (lf 8523800631))) (node (node (lf 647199) (lf 109960223096904) (lf 7453376408669798318116) (lf 647199)) (node (lf 16040468655) (lf 117658213777436) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1026920779055136822) (lf 1728595) (lf 1728595)) (node (lf 3293455) (lf 1130485979237498892) (lf 3293455) (lf 3293455))) (node (node (lf 12147957909) (lf 7114276875) (lf 7453367415764194721854) (lf 12147957909)) (node (lf 105015642841239) (lf 117659287371820) (lf 105015642841239) (lf 105015642841239)) (node (lf 17248821457) (lf 900825485704495168) (lf 17248821457) (lf 17248821457)) (node (lf 3162439) (lf 16845684774) (lf 3162439) (lf 3162439))) (node (node (lf 12953297049) (lf 819738700165857304) (lf 12953297049) (lf 12953297049)) (node (lf 15235326147) (lf 819754094268170292) (lf 15235326147) (lf 15235326147)) (node (lf 1630361895557480490) (lf 9150611991234194735176) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3473791) (lf 7453151213295266594824) (lf 3473791) (lf 3473791)))) (node (node (node (lf 581639) (lf 98964502642699) (lf 9932832788) (lf 581639)) (node (lf 58827831861283) (lf 810733700873879580) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388921869) (lf 864791189114060854) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056429) (lf 126452293746778) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 1117002668079775816) (lf 999890383050309670) (lf 5435957261)) (node (lf 11216124835161333678124) (lf 1008892084881145884) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 135804653068439) (lf 1116998268757737530) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277083) (lf 1130496974890811412) (lf 3277083) (lf 3277083))) (node (node (lf 7896026202252887867526) (lf 125351439925259) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414162721943142426) (lf 963880282963378220) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 195719848542276) (lf 117660629942336) (lf 195719848542276) (lf 195719848542276)) (node (lf 3178841) (lf 1130525563669954602) (lf 3178841) (lf 3178841))) (node (node (lf 3422855203) (lf 7379562404179991855128) (lf 3422855203) (lf 3422855203)) (node (lf 15369543813) (lf 963875885453672500) (lf 15369543813) (lf 15369543813)) (node (lf 69826438324303) (lf 131955757547596) (lf 69826438324303) (lf 69826438324303)) (node (lf 1080947482513244184) (lf 792708307113869320) (lf 1080947482513244184) (lf 1080947482513244184))))) (node (node (node (node (lf 286731) (lf 85771235967004) (lf 81373255860236) (lf 286731)) (node (lf 10773348927599370608674) (lf 1116976278525280280) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8486466154191170060422) (lf 1026919677798481972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177937) (lf 126452293746764) (lf 16175177937) (lf 16175177937))) (node (node (lf 614411) (lf 109960491499578) (lf 122055857782806) (lf 614411)) (node (lf 95119232770189) (lf 85767007715356) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1008906378532192310) (lf 13893198023) (lf 13893198023)) (node (lf 3219847) (lf 125352782151780) (lf 3219847) (lf 3219847))) (node (node (lf 3422773267) (lf 136348502523980) (lf 7453340386469849055280) (lf 3422773267)) (node (lf 3557187603) (lf 85770363551772) (lf 3557187603) (lf 3557187603)) (node (lf 794715) (lf 14362165306) (lf 794715) (lf 794715)) (node (lf 3457325) (lf 137998776336406) (lf 3457325) (lf 3457325))) (node (node (lf 50031738740763) (lf 1117024658312331376) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705567) (lf 1008900880974168108) (lf 69823216705567) (lf 69823216705567)) (node (lf 16040911015) (lf 1026930672914759752) (lf 16040911015) (lf 16040911015)) (node (lf 3457387) (lf 1130514569895690302) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335443) (lf 94567328989228) (lf 93467883945996) (lf 1335443)) (node (lf 125905692565637) (lf 8855446045267516456984) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614661) (lf 1080962874132348980) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056419) (lf 1080987070233444448) (lf 2056419) (lf 2056419))) (node (node (lf 774698310208405636) (lf 8456192011) (lf 91270471270436) (lf 774698310208405636)) (node (lf 3288719399) (lf 864776897476165660) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 1035927976699183158) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293449) (lf 1130488177992351752) (lf 3293449) (lf 3293449))) (node (node (lf 29139004497941) (lf 14362402942) (lf 122059079008326) (lf 29139004497941)) (node (lf 103915996881045) (lf 7379517379178834346028) (lf 103915996881045) (lf 103915996881045)) (node (lf 123710025162959) (lf 126452293746746) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211583) (lf 1130494776941264932) (lf 3211583) (lf 3211583))) (node (node (lf 10537361549) (lf 9150359763266782461976) (lf 10537361549) (lf 10537361549)) (node (lf 17248559295) (lf 8855473077860397006892) (lf 17248559295) (lf 17248559295)) (node (lf 16711983305) (lf 1035937872303833160) (lf 16711983305) (lf 16711983305)) (node (lf 3424633) (lf 1130525565817438282) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000343173) (lf 98965375369268) (lf 7453178241490100633620) (lf 10000343173)) (node (lf 1450151) (lf 8412490002516081475612) (lf 1450151) (lf 1450151)) (node (lf 58829979607107) (lf 1116991672091082804) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130743) (lf 1035951066443415642) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187975) (lf 117661166534667) (lf 7453277330577507614758) (lf 1187975)) (node (lf 12819226791) (lf 1035913683047907356) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 1080963973644107830) (lf 1728659) (lf 1728659)) (node (lf 3227925) (lf 1130496974353940492) (lf 3227925) (lf 3227925))) (node (node (lf 6641530511650192507012) (lf 136347495645195) (lf 7674755366246876266558) (lf 6641530511650192507012)) (node (lf 135802505322647) (lf 94565114003500) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181475939) (lf 117660629696576) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 1130517866820010022) (lf 3293511) (lf 3293511))) (node (node (lf 15101075613) (lf 8486322012608304431128) (lf 15101075613) (lf 15101075613)) (node (lf 14161633475) (lf 819754096684089396) (lf 14161633475) (lf 14161633475)) (node (lf 131957302001836) (lf 1035937873914544200) (lf 131957302001836) (lf 131957302001836)) (node (lf 900803497418096664) (lf 82472499068936) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 1630343) (lf 900819990092513334) (lf 7674737328758622568468) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 9150395794262824747036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436448781) (lf 8486367065097252634678) (lf 5436448781) (lf 5436448781)) (node (lf 1941693) (lf 1117024657037197402) (lf 1941693) (lf 1941693))) (node (node (lf 9731940489) (lf 6040420359) (lf 104465013653546) (lf 9731940489)) (node (lf 11216124835161333661712) (lf 1080949679992815644) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1108003719927611542) (lf 1026930672914726970) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195173) (lf 1130512368053829652) (lf 3195173) (lf 3195173))) (node (node (lf 13745439023113) (lf 1117018061242564708) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 900814490588217388) (lf 12685058221) (lf 12685058221)) (node (lf 195719848296484) (lf 1026926274868363328) (lf 195719848296484) (lf 195719848296484)) (node (lf 3211615) (lf 1130511270421233712) (lf 3211615) (lf 3211615))) (node (node (lf 12013838499) (lf 8855301930079440338968) (lf 12013838499) (lf 12013838499)) (node (lf 56629748359235) (lf 8486367063997741006900) (lf 56629748359235) (lf 56629748359235)) (node (lf 110621361574202983892762670) (lf 125351037190220) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 819740903416971292) (lf 111059801817096) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771236130844) (lf 6125012663782550487052) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 1026938372986011672) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453701) (lf 1116991671688069172) (lf 44535120453701) (lf 44535120453701)) (node (lf 16174948529) (lf 131949851967564) (lf 16174948529) (lf 16174948529))) (node (node (lf 1663115) (lf 9328869434) (lf 7453232287984164061210) (lf 1663115)) (node (lf 103915728511117) (lf 1026906483658801180) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 1080963973643862070) (lf 16040714439) (lf 16040714439)) (node (lf 3293443) (lf 1117019159479009382) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 9329164364) (lf 111063425695806) (lf 12013707411)) (node (lf 12148170915) (lf 810742494819418156) (lf 12148170915) (lf 12148170915)) (node (lf 794653) (lf 126450683035706) (lf 794653) (lf 794653)) (node (lf 3309873) (lf 1130494776270176282) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957989897477251082) (lf 6641530511643681980440) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935550638) (lf 1080958476085837868) (lf 105565935550638) (lf 105565935550638)) (node (lf 16175128805) (lf 1117002666804346952) (lf 16175128805) (lf 16175128805)) (node (lf 3375473) (lf 1130534361105285182) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1089541) (lf 94566456066055) (lf 792710506137124876) (lf 1089541)) (node (lf 56628540203047) (lf 9150620972045170425880) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614601) (lf 8486511179185817124916) (lf 114912455614601) (lf 114912455614601)) (node (lf 1859763) (lf 125358687731812) (lf 1859763) (lf 1859763))) (node (node (lf 139271) (lf 1026926274868150283) (lf 104464611000356) (lf 139271)) (node (lf 4228243499) (lf 963880281889636380) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353737) (lf 100064014581814) (lf 132506252353737) (lf 132506252353737)) (node (lf 3244301) (lf 1130500272620437512) (lf 3244301) (lf 3244301))) (node (node (lf 10182836931262867980292) (lf 123154631229530) (lf 122059347443786) (lf 10182836931262867980292)) (node (lf 846776247694688404) (lf 8264961094718503436332) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123160269340878) (lf 131949851967546) (lf 123160269340878) (lf 123160269340878)) (node (lf 3408193) (lf 1130507971080994852) (lf 3408193) (lf 3408193))) (node (node (lf 12684861581) (lf 810731500911099928) (lf 12684861581) (lf 12684861581)) (node (lf 1597507) (lf 9150666019036560490540) (lf 1597507) (lf 1597507)) (node (lf 1974473) (lf 109959619231816) (lf 1974473) (lf 1974473)) (node (lf 3539321) (lf 1130534362313244752) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 1008905281906409524) (lf 7453232284685629177876) (lf 11074117765)) (node (lf 1351817) (lf 9150359765465805717532) (lf 1351817) (lf 1351817)) (node (lf 99740291233317385788735498) (lf 100061598400566) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117028512710705334) (lf 123153758814298) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1695883) (lf 1008916277022687304) (lf 111061815083046) (lf 1695883)) (node (lf 1450033) (lf 85770363306012) (lf 1450033) (lf 1450033)) (node (lf 1720516) (lf 900825483422728250) (lf 1720516) (lf 1720516)) (node (lf 3227927) (lf 1130512367516958732) (lf 3227927) (lf 3227927))) (node (node (lf 10256632915856673923078) (lf 9329164378) (lf 936853182003937342) (lf 10256632915856673923078)) (node (lf 1107986125593821334) (lf 7379562415175108132908) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7181459523) (lf 1035933474257207360) (lf 7181459523) (lf 7181459523)) (node (lf 3162443) (lf 1130500274902138922) (lf 3162443) (lf 3162443))) (node (node (lf 105563586494608) (lf 864774695634288664) (lf 105563586494608) (lf 105563586494608)) (node (lf 55530505150531) (lf 117659824242740) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129856929871) (lf 9150666034429723279432) (lf 62129856929871) (lf 62129856929871)) (node (lf 117657945858072) (lf 84671522357256) (lf 117657945858072) (lf 117657945858072)))) (node (node (node (lf 9740205138888510980100) (lf 100064886997046) (lf 84672461881366) (lf 9740205138888510980100)) (node (lf 94569476931722) (lf 7379517370382741323804) (lf 94569476931722) (lf 94569476931722)) (node (lf 6376005711) (lf 864791192469504054) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563640382) (lf 9150612004428334268512) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1187977) (lf 123151745384455) (lf 11409227818) (lf 1187977)) (node (lf 16174686383) (lf 1008892085552283676) (lf 16174686383) (lf 16174686383)) (node (lf 53332287234073) (lf 109959619084346) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211559) (lf 1130534358286712852) (lf 3211559) (lf 3211559))) (node (node (lf 1261056275853262868) (lf 126450951569415) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1564735) (lf 94564040409132) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 1116998268757950528) (lf 15369543845) (lf 15369543845)) (node (lf 3375461) (lf 138000521166896) (lf 3375461) (lf 3375461))) (node (node (lf 15235080355) (lf 900803494398197784) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 900818886621462580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957436039342) (lf 136347495645260) (lf 131957436039342) (lf 131957436039342)) (node (lf 117658214260764) (lf 130851011411976) (lf 117658214260764) (lf 117658214260764))))) (node (node (node (node (lf 1335429) (lf 94561892663307) (lf 7305604284502109274124) (lf 1335429)) (node (lf 12148121765) (lf 1117010365533585432) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 1026938374865059892) (lf 44535120453641) (lf 44535120453641)) (node (lf 974899) (lf 126458199326810) (lf 974899) (lf 974899))) (node (node (lf 80999653353768227677749252) (lf 9060565050) (lf 108861986488346) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 1116978477548388380) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434573) (lf 1008923976489762870) (lf 62127843434573) (lf 62127843434573)) (node (lf 3449251) (lf 1117019159881777254) (lf 3449251) (lf 3449251))) (node (node (lf 14161207443) (lf 123159664713824) (lf 130854635290686) (lf 14161207443)) (node (lf 819754100241744018) (lf 963869287846936620) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 69825498701915) (lf 8456454202) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473717) (lf 1130507970409906202) (lf 3473717) (lf 3473717))) (node (node (lf 10403070090) (lf 702645110793535512) (lf 10403070090) (lf 10403070090)) (node (lf 12819284142) (lf 8855446056262632734764) (lf 12819284142) (lf 12819284142)) (node (lf 16712081639) (lf 1026938376207237192) (lf 16712081639) (lf 16712081639)) (node (lf 3482023) (lf 1130534361507938372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 864790088797028363) (lf 111060070252556) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1116976278928293912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 8486529193584326639668) (lf 13490495625) (lf 13490495625)) (node (lf 8523817079) (lf 1080990368768327782) (lf 8523817079) (lf 8523817079))) (node (node (lf 253963) (lf 1080969473014235200) (lf 11006574628) (lf 253963)) (node (lf 7449600047) (lf 8486403079600620503068) (lf 7449600047) (lf 7449600047)) (node (lf 1080978823360086160) (lf 9150593966940080570422) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3162383) (lf 1130514566271811592) (lf 3162383) (lf 3162383))) (node (node (lf 99516339658901) (lf 126450683035659) (lf 130855843250256) (lf 99516339658901)) (node (lf 11437512784544503578662) (lf 819749698637578284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338129) (lf 900825484630753344) (lf 6510338129) (lf 6510338129)) (node (lf 3547567) (lf 1130525563267301412) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 8855247886883911794712) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 7084369478396991160372) (lf 5033746499) (lf 5033746499)) (node (lf 58830516477995) (lf 9150593976835685220424) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359103) (lf 7453115184498247565320) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221798021) (lf 1035926879402246196) (lf 107762072190996) (lf 13221798021)) (node (lf 58827026571307) (lf 7084360458003596869660) (lf 58827026571307) (lf 58827026571307)) (node (lf 13624688778) (lf 1080963973643714614) (lf 13624688778) (lf 13624688778)) (node (lf 206716307161176) (lf 125352782102618) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 927837190414745734) (lf 109960223342664) (lf 130853024677926) (lf 927837190414745734)) (node (lf 62126769446957) (lf 1035945572509204508) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631495) (lf 1008911876090232890) (lf 122609976631495) (lf 122609976631495)) (node (lf 3490073) (lf 1130534357749841932) (lf 3490073) (lf 3490073))) (node (node (lf 118209782161559) (lf 1117015862219309152) (lf 8781650089261079969866) (lf 118209782161559)) (node (lf 32439015923739) (lf 8412580083304722071596) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007363) (lf 117660629811264) (lf 15504007363) (lf 15504007363)) (node (lf 3244369) (lf 1130512369530224682) (lf 3244369) (lf 3244369))) (node (node (lf 123158188458128) (lf 83568923983896) (lf 123158188458128) (lf 123158188458128)) (node (lf 13490495683) (lf 1116991671687921716) (lf 13490495683) (lf 13490495683)) (node (lf 69826572574767) (lf 123159664394316) (lf 69826572574767) (lf 69826572574767)) (node (lf 1026904286984699928) (lf 7453232278088559411208) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 10268778629) (lf 1035927978913873974) (lf 7453232285785140805654) (lf 10268778629)) (node (lf 26941055131661) (lf 8264961085922410414108) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 8412616117599299239990) (lf 7449731147) (lf 7449731147)) (node (lf 17249018049) (lf 123153758896224) (lf 17249018049) (lf 17249018049))) (node (node (lf 1712273) (lf 125353386082380) (lf 909820589123387434) (lf 1712273)) (node (lf 132504104607917) (lf 8486529180390187106332) (lf 132504104607917) (lf 132504104607917)) (node (lf 1549291054346862616) (lf 125351037075514) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3162411) (lf 1130496975025029142) (lf 3162411) (lf 3162411))) (node (node (lf 10268893321) (lf 1117019160754192486) (lf 10268893321) (lf 10268893321)) (node (lf 69823350956091) (lf 94565114150956) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029808365607) (lf 1026926276613275712) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539301) (lf 16845946950) (lf 3539301) (lf 3539301))) (node (node (lf 1351717) (lf 9150485864056349065240) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 8412616116499787612212) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129856716849) (lf 123152416637004) (lf 62129856716849) (lf 62129856716849)) (node (lf 85767946993675) (lf 855758701897170952) (lf 85767946993675) (lf 85767946993675)))))) (node (node (node (node (node (lf 548869) (lf 1026906486276390940) (lf 936823495189987336) (lf 548869)) (node (lf 55528357404677) (lf 1026904284635693080) (lf 55528357404677) (lf 55528357404677)) (node (lf 127008023109831) (lf 117659824390196) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194321) (lf 125352782102604) (lf 16175194321) (lf 16175194321))) (node (node (lf 106507) (lf 105557411708939) (lf 111060741341206) (lf 106507)) (node (lf 97318390292645) (lf 819740902544556060) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 900819989488533558) (lf 14027448519) (lf 14027448519)) (node (lf 3162371) (lf 8855473108646722584676) (lf 3162371) (lf 3162371))) (node (node (lf 5570207763) (lf 9329000524) (lf 114361021104176) (lf 5570207763)) (node (lf 1466419) (lf 1035913684658733084) (lf 1466419) (lf 1466419)) (node (lf 6107521051) (lf 14362034234) (lf 6107521051) (lf 6107521051)) (node (lf 3375405) (lf 1130512368188047382) (lf 3375405) (lf 3375405))) (node (node (lf 50029725442067) (lf 136348770959466) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576148511) (lf 1035945573582946348) (lf 34638576148511) (lf 34638576148511)) (node (lf 13208400242012121219110) (lf 117661166567496) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359083) (lf 16846274670) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1204363) (lf 117659288035372) (lf 738667310608580620) (lf 1204363)) (node (lf 15369281669) (lf 1080947480969560088) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852041) (lf 1026919677798596660) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023651) (lf 1026943874704900192) (lf 2023651) (lf 2023651))) (node (node (lf 95118293049477) (lf 136348502523962) (lf 7453376403172240179226) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 864776896402423836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192777) (lf 117659959017526) (lf 62128917192777) (lf 62128917192777)) (node (lf 3211529) (lf 1130480481410842632) (lf 3211529) (lf 3211529))) (node (node (lf 15944596496403) (lf 14362435690) (lf 111063962566726) (lf 15944596496403)) (node (lf 169328347742228) (lf 810742499382820908) (lf 169328347742228) (lf 169328347742228)) (node (lf 105785658228184424664121374) (lf 125352782102586) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440955) (lf 137999044771866) (lf 3440955) (lf 3440955))) (node (node (lf 1946329101) (lf 774702704831594520) (lf 1946329101) (lf 1946329101)) (node (lf 21475369008) (lf 9150611975841031946284) (lf 21475369008) (lf 21475369008)) (node (lf 16712081637) (lf 117661166977096) (lf 16712081637) (lf 16712081637)) (node (lf 3252619) (lf 1130534361642156102) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 98965375254580) (lf 7453367388276404027404) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 963864888726618140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50032947060803) (lf 1116991671688314932) (lf 50032947060803) (lf 50032947060803)) (node (lf 7986798647) (lf 131955757662320) (lf 7986798647) (lf 7986798647))) (node (node (lf 647215) (lf 109960491532360) (lf 93469628776486) (lf 647215)) (node (lf 11745452199) (lf 85767947386908) (lf 11745452199) (lf 11745452199)) (node (lf 1522266157645053970) (lf 1035927976967716918) (lf 1522266157645053970) (lf 1522266157645053970)) (node (lf 3326223) (lf 1130488178260787212) (lf 3326223) (lf 3326223))) (node (node (lf 10537312389) (lf 9329000538) (lf 7453376422963449479230) (lf 10537312389)) (node (lf 100617327796375) (lf 94564040261676) (lf 100617327796375) (lf 100617327796375)) (node (lf 140752589668560) (lf 8855337980866691924032) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211591) (lf 1130507971215212582) (lf 3211591) (lf 3211591))) (node (node (lf 15100780697) (lf 963870386016403480) (lf 15100780697) (lf 15100780697)) (node (lf 13624729795) (lf 8264961099116549947444) (lf 13624729795) (lf 13624729795)) (node (lf 16175177957) (lf 1026930674659786824) (lf 16175177957) (lf 16175177957)) (node (lf 3539327) (lf 7674512142180183867400) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1122439) (lf 100059450884103) (lf 122055723565076) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 8264952078723155656732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167996997) (lf 963875885587890230) (lf 5167996997) (lf 5167996997)) (node (lf 2056381) (lf 131948912394330) (lf 2056381) (lf 2056381))) (node (node (lf 3288473609) (lf 109960223506504) (lf 96768432144426) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 1026906483659063324) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1108007568553951430) (lf 109956263641146) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293467) (lf 1130500273425743892) (lf 3293467) (lf 3293467))) (node (node (lf 963870386017198214) (lf 1080989263955099748) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953559221) (lf 900814489514475564) (lf 12953559221) (lf 12953559221)) (node (lf 195719848542244) (lf 1080981571198910528) (lf 195719848542244) (lf 195719848542244)) (node (lf 3277145) (lf 1130534359763107882) (lf 3277145) (lf 3277145))) (node (node (lf 2886000675) (lf 963875883574624280) (lf 2886000675) (lf 2886000675)) (node (lf 1026930679425286276) (lf 864790090541957172) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438291535) (lf 136353804124236) (lf 69826438291535) (lf 69826438291535)) (node (lf 1116976279532273688) (lf 104462731952136) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 286739) (lf 1080949681804935196) (lf 7453151215494289850380) (lf 286739)) (node (lf 10773348923200854310916) (lf 83571340050456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466157489772093574) (lf 1035926877187440692) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175177905) (lf 136347495776332) (lf 16175177905) (lf 16175177905))) (node (node (lf 1155211) (lf 14362402874) (lf 130851950936086) (lf 1155211)) (node (lf 130303739125901) (lf 117658213629980) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 1026920777310109750) (lf 14966972619) (lf 14966972619)) (node (lf 3227907) (lf 9150666049822886068324) (lf 3227907) (lf 3227907))) (node (node (lf 5570256915) (lf 136347495530507) (lf 999895880608448560) (lf 5570256915)) (node (lf 3959873587) (lf 1080949680932519964) (lf 3959873587) (lf 3959873587)) (node (lf 745549) (lf 14362329146) (lf 745549) (lf 745549)) (node (lf 3178801) (lf 1130525562327777302) (lf 3178801) (lf 3178801))) (node (node (lf 50031738707987) (lf 131949851967499) (lf 50031738707987) (lf 50031738707987)) (node (lf 96111964126363120197550110) (lf 1026915279752085548) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15503777959) (lf 1035937872303718472) (lf 15503777959) (lf 15503777959)) (node (lf 3244399) (lf 1130517868430622782) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597587) (lf 1080958477897957420) (lf 7453250294686092181516) (lf 1597587)) (node (lf 125906229436549) (lf 1026904285038542872) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512069) (lf 1116991671688183860) (lf 13490512069) (lf 13490512069)) (node (lf 2056403) (lf 1117015867252473952) (lf 2056403) (lf 2056403))) (node (node (lf 774704907479523466) (lf 900825487650652224) (lf 93469494558756) (lf 774704907479523466)) (node (lf 4228259887) (lf 8855301932278463594524) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298454544) (lf 100062672404534) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3326217) (lf 1130493675550572552) (lf 3326217) (lf 3326217))) (node (node (lf 29138736029701) (lf 14362329099) (lf 130855172161606) (lf 29138736029701)) (node (lf 103366241173668) (lf 819749695282135084) (lf 103366241173668) (lf 103366241173668)) (node (lf 123160269340878) (lf 131948912394298) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277119) (lf 1130496975964553252) (lf 3277119) (lf 3277119))) (node (node (lf 86322065875085) (lf 774702707247513624) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559217) (lf 1035922480751755308) (lf 12953559217) (lf 12953559217)) (node (lf 2040037) (lf 109958277054536) (lf 2040037) (lf 2040037)) (node (lf 3449251) (lf 1130534361910591562) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 1008905279020367879) (lf 6272631656766815633428) (lf 11074084997)) (node (lf 1368201) (lf 8486276978811053899804) (lf 1368201) (lf 1368201)) (node (lf 99739700883462732043010058) (lf 900819985864540214) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781975) (lf 123152416637018) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433745) (lf 117661167083592) (lf 104464745218086) (lf 1433745)) (node (lf 16040452263) (lf 85769021128732) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 100064014712886) (lf 14430134467) (lf 14430134467)) (node (lf 3277077) (lf 1130500272888872972) (lf 3277077) (lf 3277077))) (node (node (lf 84022336846697872777953286) (lf 136348770959450) (lf 909831584239665214) (lf 84022336846697872777953286)) (node (lf 855784546461073558) (lf 1080958476085575724) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6778806339) (lf 105559156686912) (lf 6778806339) (lf 6778806339)) (node (lf 3342663) (lf 137999850078246) (lf 3342663) (lf 3342663))) (node (node (lf 12953264273) (lf 819738702179123224) (lf 12953264273) (lf 12953264273)) (node (lf 1613893) (lf 864790088797077556) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 1080973869248757832) (lf 1957999) (lf 1957999)) (node (lf 900803497686532120) (lf 7305586267904576503816) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 1122313) (lf 100064618446902) (lf 891794095985967124) (lf 1122313)) (node (lf 783720904639398026) (lf 810733703289798684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 864791191127326774) (lf 1695823) (lf 1695823)) (node (lf 140754267504828) (lf 131949851967578) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1187981) (lf 9060433996) (lf 108863060230186) (lf 1187981)) (node (lf 11879702701) (lf 1116978477548650524) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568553853078) (lf 1035937872303685690) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227941) (lf 1130514567077117972) (lf 3227941) (lf 3227941))) (node (node (lf 48929945346069) (lf 125353386295396) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 9150485875051465343020) (lf 12685058205) (lf 12685058205)) (node (lf 15369789637) (lf 1035933474257322048) (lf 15369789637) (lf 15369789637)) (node (lf 3277151) (lf 1130512369932877872) (lf 3277151) (lf 3277151))) (node (node (lf 15235063971) (lf 864774699795087384) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 8855301945472603127860) (lf 56630151028807) (lf 56630151028807)) (node (lf 131957436235982) (lf 126450683035724) (lf 131957436235982) (lf 131957436235982)) (node (lf 85771235573788) (lf 114358336749576) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 1106053) (lf 810742494416699403) (lf 6272586616372495335436) (lf 1106053)) (node (lf 99517413499043) (lf 1035945572240769048) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166964805) (lf 98964502839348) (lf 48933166964805) (lf 48933166964805)) (node (lf 141303419117745) (lf 136347898544204) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1155085) (lf 123154631229498) (lf 93468823470106) (lf 1155085)) (node (lf 130304007577741) (lf 1035913683047759900) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1116992771199696950) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 126452293779558) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 14362034183) (lf 114361960628286) (lf 14161191059)) (node (lf 12148170899) (lf 7084360466799689891884) (lf 12148170899) (lf 12148170899)) (node (lf 630813) (lf 7114276922) (lf 630813) (lf 630813)) (node (lf 3375413) (lf 1130496975293464602) (lf 3375413) (lf 3375413))) (node (node (lf 85232590957989897410068490) (lf 702645108646051864) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12886466742) (lf 1116987273641672748) (lf 12886466742) (lf 12886466742)) (node (lf 16711999717) (lf 109959619117128) (lf 16711999717) (lf 16711999717)) (node (lf 3408241) (lf 1130512371275055172) (lf 3408241) (lf 3408241)))) (node (node (node (lf 872488965) (lf 94566456066059) (lf 104463000387596) (lf 872488965)) (node (lf 10846928735012479320070) (lf 1116976278525526040) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512009) (lf 8855446060660679245876) (lf 13490512009) (lf 13490512009)) (node (lf 1728691) (lf 1080989269256700004) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 1035933476472012864) (lf 108862657576996) (lf 253969)) (node (lf 7449468971) (lf 900805693421453340) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 8412724203990356328502) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260685) (lf 16845438984) (lf 3260685) (lf 3260685))) (node (node (lf 10268876947) (lf 125351037190155) (lf 130855440597066) (lf 10268876947)) (node (lf 103366241058964) (lf 819749697295401004) (lf 103366241058964) (lf 103366241058964)) (node (lf 14967029966) (lf 136347898544186) (lf 14967029966) (lf 14967029966)) (node (lf 3440961) (lf 1130512369127571492) (lf 3440961) (lf 3440961))) (node (node (lf 846763051944411276) (lf 963869286504759320) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4765294659) (lf 1080958477025542188) (lf 4765294659) (lf 4765294659)) (node (lf 2040009) (lf 8412724213885960978504) (lf 2040009) (lf 2040009)) (node (lf 3187075) (lf 138003608223832) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 1026919680147488820) (lf 6494019607249497178132) (lf 13221601413)) (node (lf 1450121) (lf 774704906270769180) (lf 1450121) (lf 1450121)) (node (lf 13826089154) (lf 1026920777309962294) (lf 13826089154) (lf 13826089154)) (node (lf 2039929) (lf 125351439925338) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 1026930675263766600) (lf 114360350015526) (lf 1433735)) (node (lf 62125695688749) (lf 117658213892124) (lf 62125695688749) (lf 62125695688749)) (node (lf 1720468) (lf 105558217064506) (lf 1720468) (lf 1720468)) (node (lf 3277079) (lf 1130514566540247052) (lf 3277079) (lf 3277079))) (node (node (lf 10256632915856606773254) (lf 1035951068658057312) (lf 936856480538820676) (lf 10256632915856606773254)) (node (lf 1107989974220062870) (lf 864785691555921964) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15504023779) (lf 105560230428736) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 16845717546) (lf 3195211) (lf 3195211))) (node (node (lf 123155772539024) (lf 900803493190123544) (lf 123155772539024) (lf 123155772539024)) (node (lf 55530505183301) (lf 98962086772788) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826572574823) (lf 1080973870188331080) (lf 69826572574823) (lf 69826572574823)) (node (lf 83572212580376) (lf 7453178234893030866952) (lf 83572212580376) (lf 83572212580376)))) (node (node (node (lf 9740205143286557491204) (lf 1008906381149601846) (lf 7453178242589612261398) (lf 9740205143286557491204)) (node (lf 95668988559498) (lf 819740899189112860) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449747535) (lf 900819986133090358) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884563509310) (lf 1026943868799320160) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11879456905) (lf 123154362794060) (lf 122057199960106) (lf 11879456905)) (node (lf 12953460909) (lf 8855446047466539712540) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769369) (lf 14361919546) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227943) (lf 1130488178931875862) (lf 3227943) (lf 3227943))) (node (node (lf 1261056275853262856) (lf 126452897759334) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 35738356244535) (lf 1008900880974053420) (lf 35738356244535) (lf 35738356244535)) (node (lf 1062975421309026468) (lf 105561572720704) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3391845) (lf 1130525564072607792) (lf 3391845) (lf 3391845))) (node (node (lf 12013887651) (lf 8265042148516679974936) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347334) (lf 963880283500249140) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1080995317645164718) (lf 8456454220) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 117658213384203) (lf 7305766411889671651336) (lf 117658213384203) (lf 117658213384203))))) (node (node (node (node (lf 1597573) (lf 900814492802809900) (lf 7453178237092054122508) (lf 1597573)) (node (lf 11611185285) (lf 117657945751576) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 1035945574119817268) (lf 48933166964745) (lf 48933166964745)) (node (lf 811059) (lf 14362165338) (lf 811059) (lf 811059))) (node (node (lf 81000833945388945089052676) (lf 7114014731) (lf 111061009776666) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 85770363158556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434569) (lf 1026938374999277622) (lf 62127843434569) (lf 62127843434569)) (node (lf 3482023) (lf 1117024657037197418) (lf 3482023) (lf 3482023))) (node (node (lf 12013756563) (lf 123159664746592) (lf 108864805060676) (lf 12013756563)) (node (lf 1482805) (lf 810742496966901804) (lf 1482805) (lf 1482805)) (node (lf 69825498701855) (lf 1026943867054456890) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522869) (lf 1130511268944838682) (lf 3522869) (lf 3522869))) (node (node (lf 1286173) (lf 8412417942723020161048) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 9150593961442522431532) (lf 1581121) (lf 1581121)) (node (lf 16175128777) (lf 1035945575461994568) (lf 16175128777) (lf 16175128777)) (node (lf 3539313) (lf 1130514570432561222) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1409392645) (lf 900818886352863239) (lf 114358605185036) (lf 1409392645)) (node (lf 12282290339) (lf 6715389547731715719196) (lf 12282290339) (lf 12282290339)) (node (lf 14027399305) (lf 8855464075059188760628) (lf 14027399305) (lf 14027399305)) (node (lf 8121147495) (lf 126458199523430) (lf 8121147495) (lf 8121147495))) (node (node (lf 385035) (lf 1116998269764829248) (lf 122056797306916) (lf 385035)) (node (lf 11879702699) (lf 8855337961075482624028) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670224) (lf 8486529194683838267446) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3211535) (lf 1130517864806744072) (lf 3211535) (lf 3211535))) (node (node (lf 10537345173) (lf 126453166162010) (lf 14898937944) (lf 10537345173)) (node (lf 11437512784544503578646) (lf 864785690750566444) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690018385) (lf 8265042170506912530496) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178821) (lf 1130534359360454692) (lf 3178821) (lf 3178821))) (node (node (lf 4228112407) (lf 819738698957897752) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 7379517383576880857140) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098570) (lf 1008916276150272072) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3383707) (lf 630578720528236552) (lf 3383707) (lf 3383707)))) (node (node (node (lf 73735) (lf 1080962874132037643) (lf 108861583835156) (lf 73735)) (node (lf 58826892337187) (lf 7379508363183486566428) (lf 58826892337187) (lf 58826892337187)) (node (lf 113263322349706) (lf 1116992771199549494) (lf 113263322349706) (lf 113263322349706)) (node (lf 25233924184) (lf 126450951569498) (lf 25233924184) (lf 25233924184))) (node (node (lf 1187857) (lf 109960491778120) (lf 7453340380972290916390) (lf 1187857)) (node (lf 62125695672337) (lf 117658214023196) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976631447) (lf 1026926274868150330) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162395) (lf 1130485979774369812) (lf 3162395) (lf 3162395))) (node (node (lf 118209782145171) (lf 123154363039840) (lf 999913472794493008) (lf 118209782145171)) (node (lf 1414164371814629418) (lf 8486367059599694495788) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007331) (lf 1008923977160851520) (lf 15504007331) (lf 15504007331)) (node (lf 3293521) (lf 1130514568553513002) (lf 3293521) (lf 3293521))) (node (node (lf 1335331) (lf 1008889885857628184) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 98964502691892) (lf 15369543875) (lf 15369543875)) (node (lf 69826438324327) (lf 125358687682636) (lf 69826438324327) (lf 69826438324327)) (node (lf 1026904287253135384) (lf 747672310840082440) (lf 1026904287253135384) (lf 1026904287253135384)))) (node (node (node (lf 13490004101) (lf 100064887128118) (lf 7453250300183650320406) (lf 13490004101)) (node (lf 24741897609229) (lf 8412535038512355262492) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 8486403093894271664182) (lf 6375989319) (lf 6375989319)) (node (lf 17248952545) (lf 9150666047623862812768) (lf 17248952545) (lf 17248952545))) (node (node (lf 14027202705) (lf 125351037075467) (lf 999892582073565226) (lf 14027202705)) (node (lf 132503030833297) (lf 1026906484061798428) (lf 132503030833297) (lf 132503030833297)) (node (lf 1549304248486395928) (lf 126450682921018) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3195179) (lf 1130500273559961622) (lf 3195179) (lf 3195179))) (node (node (lf 10268876937) (lf 126452897923174) (lf 10268876937) (lf 10268876937)) (node (lf 35738356211759) (lf 1116987273641558060) (lf 35738356211759) (lf 35738356211759)) (node (lf 65428391780391) (lf 1035933474525855808) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359079) (lf 16845979722) (lf 3359079) (lf 3359079))) (node (node (lf 29140078338083) (lf 900803496814116888) (lf 29140078338083) (lf 29140078338083)) (node (lf 127007486189767) (lf 8486403092794760036404) (lf 127007486189767) (lf 127007486189767)) (node (lf 202317723713616) (lf 1080987063388209228) (lf 202317723713616) (lf 202317723713616)) (node (lf 85771235835932) (lf 7674728314962298044424) (lf 85771235835932) (lf 85771235835932)))))))
set_option maxRecDepth 524288 in
private def p37520 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e1c7b482b11e823d74759848101ce4b0c07992c901b64a5c7af83bd07ea1d143a686890d2e1a9437d8075000a08e2964d2091e2e4994034839d01ba0ce4244823b1eca4b1e37b81bd0d224b1636080c8a58719943318619257d4b0604782c904e60a3412c52bfa4c60ac49328f171eba3d8475984810bfa3984695818d257b032435e86c10d121a44352874924cf499c03a52bb8f4e1d2295cc2c91ead4a9e9048399073a0e7c19c82eb0e1e1a2435e86f3019208ec95352b78c5e4ad621e84d4a56710ec31784d4a563104c31792a508761352957c6f325414ab637d87710e994a9695486250c5a164c33286630c324a92955ce931a56098417352a980c601947a452a581160ac495284770bfa3a4c7308d2b04c20b9c38786890d7a1bcc06492a1254f063478a52a59e9a3e8495084810df61a5c3a683f6a54708e405dc1df04ed02d605a82b101763d14950c1e7047102ee05d80b50df61a5c3a68f7d08260fda94fc3bd07e94a762128f74a53709a494cc27901594a5e047845aa52b09846955293877a0fe2948c5b508154a3e0168276a51b018c11b920b03be3d541648276a5170734299528789c614da93fcf7123723dba92ecf87059a497491b9287251e0e641ce8349048a3da41cf80b7056e022c0358ed104fa4a34171870f0e221a2434686fd0d6649fc8c380fd24d6037491481ab090a067c04e8005007e09a42dd8eeea4ff19943318619175a17f478581b904963c9479d9229033e49fa5d6cbad25162ec2947cf87250e497491b920f059a01ac1cc839d069209147b48ed1073e09f4004846f08ee120c94680dd01fa074c2998fb2a51b20e441685df10554a2e2ef8bb68013022c13e80e300114a268dc8fa4a50f497491b920f1ead4a16080810923e63c5a941cf2123723c8a940c0710006053a174c2e9019149fe071804124fb027417186b324f71ee43885279812a121406e5271a4e2032293bc7a70da949d636a92738f4e1b02938c6c324df46940a7525d84964972174c6c505d249b634b8714a4d749a479481c11ded49a60dc81bd1e1d499e00383f480130ac417192070e1e002403080650d123bf478386fd237209a42dd8f08a4cb02240458f16a4c703ac0738ebea4bf023c056525d859a023c929806b1f0e199c332829f07320e741cf834901de037491f925d1eae3c047b48f1b056e06e492f52618bbe2c8a92fc08908de023c030920701ce486475b525d9ed2497479951ff811e06c48ff525d84f63d5a92dc7b70da1496603892578192480690086a4a4ab1e44372525383e209da928c42d07cd493e19c839f247949368d882e2a497139c0b15249855a018c06492070d820e7c34883970dee0ce411b5247a4160e7c19c8396a48b023c05552438372053a920c2cd06a948fe0d69228a47b0b8c8d88236a4771edc37952398f721b8291bc6670cca48d615182a701260b24919c1eb04ed48c63db8744a45f1b84916c7b90d7d48ae16183ab073148a60488198a3f318c4312806900d60d548fc52278d121a94038522582220582911c6d70f221be2910c14f00e2487e36887b70d4948763dc86caa4371efc3d0520f8126483a90cc04b0159485e8c38fb4a33b02548ce52158db2079c11b86970df5484e3e087898f761e22908c6fb01921a5c362520f859209ca906d1871f75482604892088183030c060920b83ce08da904c1190339481e17192058192480e38792018f6e1af28ffc053015147f623f847b23f73e9c8dc8faea3f3035c1ce479b819e0e7234fc69f0f3547de31e91e30ce947d61f084d4a3e702440ce51738c7a45ca8f8c2d10731471e8e3872283e707cc0fa8638a3df474c8f1d1e30f7947b60ae8354a3d718f433b51c5a38a1c8a8f4c65d23cf0c8c8f2c7ab0e331eec38c469d8f5a1a7439b83a0a3c71a8c3d4865ca3c30c4c19851df824a0c8a8eec64d23b719f433051d98c7a19728ebd1a10065475626491d0a3a7191433b51d18292135a8e7c3a3067e1ccc390c7bf0e41473626491cb827e135a38dc71b07461a7439b51c98f7a471e3df871696f30c241914a4d9736144c5bc47a58a2a293236ec7a50c451a8635086dca38b1efc3d446e98dd2470e3d7871aa38300b4017856089870b841d344b98972034426151bf812607ac8dec2c904e146ee1958115029946e604a848d078e117a8dbc367065d46d60bc8111029946ce17391b18de646be3db870ea35b124c271852ea3570da433751a981a2075a8d3c06701ea05fc0414001800e000c000847308360fcc0a8874b234b1e4436b51a381aa036401951a183da07bc31c519f80da1234204519d891e117a8cdc49701b9466607a817d03ad465e8c3918ca32b150424484c0a3270ebc07d8304a32312ac277c7450f6e1d6a274c4ef0c5213a28c7c5450cdd463675e85091d81462e27584e90c9e462222cc095078211628c4c48700da10b41df840aa30f15042448532a30b019c24384350815460e03380f90876020a22cc48508b108be117821b0065460632084f70cb945fe1b8866ea2fb0dac337426f83e209ba8bdc65b0ace45e63d591778f761dda8bac6370c5209141aa44b7896212dc06e51738cb619d48b8c7a922df1efc3de516d8c8219728b5c4cb099a00ca8b4c2dd0c05459e187837706bd45960f882c7048d458e69d84f31abd458625184a71c01) (ReplayFast.packedGroup 6 0x4aae5838f650a1206f40468063241209e495580c901be03ac07380e31ec23acc76692d5086a4ada955c279011a018c35f86c10d1a1a4437087570dee08ec11c8339001e004c3cd839d0326113c069819f013602bc7664bad81260b2413992b9086e25d691b806900964ac2132c0b5160e48247c38f690562497413289750b764a5478a8bad1ea14a56045806303ce4a84939c26924971bd48d9c7b90dfd2eb67c3925d1ed202d413289750b7611f412d808b0562199c33281bd0a1225045c9829f04aa2eb406486c10d223d1437b92a0975b039c75b497581162c1c8dc920900d23c8c7a58fad037a079c241924901be03ac07380e31f523af476b851f82fa012c21a808284cb022c58391b924120ac413c827b04fa09942fd85fd05ba0b7c28f8f231e963eb40de80632542120c9084523a4e61bda28fc5bb12ea147c0318bad1281147e23e85bb12ea022c963808f0a3e1a4437b92a11e9a3c5479680f3090e142402a84330982465c6b8451f811e1b043c780c90bda06f428f85231e263c947278d7100aa03cc8cbc1cd015125d676d8f3d1f66023c02a85e981e602b2132cb0724120ac4132847d0b7617a43c786910dee25d47a8898380c64a824bac9830b4225d48cb8e5e9307260c7339197a5422eb62848f1484cb09f413d827901162c1c8dc920905623b5c7918f4b1e723eb403192a100aa120c0de86f50dee1a3434886e10d821e3c06485e901d609841328fa8960f124c9434265811e46e49048f2301e6121c0549287033e3eb40de8191020a47fc77740b5a4123e1c7b482b124ba1994331862d0c4a164c583924b011e02d413c827b175a099430c80f3252e465c2dd8e9b1e71465e96592a91cbe17a43c786910dee4a8478a85071e952eb613d827901164aa415885fd25a60b7c1308e971cbe2eb42ed80f3232e03240c68523230e3ca28cbc08f25521b0434886f725423cb474dc05501592eb604592a91e9a3e8479292a109024b2437b4265a52a3a4a05ad24b160e022c92e92a90c4a18b42c992091f0e3da415886650cc602d478a81e725421bcc37a86890d1a1c3c37f82690b763c8c94b86191e4a03ac2fe92aa816b199c3328b0704b6099414f924b011602d492e92a90c4a18b42c98f871ed20ac43318bad0c32465c8d98e9b0bfa4b4c7a68fa103ce4a8424082550dea498c34692490dfe063413492a78ba6399274dc08f24120ac49668e931cc234ac74d80a5256e1794931845b01b64a9a8d9c08b1f524b2c7a580eb0bfa079c9248e61031a34aa5d6c6670cca2c1c12d8265053e492c04580b524ba4aa4312862d0b2648247c38f69056203cc94b92cb2366465c7a581e725421bd434686ff04d2099c96192cd256e2eb2961c5d31cca09540c68ebd01ce49228d9c6670cca096c14f82b10bf609545d691978b76141c72f4bad9e963af495080e7236509969258b07011602d492e86250c5a164c9048f691f0e19943318b9116962eac5d78bad04ca16ec2f2861901e64a5c7a58f23031a06249248a4f01ce4adc8cb52a5812a116a925c0b51ed23e1c92592a508ee120c2408fa1230e3e92925c0690c5e189406f80eb01ce038c76c8ea7230e05f4041801b24954a9691b8b070116497495486250c5a164c9048f871ed20ac495280cf01a20e6496181d304fa14cc96352a5a46e2c1c05a925d0c4a18b42c992091ed23e1c332866325ba18649528bad04fa3b547638ed90bfa107496692b71d4d2eb65d58baf0ba62eb296ed2a924120ac43178625230e4b1c13e84e7170d4b1e0458ecb1d8e3b6c96392a0a5870ac45c88b4b17562ebc2e992a6960f49749548f871ed20ac458392b91e823d74759848101ce4b0c76692c1253d4b6635e87b70d614b0e96c8b0724ba4ae47598f5d011e4b0c20e84191ec23d6c07992db80ae02b296ccb0724ba4ae47598f5d246e4b0c960c41f1ec54ae604982c904e64b0491b4b07816a01a45838093059209cc13b9237003a4ac607692b8960f02d492e92a90c4a18b42c992091f0e3da415886670cca49947a08f171eba120495880f9256e2c1c12a829f1e5e078411c86f30d121c3c96a8ecd25af038c14082e6a5ab023c02580a8960f0ac4333866504aa0a7c79781e104721bdc34886c125a64b5458185d3160d4b560c2818901920b7c5c852d39a5a174c69452cd9cc234ac0c48b04a56f01a495b92b982fa020a95bc6672567012c02681b6a5633e1c7ae80b524ba189431685931ed2199433186191ec217f46e5841b1ec502d692e92a90c4a18b42c992091f0e3da415886650cc6104c95b9237241e499405a8ecd1e823d740718481253e3acc95986191ec217f47308d2b25724a9a94fc03724ce01d411c86a500261a243a283f4816b482495b9237241e4994209925d0c4a18b42c98f871ed24b3405a92b1253e4b4604a92cf890a116a966d2a501d6038c76c52b788264974312862d0b2648247b48f87256e4b0493292c3259a498c95252cda53e4a5e2429296a53f0ac4965929f01ce3ab475e91970b76397a965c47d09023e7a94fd2a9253e3d247908f9f254216ec37b8d291cbe4b26348818d25894a7e96492a10df6499c34b8ebd0e9a4a7a964cf151e9616ec1de8d291cbe0fd40c686998e9e032434c86c6a4cf1bcc37d86890d2e1a943a69266a5874974960808f2552189431685932412)) (q (ReplayFast.packedGroup 6 0xba638a82e901be038c07592e901aa122c93192191db11c5615582ad1e810ba6954920905c61c4c3d386f705d21c549058f448e2b4aa47a0823703c2095479742e985c61c4c3d386f70d524aa493282e90476482c11b85791d663d7400285f100ea181c20e8f6085d30b8c38a87710ebe4aa478a8f491d620ba42fd85f508de125c90381bd1ea10ba61748f4d01fa181c245882f01b90ba6239841d0ea212bc0de85391ea2125c29942e585aa002416891f1073e0e7419c8245069217c42fc85fb0c0e125424b824b049e498c17282ed0e261e9c34786d5250a0aac174528580c23d9494281c102ad0ba603082d10bf2125c24a849101160ba493581c123e63e947608f3d1f5a04040f1803b077a0052172d2631dfa0aac1728f0b1e0e1c4c77c8eab083a01943d3803b0d5201d2976d2a51f3d178623f847b0bc14bae08991f2a5d317e42d085f485d317c42fc85fb08de0ba2973c2d500114b9607a81d4a4df49bc03186c30df203242f3823ca5c7032491686fea5171edc37e4f059e0a4a2c76652e19ebe46e47ae524981260b24139827704f2077c92452df80c6482c11d85811eb94b76291920aa5ab1e9c37b52c99dfa3b94759921b82da053a902c0e701c63a9a782c28104fa3cba34dc7a70d511a5e031921a8d2316ec7a5468988fa12042f0cf4b23723d2205ac061019249d40ab4009a4ba3e1c7b480b50bc21a447a591b91e92120477d80610d360ac4318862506aa0e5c132839f01b60b249028f410012022c76580c9252e1af47a686890bfa1c3c1754691816a3e1c7b482b124ba18c4312806306aa0e5c13280d301b60b2496491b908be00bc1da83c123e61a447838f051dfa12042c092a10df61a5c3a683f5082e3c32348d26523720e7c03182b11eae3df478d81e7090216040dc823900121bdc7688691252e1b047c092cd81d60322964c5e11efd4b1e3df8722a56f05c47d55247883e3eaa346c1e700c609a437e86ff0d121a3438786f5248e0b8a8f3d1e50cb517a637f927b05cd178605a8f0124ba02d413280db0c4a18c41aa83970bc206e40e08f1b23ce3e122f0d25d016a099416486250c620d541cb839f1f0e11f47b4862f1eae16ec0048ed1247e3c6c2f091871f0a14242758e1e8bc33e1c92e80b504ca0b247ab85bb0bc211f40468f690562199433186191f0203ac2fe85e8a51709ec76451a7809a469a90dc03900e148160dc81c11e2a3d448f3d28b2451465e1858bada3ce196a132c6310c4a0d541ce40b5a4ba3e1c05a8265175a3df44bac5811e8925067a585811f3d099613285e08eef1ee43594751a40a0b9a34dc0eb01c63d3494b8eca8bc349747a2435da52e1862132cf8724ba482405a835d0856099493285e123723dfa2f0cf870b02079c0318f6905623e7c34d85e104d21bf437f86890d1a1c3c37a920b06720e5c1cf82e505c617f40718fa1252e3b522f0cf870b023da42f085d10bbe1ddc94b92371daa2e645a980e30ea11dde7b486650cc618647d08e6f1a6a03ac3a8c18d24911a6e7c385811ed20ac4332866304f609f479b8ed504aa4a5c30c8fa124c611dc2fe85e90bbe098469a45e983ce018c7338d2f0ea2063434480c90e1e1b041758691073e1bdc1cb857b8672482a215cf151e4616048dc8f2086bb09949049265016a3da492e8f870cca198c2dd835d1e2a16047908b071e5210ac13c827b04fa3c4c76380550af615f430c8e671d4214742a38e7a8afb023c2f4457b811e09e42fd85fd0bae0b747928d83086603cc2439197098110ae90485811e42079c03182b104d21bf437f86890d1a1c3c37a920b06720e5c1cf82e505c617f42eb80e71e4a2ecc756843312e90d767c38265016a3da492e837506ba482493285bb08563d445838f490af616ec28386670cca1a6c0fe827b053e2e4a215c47d0af20ac433286630c5e06f42848e6b0bae399c30c85b508563d248c484d4885725041de84550eae1a3435f876d0192149406f80e70a723ac495b919886bb3e1c13285bb2412499405a8f6906ea15f4215835d04f6141c34d47518d7a1bf4064818d04d91a8e35187bd0ced1a6e73585d71cce16cc2d58e691cae159c8f5857fa2de1dd2285cfa1160e3eca1aec57d0afe079c03185bb0562199c33282690dfa1bfc344868d0e1e1bd49058339072e0e7c17285d7176639ac698829f0442142c1ae81fd1d1a159c28fc62324361dd2215c0b51f0e16042be857f04ca16ec23e920924ca3da43328663037a142473585d71cce18642d985ab0b6a126c7348e571b5e147c073842b172625d475b442b8c5e09ec2b387770d361d4421592b9879e135228fc1e7249209ec8bd4265a412499405a8f871ed20ac492e8f411e2e018c2c08f5d23722c1c28f8f5f1eca11f40de850901921af435f86c10d121a34348870f0dc21d5c37b8265257208dc19c8397073e0bac961c5d70ba239aa95cc2790b023d748dc8f5f08fa1994331800f002607840c98455089e3cbc0cf85d10bbe026c73789551d9a1864958c0f325570154054426580c611f415880c90d7e1a343ab86bd0d121c3c92482e70026174422a40b5a4123e1c7b482b124ba02d48dc8b0704ca2eb47a08f651e2e3d7c241808d0a3e018c5838f65037a4aac06492070d820e7c34883970dee0ce411d451f80d2037c07580e701c63d84759851f1d99) (q (ReplayFast.packedGroup 6 0x3a4044805f056a032435f86c10f721e9c37086ff0e921bdc9ce93e31f4a16449508f50a7c7017c9f0c41d07e94f7e90586f324ce4f5e3db85790e1e4f5c2f852db84f24b6a9eec05f03e209dc7a881eb05724ebc79e53db81ce038476753d98eb612b29e8c09304ee008c3338665012609cc13b80dd03d64f429ebc5fb05d54f5601280dca7a709ec17453d181e60a9a9e7c093059609dc018849108bd4f362bc9210a78f017c7af8fa9012607c416580e9278d4f2e24582cb25dd4f2604a849108b54f1e13b841d1e9607ac15c8f39275f032401d93aea78b17d42c88f6f0c163e829e1cedb252e3eca7cacf111f2a04249e0c35b032d4efe7818f09277b4e7422a535b8ce24d6a9ddcf0f0a123c229dccf1108fa3c229dbd3b7056a0adc7c585911f294ede99d8f591eba16449ab53b58f4e1a3a9d9d3571eb20adc7ca53a388be4e8c1e08f88a76303249d7c6bd0f6e1a9403a53ad82da05429d2c05f27494eae02f803500e94ea60c88511032d4e9e0cc92631e5511562dd8454a6af0ad49ab53a581924e8e35e87b70d4a017c9d0c03d083201d29cfc69b0eb94e7615a835b0022004c0cb844d04d94af602f92bca73714440c85399a3723eb2965d2cb1f4e11e47d753978d7a03229cad35d055e3d62901d20301914e4e0f39210a50711ec23f9282a407480c17553918b163dba9c7c47b08fe3e349c6d1b91f154e2e17c8272a7134e2415d82bd1e8d4e267a982b91f294a269448faca6f31a949bc53879eb23d7c33885091cc94e162c092a0a70716ec68b538189d61042908d21104714df69be823aa6ff16ec7ac537da3620baa9bdc5cf00114de6205841300e94dde3dd87a38f46188a9bac1e706b609e41335353a6a64dce1bb83831a3931a66348d770712336a9b2c05f26c94dc61ad838ea6df1a6c3895257a4ae01e29b6c4251f214dae1df8408a6d3017c03c536780a602aa9b2c03b00e14d8e2bc85f8a6c33d9c1438f3ea6bf017c92c535d856a0aac7b5522780be489a2c8c5910bf14d6e2dd8faca6b300dc01c8ecb035e3b8a9abc2bd1ecd4d562c685f8a443017c94087710df608dc007800524414a0602f86ad0db24a028fec48323f9148e291823aa6a732d41be8c548e5f1e443975227a44e1af29a8cf6b06763bfa9a7c2c3073948b600a80c9245a1a2a919c7710e093cc67988f55012648ca9a6d34d1e550a1e0f58286a69b0d6c7b3534b857e3d029a4c7310e9d4d1e047828b04e54d1616293438c1217d29a0d2d901914cfe35f80c8a45f0d6c064922f03214cf67aa835b1ed54cee04981f0850f024c1438274a66f017c0709336a67305b47745337813a01cc99ac69b0d694cce084814ea6630d6c133532f85860e62996c08b04cd4cae0b981711dbd4ca61be83a0a64f0afc13b47258f761c92992c7910e054c8e39886baa643027498fc7050ee21ae2955c08f01e20a4c955531da4563c6298dc7ad0e6d07c60f882c704ed1a563b88694a40303249008072a62f182c2fa47ad8f5e1eb298ac6c501914c4e78e92091e054c1e78092f9a4123c6a44ec30b0645066644e81991e363dec90486670cc64be498386310c4a0d4a97cc6310c4a0d4c180c39f25f20c04698530787660b928d7c6fd235e0b8a97fd1871e4949ce1919253824a135a346c1e724e6482a172d2f919c5066697d8399113a066497f8f1905ca3c54156806305d248dc047800925f60e7c8fc80ef073a037419c849109163c8c792808d01d61a341718f170e2609dc3d381df0dee08da172c2e9246e023c97d925305c94bfe97d86310c4a0244904930723e600b41aa827705ca3da244ec1992456227273ec24d06a9227644e86310c4a39f478e931305ee4bfc97c53139cfa3c7444e86310c4a2ecc1c492ff166d4be697c83770712360a97ccccf06fa31ba73ed209113a18c431283531cfa0bdc5d992f9166d39f6318862506a6227473e8c6f1b064be61c48f7a9cfb18c43128353113a3dec1be8377199d227631886251a622d3417b8ce324563c6c9048353262906660cc922b25f1066697c8e7d03323c6a180c38318b5066669886310c4a48241a98c5b03324c4c6714199913a228468b8d3105e60c0c1808d2f033203740e68d210a3a3e142448f81094a340297cce7d25f24c5c78d5319a3ca0c8298bd2091a62199c31886250cc60ecc1a98ce3262b316c989c3831ef54c4617585fb0bdd4c3e2fd85f0a5f33c6c13c920f25ee3da273ec2790c62189473e920f1e36482498392f706aa093497c8f5504fe092c7984e7d9cfa3dea986c30b06414c2e9528f8ca6133e3423e8f94a60b02449825307a5f60e72982c275005a47ca981c1df04e94c0631e865a9cfb39f478d52ff849a0d4273ed2ff07120ddc6c18e6b012206640e6850d1cf94bfe904837525fe0df490480910c6218941a98caf18de06640e6850d19714bfe318862506a6333a0d7c091035d4bf6048803700723b4c77581af822606bc0cd52fb85a20b0c00452f9a47e3b3a97bd2090c62189416a800905a20e741aa923f04963c1297ac30f07120d828ffc0ef23fd4bce16892f189164bbe30385f48f7b1efc3de91ea8e470c2c1b087230f7e1ea432d52639e2e16ec791518da31a3ab2174c2d500120b441ce920f05ca0b5400482d123f218c4312833906aa0e641cf82e9243312543afc58b0bf1) (ReplayFast.packedGroup 6 0x141c7c654498d821e9c3a49447883a017c9fac3bd07e525d612681879f0a061c24793f51efe3e1424b8625092618b42c98f870b7625d469453f5888a3e1424b8f87030e0adc247846f01b6022402f818d01921b043d387490dee3d140f3858127c208f49fa8f8c830f3e1424b8445030e511c99d925d1eb1511e7c284970912198c33281870c3210747c3848f092611bc06d80d5030618b43128593257e09cc13c8447031a34aca21c58127fa3d0a695d2d31a55111ea1f808900be111c7b885fd0ea150fe15882bb1e854afe02f806f1eaa3d042c092be830f061ca12d33b1ead061e2228f85092e3e1c247849301b6035431686250b26061ca1f942528864d1c9158f58a88711149158ed2a84b1194a12543f9ebe25047c6827325a60e6417e8d2aa84b340468285df19fd061e2378089031a0624a1293f9030e4d1c7ab41879f0a125c7c3848f08de3b340c38ecaa84b3e1424b8f87091e11bc7af8f4b030f0aec0c353f9806e0ef4232809f0d6a1e9c3a49424888b3e1422280df01ce0384074943d28760d6ca1f808f27f2504ca2092a5230e510aa22c33b0b76316aa21d41306ea146c31886251f52142ca1a8f4d06b20cec9a28c5b0b763ed2a09c48909263e829fccf85088a0384074943f011e039ca1e943b06b6037ca09944108b64fe2a20c06b05820372a09cf85091e504aa1fd1871db14fe69a291871f523ed42dd93f8a87b461c7b9543ba30e50e676c93471ec150867b393471db9504e22280e91f0a12242838fa8a7f30fa4316862527f23d32222cf85284611129cdc477256f50348fd4f99883e10647cc4fab884612aa222d41303763e1495b846f273611147cf8b071e123eac0b894390b223ebc23b94208b230b3c2c854399e120ad4a048f4a888b504c95b835b088a112c680539b88f211cca1052b7a8260ad40dd8f850112017c06486c10f4e1b549cd85071f3e2c1c7848109256e0542a18c05f286204240a881711f7150de1609342a86b142c785543380be4f32a18cfa7160e3c429e1c1bb01124f0aa17c493092e3e9a9cdd413056a02240dd805f01921b043d387490d7e1ee41ad8507248e0fcc370808900224e6aa16c05f000e01d29c9c941272550ae24b940ca853017ca1383f307f2107c2bc85f91f71509e24484971f69509602f941ca8273e14a099423812a5056247845aa8273e14a09941508ee11f4a10d1871f515056a0982bd03763e14044805f01921b043d387490daa505499d8f5f25823d74583941f9dfa04240a881711ec54b0699d83bd2581507620e83f2a583017c96083f2a82b504c15e80890376017c06486c10f4e1b547c294152836141c7cf8b0727863c22a0dc05f1e922c1c77d810902a205c47a7541980be4d447ba8eff02e2055279bc0930d821e9c37b86bd0f6e1c3c35282bd00be3dbca0c827904ea00b40ef81eb046e3cdc19c833b26ca3c1c0b58160a8330af417385fd230e3e82a0ac2bd011206ec02f80c90d821e9c37b874907d2111c7a589410472004c1fc44478112017c06486c10f4e1d241de8447282a0fcaa0bc0930d7a1edc352805f04ee07ac796803b00ea505620f8f4e888f0ef402f80c90d821e9c3a49414830f024c044805f01923e1415f8287268e09cc13b82790046077c0c392bd088e3e7a95ec4931d9303ec06e44478d7e1ee434586bd0f6e1ac4044805f1e6e3b5401d8446830f022402f80c90d7e1ee434586bd0f6e1ac4764803b1e723d2c76583bd030d3ce602f92bc9d931afc3dc868b0d7a1edc358808900be3ce476483bd006e061e0c3809ca8030af404481bb00be032436087a70e923d7c7a094171eba2c1ca00541780be0ef4a0ac58107f1504e7c293ff1f5e504c2389216a8273d9c04981f11ea60dd49c481bb0112017c06486c10f4e1d24a078fa7160e4f0c788540f877a503ca08c41f1f71503e02f83f2a6c31b043d386f70d7a1edc3528f67012607c47a983752712017c9b082bf03c24d9413b823702d6008c01683390676058478853ff892e4ffca06c2cf26a94ffe24b81bb27f6500c9ff9407160e1d7c7a08f631dfa502e0b8940986764882a03d4051f3e3d7423893cb1f41501623c84731ebe4f2c7d45403855e0ae47a153ff892e06ec044805f01921b043d387490dee4ffca018f5d25460b2c9b15403892e06ec0448b070ebe3d04a00d3c31df91d7e165875ea547017c7a48f5d01260b2c95153ff892e017c9e383bd07f20fcc2bc841f0bf20b2c7b153c79ebe4f2c9e353fb892e4d129e1c109259f0cec05a4f858a063e1295ec58124213e6e95e808903760d6c7cd52bd81c203a49e14f9b9f760adc7cd91b91f4a120404a93fb1eee4af49fe92cf1f654ff63318665093617f430c8d350bbe34ba9fdd1b91f363eec7d28481056e017c06486c10f4e1d241268fbb1f4a120402f8f510b020fda7cdd1b91f4a106420e8f9b08b23eca9fcc59327ef16046945347857e4d1a223d3ed013a111c0c3c18700294fbe04a93ef27c54fd619c839ca7ab025424280ff27aa117a9f9c05f083a02549f8c3f327df0ed422e53a180be3e9c9d08f9ca7db00dc05053eb8b024af29bcc05f012607c413b8f4b004600c40ef81eb05763ce4064803b0d7a48443db857926f225029f4c05f24154f9e34d8700a3630bac8d8920aa7c311c402f83bd27c14f962fc857908e2)))) (q (q (ReplayFast.packedGroup 6 0x1bfc35e87b70d62123c24980db01aa061c3a7841d285e3e7c7cb8453089e16ec00393748e9f02240dd805f01921afc3dc87570dfe1af43db86a5092e124c24781870e9e3e7c7cb937ba85a113a3a7c0890376017c06486c10f4e1d2435f87b90dc2061c3a7835b1f6f065c00883f28e9f02240dd805f01924fac9b043ff830e022402f874f07fe4de47db8f931e8e3e2c0de806d23723e349a293891f0e032435e86bf0f6e1ee4352875727fa0ed4009942d08264f1a9bcc47508e24a227dbc3ff0e9e061c9a2938928c201b47db8f511ea619c468e895506b63d0415f8ec89f6f46e404481bb00be032435f87b90eae061c7db8427279a4dec1ad8d1d26f23ee29bdc6c30f221dbc35f87b90eae06ec0c3808926f64d829e6c41300da02240dd805f076a004c9e3d3cd08153ede8dc86bf0f721d5c0c38089278e3edc1ad8d1d1f0e4de622a93f09f6f46e403686c30f221dbc35f87b90eae06ec0c3808926c23edc33885270a7e3d8c15f937905fe113c2528e6ea8c318b43128fa51f4e164c3388e651a3a39ac4a985d106b639bc7ae945f857e0bfaa2ec05f01921af43db86a500ea001490842ff812609cc17f80dca8b303ec0eb43ff8e9e061c044805f01aa036c23783ff1f263e2c0de91b9092a3e349c48f8701921af435f87b70f721ac43ab93fd000e51647ac945b8b76118c2295459a68e09cc769827908ca02829fec455089e3d6423293471da54fc63388faca6f73edc3388527094237da7dbcfad1eca113c9a384651db50ffe3a7805f030e4dec237808903764e2406493dd27161b0c3c8876f07fe109c0dd846f0a563eda9eec6bf0f721bfc37081bb011247ec9b0939d27e10ffe8dc86bf0f721d5c0c393c727e24f743388e6b1b6a0ffc73285d10b6a39ba9eec1bb08de036c06a818701124f729f8c6bf0f721d5c37081bb08de034406a8187011247ec9b0844f06b6118423281951f3a3b740cf805701554f769ee8fad08aa3d92295c6710a554f1e35e87b70d4a50b29c5c0db01aa061c31686251f4a3e9c2c986711a3a39ac732835b0ba23d749c58e6ea6f706ec23780db01aa022424884951f3e3d2415c80c90d7a1afc3db87b90d621b8437f87571f2e113c003939d26eb3d749a382731daa09e40504f978572034406a808908c211947cb8ed5268e015c7ae937501591d3e044805f08e610743a7934527124f1c7c981bd26f54f1e3a7934527121074239808900be06ec9bdc0c90d821e9c3a483f6a6473d049a38eca87ef0fa41f983f7076a0ef4a2589411f5d1d3e20e84730112017c3a78f931e8e06f49918f872712160406486c10f4e1d241fb532381b611cc0c3808900be12447c683bd2646115c9f053238e8e1d243dc87a70eae1b0422780c908ca0acc4baced3268e3d623a7c47307d2126c044805f03761d3c9c4849912ea03227c2c02f08b925d636087a70e92035420e847300be4fc23a7c4910376036c06a841d08e6022402f860901920ad415c93c71e820ef49a3827307e63b2c13c874f08ca4c8c9f6460980be1afc36087b90f4e1b843a4844507e5115e2bc86090be111160dd8187011200441de819706b64f1a0c3cf85088a061c07380e90d8e48aca1e4187830e115c4ba93fd059a4d5492e4457a8b6115c9bd897592ea3e14222944e88af516c2e78457088a3e2ca2c91b92611516e4ba84571f0a061c2228f87289e4ff48c38f4d1ee60ab492b53fd9f0a11143638975830e11144ba940d1f0e11dca2d925d1ed60ac49fe545b92ea0b04915818708ae25d4a068f8708ee4edc9fe497592ea3e1c23b945924560022a2cd38927fb115c7c284450112017c9c8cf8b160e3c0c7c88109037205c49bec0c924ea05424bac457030e4d144ba82a90bf2162c9c882ad1e9125d62228187268a115c92b8f8b12ea46e42388f8ca4af017c1688399073a17d42fc839f067217ec2bc858b27224df47a4497588ae3e14222808900be3e2c5838f031f2206e40b8842724ad115e22b8975088a3e149fe80090d8d514622d8f8ca89b0aa42fa86071e9a0ab47b953fd88ae061c2228f8525d20b44363d1871f1d115e4ba8f85030e14cc29c84450112017c239841d08ae4ceca218f8724ba3d647b582b70bfa12bc3ae87610f4e1cc43a486c707ee03240c693fca8870b3ca284457883a11cc4ba8f85030e14cc29c84450112017ca2b8f87287e510c0c680c92892115aa21c62507d218b42c994432899515e20e847300be514415482d105963d647a381e728aa0fcc1da83bd28963e32a2ac7450e9a1edc3b8875b0df612bc11c85fb0af217ba4bac24d12e9514e1a4839ca8a311cc2fa85f90bf613be2bc84ee92eb11147c28975289f461c9158f8e9e9f12041f4805f1e9e0ed41de944b1282491c1fb544b812a117a8fcd1f901b93d3e240805f07e60fe420f85811e9d25d62228187268a3e1c4ba858124563d1a4bac05f030e3e14299853907d24d147c3841d12ea115c24086250c5a164c044944b289b120496984ef87ee13bc257445789020fa436087a70e920fcc1fb83b508ae25024bac41d07d2061c9a28f870902189431685931f0a14cc29c808900be0ef41f987450e921edc3d3875b0d8212bc255844912ea512e0c680c905763d124bac5fb1a62175c69541879f0a124c7be8f8509123e042228f85092e123c4ba818724ba) (q (ReplayFast.packedGroup 6 0x3e1c7c98f8b23724af49e0c74f1f194e66160933b00d6061c9c1853728624a949c6835b1a2e22542dd92bd1f3d4e3602f8f5d09c6507a9c1cfa51eca3eec8dc835b27063eb2985c08900be148c05d82c108b64edc06486bf0f721d5c99d818726164f749c6530b8a4650dc05d445b8a4602ec99d81870112017c20e939908b64ecc06486bf0f721d5c9d18f591f0e4dfc98553a38d821e9c3a486bf0f721b8405d81870112017c95283f3258200449e04f9b830e02247dd8f651f364dfc7d6445b81760b0499d93a308b63e4a9d1c41d00be14cc29c944288b7061c7b293e506b6116c7d653998a4602ec99d81870112017c9cc93b301921afc3dc875727ba3d647c3937f1f1a02549d153dd8a4602ec160933b00d6061c0c180fb01ba22544aa867126994e6629180bb058201ac0c3939901f6037404780951da63e349dcc46511e54e6605d82c10a4617e42bc806b030e022402f80fb01ba025444a8955088a0e2c064445b912a116a291d22b0a453df624a8f7ca6ff0ef422a531787e600441de81571e11148e98b852303761a242498f8a8a474c5c05d933b0a464ecc0c3808900be032435f87b90eae4dfc9c6cf591f163e1c8dc945b1f194dfe05d933b0a464ecc044805f01921b0c3c8876f262e061c9ee8f6326fe0d6c68b8d1d0b76177c68a858f1f4a123c7cf537f9eca124c7ae4f63a67619c468e852706b614fc7b15317a62e06ec7bd531781764cec29193b3030e022402f80c9262e1afc3dc875726fe3e4c7c3848f1f1a0ef49fe537f81764cec29193b30112017c06486bf0f721b8435e87b70d4a4c5c20e818726960d6c9adc197000601d29a5d33b1eca123c960c6c10f4e1d2499d92c11ebd4c5e2918f7b0112017c064849b07d2146c24c80d5030e4c5c1ad8d1d274a19c47ce83c108b94c5e36187910ede061c9b086710a7a149a291c0bb2676061c044805f092e124424a86890a463e2c7ae8f9f06b60ad406486bf0f721b8437f875727211a260dd81bd1f25148e044805f0a46032434482b51ef51a26a1280ba8a47124420e86091ef5111636087a70e921afc3dc86e127c24f8c2228f8c817748ac05d43ff8a460322178c2b3241502ee0c383ff01763e3c07f868908de1bac98482f127191a261ff80bb0d12485e3638f928d130ffc05d8f8f01fe061c044805f037a1a2437593891f0e032435f87b90dc21d5c1788f8b00da46e47c6874f01ba0afc7ac85bb08aa114c008851703251d3e049937f128d0bc67c38f470c5a18941f485810b2624ec49f8e5f1a2a399406e85d3057e39847ac82f104c22e42375c2c5262d1a261ff80bb1f1e3d1c0c3862d0c4a121c2458f8b0b263e1c105c5811cbe39942e986151cc102ee1ff81870c62189405d846f04164d141fb91b9160e0d649dc92170d120cec65a85e5195d0fde23792a52595082e237820b23fa3eec240847d27325182105c46f268902ee0dd83ff0112017c05d820b268a4e2406486c10f4e1d2436a83f71e9e506c05d83ff041606ec044805f268a4e2406486c10f4e1d2436a83f71e9e146c9e1918728690fde02f943128220fda105c1870c5a189406a80db0912124c24b848f284e504c7a68fa90b26160472f8d151cca16ec1be85d3280235bc73082fd04e502ee1ff818701764d141058f511e9a3d4c33880ff1a3a254c4aa80dd06b64d2a105c1bb0112017c1ff80bb268a4e2406486c30f221dbc0c3820b07d246e4375874f06b6345c9ad8d1c8e9f01b43a793cd9f663d9407f8fa28e9f06ec0c3852a8dd706ec044805f01921afc3dc87570dfe1b840c38fb526c247ec07f835b03ce4e742278895032a099c04d819f04f202bc76e420ba712061c31686250b26518410585811276397c68a8e6506b619c42e98f6528be3982105c6bf0f721bfc37081bb030e02249b0835b03ce06540cb8267020a09e477a81a523fe3b7205dc1bb07fe061c044805f01aa036c3a7938901921af43db86b10d4a1bac05d938b090e3ecc7da86711a3a0d6c7b09439050e09dc13980371e76007401681df04f24d94105809d02d60c7c096819f029a3bc205dc1bb0112017c06486c30f221dbc0c3862d0c4a0fa42c980bb1ea214ac7a940bb8376022402f80c90d821e9c37b80db01aa061c9e685811a2a39941ad83890ce23d9405d823ca79b06ec044805f01921afc3dc87570dfe1b840c38fb526c212147bf93c786b64e469ce8fb1832a3b5628b844e8e9f036c0dd83ff0112017c248848b092a3ea47a68fa1077a0ae406486c10f4e1d2422b83f5083e3ec21ffced50e9e3d1c1ff81870112017c9e38533268a14e49c48f87272218b431283e9083a3e5c2c085930e8a399472f87b70ba61d6c25753c7830e02242498497091e3e2c7c38f8d0b020ef49f093fd0e8e4dd63dc87568e9f1d3c76ac46f08e611dc238934523f51d3e0dd83ff030e022402f874f268a4e2406486bf0d821ee43d386e10dfe1d5c3a486d51f2e3b54a18941b00da46e458393c3277e5004976c0fb1f47024c15f80dc9dab4d1404481bb00be032436087a70e923e5c35f87b90eae1af43db875b0d4a14cc29c8fa71f46109c25592ed030e0224a16846508aa3b549a38f5c9f2f017c20e83f68e9f06ec1ff808900be124c24b848f2712032436087a70e921d3c7a494471e951d3e04481bb00be032435f87b90eae) (ReplayFast.packedGroup 6 0x4ecc0c380bb0936198c33286191f220bb4044805f01921afc3dc8757262e3e1c7ac85fd26fe252ca285317888a4c3c99d93b30112017c06486bf0f721b8435e87b70eb61a940c380bb0936198c33286191f220bb420e931706b649a298bcf670bfa39bc25786710a7214cc7b2530f893602ec3318665088a186417683e9030e022402f862d0c4a4e242c98f97019206ec7c392851ed53e5e36087a70e923e5a942c5fd25193ede1f486250c5a164c7b58f431ef23ddc2cfc6710b023992222c2ed083a061c2e7844506ea0b442fa85f90b3e16746da91731b651116176940d088a06ec34485330a72515a222c41d0176022402f844526ba032435e86c10f6e1e9c352874900ea001c1f944478112017c05d935d01921b043d387490d7e1ee4370825b030e4cf47db44458176111c2229403055a3d1a222c44705da1074044805f0192116c9e782cb26c6111222dc08900be032436087a70dee1afc3dc86e10d7a1edc38786a5030e3d047ac945d00ea15e400180050bde065c11b85fb06ee0baa223c0bb1ed63d549e7845a85db126c05d81870cc61994176933b088e497430c8f91250a06ec3448f871eb2123c2fe92bf9f1a16ec7335285830e02ec176933b088e497424d86630cca18647c893b3083a022402f80c90d7a1edc3ad8f870bfa12bc28984aca4d3061c044805f26b53e4699e8f791a2e3474304c5d31a31111e17680db092e111c344945324d1111e248849705da4cec06d841d07d2061c02f86250c5e111c1ce8339069213c43048f911c3e098c6834f91883a022402f80c90d821e9c3a486d5262d18267af8efd077a4a1436d934907e5111e248849701a2036c06a841d0176061c044805f088e4d7406486bd0d7e11143db87b90af21a943ad86e10be24eac2fd84af095a18247d68f9308ca0d6c76d81951a57067c0554609883a14fc3048f90888f1244176933b083a4d2a176c41d07d2126c05d81870c5a1894331866505da18642c992bf088e06ec7c3928d0bfa34ac7b5528d9cde399c2ef8e609a57017c7a1928d0b02499a223c0bb05da002405d82ed257e111c044805f01920fa4312862d0b26126c33186650c3210749cc930f1ea23d1c7a9848f06b651244a08d2aa73302ec95f8187261e3d1c9b08f52a61f0224a2e85811f0d4b6e7b593611ef14afea1f8f86888f02ec06d80d50306126c20e82ed257e09cc13b82790062022402f80c90d821e9c3a4845d088e503c7d752bf87d2189431685930cc6199430c92bf1ecd0bb606d841d0176017c24b82ed018606f43448f511eee0e641ce839f06721d149ef8f648e8b036c06a827704e6077c13c923c85db02ec176825b0e8a1c54798c2b31e851d1617680db25b60e7419c84910112017c06486c10f4e1bdc3a293e91e951d16044805f01921b043d38749083a4fd2176c0db25b60e641cf849101aa107405d808900be4e6413b827303d609e49d28f31055a3d2c796803b00ea1a9435487b70f4e1d1438993e105da15e49874f3181b602ec02f8f711e620ef401d93b780ea4ebe35287b70e8a0fca9d2c0db01aa10741cc839f273209cc13c805f01921b043d386f7240e4a3606d839d067203549468f42a733017c7aa8f41055a0324a2e93d70d794b6e24880db01aa107405d808900be4b6c9cc827703d6116c7a38f6b1e6a0ab49d7445b883a02ec044805f2806116a96dc49101a2036c06a841d0176022402f935d01921af422287b70af21d6c2f885fb095a18247c68f6b08ca11843a88ed325b63e229ccc491269702ec044805f1eaa3d64157845b8c12032205dc18705aa02ec03582c108b611bc291934b278a3e1c23e92b701fe03744aa85e5128d4d2e291846f05820fa423c92b727aa1bac96552b7a54a3ea2291c46f08e611dc23892b688b7116c29181bb2456513c3444523a456148c22d80bb05824cec03582d5030e022402f9247278a4edc06486c10f4e1b549e0939926964e929e0cf8f1f0e03fc9ea93c101b94e967b38f591ec219c407f895501b9491ea09924725824d0c9d1936127054e8e7c784871f154d861ad86711a394d0e9238fb5090e3e9a960cf61090e3d72923c48b092a3e82291d22b0a453ec606493750d7d148e22d80bb05824cec0c3808900be148c9a193b301921afc36087b90f4e1d5c3a493611f624e8c7cd92a52582491c1de937f28513ec6044805f01764cec160845b0a464d0c9d980c900d6061c7d8934b86b6347444a867101ba03fc7da452388b602ec99d808900be148c76a93b301924d2c7c784891f254d2e35f87b90eae116c76a80bb2676061c044934b1f361224247942726fe3ea276ac49709163eca291c45b01760b0499d81870112017c29193b301921afc3dc87571daa4d867ac8f8f1f0e4f549bf8f8c9dab022402f80c90d7e1ee43ab86e108b6061c7d8835b1a3a4e940cb81950ce23e740088fb508b23b547bf4fb18d861e443b786bf0f721d5c22d80bb05824cec0c3808926c23d8433893d50a4e3d7c1de8513089d148e044849109163ea47c78f61077a0ad41ad80c90d7e1ee437087571f61116e05d82c100d6061c044852308b606ec0dc922b01f61a2478180dd0a6e138c0478095112a3e2c7698f8d030a4fe222dd22b08b54c2e276853688b7148c05d82c100d6061c044805f08b64edc06486c10f4e1b54985940d2732))) (q (ReplayFast.packedGroup 6 0x17c9c480c90d7e1ee43ab810d01aa036c24484850bd6043e13b810f04e517ae7b38f9b0b024e1a2dec6250c5a0fa42c986630cca3d3430c8fb509df16042778e608a4f017c06486c10f4e1bdc35e87b70e1e482ca19838326210bb606382ed088f06ec363868885db0bb422380bb26ba04340c3808900be032435f87b90dc21bfc2938f4706b622540cb8195001e067c133827904fa09ec76592b11e59149e36087a70dee122c02f92a10af2116e30385ee888f02ec06381870cce18c431286631f1e0d6c1a883b326a6336a176c10d018e02ec176848b279651347ac81bb08b6104c30385f5019e12f2176c10d018e3d347b08f8f0572024c165827704e606ec087c1df04f21e8a086c0bb021a002408680c701764bcc7b9410d818e02ec7b981870112017c7b581bb021e3de415e80c90d7e1b0436187b90f4e1e4437086ff0eae1b543b7810d1ede49fc176933b277a3d52176c4871ed63de40dd81871e8617ac2958f76821b02ec7b581bb0112017c0878f79057a032436087a70e92031c0c382ed26760432176cf791ee63edc2448f4e821f02ec0638f730916043c16792ee821f031c05d8f7309163dac0dd81870112017ca0180c90d7e1ee437086ff0eae043c7b7927f0ebe3d5499e9390821f02ec7b581bb018e3dcc9e5810d9eaa111c20f8f74818f02ec0c386310c4a043423780c708e611dc238937923f64e6c92b82ed23722c1c7c68f4b021e4ffa176c47308e24de4a118f9e821f0d64784835b06763152086c0bb021a002424d80bb0cc61994086861905da061c044805f0a4e3a6c087933b27663cd40dd80c90d821e9c36a85bd0bfa1c5468c938306b64e3429b45bd821a043c99d93b30112017c0c382ed093602ec33186650c32149c79a81bb01921afc3dc87570dfe1b8435e87b70d4a060c3c0410f9d36149c24d80bb0cc61994086861905da061c2de8793037606e408786888f2704349c48527093602ec33186650c320bb40c3808900be1e4c7c38f471e6a17f494280930af21d44908827926051e4e08693890112017c06486bd0f6e1c3c293849b0176198c3328619030e1e4c2fe8e6f1a323d6e1be82ea8f271e4c049810d2712022402f80c90d7a1edc35285271ea63cc403a84271f713cc6044805f01921afc3dc86e1030e00d40018005006e064c3d18edd033e09e40584793821a4e24044805f01921b043d386d50d7e1ee43ab86ff0dc2061c176849b0176198c33286190a4e16f48dc8e9b0f2614dca0d94312802138c9e193be9d37149c24d80bb0cc61994086861905da061c74d933b27663cd40dd8f309e6b3e1c7c58f590bfa46e495f4f318112017c06486c30f221dbc35f87b90eae1bfc37086bd0f6e1a9499d849b0176198c332810d0c320bb40c381831e62124c9c18f630f013cc67d38f5d0bfa0d6c68c4e9b8a4e126c05d86630cca043430c82ed030e16f42498689030e0bb4086849b0176198c33286190a4e16f48dc938901b60354044805f1d363e1c7c685fd1cce1d442dd827904e63d6274dc18705da043424d80bb0cc6199430c85bd0926036c06a879304ee09cc0ef82790f463d4c38a8f508f47022402f80c90d821e9c37b8187240e4dcc11b47938112017c06486bf0f721d5c37f86e10d7a1edc352849b0176198c332810d0c320bb40c3818327061c543c0d1fb1ece4d349ce92691a32128c22747158bfa19c473745bd8c5a18947d385932509149e24d80bb0cc61994086861905da061c044805f1ed63dbc7bc8f91037646e415e809303e23dc40648f430d821e9c36a87150bd63ddc33885bd0a4d17ae29b84e32831149e0dd808900be0af406486c50ee21e4c36187910ede1afc3dc87570d7a1edc35281870ce2149c2f584a7094a4dea38ac0bb012607c47a182bd0376061c044805f01b6124c13b8f7703be19c490885bd9cd61744737410d85da04342de8f7d281916f605d84450b7a495c38a82ad0ebe3d222dec2d1073a0ce4044805f092e12547a48fa5055a06f492480c925ba3d72222cf6f092a1d7c2c892571e623d52086c2ed0176061c044805f088a043499d940d272a125c24884950d123e7c7c58f5d01921afc3dc86e10dfe1d5c9ce8463089d043617684450b7a04340dd81b90d123e2c087d2871e05043617684450b7a022402f810d1f163d1c3af82ad1eb2079ca1985f90bde034c06785fb0ea209e413e827b1da63a6c79a410d85da11142e781870112017c15780c90d7e1ee437087a306b6345c68e8197001e043c0868f5b1a2a154c321858526ee1e027adc58b28663d223d1c08900be0bb422282af01921b043d386f70b7a1e8c7ae845b00da162c209842308160efc7ad47a385961d7c2fc8579254516f60c3808900be035406d8497092a1a247a48f8b0572032435e86c10f6e1e9c38786f70b7a15e42f885fb0ea20bac13c935304e60ce49058f5c8b7b3d2402f92a1254511162e780bb030e022402f8f6b1ede06ec8dc84950ebe3dc42c88f55267a3d0ca0181e71a2e3474a1980c90b7a345435f86430f7216143708781032e1eec087810d0f450bb624d80bb030e18b431286630cca0fa4222861905da49747c38593250a4a347a1858109df4a9c72f42ed893602ec3318665088a1864176841d030e017c987933b1f224c5c3448f870a6617f4942853909dd4c5e222930f2676) (q (ReplayFast.packedGroup 6 0x225444980e9021a039c070810f04160374318862507ed082e68e8d170c5a189424385931a2a177c7c341f1830e02ec07380e101d20434087820b27b650f47b58f791eaa023c7bb81f10ce23edc7b782cf23123db4219929d1b690b3e05d80e704160434074943d030e038408793db011e3d540f88fb71ede121c06f84330b4212f2105c0bb01c225d412680bb01c24c8c074943b021a50840c380df0c62189410582cf28c201b49e6867112aa03741fbc2f306a21152167c62d0c4a0fa42c085931276399433893cc8417061c05d80e701c203a4086810f0c5a1894243859304164e2a087cf731f1e3ed4a1c835b26c2345c7d985bb1f52123c95b410d8176039c0c386670cc6043424586eb1ed614ac086848b0dd602ec07480e7021e3dac1ad818701be4f6c047889301ba0b3c285410d8176031e0748f80817702ec063810d00110bb602f91b0821b0434063846f05a24ba2063c10d030e0bb406391fd088e0fdc1ad8d171a3a179490643f7821a031c98491b907ed031e27780c7059e4bc2063c10d018e1a449c792168d8b067c0ea4691830e02ec304c6670cc6142c295c3b308a9142e318862506a113be176810d08de031c0c386310c4a3e3ca06835b1e9a13bc7d091b91f5211eca1a850b06760d6462a44ef821a031c23c847f1f52508c7d94455a6a631a2176c10d05da47f4223920d090211f48c39288888f04340638fb508fa0fdc8dc8fa885db04341768f59088e4b84221847b27fe3d92223c47f280a508c7b242ed88de4f3c3af9406821f3dcc7aa82cb27a1043605d810f021a00220cbc05f0e890436087810d018e0b441ce819705560bb4223848b0bf2091408782d1018e0e74086819705560bb4223848b0bea17ec1cc839f0112017c8c38f51037a480a223c33901123d341a48f0b021206e405a42ed821a065c155810f05a20e7419c8399073e031c044805f24161bec37987710f6e1b1438780c905d606f42fd8ed50be9065e08782d1021a031c979839d06720e641cf805f1ec2024c0f8920f04ee3d3413c81df055a48f2087c10d018e02ec0c3808900be111c087933b272a032435f87b90dc21bfc3ab82ed09de1a440cb8f8f1f0e3e2c8dc8f8d0e9e16ec22a80110026064c134819f04f209f476980f3015d065e9239395088e02241ad8d17112a065c0ca852b001e0414084819f04ce09e413e827b254a18249df93610b764e0c5838f9e8d2313bc17680c7088e022402f810d0176043c99d939501921afc3dc8757030e1a447c78f8726fe4b447c6469189de0bb406384470112017c08680bb021e4cec9ca80c90d821e9c3a486bf0f721bfc370818706b6345c68e8895032e0654008800f020a067c133827904fa09ec29586090bbe0fe2304cef51dba3cfc02c87148a57347468b86630cca18643048fb489df509408742ed818e111c044805f021a02ec087933b272a032435f87b90dfe1b8416784ef0a560bb47c7452b859e031c0c3808906b622540cb8195001e04140cf826704f209f413d92f11de23b6479d940d00b2034405444ef859e4cec7b082ed89164d52087c0c7088e04340c3808900be0bb49c480c90d7a1afc36087b70f721e9c352870f0dc21d5c37b84ef021e14ac7c78f8b1e8e3e1c8dc8f8d254211542bc83b923123e22295c187018e096c923938906b6345c952852b0b7b1a447a9452b818e111c044818706b6065c00181011126347402f920b254201c419c8e9b02d605847ca410f89de031c223808900be0bb49c480c90d7a1edc352810d0176043c7c78f8b27463d1c7ac93d1019e14ac8c48f89007a4db403a452b812615e4908843303be09d413c87510bf612f2087c4ef018e111c044805f05da4e2406486c30f221dbc36087a70daa061c0878f53283614aa087c4ef018e111c044805f05da4e2406486bd0f6e1c3c08680bb030e1e043c98093021e16f406b80db0af21e8c7308e9b1cd6174473787510b6a09e4205803104e93a6e2ef85d71eb6345a730c6bd0f6e1c3c31886251e6e3e943388e6b0ba20bac1a893528f470434044805f01921af43db86a51f4e3cc48c480751f3a10947dc479389de0bb406380bb030e0b4c7b392e11eba491c221806d28024e0c338895501fa03723c0c6630cca3d8430c8fb50b7a15e4961928c8b7b024c06486bd0f6e1c3c1ff92110672077c9a9827504f20b8a087c093021e0432277c0c7088e022402f82ed2712032436087a70dee1afc3dc86ff0dc21af43db86a5021a02ec0c383e90b7a13bc3c0835b1e8e4e147c347818c4a18b42c981870112345c68e8895032e065468a800f020a067c2ef82671dea4e8413c827d00b63b7438ac0f3015113be31282ed0c5a0fa42c99389018e111c08681870112017c2778f471eb23e1c04985811cbe484473281df0ba617ae13a82790ea113be06382ed088e022402f938901921b043d3874909de3d4c7a085eb1e9d14ae2958f508bd7036ca0b44ef830e02ec06382ed0b7a189431683e90b26111c044805f2712032436087a70dee1af43db870f021a17ac38a809327a2033c27785fb0ea20bac13c935304ea0ce40ef823689df189431683e90b26061c27781870176031c2de83e90112017c06486bd0f6e1a949d0843909791c561f48f6725be160468a83891cc917ae0c380bb018e0bb42de86250c5a0fa42c984470112) (ReplayFast.packedGroup 6 0x120433883f513021d243d386c10192038406392971d8d1d16312810f0c5a0fa42c993890a1602ec0cc86310c5e4b2c3a28943241213bc1ac84f1057e1a64045897f0b7625047d686711c7d25fe048819d0202482405d81f11e223d4c19d80b50f2703843c949438c4a18b41f4859301763c947958f151e5216f407f86710b02024c15f897f01b91d1608783e9259602ec0f893890a16017c318862501d21d1490484ef06b20afc34c808b1f2e03223a2c0e907d24b2c05d8f2b1e2a3c8c2c0810c8b7b02ec9d3450b849a02ec28586eb03e2036c06a810f03324e242de93430e8a48240ce802d0202044c13b92c10b76250c8dc93d51f41250e49d80c7090e3e7a3a2cf25090e3c82375c0db01aa02ec0cc8489284e123c7928fa9033a16ec01682771ec116f6312810f0c5a0fa42c9850b01b602ec31785bd27aa3ed47928f4d1f661604904867109e238fa2dec0bb03e2043c9c480db01aa066431886250b7a48240ce8359005a040408982771276038434c87930b7648fc76b46998c4a18b41f485931eca1d1437545bd88de036c06a80bb03323cac78a8f2324c602349a382771d8e077c0708f388a17093405d85bd0a1607c408793890d31142e06d80d901aa02ec0cc942f257a123c28585bb1f3d1a66074846f01b6035402f8699241206740168101022609dc49d844323724b847a48f071dda022c19d816d24e124ee23780bb0332017c037808b01921b043d386d5112616ec7a58f090f3e3bba449c05f1e223bd43cf8f5280df11bc06d80d500be01bc2238f411dfa023419d80c924ea4b2234cc0e908de036c06a80bb0332017c7908f2b2372498c7918287268e09cc0468f131d8e09e4064803b08ca4b6405045bd821e1a64126849981b603540ce802d04ee044c080920901760664318862506b2126424785bd0f4706fc7888f090f0316ec77e45bda6ae03a423780bb0332017c3c087450116032436087a70daa16f402f85811e223bd43cfc33b24351e061f486250c5a164c074846f01b6035402f810d1f5e3d2c2238f091dde079c045878089330fa406a819d005e126c22e84988f2748fc76e4781867605b49378cca8e8b3d9c2c08f408dd73d9c7a08efd0ce20cec665469981d211bc05d819900be3cac15e869926764994931848f03e2032436087a70e924fca34cc0bb1e560af420e80e908de066478a85810d32498c24784568d3302ec02f9347253e3b1a22bc0bb1e563c542c083e90c4a18b42c982bd01d2126c237805f03e2126479486711302032436087a70e924fba087c0bb058a14ac063810f1e3a3e3c048819d00423b2405d93131e3a02440ce81131dd605b497e805f08de124424a8f8d1f160ef434c410f821e4d12105c091011e025476393b91e45043e105852b018e02ec312862f01aa11bc2488497092a07c4375810f1e4a3ea4904819d011a3c2c27881011c4a341c1c584568dd702ec24b81f1092a11bc06a852b018e0b1402f850b01160ad406486bd0f6e1a943a2410f8176125c0f88495092211bc06a820b0a56031c16286250c5e043c2238f2301160ad4904819d1e1213c40808e251a0e115e1c480b4821f115c99d80bb092e07c423780d901aa14ac06382c500be043c904819d005a040408985230af24f84086874b056a1e4477e8ee50dae4eb2291c6310c4a0d4c123410f88ae4cec05d849703e211bc06880d50a56031c1628f17056a043c086846108ca15e478f8ec70be2015c17c80ac88af02ec24b81f1092211bc06a852b018e0b1422b8f4b088e3c8c15c808b0a45115e05d849703e211bc06a82c50dd60674016827708ae0ad43a7c2b91e81115e29580c7058a115a375c0bb092e07c4237852b018e0b1478a82b908af115c086420b8a56031c16280bb04163c747c78091033a008476480bb26263c74048819d02263bac0b692fd0332017c2378491092a3e343758f8a89df02440ce80211d91082e29580c7268a02ec24b81f1092a124423780d509de0ad4045852b058a017c06486bd0d821edc3d386a50daa1d141058f2524120674785810102264eb477847458176017c7909209033a3c1c0898eed0e2b00e42f2c16d00e1082e05d805f04163c8c904819d1e12040408993ad1ddd148e904819d1e12040496744ef8a560b1405d85e509de4cec7b08f170a46024438a80fb28811c5605d8f1724123bf4048819d02263b940b680390332017c2488495088e142c375c44d0d3310749d780728d2348c4352452b89161baa17ac0bb1e3a3d6404882f489df4d142f282c5017603542488497092a13bc285844703e20ae429545e581c203a4a1c452b811a11bc162805f01921b043d3874908ae4a4a285c0bb1e420bd47ae44ef81763c5417a8f40888f02ec7918f5f05eb4a3c0ce420b81760664224810e83e306fc0e18f0f24123ca2087c08d083a017c08680c90af21af42f887b70bf64f62086c05f011a1a649f040bb8176037c07380e9021a043c9ed8f73011e00240c3c2d1091647e2087d22b021b02ec07480e7030e04340f8810f287a4b6c7bb410f849a07c40c380bb01ce0384074810d021e037c1058ed31f0e023c94b8f8d0b76250c1fb848701ba0bbc17a82f31726399c6b883a5874a1cec39e879f22d10fde7a38f870c5a18942c98f8b0b02397a167c79f0e7a1cec1d3420b8176037c0c381f106b6))))) (q (q (q (ReplayFast.packedGroup 6 0x78419d80a11df20a34762452780be3bfc773879f1e8513be048819d02260404904898118d1043605d8f2b0b7a3c647918f211e2a023423e810d037e07c45838ef6821b039c04980bb0332017c06486bd0d821b0c3db87a70f221a9437b876f021a3bdc19d83ff046e17440ef85ea821b039c05d8b071e5219c408681111dc21a5c0b98f26821b01b404980bb00be04349b280711e2600d401e81eb00660efc78f410d81762c1c794806d00be05ac0b08339046e14a4793800509ea01d2063c06f021e02ec0cc80c7267616f490484af0f464d5c2de8091033a044c080920907d24b2c05d819900be043404680c90d821e9c36a83f909de16ec9d68ef489df017c9d68ee487f31e04788410d80be3d7c7848eef011605b49be40c787d201bc05d80bd2412031c0f8850b09321baa063c10f00de4e2405e8091033a044c080802d0c4a482425783e90c5e031c985806f2712043c05e8091241212bc0ce810102260fa4965805f0b1a032436087a70daa13bc037810f271202f4904858d0122067408086310c4a0d6425783e9259604341fc930504f2149a2c6c62f0c4a0fa4278862d0b2602347d789411249149e1f486250c5a164c02f897f240e1d442c092d306ee0ffa1fccf7126a23bfc04680b4821b02f490484af07d24b2c02f810d0d321e4c0459392818f036c13b893a817b02ec78d406f80de5034063806f021e02ec2938091241248a40ce84af033e044c68a82cb07f202f40df81c303e23bfc76f8efd007248fc8c38f0d1d8a50d4995827d084e4cda1fcc10f00de031c2938091241212bc0ce81131a2a0b2c080940300be16342f08f411df63b8c7a5808b02da054436886d70f6e1e4435286c307f203222f0c06f021e031c2938091241212bc0ce8021022600bca0185e10bde4a4429145e180de163408780c70a4e024490484af033a044c68a82cb0202500c02f85790ebe4a8404581e70df650cc3b886ad0db20fe4784833b02ad0fe6238918707f11636087806f018e149c0489209095e06740898d150596500c02f858d1e824d6477d8ee31ea2022c0b685e124b11636087806f018e149c0489209095e067401081131a2a0b2c01794030ebe148c74d8e610b193a6e312862f270139860f3808b00be15e4a1992a108f61bec7878ef30ee20cec0b692809a2b500c2fc858b1e92142c291cf070a463bb23afcee50a463bf2293d40301763c647918f211e2a039c293853709c63bdc79381bf2815149e05d8f210ebe3c5c0f38199011a3c64073805f03e23ca494194330a4e17bc2fd875104c2140468e40c780de503403783e9018e4824285810f095e02440ce811328064ba4165810d0e8b3d2c2c6cf091dde148e19d816d2441142e05d86250c5e4c2c0f844afa47e4f6a086c3bd08f20234a018091033a044c080920900be032435e86bf0d821edc3dc87a70d4a1a2c36a86f7021a12bc277cefb275a3b8a257c091033a044c080920900be079c00a80391dbe0bd619d920a821b02440ce811324123b9477e82f51e81031e03780bb1e4650341de8479021e02ec78c82af01ce3c5497482cb1e2e079c0638f270a6614e405d805f083e0fcca2a92fe818f02ec78a92e905963c5c0f38479011a0abc073819900be07c406492110d7a1b042bc87b70f4e17bc387875b0dee17ec30382e705d608dc79282610706107425684491a3901be08780bb00be035406d846f0916125c24a80c703e20434904819d005a044c13b82c100de3e7c7838eed011a00e40b6925880df043c06d80d5021a0674016920901b201bc2c6852285834d749ca8f5480df036c06a810f021a067401682770226040490480bb092e07c424580c708de017ca01806f0116032435e87b70d4a0fe41608f4b1e120bd477743f9818e3d347858ef105eb05b434b42c1877a11bc08794030176125c0f8848b018e017c06d80d5021a0674016827724120404089806f0116032436087a70e925072086c0bb092e07c424580c7092a11bc06d805f1e323c8c7928f291e420abc046810d083a03242bc86bd0be21edc2fd875b095e14fc793410f8176066402f810f05823c749898f870122067497e802f02263bac0b682f501160adc2dd8f8d2372117c7c5846f090a123c0638f8f1f2610740e0920085eb0b0417a82bf1eb10b06087850b07f24cec16084ef254a16f21fcc50b01760fe43a280952372117c790802f03391d161fc810f2712142c05d819900be1d14048920924520674277819f0202044c15f8c691a2a16ec7a58f091dde0cec01c816d02a61b443db86c9026534569048f5f1dfa06fc4c04c6980be3c447b38f53037e0cec90a8892930302440ce81130202482405d819900be023423e85bb1e823b9477e816d0676053c36b87910d8603240708943a47e3b323c9c0bb03e202440ce81130202482402f8f671f76224c04591fd0dae1e44361879301911d1605d8f210b7a01b497643f9821e4e2428580bb00be1d14221809508be00c401783b523e63cac78a842b09020fe43a687710df64c9c05d805f25423c5a3a2c50b0e8a14dc1f4810f271218943178943241213b24a1c3e9259602ec02f8f2b1e2a3c8c2de8581077a0a1c1fc8f130e9a07843b886fb04711d16312810f0c5a0fa42c993890a1602ec02f81f10e8a110c04a845f005e0ed41e091f31e3e3cac794842b0832) (ReplayFast.packedGroup 6 0x66478e8f231d5a3c5477b8f2500ce03dc19d810d092a0374062820a821b3c5477b833b0c4a18bc9fd84f11e52140464d40bf858a02b405f92190c6218941ac8f7b0c5e18949fd84f106b6341c9dd810d1e960cec629410da77614247a8833b18b6031e2248c50817f0b14318862506b201bc7598f591ebe3d0477e806701ee0cec05f849501ba21fc43a80c5889221c205fc6250c5e4fec2788f650a12326a056cf57015a4e9c12b806f0c5a18947588eb91d7a3b0c1ad85bb1a2e4634583859327ee3aea056d34500de18943178497092a02b40628eac815b125424b806f0c4a18bc05f80ad018a3b0205fc06f0c4a18bc0628ebc815b1254954849708de3d5c05e92650c4a18bc05687b90d7e1d1c06480bf018b139c0be80690c6218941a88166817f142424a92a9092e11bc295806f0cc63ae475f8ebb06b60ef406285471a2102b62848495092e11bc06a80fb0a56198c3ab80c702fa02fc7c78f8b077a113c2328ed3009602b417b854703b902fe23780be818f1d5c37f86e10a1201bc9e38eb8818b12a41f940bf8eae1bfc3708509278d02f605e82b505663d1a05ec74f1eb102ee12b8eb880df01bc91580bd0176031c03740bd80de02ec99d80bf08b648fc91b825d017601bc22d925d017e0244166806b24520e641ce81c901ba125c1a480bd1dfe07047bb40bf80de02ec166839d06924cec05e926b285616f205dc06f017e025405d9209033a00bc22f80db04c902ee05f8095018a02f405b80c300de02ec78a8f19021a3c5c1648399073a09dc1cf83390062065c22f410d818a02ec78c8f15017e01bc00480bd016e030c03782d109220e641ce85f5073e0ce42fd82ec817f02fc062806f08560022060c7910d9d02fe06280bd016e030c03780bb00be3c5478c80bf0126483c164827704f20e641ce81df249d02fe05d8f23017a02dc061806f0b7a3c5c1688399073a0e7c19c82ed018217ec37d85f50be21dc424584950af21d3479293e11e4102f603780bd017e116c063d3c924b902fe05e8095017e0674017845f01b6043a05fc0bd018a01bc05d8f151e320ab40638008817b01bc05e8457245612ba05ec06f021a0b341ce834907324cec05e8447012248a4975819f08b6497491f81c9246e061c24c80bf04bb4bdc17440bf817e01bc05d81991dce3d5476784451ee600e40b6825d083a4cda24cceff05563bf2223c06f01763c5c155931c817b01bc08682cd073201ac02f80bd012248a40ce92eb0202072406e846f09320324045808d088d126603782cd073a0ce402f86c10f4e1b5424c9339029d126605d930688b748ac037410d80de18c4312810d08ae48242578355269d115e073806f01764c72086c06f021a0aa405e920904c910ae037920905a20992086c06f021a4bec087d20904ca01ba086c0c501763c647918f15021a11ec23892ff1e51043605d8f23011a01bc02f80c924921b042de8f170f4e0b4437b857b0739031603780bb0c621894161839d25f20d52037c0bb00de3c74048819d005e031422e8f8c818b02ec03793131e3a02440ce81131dd605b408784af25fa066404680c51e8e4cec7ac82c10b763e1c086935f038250ac7c9410d88de11e42c88f8a818b023405d806f26263c74048819d02263bac0b69229033e043c25792fd0d2e1a9c3dc86b3018a07047c986c7247e3b4c232809e818b043c03780bb26263c74048819d02263bac0b684af0d2e1a943db86d10202017c0a8406f821e02ec0378095018a4cec16093c9021a50540f8410da372025405d810d08563c82086c095021a10ae7c2819c851b17f4256410d8176017c78c92651e56039c24080c90d821e9c3a4810d28960ed41e08f1f08320fca086c0bb1e56120424293f31e49031603791b90176017c08680b7018a07c4247944b0a160ed41e092091e3e3c847cc803d276d0436087940300de46e404a84430176043493f8f211e92039c904819d0226148a086c10f00de500c06391b9012a18c4312862f021a48240ce8359005e117c24c8485091e3c2c7a68fb51f6613c419d8671194d0436a0180c7088602ec02f8f2b1e323c54215848101ce0434a2583c11e3e1064a2e9267001a08e2086c0bb090a123c22b8f24818f46e405d805f09224f3ca25802f078247cc78f8f191e423c549328f17007a106407380750d4a1edc35e86f301924a84239857908b63c92037c0bb033201bc086933b0b7a48243d1806f021a4cec2de8091033a044c08784af24124d5c063805f051a3c247778f5f007205b40459227019211bc9cd91fd1f52461c7d6428d80de043499d85bd01220674089810f095e48249ab805f011a0a3429380c8851b02ec0cc933b07f2017c35e87b70d4a0a342dd87151dc90a3635e87b70d4a017c38a8ef4821b031c037810f0176198c3329389021a02449049229033a044c14681bf03e23bfc7888f071e12124c2999187247e071c30c8f0b1d8a3c342fe84652656282a146c10f00de031c9c4810d0122067408984af24121d140379389021e031c08692090c6218941ac84ef051a149e23d847d08e248347da428da60a0234048819d02260404257920900be032435e86c10f6e1e9c35286d51126149c14693591df61794771428d811a017c06486c10f4e1bdc35e87b70e1e1ac413c80bb03320b9c90385d126a6484411d8449000a)) (q (ReplayFast.packedGroup 6 0x11361ad909e88971aa47f69061088f039c34b438783ce0abc034816102ce006c017810102220bd47eb904d01ce00e422381e700c6022c0e190ab09c6429c854841f00ea1a943db86f30dfa482c1c3826c888f3f5c01c80e703ce03bc04582af011e01a494d844583ce018c04587010dfe1e9c3dc868f0d521bdc35f801500ea4a8406483ed082615e4237840b214d10ae1b4829e85eb03bc0478d2b04b902ae882815705ea02ac87844118222047426b43f781160d6c13687050ee21ae412e8003013902ae0f3808b055e01a407a817d02c2040408880ab07ee407c82680e304fa00fc1fcc2690dfe1c143dc87710e221ae4171809d073e1b121fbc1e7055e097481e81a120c10fae13e827b204902ae034817d02c2006c080802703ce0abc055819f213e097604581bb06b609740c840ab81ea02aa17ac2af219242540dd835b05e90f4693d86fe85eb022c034817d02c2009c00d81010222415417a902b01c609f401f81a1264209aa17ac0f5015603d4045819f03221b943c88703253209aa0abc157222a0bd484d90cd21d2420404481bb06b6042415c81e7067609b438086ff0e0a1e9c3dc87710daa1cb4373835926e206440b5839f033e4b9217ad0d521e2427c0f3808b00c60abc1ad826d0e021e9c37b82f5210d0d660dd806306764cca160c04b01da49120abc15722290a1e04780ef0155099e2ba83e684a3023c94c407980c601e420886a50af21edc957407980e201e401e841326d645120abc15704a243348648fdd212a41f4045835b037604249d480e706b6022c15786e30dca1e9c3c886a90e0609b4135800504f2017c8ff85e520a909460ab81f10572018c1288fd72136426483b80e70116079c0df920b24421bdc0b687a7209a1c048ff827904d1094615c806301120b040dd82b9011e43a483f8fe101ce4884077816d20b206c49b34157850e07c41438267050e02240dd8157219a43247ee907d20560abc1ad805f04fa09ac38087a70daa4ccc0b890e082af06ec044806305720944874908106b6079c084826d0e021e9c36a815685ff01b420842518572018c044825105830d6c0f3826d0e021e9c37b920a84a30ae40dd825120fd0a1e86f910d214a43e47fc9091208a018c156808903ce039c0dc8109006e09f413492950e021bfc38285790f4e1ee43b8868f0d521afc38886b9002a01d406482e701420f441f5849f228a451c8c4914c84cf425484d901f2132018c15c808704fa1a3212ec23904d909467f080e7244205c487e4239a64a1b92105c0fd097907c686a81998676421a0c3c5d71cbd02b6915802281331edc36f402380463dfa01ad20b04c24932011cf7b004648a40d5923f011a060c318862524120d4c0cc8663030e199c1d9809908aa112c224803526760b047808061037e07c41248f051e663ba4768804501c602b20f8c1871ed100d601181830c62189490483530332198c0c38667076600d20cec08701c60a04020809c832f005434a86fa8133023491481ab033e48fc904806f1d6a3aac9028ea71d520abc03081bf007e065c04e86b30f721afc04c80c91d7e11ec8c38ec0832f01bc13c827d260a3aca0c3c257021900d622a84491e0200d419d8f44806b00d463240238046093c086c06f1d6d03fe20084ec818f4b8c136402380463c6a062c0512305008e7bd8f7f0046141c3044035806a0df464c40bd80c608e205dc17d0b4a020a05ac6c30191026623892cc806b316c0638c5480473c6c03780bb0112026401a8093057e09dc011827304f24d1c14381bb016a031412b806f017a3af2062c0ff090e037205ec06f1d8611f47588063017902d601a8093057e09dc0118287268e09cc13c8099011206ec12b92cb255201bc75e80bd016a03fc05fc48901b902d6312862d0b2601bc7588ec31d7646342cf8ec0813300d404982bf04ee4d1c31886250c5e14ac05a8497092a026478e8f231e2a3c9476380bf08ca0d6477b84f10676322204cc035016a125424b852b01260afc13b825b0c4a18bc04c8f8d1f1e25d47c980bf08ca14242788dda816b024c15f827700460bfc2fa409981120264295803501260afc13b934704b64feca0380bf018a3d2c7848fa91dae0ae419d810901ca02d2062d3fb0c4a18c41ac92a901124d1c2958093057e09dc0ef827304f20a1c0628109021a142417b8454821b3ecc7d28f3d1db60ef4020846501ca028400a93b50d6903169dd8f0b1d8a119467c8df70712322a05fc02d004618c4312862f06a2139c0b440bd80de3ac475f8eaf1d4e0ae4020846501ca02b69a080a0806b18b4312803501324e9c0dd81b90d123e347a38f591f0e3c0c58385bb0b263e2c1fb8581031a34a204cc0991e3a4fec0f84099a7f61a2201ad26500de02b405f93a7018a02ec318862506b202f41ad80351e963c247d7806303ce042419d8c6118b6177c11e86fb0ee21b640ab403586b618c43128359017a043407b80350a0e345c1fc85bb06763d4a01ac35b10ce21ac62a8c5b08960fe42dd844d02123d4c0f393c302ae1b5c36a87910f4e1a4c38186e3002a099c0c88035013209e40cf80a91db9043e5388383151104360378eb11d56511476140c5817e4e9c05680bd00de3acc7ac8f411dfa018c084833b02ae1b5c3c886f904a23cbc0f08236817f18c431280ad06b201bc162852b017e) (q (ReplayFast.packedGroup 6 0xdc13485e90e0248cc34d86b900ea128c365470980e200dc81e43f983ce48ec11b83390729049e06480ab01ce43540f382ab024e05ac81e827d006e1c22093c1e7207a039c155808b04fa00dc1fc40c98156039c86a81e7011603bc093816b0e8247fc0d8827903aa0e7c0644741a0c205cc8994723a34208c2382c69b00e90a861df840a84a3067c099412784a201540ab828720c2067c0934251a172039c155827b0e1906962c687168157435405582510e82079c03182ab011606947de827d0d8e09a42f485790e0246cc91985fb25aa1ae411b82a1067212647e881b9267e11bc2ec900507d70b442fb41a584aa0aac1f5903d034a42e2128c2510e0a3fb4077816b0096020c07587228e0b09443828fec8e770eec2b24705a1aa0954077816b0096020c21b843d0e0a09ec85c470581de05ac0f380630556022c13480c90e020e7c0ea81b120c242e48939121020a011439d42518e0a09443a0c0e32079094638282511fd91cf606d839484a3037c025825103624912128c04b01be094486a81e7055609a43809277016e1cf40be9061210e04140a8473d809603ac06f80830e4710fc8984705a1aa1c8c382471f82220582382c1e705561c147de827d04d21c04919927725aa1ae411b8339054212647e8849f837204240a842a19f7a127c1508fc48e0b1c7c12a817f234e03d40f382ab053a1cf41f5839f0d8e09a40ea8701033e4b5411b86470b6216dc81e89ab135a1c142a5917a8e3f40f413e81e705561c7a39ec08b0dfa032413e90248e3f09a491986b920c240f438f82a1807e027214ec2a10cda0a72391d0d50e46079c04580ef23fe06c413c80c9073e07540bf8fec8bd30aac2f482688e770edc2bd47238e463fb2395c75b09551c8e39587228e6303bc92f472d805a046c19882308e57012c07782508e4743540f382ab04d21c04359871f20c20414391825521711c8e02281328e3f068c8304715877e0f9a058c05301611c360f1803b0e1309a49f380708e0b01040f1809d263e09a237fc6b302651bf6045827b03c6032237dc0fd03ad069602081e304d248cc35c81a48def1a5c1d146f3878a0f0c31c430180e2487c18046bd8d7a1c021abc1a106ad1bbe15686dd81c6010414086dc8ddb03f425d46eb889a058a0d2c1a501391b9638092d505e1055e02981568dc709b48d9872c889b194c1a84357820a0972055d0d501560ce4226910d213643a415a835b03ce09b438092d5046d0d3e1a7862b06ad113622690f08dc308ec36fd2ad07e9113686a82ad01560ce40f382f10dea46cc136844d222900d6031803481930aac06443f7856a0fda36ec08724f91b66031921087ff018c1ff46d78c821c8a176c2ad05d91b56032926684bb0ad412e46d181164cc205dc06901751b3e0748faa8d9b021c99b46cb810e4fb2363c2b3252901d602f807480e3017c038407780be01da039c05f00e506460448190846f018c11b40a1810e0282051c087014509a60458268832702240c943f580ca0fd204ec08701391146046845087e701941f941958112065211ec063047908ee031823a82a301840a8415380c2054a0aac06102a9053e030814e889f02342274453811a114a04fc087013d09b6045826c8d8b1ebc36e46c38f5e1e0a360c7af0ef11afe3dd87088af71e9c2bd46bd8f4e1bba359c7a70d991aa63db93968a531edc29446998f6e1d5234bc73d0e751a5639e872a8d271cf438f468f8ee61d4a346c79d0f191a2e3ce87848d131e743bd458d8f7e1632343c7bf0f0d188e3df877e8c131cc43b445eb8e621d822f2c7310e85131e3c884c68bc31e443b745bd8f221d9a295c7b90a55167e3dc87408b231ee4376458d8f42188a28cc76b0a31131e3b184c6802b1a4c00a457b8d1e0052295c68b002914a634380148a4f0d6c0dd82b5071d0bc603182f086030424030924285cb0c0417245238c961982285c093237913be02c91ba895f03f48ca40b1811e02c222ec09508b9091e035824684ef024c13b4271812609c2139c09304e509be049826e84eb024c13a440b80da102a0b0c06902c1059e034816682d301a40b4408380ce020a054c08f015102be04780ae82cb01a40b2416380d2058a0cdc09103351036036840c881f01b4207440980da1022256c443015912a61e3919e88bf01ac8b2445b80de3af2225c06f1d75111e0378eb4888b01bc759438780de3aba135c06f1d4d055e0d88286815702ac88a40c9a35e09a2055c15701560e1c88280c9213240bc8648fe10932416422f81a1024f039c01c810508b5032624c82af00d2022c064904d212a3f5c80f803900c6079c073827d04d21c0437f87050f4e1ee43b886a90dee1c4435c844724160b8c04e816b024e0e040b0802f088903260458499055e01a40dd835b04d6079c13687010f4e03240b0816b08950326157808b06b6079c13686ff0f721afc38087a70dee1aa43478063037600bc080825d093e039c06492a108de15e425481a10072005403a83f10826102c82444a98af211bc8078037002a01d41f88413081641aa24fcfc503423ef2135c08b2056415413e8105034209ac11c8190893301a40bc9224870f44141c390f088bf05cc87e445b8d2e1a9c3dc86cb0265115e3ce870c88ab014c922438781160abc055815721aa079c1c3816b02f2112c3d3870104da) (ReplayFast.packedGroup 6 0x473a759c6c50f853ac61f087449d5f144444a4ead8c96476a0fcc15d0992135427584ed09260fc20fbc1f703f218e2755c08b05564c522bec57d06e249121f8c3bf07e13aa608489409d4f0ae40e192c49d37190c33a4e61a24a108c89c4e5fa2064d3c8894d2b809e020a3dec7bd0f5134562b68c99a2f2196a358c0690d6131a61fc85c098c31804544c69f0f6126ae371916c9307152c2a98cc08dff132427646b180da13a204cc5bb0131114e01b8465013d0e3e13e809d263e4cb2136c3bf09a9063637f86b4801711f42dd82b701ca119404f86b125161a6422884530016004c1c7818d04d9260699a809c92ff011c099497581260b2406e494180c24df249ec27d03ce4cb249dc05d006524962ae86510c710f4615582e307a24cb21e3c48d078d240e189836f0661224e326866081e30a5c078925e90ff470c39b486b84c2174c87d4867871247ba3dfd16f0ce51eee2a585668f73161c31187748f6f087419747af828a0cc23d3c67d0cdd044e089819a8f47174c33a43c7878e102a3d0c5650d821e2a3cfc0fd03b91e7633c866e8f271afc3cb47918d260c823c6c78d12050d8e1be83628f1b143c49e478784560cd23c2c65306a51e0e26484d88f030f8426d477f86ce089419b477b8d06151a3bcc67f0cdd1dce26484d68ee30d9c337476f86260cca383c36706611a1e34387068ea71c9c8e1889c8b87174c2e147418ca60574275472f8f561972384c14709b11c0e2ad855900651b8e98d83a28c17072c06e428385ba0a0a2f4c225065d179e18583648a4f07ac1384521811a022c1fa43f98f5a1e2a1fbc2f707650fd62a685c487230b241ce438f811a11f435442b5811e03bc06e425d81e608f602b924483e303f429341998eee1d1a0cac3f50d2201d205fc0fd017d047e08c819a818f047c0cd40ab81ca010c23580a0813309ec0f185e880df01bc878407980ae497a037c079015602643b980e901c244c4037816b0e820ad481e4099a13e02ac86a8079013207c499780ab00f243543b9809903e2097407d81e702d607540ee819f036215040cc908709320ce488a80c7207a0b1430583f704f20c12063c2b303ce018c1ad81bb018e09b4380870325aa4954397823d032a0e4429085e722b906660848171033107c615981e7075607c212ec0ab00f2435404c922b04b90bd62b0863884bb03ec17a816b03aa067c88a81e700c606ec063825d0202042489883f9210e11d40b184e322690bd615981e703e307c488a419984ba453a04cd22b03ce445404c816b222a06640f380fb03aa067c3b7419983ce0acc1ad826d0e061cbc0dd839f071e0ce40cc906102c2041400d82f487f34454898912708e6031a1f6c2c3060907c61ad86e303e10d661e583c90c710ad68ff81b1052e0a548c783af03b1094604582b5245d053e1b7832e818f022c15a835b018d01e603c90f081730cec1ac9223046d01e603c909e81670cec08182f12446053a03cc0790ee6038481e815700f21dcc86a80ab016603a48309131058602e41d583f90072041436482510756037c0ed8545015e0a5c14a8708816701e43b980e9016602e486a913120c2041401c83ed22290ebe1d883af0cdd0fb60f3806306b609b4380869b25aa15ec03b8983076a104c1f68579224e121c205474589921352386c1b10ee11c267bf866e8c2f0a5c92f407980f243c21f7c313065d01e686a80ab0ee60fbc03c43f1885e102a1f7c3ef05860acc1d583f90d4a1c221f7c2c305660eac3a293650ece42e203cd09f015603ec03c4357806e108c235818b80e6061699a809e81330d5c81e40798ee6435415981e70156185c03c81bb0132411401b80710d4a1a9c91d928b243a0bc41368339030a062c24c813320d102660dd82b303ce1c348ff9069020a00e403886a50d4e4a2c90e826d030a04ca03cc0ab21aa1dcc30b82b303ce01e404c826d06b6411401b80710d4a1a9c91d921d05e20ce43a9849920d10266159808b00c61c048d9869b25aa4cfc0389369130611bc01e803708260fbc2bc90470542412203cc0ab21aa1dcc30b809905661c3404780690566079c045806323fe41a4082803900e21a9491d86a90a52260c23783b507e203748a382c500f2454c271848322a1026615981e70116018c1ad809904da067c38091b325561a6c96a933f26ca01c49b4898308de00f420983ef0af2430c15090c48ea704143a9435786ae418230bc2b303ce185c848835b013209b40cf87010d364d940389079006e1de230bc2b30c2e488419d91148ef34aac809470d84f20a4c38690c08ee702ac12b8fec8ee305e40ea476f84ba0414830476b80d2037230bc1bb03724242308c6170c2219ba3b4c0db09751d8e07d84bb097a18448c745278a82076a0f8c39f0a4e0ce424c81f08133026435280710006001412e409986b60ad404c928b0ec6003c136476781e20154149925e8ec70d6c0dd81908d7b078c13486bd041d1d861db83f2815702ac882475f822205a2055c0ab21e10d361a683450c711d6e168919a815702ac84f475786160d7a3aac46b013d1d4e0d081328e9f121c204474d82a2469400a4749890e12ea309c6130c1a19ba14dc0cf07310a6614d82990cdd1d161fc86a48e8700c41f34127818a136a064c0c1002902ae06480ab21aa049c07e80e703ce0aac898903d04fa)))) (q (q (ReplayFast.packedGroup 6 0x3d0c785866d095a0b5406b80cd00da01ac034888f0c2a06cc1d7919303aa0a24148829502d64bac428908521a642dc877903b213a00ec0f082b301c20c0405c83391cbd2146035806908fe107c84590d9208243d485081c1010e03844284f538b02248a447c51b0d62019c0d987f525d6223c48c81891fa93d0e256841301b2033403680671e163d4c7f58ff1082e18447f48f4309813d4e78584ad08260364066806d0c2a13047a9912b084a3d0c88f4f539e16104c20c841f224a3d0e7a1918e9e1701b478587d98fb2107c79dc41d22711f667a7912a8b071f6479d841f083a44e42c187d91e76107c2a0913e9ea308141938f4d9dc215b27a4c0d9019a3d2279dc7d900da3cec7a68f4f884e44a27a6c06d22553d0e06c80cd1e6a12f279dc5830a823cea0fcc65303f13cee036912c8fb31f647854f1b8f7a4c02785c06d00ce3fac7f8841b1fdd1f662c185410fb13c262c887109d53172433748f78c8221de8f38b7890a30acc75447d980ce3fca3dfd3d3088912b606c8067004a512c22dc4ad08b5160e4288f1b082603643df841d083e160c4ab8f3f0a6a1684785458388260364066806b0b063d0a3dfc8511e36036403580670fb240247ef858312ae3cfc29a45839e12256c2c185810cb21ea43df895e90a3214406c806d0fb2456c26a84c90a5d214678d8f0911ee256a3eccf1b1e12256c79d84f90fb224740a28f0f10a2257c329930110ee3d2e3d5871916f123de2098025002e0f9c47b85ab0b3625644ab84a30c7e196c3d8869f0bfe175c4af4f3b9e7601b40338fc31e9641b4213906e9e9701b479d90710a823c6c3b9891c9e773cec20f877320e6036429b4f498c2612f279dc7731e753d062c687a89e77019c7e58f1b1f92106c7e3854112393c6e20980d9019a019c29c8f1b1e763d0425d8fc69e8314e479d8f091e363d0420980671e06401a7a3c6330c4e13b2347c68f0f653d0e25d90e29e8313cc27a87e7027e14544084f3f8c9e3c3a79ec719064d3cee78d841301b2033479e806d1e36104c06c80cd083e3cea79ec4bb22713cee25d91289e3701b40338f1b1fd6109c8954f399dd2197a79bc63d0ce53cd601280170b8e0f9a798cfb1089d3cbe1be91ea9e5b0ef42274f1b88363c1c78d4f298e320c82792c54b0ac90656102856c831b063404f40139e4a3faa002c013000a0652793c5b312513c9620e8423223d3c7e352923107e506660cc809e9e3b172c3374f1b80da019c804841d22b53c660d283209e273b842b24f118f221eea787c06d00d21bfa786c59f07b13c260338f071fe63c1c7844f0b80d201b427480d9019a13048af9159083e232a784c06900da13a489f912d083e16dc4654f0781b214ca782c1dd06d6075a781c0d9019a12ea780c0cd03ba075c1b580d90c26130277fcff3211a05b48334efd87423bee34b87c69df301ac034831306a91ffe06c80cd0ffd001e355874b083a0fcc00380728dab1b5405e4ef78c6618dc0fd4ef5876e105c1f94ef383c23bc615d80bc8e0b12ac382875c81db012c07680829ddf007c012802b00621b9e8b584d88da3468c2054495892a102a1c7c2cd28a50d6e06880cf0bf106461e0944a801f0ac407192c480070d6c13e86d10322000c007838e8da31b9c92a92330d6e1b44002809c871f0aac1c74eed82f2058a775c6e30cbd3ba63d591770ac93b9e31f86589db3132475fc6530c713abe34191aa92bb15342b249318ca613aa493c3d70ac9247e48f86890ace186c30f865b23ca0c9248fc71d0f620c9430e865a9237194c27347a18a9a1e842df4897862e04ec19a48958ba2154c2df487587060e8a438c3b305aa180241ccfdb21a21064869482da18e43542dd90dc8f331b043cc482b8a9a159c3c8c7910ef91fce3f986489037023c04985cb04560a923f9c08f01260bdc3f7c21d05391fb610e83368c9319243f68897039a3abc3f747ed8a1a2252324c7ed10361a0c3f988710cc220b406a80d30c9220ac2fc839d1072177c1c4911c90e30734069809310e22034130839d102a0e2487648718d06148c438818910ea098449348758126024484b48719d7e21c4130894690e3034c049839d21d91fce40d81cd0fe620cc409808f0122244404d8871129d206e3f9881b12b921c60c49018904f0a04816481b903619f406a808f0126024429188270a5e410c85190f706b609f488d83ab2215206e33e881b0cc1215625185fe9037192c48d891f0a3a24c23ffc60709811fb676c8875039a1fb40c487ff1035213631486608fff023c048887120311fce42688551dca1ffc28787f290f345bc33a4855839a215443c4ed58b8e19ba42ac641039a0dac0478091036e04940a4919710a9213628a8ed5109a071428a8ee6909b2134773c50d0ffd2136047809106d606dc09281490a1a1f5c42691810f561c6444e4ee58a2e14444794ee3898a4ae2770c6890e393b7e1b4808f01260bf47614edd861204b41914edb811e02440db40ff8c9e03fa76cc8791dab143443a4871813621c2769c38922e53b463d5871926193b3e0698095073a008a765c2610b8125764ae850d129d3b1e4098511129d3aee1b68eba9d8b1a7c2ff4ec38b920a8a760c68d0e513afe4aa838910e93af62a685669d7708741524eb9804e05a424c87729d6f00dc03993350d953ad6320830f06ee) (q (ReplayFast.packedGroup 6 0x1e025bbcb8d0a1e2dda654cca90a1e3232853ce110a2e2c32852c2050c7a3ca284ec3c108b93ca69808e4fa2f61eac30f8f288f2318743c84dfd9bfa144c2868df09bfb393c2878dfca12b04fc26d5025a04a425284dc5131b21409628a9024a12b37f428b8af4a12313cc6d050878a3a386a840c5130a1a37b2729c12d1f2d3806729850f0a1a3802729ce530a2637d283fc6510abe18e273ace5b0a1a39d2612c51d1c5d302e605850f1849380e701850d20fb144c6fb5079996e14346554e039c06143c72a4d51a0f235442878d6aa0f314342898d4e9bf337e42878e4aa0ef0f041e684d4a0e745ac26a5071879e3262837d1790cb141b61e08fcb80b60f9a7cacf951f9541ae0928b78a0d3193c31c5067824a1362830d06115a6144c57c50618a2e1454700505987063ea429d83a31df6474a826d04d0a2614545655055a0aa354428b8aa8a0ab144c28a8aa2a09b37e428b8af0a0934124701851715f54126289851515a9411e73b85131c0d41168228c0b0a2e299a822c5130a2a2982534cc0d0a2e29a281dc05d00b2136274dc5df1f96484c74d469d8d3a196a64ccc9912b93f0e7e192a4a0570c2464650258a1a2baa80cc5df0c8619ca809c30926ee1cba311c6230f51069632381a4a01f152c31f917aa00b0c24323858c9ff30c0c1d94fed9dc20c9a7f0c65106a93ede1028fb722d93f7e181858a9fbb49845934fd78c7e196a7eac2051fa30c241904fcb8aa6177c2df4fc9817221b202ac05524893f1e17c829e9f8b0b5414f4fc3890a151a7cbc3831f2d3ef6a258fa1890a124430c44b5896a3e8237bc6f70f8d3eee110829e9f7302e44694fb786124c627b0cf6109d13ed632785929f67197c3d58719113a0c8c1848c5a9f63062455d4f3d9e7a19723d3c3690f4d3ebe2798e2a9f5b0ddc4d54fab8172239a471c0b911c522be05c88ae9f530e0c4d54f6f805a00bc7b782769f4f19ec3374fa5899e00ca7d0c67f0a8d3e7e32283830ce93c2e2a9863f1e153e761be9301238a1d5a7cdc89d23ca4c027afc63f1ebe22527cccf911eff3dfc3e141a5861206945bc44c181fa13027cbc71b16f13e5631e88210f153e4e3cb85fe9f23190c2eb86729b97174c2ef8dca9887174c2ef8c429e7b3cf43d54f8f89a218e27c6c5df23ed39867308ff085f70bec1534dcf8bce471c98647bd8f7a19726e4cdc91b9d3e2e8b78f7c9f13174c8fb4f858d260c8a7a5cf4b22d93e063498b78845b08b42bb4f7f8f5a4c027bec5d71d35210605c88409ecb18f48bd46e98dd20c9a795c3f90b853c8e2e98ed29d4f310c2ef8c4a8e0b03a43824003855e000a433c64510cd09460dd82508e5b044439643018c860c02003c0e9000d003e043800e85db018c75340b3837e02ca050c0e705d9010602080a0911f018c447475581ca1d52790c2c31d910d5e0728356817703d405d46cd806e1b323d7c3670f5d3c5e1c191d28afb03cc2be461781e6185a365c0e10d953c56044808d1e4646e4790808b1e2e4cec78a93cf1e5618b43128f649ef3035c034802501b2512c03582650045206e1b6881a858f19ec291426f858e09ba7bbc50d0a2623c2343c5c70bf61a1c47f4f7580aa08c27b9c5a10b6a102a7b8cf6b11313dbe06d944a9edb16040024f6b8112022c2f34f698cd2151a7b3c497059603727b2c5810b261e32484c205050920863d6865a8d0f2424043808b1042081448282850d0e1482484c5c912113d8e42684d49ec3246c24c4f5f87f219727aec6031512197a36ac63706a917ce16585f2800b001436a4e098f76159c2a68e089eb737246e685d11ba537262eb85d31b91260601b898082ab488c0aa4f5983c20ae411b4f578abe00ca783c63d1e0d3d561df874e8b171a0430c44958b1612527a9c0f9087e020a4c0c0e1130201c2090c12123e51c36077870c9d530dc42f8c67f1d5117be2f780db0be11ee62a587bb0bae1ee22c8c5910de93c36210846b008611cc1db8ef51e1a1d1a7a1c051087a020a7a0c1d71d5e0752774c63f0a963ba432d4f0b9e82196a778c5811de13c1e8f186729d571bd411b40bd8dea02f248cd32d24663aaa428cf0709d11fd63fa85111231112e09284da817302e40338851089605b40b78ff08897112c03480671f9a107c845485190a23c2a780d143226a16ec87b485180ce043405c8125082601a478047d983820542225c851017201a4036908502da019c225812508261f64780c1811e02150435887d29e4f140c0c94e5f85ba0e9a447c08b03ce14aa428c06700da3faa3ffc63309b1028614080a08d1f1ec432f458383c208da256c1ad248910a613091668603175c2c242918bae0e0c74d42898d1e10a2133c2671fd6109488f4267883e105c7f440b99e16160c28d86b10826036406680b909821ffc144851b0d6201b4035912b21b245042c085a1124502e6148806d0172104c0358067004a005c180912b083244941338258860301b42c1851b0d62035c0358069083e440c84290d301ce07040b882ad244250243e98339222607441ca42918b06146c358841301b2033403680671fd63fc420b8fe9097a01ac0338fdb00da3fac01280170c0e0f9c1488ff4852b4b9c22342918b2a3d4a144c41301b20334260891d0bf613cc793892a8173019c05c8fc101720a2420f9064851301b482f40b98b06) (ReplayFast.packedGroup 6 0x17c9d8447f88fe3bd2967c4731de94b3623c83bd07e5062e212846903154b2e1d683a90cdd03ce0798485248a007ca2552c9a1b20cec88c52c384f202721bcc37907414b061c18f1aa393472444e4235846a161a475c8eb11a53ee60a684d692bf143428a87fa92b716d425f49599dd21f724abc30b06c123ae28988ea923b234c289890c91a73ee44ad891d2582255c469895912be175c7bf851b0d61234e05c85b511a52a26544865aa58302e42d288d2a57f0c2c2c652bd8e320c2c310858ca56f0f3c24d84409f7316dc7dc52b1861e0ddc19e52afa35e07f412d829ea55b491415352ab85aa0eca3ffc5cb0ffe15da7acc1f704ed065e0f081971eb11ee632187b8800f11cc003413d86de04f2020c0e300813bb60888eeca4e346e4011426380c249c201ac26300691b7e2c086df1de14aa6211803d00e54a9e02680828f6f0db43db52a386da19ba950c31706611b8e371865aa53f0c2c94ec12d23d14a6e541851719250b161628ec8a33f467c8725065a0ca3fc40b6908a85f714748e940a5814a0bea377d109217a410437790d89dfb0df477e529982be13b420584eaa52f057c1aa415982b20d5294ac15d0e8218dc3c252938a0647aa46ac30b06fa443a091c6290c56048a001c0e300051f6e1be8bd08f9f1f6c27984f70f9d1f6e3ed84f911a94a2e31984d4a1d7143c4a74915922a143c4aa48cf89f2233a873c37d137d42ce329815d09d9361676d813f21f9334e19d908e984b033c0ee4619984a388a223ccd31b090d6e1ad861885d30c4c492426b888e0ba41354eef87be3bba858d0b11a22143c67d50b18a1a144c67c50af84f61d5a7c7c64f1f1d40d614d81dc904f439c41390aea06343d4884827d2081409e04a928a96532ca4875903504fe42ca594cb2904f60a048184b29a04e09f485847bf87060df45944387888e008c3df838684e70afc1395037a20240dc14090b485d3483c174827d08891d560218754a52307ac13a528f8a66246a946c11902c1484e71192131c854a2e1e08032a51311742ac83c10aed4a1e0818150a50b0bf41535283859209da3dfd20f0f7d4a06a258022a4ff0f34a25525982c60d52887c71b064143fe1e3919d09cd17e616885f88817124c2054cd39a6e0ddc66950e586fa0e8a75fc3131d7d402680490ff221e028487246eb8dd60d3a7d0cfa1254931ce92c8c72a4fb0df4627527b86ee34c293ac03900e543ee1df926a93e727cc87d526f86aa047431c4c4797ba0984623526b862a0c5c0195269863249a2924c06b01ae4922934c31b0065339624484ba98e733941c48c72a4cf225c19a83150065499663785df18d9498e32984d1063618e2930d16b006604e426b51ed8ca647b292fc15d069d04f609e8336a4bb18dc1a851b186fa0e0c62949e386ee278a509d1b1142549661c1837d18bd045608a81170c71495e06881dca4ab0c6c1a8524f9da24c02926c37d1ef949260348399069d491e31f8e3e9eff3dfc79b5243a0e2136a91ecb6509f226922b5c6410ad548ee31b84d49e9b3d3419052338a1e3652917c16109d936466c8850f1b5d489e5fc850f17e948962a68926a44718f43208cd09e5308147944c2b985a143c6094c119822143c61552218502260290fcc310a1e305a90dc0f300f128a633d8892941b28a42878a0ca433033c1cd4e0f9cd2143c7075217877e103290ac54d0b7d484e2248de6a4231a0c2e68770a41b473c197520b87060e82902c5d318c24762624c3cf1dd12ed65da820518913e4e8bb8f92a4070b7477e52019df619d28fec0d10a6d47ee27b8a14a3f3144c60651bd8a1a46f2874d42321d11e463c88566a3df193c31c8f578aba3d5a8f2d07f006530d67748c34a3c73dfc86147bd8c7a1ef2347c68f0acd3fe615780eb240d3c663408ff88ad7081478c84c5040a0c24190871d0d124ae42b551df879e136a8e7c213044600ca809c4cf124938162878e048d1f1a2434749198556246243cc64120251e5632c91791d79178643c8794816b02d42f08524a38f143c6ee4f1986123c628cac2052329470e2bf8ebca37b144c5ba51bb8a3a38828d9c51d170546c628e8a10a35f15342e0482b840a20aa167c2cf0c050e9616e83a4a35746341d0519f90fe0c8a8cdc5131b19465e37983e6a32b0c2478842ff86b20bfa8c9c4eb09da124c299518d8d3e1ce28c1c11d02c940662e990b89f2b40647ca5181a43a1d1a398c73122f7015c0db51658ba63e7a8afc6431b3d457616e86008e03078c2bd870126591cc639881b6a2b7174c2ff469d85ba1a72634cc690cb545668dc84e6a2a70c24320833ca2a312648c547cd81721f328a7c63d0c8218fc665514d8ab608542bb48c58172231428988d2a28f123c0c851458aa617442e051358c822f0a88dc14909b54436611851d183126de60d84f7136d302e8868c0a9e0f174c783510d8a26143460449f389ee13cc4f950fd8196077287dca1309f2366a87cc55b03f543a68dc816109e1438e0db80ef03b94386289850d1915437e16e83a0a19b0afc1384e518a1e3942510ca210a1e2812864c5131c2d43162898e12a187174c79b50ab8a26376a310c4c50c4242aa3cec5c70f393bf677e86749d8b1ec42518ec4a183156c2ab86d0a173318498050b78bae17fa80cd3010f5245bc2809018a157477c26c50a9827e))) (q (ReplayFast.packedGroup 6 0x2c042888e5c98b3172417c935e96c33384696837719952cae6628d7d06ee349a4f1c9e318d60e2466f49e387060df462b49d399c20e0c1be8c588f7f1efc5958b3f07122d823dfc7bf167a0ddc5a949c19352278c4f749a99382274a223cc73088d269e4d3850d13511e169348784a1cf0f2426a4a239446143c50346f18206098a060c0c10de13ade0708eb69383439c4e0537f978e2cd41028cb681f303e4953527d870649f2687cd0f194e0ddc6b4537d9912145c53c537b9b7e144c6cb5371a39e0cca53acc770a2e29d28e2c4c920d1405e00c802904624dc49bd4ebba2da47148b348a184c222824a5c08f01263aea450c095011e024c048809b205e405c2248189114124e6480850f127124d64a5850f121523ee49a88fb0a1a23ca49ac50f0a2624d29b8c01900524dc29bdc3711d854de631b84d6a6e703ac1e84edb86de052476d480792721444403480f92961444407536b81a64daa981d3031e2d4dc617c8230a6df0f3c3a2536d811e024c334866b0549414613f827d20a13b0e04780931d85416e0b6905aa33f0c2c8cf536b873a26129b4c0d30c920e529b3c6810ee14d960698398a6c709844135361805600641f34985811e024c324836905ee0fdc33482a287ef0da41fb482f905e261413088a4827b087409e4f8592ba32643be861d1f093446837895c95272a4c688851515212a4e288850d152508b62e583e504594d7e1b6821d053d480690090e482570c340958322a6bb03d4695535b8f76161c0fe823304b14d6612285b8a6af3b7c3245179a2f21eea0ccc19f0331054e0818152a6ab19048f38fd0a6a7187c1905351a4621d9203bc0770d231a449664afb890a12f228fc51f0ac90b5e16b8afaa69b48c439f534b88e646468c892cc83330394966846503314d1e0df9286a55303a4954534588ca1c123fccee50ff14d0e32086e29427284c50f533f861609841b251c3a3861e8a634c5530ba231a27e2c37722ce0e8412d8fc4a67b153432d87ab0f524ce664c9337879e4af2999c35524de3b640b15331840a1e423a1c01d0e854cb60739364a0cf419c192532b81ea075a162c49705894c9e01b8ef49f9f017c03080651f9d42ce26490b2a64b143c5625323a5020f04011532189921d0298fc63d19314c763b9931980b6135298bc389061e0d7a98ac5d30b814c4e1e891aea5f3125c97c53118a2e0102987c3310cce18e2985d2d9147949763c181629b0318a492e4ce19b0233841c48c6c9edb12047b6530981c201d2983c2cb04ed4c0e77d8874a5ff03f42a346df89020edc20b86de95132a2430152fd807601ca97cc2d10be94bde016814ca5e700dc04e4a498a1e2922978c10903254bbe26b84cd02c54bb613e82ab05c54ba61e283e6a5cf4dbc1714f55885a3d52972c03700e5047608e8168a5c3006c9704361861e0d82971c57115f10f460f1827b07a102f615980bca5c300bc1f352df87ce00c6018802f063a1bca96eca7b0a1e29da903c08b055609ec90342eb85560baa96dd0d30676444a969c5e50d753e4e07a81dc911f2b0c55c851d156d046608c8162868301840318340817b223c05e4f3781da0962215c5c908553ace08881649c9f051419b47919c9e186c3c84e4f9c9e196a57cc05d04612bd60928772935713dc4d54af18292240a3b6c63f0bbe19ca33bceb30ced1496292819324721db2554c5d71da5292e2e98f931d7921c62eb87bb25b245dc1ba879710e11e6625183d70b8f17fc3cc85648a17347c1c48cb685af2aa416b8f370b8e2be42d98af70cd219b4579850b05ee17ec2d785cc8a170ecc1ba8f7d0f8a142c2d78af08b8f3cdc57982d70b8e2bdc57a8a4b15913fe68b98f272171292e98087ab0f621e2434f889508c642da2e3c5c90b8e292c5788af50bbe3fe43d593009e6f168479b52ab9e4e1e8a7fcc78925b646ba79bcaf70b462be431e859b15e24c043d587b10f121a7c57a8ac91e53174c64c921508c217fa793c3752555299e23a81c31ff120061ba823306a11b6625190b685130a2432c468d86ce0fba285c5d70a961a24345869f0aca0c042ff84150b6e2ae216bcaa925a61eac3d887a922ee1a7c8b782d70b4619f457985af15e21a342d98af70bae3df43dd860106ea0b541d983690a151a3696987ab0b5e2bc42d18af322ee07f43dd42d795260b5c5788af90d1a45cc2d586d915ed1a3616b8af10b562bdc34686d98bae166c579468d95520b5c57892d30f561c641c48a7d0d1a299c98685ab15ee0c2c57c8f9b07160e343d4916f0f621a7c40188011e6e1b642ff92af21711b6639285ff217211d416f827b267e0d9491c81051e4d1a361b38551844a0fba16bcaa915f218f496987a922de1ec434f87ab22ee200c40092dd15ee1a345258f2914ce0d9c96f85ff1e6e19d4300847503860b5c16f933f0eee2a4c7698a7d07de47840fe91ff0ace1eec68a855115e61b643aa824520514b7e96e8af70ba62bd2346caa925ba2bdc96987b106d20bdc57a85d30d194b7696987ab22ee16d42d08ab915e6152c4938ac88a17292c102828104f6299c1b391b7066e0ecc18a91ff0a1640b2268c4d109d94b6e1308a92a5b33df42bf87baa5a74c0457c8ead15b14abe0758475240d1a362a686890d1a4abc2b3502780ba409a968c509212502fe05f848709cd0a36075828c9deb) (q (ReplayFast.packedGroup 6 0x43c5398a9ea2e314746d345bf88c216fa768ced10cb145168b691711f3d0fe677383f922892aee6c6851715754146828900c9d3b05bc89c4e959d2a3a729fcc637099613348e7814e8def1bdc7be4e2f93e628746d284f51c5d11ee2878aee86b30d642c941f986e207e423d90610cd6148a69bc5a320c12c4626484d521664fe4990447b86e211ec536c515162111ee69b847b06162bd40fc8371175a01f42888a6ca7fb14446d453f9877e102a960c4c90ee642cc13693eea4c749f467a4d3783f20dc41b6904497bb0df498d4b118a1a144c5634aa78a262b32536c50f159111ee1b88a9303f32bd423d8aa703f20ddc18782c706e20db45ee8a6d06461c5c9638361233e2c425eec47b154e45d40fc4a878c82498a0fcc47b0cd607e41638aa706e20db457a8a8718aa1dcc264874520d2146c9604a879a6e3e5c5ee447b954e0db40fc8371150e11ec57a919f178a144452c5263861e2eb292fc08f053907e693181f924c642cc3a283bf0ee604dc3298f0f263a13241b4866720fe00cc0698399048a497a94ac39925294c6e1d1931b2601498e1b8836d24c529b6617851114d9498e329866709924c743b98745029a044493186ff09d614b49fc49a1a7fa2682a00c50f15a94ffe013814ca7eb4c740a64c559a3a144454f4aa786d20dc4551cc55154e143c5514c558a22145c6a7478581a649a43c24a8798aa1444538447b996a1444543410f94e6043a05ac0890a1211ec05a52418422087c0194a73a7ea29cc55847858ca649043c24a73871229ca8c5d18723154ff62888a2aa7f714446bb52ffa5fe07529fcc58907e1462e264918b09a92bde289851715ed4fde1bb8360a7eb0df41bb8a86a203445c88085fd22394726126933b05392cae8e48f2e93c7278c595495786fa255a9f9c62b0c6218dc7ac51d38712474a653c6410c7a329a9f8c63d1c494e6e253939aa7df04dc0a18032927b0ab449e4237857208da976c0e325d90a3623b828c814b0dac05240038376000a796c4791e591b6e23986daa7db14e403e426ba46e09aa971c1ef25c54b9607092e488570bf42155309806e4c227c9c17d1f254a162e49284a63b132498e526f863649ba396c01b0e59491e31e9246a50b0da494250c18ab2430283fc31920fd4fae077823ca5e710b43a444ad81de12b28ebc05923ad3ffe13e92f29a5b015c1e083e685970b2c29346e185761b8236ac6290da9004e0098d2d083e106c20b8ffe8027004c89453e98cf6151a9f3c14702723d5a928c3bf24a14f960a28772a783439498d93c0a7c717248bf53e18b9e3dfa3afc14307c61362208c41102c5047608e875f09ad4f7e1ee84d498c3318432d53dd8bae45ca9edc245069d4f66200864f272d4f5e2eb86430bc14e3e3b984c920d21352988c54b124d3eee2e5836905ee3eea7ebc3690d024e3a788d2ff097a151a752c63f1dd20f3c7eb87ab257a1ea2751c2051e213a7e2b38ee106493a667378189161d2c46738818916213a5674a8e990bbe3a7a74ac5d30bae3a5274ece9d1d4a1744751419d8dea1ddc988819ca7ab193c27653d38dd60582370c4810b021b828a8c6830ee117862f085fe8b8f175c2e35069a2a2151a2abc55720d14f4607d81dca79b13b4088922ea79747745aa432586160c927f6cfed0f754f2612c82cd048d4f1e33e93c6817b079c05e53c786ce4f16197862b0cc13e2e7c5877496a30e245a8474186ea1d029e1c30f26ed4d6e2a587c10f8645dc361935aa5a7010c1ec92d3013d4d4e10291770e324d4c2b3417780c2017c0bb53bfa3b24efc3da53c189ee47629dfc69721c94ef676891d8a77721348e553b993ea143c4f853b7a72a15848e0801d02993d361858f4ca1f701b487d435986b21022057c0ef015d4ed62e991aea7674d4427e53b186ee0e246a54f1fa6be11cc78f53af8196076a8f6c23f23d94eb613091449f4b045c7d25371828a135c31b84cb099a4dc2760c5c11d820d7a8f2c31305d247929d5c70304564e2a9d4c35908194e8e8d88c66a74341bc2b65267894a17fa8bac37726853ce61b6926692a70d9c346805923c10506189814106651d0612d835e80fb18fc320863d0c76254c72a8e25196a39944aa8f391456057412291750e8213b48f6834f0a5a1014934807d27523c8412c4f39a74618f49d08e5d1c4a186c9b78f38a75301640278180a74f0c4c8f653a58b4239929d1c63d0c7e399427c85a51b694e8631e863f0b3639923c3c36d0f0d46ae8d58600a73b0db410e83eea737128c6f5539995ca145c6f553978992139a9cac02f003e05329c9c6690cda0eca832d08920c605b47f7504b8a1a144416b4fcd86a6135a7e0d0651f82412c0b98fcc9f8305c40b78fc0a72346a429a43538c5218dc1a9538f85fa0eca3a8c087055609f43a845c78a96171a94ec30925394e362e885fea5f74bec1cc538b8b9615da9c4c3df09a908e698b92f504d208e40c9538784c24c5a313c6350c4e0d424e0c47503861aa24d4c9a913820e0c1c489d4a70b040c19d8196a7070d9c8f05381807a108c03a535f883a01d2800c3bf200108de19d82368db710543b046098db6182427e515781d23bd23a7c5fd05cd10ce219874e92771bcc49d407581d201d2803c27b0d8d400621784949a5b34b4800841d22ad34b620a8419200d33862888dec98e7) (ReplayFast.packedGroup 6 0x1ac6002875a845f001411740dd800a037225bc005096d00ce00280328ae700148b5439b86ee0e8a0bac4490f4103662878daa81af145c2888d88819b144c6c7406b800a4832033ce5f231a4572012c6e5127900867628658802f04440b14005804a0e6c00293c710a2019c3148017004223841cd81cd1f71019e00291db0735009600285b70736001433e86610c5213542ba8025002e0f9a002c005073607344284005873601ac1b38067000a3c3c315809b84a60cba035c017004221c40a6877300cf005c010887100ce053446d806b10e2019c002839b05ee026c3e440b98daa135a04dc7cb11d61f3449693310fb901ae00b802110e2019c0a680cd000a0e6c17b80a90fce20c44088861025a01ac8064067800a0e6c1b3806704a60cda033c39b000a019c129868c80db0aec539406780ce24aa035c09b121901a61db83d880cf21c403387d310e2232ca07800507360c0c16a84f711a624a44968921109216944914067a81e19743d986a10fd621c43e98125000a0e6c03583ab259205d2002c067000a01a42da8eb510f501a61cd806706d600147bc8f4880cf019c06b88e280cf019c0028021002e01a40a6877311d602e421c84da80d3001406c80cd11c2256c7814067800a01a41cd83670d0615047bc861301b23c44034839b039a019c035825903fa08942b985a50d621f8432d4069800a234c78184392236257a002c7d100d22104002806b00ce16c412c86b103fa01b23f0c7ab22ee1fec404406d87360734036806708820f3c68a88fd0a2e20123e8c069108200141cd806d00d6019c4698441079e16c42da85a504b207f435887af10ae13dc3f287dd0fc21f4425285c70fd1215e32c87ab22ee15b428988fc8d6318ec77c86b0901320143dd88088d63190431f85a510f901a6420800500d201b40338441079e16c42d2885d10ad01a642080050d6201ac034806710d20d3c12c85b506ea16c42d281fd0f22259c4b793dd12c521a6036806708820f3c2d885a510d11ac642080050b62019c03685a50b6a11041e786410cb61eac8bb86b112ba3c944bb46b192ce1ac44b1487191c22142420c0d700091fd68028125098a135a06bc0d901ae01ac034806704b216d42d885a503fa262c4b5897b0f761dd48b78841110626442fb87f51ef921060358069108115ce2da85b10b4a15cc4b54841869e0dd496c89908ae725ec2b9898a8feb175c66987b88ae70e6c1b3891d00d6019c12c81fd07361a0c4388990800b231400288e301731dcc1cd81d10ae6232c03580670172210412c88e7111207f49de457387361a0c06b836727060e741d9400591c623141cd86831ef201ac0338021002e00140e881cd029a1dc412c85730fea232e46584f90fa51fd679f87451e6a16e2002c8c518c207f4036806b00ce008400b80b91d6a23840a687f5044a47fc46b910922563fc489c90d92066403c156847300093ad60e6839a98c301ac033825895134de4198433591560cd2457c149115d25660a49379029d23be9bc83348ff71fec28888ee925b23841cd86831ef2008400b878107c205343b884d50c6e15cc8db47f5873601ac03382f70fe923860e8839a91bb19fc76a48c18ba2457245bc47307e522be0a788ab8c6e1362453c5cb22fd1ac64b78f990a361ac4490487b81b2033425f486f8c7e21ba439d25316f121be2e88c608ff7145c28787fa90db0f3c84a485180da01a442888ea909301b40338ee9256e2a2241dc0b700e51fd610e825887370e6c3fa886d116e1f9c3e987451e7e3ac41e789590fc11fd63fa80cd281a04fc0ed47f580da071c41d90b30fe920ee41d884910da503409288af10de21cc7cb892c90df01b40348eb10e8a1bfc79f83cf0c762eb4184886990f63ba443e484990da50340a288491d621d1479f8857079e2176774885c8fd71fac28b886e9077503445b814510c20494457924913223e5c441439b918222dc457806900ce0e6c43089911f8204948cf88a68737035c035806910760ce41cd8869110b4b24845486981ae20ec19c839b00ce22bc03588ab02e23f9c19d8fda907701a40338fc1024a22bc4609249107622148cf886891b701a40338fc0915701a475a9083070622aa460c16b019a01a403381d502923f0245fc4d90c6e0cc2436c86d00d202e403688cb0ca61bfa436c86d0172232a436c0b910da22dc47188af11ce0e0c35888b98a363c6a45bd2490b6616bc45b85b7115e019c45c86450172238446b88bf1f3e1f1434f860105aa168c9ad88da917f174c46e48b98b6e3eaa45bc5b71f9122ce2e492a2915f230445c88b3115e01b403486b11e8e146c45b85b7117d22de9f08f99116d4f86036806b27c23ed245cc8b90b6a22ba8bdc05b22f5503e3208872a81b019c03481808f5f05149bc87aea8170b249f954098a26339aa03c30f06162f1aa02c5d10b7f16fc2ff540388ca1b2a886d10d183540cea01903f01d640caa01c0e301ca441a80fc087011a407a817c48f24fd0f6e0458087011a40ba1e6c04707b50ba61e682e88b83196c3d5878918c209ec2e0505ba2ee1e244ae8467112931a631f8c6885af144c28b82d69edb13e450d46bd808a1af2134c1e7056609a27b3d05b1fcd1fb61b687ec95ef09bc9078350846f2bdc56885151bfd05560df833b02aa08da54fc0931ecd29ce0708f6c821f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bca675c0550545076e06881da99cf47643da86970f561c941be93bd215e4ca2669c50f1cc931ee2898cfc98ef08fc3e94af398ee2bca63cc5131bc131de28b8dfa954f14545534c619dda0d3a61dc4c90e8a1dcc8c48f6097f342446dd4b6f95960d5222dc45b04d52d9e60b851318752cae02684d895b318dc1a384f095970c4c0b1811106612b0e319855d09ae270e0a589c2956f212426b4ab3a632135a550c4d709aa4e547e54a8b89f2369a543cad90a223862539d1f91865290e0e980dc944f144451349f59dda135a384c3e30e11275e98e83e70e89270e09d803293572b9c2878aca8fd31944122815902821fa24b7c5111ad9056618d815890ff4c3443f9328927b143c703492b8a26377a472cd790f4635f245cc313270622e4088835491c349bc92c41418446050245cc7cb0d19223e26787ea9107426c6dd487d9dc6163236bd3730bfd1a8e2e992668a77290c28b8b62856741ac3b941a381ae24ac06b81a3118908e60fe814e834707340c4c0d7118a035c49581a301ae300c0c4867f1bb235246798397190a0c3c6e283891ef64f8c43e910e8347035c49580d70345079e3cd81d681af035c0c481e704720acc29d8a8b127a0e2434088b9271e2ad229dc1e7157d0bee1b38f188567079c53a423983ce2afc4c8931b1251079e0f3836b031214ec11c82b305f604fc46542fb89ee14344fa42b399d636dc1598bfb12f616846dc42b382921dcc6cd4239a6f647643d4916f11c2236c1c486a305660bec36b838923b21eac3928bf9277a3edc3ab81fd04722d9a36bc38923b21ea48b782fb0f5618f46d7854d0dae4f0a159d1d90c7a1eac6dd854d27861b5c1598bfa8daf13140a484d9079e3442351c38923b21ea48b78db705f636aa29dc1cd03cd08e612d842a83cf264411c853b0dae079c3518d3f1a7647344f284f710ce147469e46a3a77e1a8c8e68f1b10e3366428e8d9a8d4738bc3b9812502921a8c8cf89b28d474f048cf8bfa83cf08e436b830f0312264429d8641072e19fc0f38d3b099247543b9874517c20494351906883cf19fc0f3887b1ef64f8c43884c90ee61d14834851b260521c65fb830f16ca081488741e79b3a13248ea87730e8a2ff409281e68daf06244c882390a76335436b8ceb19d247344d589d68daf190433f8ce9099247543b9874517a2049483483090d470c8c28d86a30e2d14ee67a8da723aa1dcc6028125150d0ace38c87251faa4c3498b8b6903fa096c2e483711f8d08e60c48c87189e318c11c8c7b2782270c8e68c788473321c6278c630cfe21ec5df8c7909921dcc09284d503cf41a428d8b2a831306246d981892465068e0a488e510e1062611c853b12760acc53a8abf07122a843d5872506c206241c48aa10f561c941b08719061e079c28881a306462fe2159cdc718fa2ff41c48ab30dad08e60cf853b0566220c373888f11de239c0f3c389061e19045508ed31e361eac3d485dd0e4a45bc390931725ea0cfc19e81bd0212079c11c48ef9b2e143c6da488f839a2382373c1cd0dcd220e0e688da8567067c29d899111062a843d587a90e4a45bc390888f14e61904187836106be0cfc19e82b3037204240f38c7704724d0c6a342399e360d8432087a30a062fe48528238911f2644627934319a914ee630887b16de223c29d8389157d14ee55d8abf156e190429d868311de4c0478d87ab0a361c942a383610932462c2818d9891df0d9c26d896f11dd2ade32086590f7a1eac39283610a06035c55b4abf958614446da488f98c221ec4c88abe8a773c6c29d93fd111d2afe9a1892883132afc0c48db098ef4d0c6a54c6190f629d25fac26127692dbe49d8c4f0c8233b40a4895909b625be0fe896e95831b1c8a94ab39f6236aa550c65b260219046434a9f85ba482a539cc87190a4c6c63149919322318c4c893b119a92646931837724fa321a4c5c5171b0d258e06b896292f7152c752497784c246ba2b5c54d0ad525d615a829c92df0f3c68a496b89921faa4b3c57309ad258e55b850f1565257e13083f492b724f428b85151b1524f655c8513156508a61b684d9066a13342658229042e00ca49dca8b0a2e339a496c0cf03b524ae6ca8517158124a655085171a71248e06881d492430d0c12c491d89ae13340db490d921a2474232846120712476890846b2079243681f913108d2448a0dbd1f3036d232e26b84db099a132c8f988ca91fb36542878db291d7363c2878dac91cf36c42878d9291c70f3c310887881b303646c648e198f6144c63b48dba81233aa46bc44b1139234e69c85131a7d232e8bd83e6819b03346dc48c59b2a144c6de488997f6144c5fa416982d2060243ec87d1805220e6768dc51a8245d463e41198232438a1acc6330c6e0d6243ec20516dd21ee76d814910e3215c26b46e7a33636da002c0050dcd21a60028a9e90c30014960485d800a475a42bc00527f121460029240909300149f74785800a1e12420c00527cd20c600293709023001479c4809800a4eaa402c0051f491fee0028f568fd700148f747e9800a47923f3c00524f11f96002893a8fc300148134703800a1c0a3eec00520e502fe00280be858b001416247d3800a49823e8c00524d51f3600292688f9700148e747c9800a3e8a3d0c0051d911d6e00289748dcb001479042b5800a0ad2305c0050c15) (ReplayFast.packedGroup 6 0x2ab21d0cabf09f2287a1acc5171911043e16f87bf021e145c66b42dfa7f62ac20a0c54701af248c29b406f8c9e13243b98f791d9101ae2d0806b0f5e01bc0a0806a80df01ac3d7806b00de20c404988bd11022294417936906ee43b2035c06f00d61944189824506aa035c1b3868d0e5a0c4c328824506aa0d9c5658af1101e142a06bc06b06261944122835106aa4bec06b8163158623820acceeb1af5035e2d283a080d701ac16f806f2446035c32c87ab0e4a0564222814906b21444710444594fa1c1a0acc7f32066056428a91d106b32a6c5848a8514a64e1c58740d78cae3db42d280d685bf01bc91186570cb61eac8bb806b0b4a068c7b68ba505be3b6c0a4885709b20f3c4ae835919990b7e911865b0f561c947e382df18e231749df8cd086b32a7c69742df9d3234920accb9d1cf632ec74093871a4501be16f806f0f5e05061898651048a0d441aa81410ede4cbc0bd825882831944122831306a24d941898651048a0d4497d815902821fa43e587fb079247c42c9406f85be0c4c328824506a20d541ba85a5088a0d641b3868d15961cb494887df23ee3e243de85cf23e61f8c04a89470a0201ba3f1c953048a194445c87fb080a164a3efc68d03fa0c4c328824506a20d541b38acb0c7a0dd428588d909f21f8c8e187de8a171a3410989532706201428548d991be470c46c450b92a60c4c328824506a222e43fd840512364be47da43a186261944122835125f64cbc14d83990742034c1e8444586261944122835506b20d9c56584450a161a340fe84c915e2412426a83cf18e64e849f687f98a225002285c4f923aa2682222c68d2522374c4748b7119ea0f44130825508890d661898651048a0d441aa92fb265e0a6c1cc80d301b60b441d083d115960d6419684d6880f3bac6be43d186261944122835502be404c3e543a18ede4a9c12c42df87a20b7c4188edb0ff10b7e1e885a50a16195c0d18ca713b619643d58725147e0b7c1b38683039a0e8454c840725352a6654c85171a01101e1c492f50f7a140c70f43a19f123c9c90242df994e19643da869705be101c65386590f6a1a5c54f8ce307422d3254fcfad1ac928fe65389db147e2a7c0e690a6953f38e43ca81fd236e29f63189210947f329c32c87b50d2e2e2c72f8d6893b713e450f89db138e269450a8a19061e0e2413085d30a9a3b02285c5a507a227cc51f8a7d073e1fcc81984d70292142a53ecca70cb21ed434b82df14fa32e44e78c6f2782316a53ecd651f5a41641d08b48947f28fc3f9903309ae05248244a3f994e19646d78a3f199e360c3da869707422e2a51fc79503fa256484343d1a7ca01aa16fd1d90f561e2431e8f890ba648144f187bf235e0b7c3ca82dd04c20f42203cc5b20e62cda035c64f23aa13243b9931d09aa04ec9e68405080e01ac1cb93230dae1fae06581d48daf43ec3f5406b86ce1fcc87d806a8a174094549850b2092476436b87ab147e1e245fa450ba0f219048b687a9153e45bc2858b0094a3412453e9055204e2942561c02d15854246111805b066d421e82a8a931f5a29f259ac9c30f960cda267c02f080a133a51fca3f0a2a2cd2839cc6f20d70b7499443a185ba0e84905927aa0d30df47c446d78c8219643d8869f0f561e243ca854d1f12174c902931507121b5a81cc5d30f2e1f04955860091cb278c472503386ce18dc2668b0d899601aa54fca931e464092528d0330a2e2a0c5288aad153e2c32819cd571c222df454f8c929be337c4575850f159d37c628885171be139de1f183dd1386259a561c027158539ce8408df89a3f47ec713450b8a2a39cc73b850b0f452a5654a85151a3d3ee67dc8adaa04f174c8a2500598222fb48b28c449f93177c8a24ea79d4e30427e3ca851612294c5578429153526ae4d58ce18a2e33827dcc5171bbd2b262868ac89d6b3ad46064e898ba63a227dbd08302e23f9a684c5731a113eae7d587d29f6315cc684814d00660f740024d099a12135a7d5c3dd0fb934269ef884898a7421c7134bd58c8218fc65f4b61803a084495649d393a62d825a2cd09168a3f546294bc398222f945ea8b1d08522f0a7abc63f1ead387670e851d1c5136be6d78cc49f4b47347bc4fa387c60f743e84169899a05a25d0cb810a262e827bcc64f080213247bc44cf899e48ba77cc637062e48ba53ecef914f9335e66b93871aad3de69e6877294fb29dc2898a7c9eaf19046504e4d8a1e144c7264f499502145c6484f478b56035a675cceb053d3cfe07782a29e734c5c701422f82923bbc4ac84d7099a08ba79ac773272a275a790c65701ad2bb67908ad10a1e2bb2790c5170a2237ca74cc5171f523852692cd590a2e2aba5d2ce8b19862e946928dad1af534d674c8d3498b30f7c18a89c2916722cc62c93cf00453c3e42487729e0729842878a649df7145c2888c8a9df3145428b8c8c9dab193c26487731d93275c20293cc96bb2d746be4cdf991e143c6554b5d96ba35e49c38cde9d8b31ac65b8cc513964f0462b4eb58a1e309a63dcc7b1a3d3a9653f8517191d36de1c1920b1df61e8a6d8c39713c644626d7cd7d1d1a2ea46938dad84c23aea6c9c3df0fa5363e1f283df1b1b1f3476c84c915e61c0a6c4cde10a1e387269fcde10a2e2b7269ec227042a00ca69cc573156d116e22d802295e7194c94c4aa7954e)) (q (ReplayFast.packedGroup 6 0x9ee0bb8c6702ee09ec1ac81591eae19643d8868b0d3e11f43508b31118216ac65246a19eae08842d58a7688fb3d5c32c87ab22ee327c9128c8886b305dc651427b82ee05647ab86590f5645dc13d8cc71eae19643d8869f0b56332464888550ba6332a13dccc7197e4894648417782ee05647ab86590f561e2413d835910f611f45f08d4516aa350c4178d410b56351c9d68cd488fb05640bb827b06b221ec7ab86591b3e368479085ab0aa61ec434f87ab0e321ea43d98b19118230021acc27b02ee05647ab865906b2359443d8d630f561e243928b590fde358466c85ab275a359a1acc8570b561a841ac847d04f605642a98f570cb21ec43d587190f521ecc34f8c2111822c7242bc6a106b209ec0ac8f570cb21eac39287190fde2e1460e842916891fd62878e1a8fdf20bc5e146a190f605da23ec35904f605dc0ac8f5710f61fbc2d586590f621a7c5c38e3d22d2128c6f0435984f605dc0ac8f570cb221ec60888a506b216ac71a43598f621a7c5c48e411102378a13dc27b02b23d5c32c86571b423d1c3d8868b1eae3c841108d9f0466368a13dc1591eae19643d5917706b2359423e85ab04f6358223ec1591eae0d646b2847d0d42359a23ec1591ac60d660bb81591eae19643d5917706b221ec23e85ab0fea154c42b87ab0e321ecc3d44857983a489460347f58b561fbe60f882f1c651ece3fa8b7888fb11f40ac83591eae1a847d48e468d43154c32c87b10d3e1a2c2e8938d0466161401081fd0442105468a8dde88fb05641ac8e3d204e38fa1acc17706e205647ab86590f561c641ac85c905f221ec6088fd103fa0dfe14f82a708be3cda1acc1591eae19643d4916f1c7639041488e4482ef05dc1ac8a7902ef05dc1bf83818a2e35321bfc5171f5a33da0bbcaa50fde05dc1bf81591eae19641c085ab0cb221e43d843818f561c945278429152d0dfe6b28adf02b23d5c32c87b50d2e145c1cd8d0085b72b245634177a6fa1fbc0ac88571e4205dc16d896f1eae19643d5917704f748946a641779e4205dc8ba8fa91a4d05de7ab86590f561ecc35087b50d2e0b6c28b878922ee3af41e985111f5a27642908eeb074e05dc1c0837f04f61efa16dcf570cb21eac16d8f210cb21eac8bb8ac526222b6a16dd177157a2bf49128acc84f70b6c13d83f5235e11f4798487990f21a7c2e8915d148d21e632c87ab0e4a3f1a42bc1591eae19643d5917710ae35146bf8a3f1af1215e8ba8d0c8fdf1fbc2d5889702b23d5c32c87ab22ee195c0d188791166236442b851713c226fc4e5897b139927867ab929f18a1236652c8a8114fe25ec53848b398222a0c4e7929f18b521e632b81a3112e05647ab88791166289446c882f13c23eb44f54a258a2e301a459ca63105e2b6a43cc6590f561c648bb8c1114de3d2c52988791449225e3f781d906bb172410e82f906da0a9c33f8779072e008c459835c8fdf225c535822102b23d5c32c87b10d161fbc5138f4914ef08cc6524a278cb21eac38c8a7714fa2a1476e8a26950b2abc7d48b0e94fb2fbc7d48c4a94ef088432c87b10d1634fc119c55318d21744437825b0b0e0b5414e82331e6d1fbe6088ca30fde3d2a44bca6b0442206c1b68809866a0f7c1f287d1065d0cd61b688971012052c19a4a6f95fe28bc76e8c1094d7195c0ac85b894a72c0c0968a32881b439c2064a3fa622355a512d311141102fe06d80be831703840c549db8c562b624d0c0e11ffd08be76d822e92b319f41fb49478112407a474c6670cca1c1a031c0632709065e03181968ea3038c3a840bf81aa02fa0c5c043031514960de852491c7107478f48d98c824a72404c81b101105662d28158914b4cc45c441598b42166c32b81a302b2229446c8c9f02b2229432b81a311b2358432b81a311b2238a2c8c591041d238e71b90271c71236632f87ab22ee48944178c88914b195c0d18159114a01ac40748a58cbe1eac8bb8159244a01ac3ef81598b3638d403581590cae068c4528c1126622e2409288cb86e2232a1e9c3d30a9e159245ec50f1cd522e62878a24914b304432f87ab0e3245dc7a583231982187c4938c9282b316940ac4881894645a242bcbc9244a2f02417c65f0f561c648bb854d11c625723f4ca5d14d6409c5374407a3be25720acc5a10fd2215c3f4859b0cae062441789e3080e3e240ac485780d61fbc42b4879825a2b7a3f4c06b0b36195c0c487e91821215e7d98c1090630f3c396482f8a9a197c3d591770e3248944ae83cf0c4221e477d8a768fd344d432c87ab22ee29a491287e8901f31045e48c3f204e2faa3f7cadf025a144451247e994c21f8e2888c088fbf304c5f18bc1204e305a1d0c4f913cd0bbe27c8a188487090c177825880d701ac1d087bd86da087472743a180d60e842d2828785ee1fb410e895902961f7c14391c88e0f0a9c15282ef04ed1b5e6678d8322ea34c21d0c06b0f6e1fb42cd85a5273a052c1d083170c5618c431b84d51df24d8436b43a180d64e7465387ed029608744ac859b0b4a195c2d081a30f7a1f7c16a87071eda13e41d089c713ce36dc50c47df8f6e087412c80ed01061fbc06793f28f7b01ac3f6821d02ae4722396cdfd12ba39ca383cca70cb24df43da8697074e0b7c6929205153e338a035c59b00d5173e31b84cd09961f2c199450b9cee1352222cd570a2e) (q (ReplayFast.packedGroup 6 0x358415d830f19b108d65528235155509ee03084f709f20324083827b0256362c28b8ab884f719045438235209904ae11583e106690326083835904f50056320865b0f561c645bc9355008a1ea4390830906821e242a685211932080c0649377025614441dd84c7002909ee13d864106122eb409287731336145c500435980c213e408386410cb61eac38c835906fe3ac44b1437f8b622fdc76e8ab486b3190432d87ab0e3245dc1ac87450ee60f3c092895d16f229a21acc6410cb61eac38c835919320f3c26d812516f21a82083c87b06fe12d436b40c9808a196c3d587890a9a148464c820326ee041c1dd80c912fd1b5e320865b0f6a1a5c3d587250e3245dc36b87f59372143c4da46d786e23f445bc81fd024a136c1e7895d1446172c7e2852993b2143c4ee44b580c213e4320837f0cb61eac38c84b50a5226449a145298f023ac4294812516f2212a294c3e10f0213540a386330fba08649c544b580c213e4320865b0f561c648bb86570a52068c25a85910ee61d147bc8125079e2de44ae8c4118863b4c5ed45918b221706603850f18311646320830905761fd46ef452989ee190432d87ab0e3245dc29484c90ee6135409283cf16f22574619452989ee190432d87ab0e3245dc4db8e2716f20494203437f80c20dfc4ea86410a5216444f68f2313dd1646754839713523dea294c9e909e627944f38eb10e8a41c44f5437f80c213e4320837f0b56196c32087a922de16c46a389910f46352a1bfc59100c213e4320865703460dfc25a865b05761ea48b785288b230c24407452991ca35ea25acea9096a0e5ca11802286ff018427b864117d23374a038d5f05cb1dcc16fc12517590aee32d87ab0a9a32647719376846b41c43a241e5828e04e4381410f8b3608842e585b106fd0186087806118de0b947754061821e056408782350576018416f865f0f62166c34f85ef228214a40f2850f196217446564529a4ca31d217cd0e119510aee030810f0cbe1eac8bb87450b560f3c2d0895d197e33147ca8caa846b018408782350cbe1eac8bb81f904f21d1498e8f83079e257416f82210b96166c2d883df114e42f41bf85ef26da095c12691410fa63fc486c82bb03be00ec2c8858285bf197c3d591770e8a0f3c4ae8db0846b07e42e485290b4216ac32f87ab22ee07e411a81fd1d7a3b120b6c5d3240a3e248618a670bfd043e08782f905be05b432086590f6a1a5c2e08fa91cbe2eca2e0cfa91d4105b60b6821d00d601840fc82df021e0be432086590f6a1a5c3d4916f0f561c943a283cf0dae172c7e285c08daf190432c87b50d2e1fe43d4916f1dd21b5a3fcc8751d2d1b5e7458e8505223a322e0cd311a5e0a446944445876e238a17cc10f05be190432c87a922de018417c867f271e146c78b86d685f3043c812806123aa05b216fc10f088a05b4087806b1afe08bc88d82b3989235e20b6c641021e19643d5871900c20acc608410f85f2190443c86590f621a7c0b6806b114a043c57690270ff22362087c87905f2190432c87ab0e4a229469282df021e3e2217cc2f90b9605b44a5806103f20894404416d914a0be4030816d10f2166c32086590f5245bc3d587190b82409c3b9812516f2487a2e0c7191166170428b8b7915a204b450548a585f208bc45248d99732230473248a5914a21e417c80610b3617bc32086590f5245bc3d587190ee645040928b791166174480248b39d4e3e7c62548a585f208bc0b64897894e4e320b6c87905f2018432086590f621a7c34587ab0e32158c32087730e8a04942ba859b16f242f45f7816d17d922562f7914090f316ac17c480f861e2f3a11ac5b504690be617c806122da1eac8bb880f10df1d141e7895d1355215e8248fc9154d203e8ea80608b832c3c7e48b0488bf002401142f988be01842e086410cb21eac392871905f20acc590842917b5170632086590f561c6417c82b317d5117e030845f05f23b5432b85b903f2172411a81fd26aa30342898c330a533e0c3bc42f98c820be432c445f80c216d422f4463a572257222fc6410cb21eac38c91770ee61d1409283cf16f2257440742f98f5645dc9b7895c846b0be42e4837e841b117c12c41e5992a2cbc4608c9082ef23045b9416d8aa608d463485d110de4e340f185c101d60b8c784820c80c305dc2d8816d10ae018466793bf18b5056677d92dc80c305b40bb81591eae19643d58167211616d403086590f621a7c3d58789197e323c661810b8ba2225423185fe80c30184209878922ee3af42a6895d0a4201241e784d5098a132c22e93772266079408583b90a521cfc23383d890af05b40bb81591eae31b463789830cb21eac8bb8c6b12ba1ec434f878918da3194a0285b518e105b60bb85b102d920be5ec851317a505b62f1817702b2059c43d8f570cb21eac38c9177105e059c8458857079e10f44ae8ff1142a30740b68b7890af135426d84cb024a11745bc9133180e112460c482f98222de409284db1c760f3c21e8ee91f8228ba1c0c38115491fbe3f785170a22280a3f7c99d0a1e2662350ca2514c5178e23e85170a22376a23ed32515ad0d6660e8adb1dba285213dc9950a2e26d211ac5530bc608d2119cd070a222a3a0bbc1591eae19643d8869f0d1605dc13d8c6318fe32047908233165a23042d58c82846708842d582331905) (ReplayFast.packedGroup 6 0x164426a45198f5e19f428c86608c47188c71647018c6a15742af86d793860cc220cc41922491a866e58dd68d331284709467f897244e2311d1bb1c8d170606d839c897f03f425f45a99d2a225220ccff1083244aa2c8c57518b246da28cc6250a3115ae91d91b68aab37246e945198cfa198431493c709aa1dc42ba82870b99131e38187cd1db112d646787d487eb188c32d43bb9bb61444562439b9c9a37bc2868dfa86ff0ddc16dc2db0a2a14446f542b3912e3772152c4f9142909ee13d8517149109ee522851116e9083e13d8517041d09ee67c8511151908ae9f68511264904f68e3807c820f146434c844e80c307f41424015802a018408381c702b104ce0fe8790820f005417c40c987123df200ac0151be2041c00a8dfc817b024c04782a4802b005403093e5002a032405e81330279032600a80c90cfe04f4320865b0f5245bc3d587190ee64e3c092851b16f23c5c90f413d802a02f43b98125056504ce320865b0f5245bc3d587190ee604945bc8aed22ca487a064c01500c24f94320865b0f561c6405e8015099221cc82240bd80c2473400ac061002a071c2f14015819202f400a8061028a08bc09940c9802a190403080c9028a490c26340c98c8205141bf92431f710306290921507ea0adc38040bd802a09ec03080bd0c82051426d83cf1932131c11581c71f5a030428b851119f103061078a8d1b5a291205ec0610c82196c00a80bd045e051411587b50d2e16ac5288236817b09ec00a8061028a02f406087bd152a36b43d28b9a8183190432d87ab0a9a34441e784d9152613149e140bd8c8209ec00a80bd0776018409e8014817b34440648794802b02f4060801500c20e6c0e3847c87370e6c5fb90a920890e6e2798c1a817b005405e86410cb61eac38c8b79024a0c2426b84c51e16166c69f413386ee1e0409943778a2e143c2898ae48267361c2798ddc817b09ec03081c70c82196c3d5871916f24d5402283090f521c8439291cb098a42c4785937727ee459c9588555020a02f2060c061018204cc0e38377073511f62b58f0287371fa428b87de86ef16ac00a41339816030600a85630c8209ec32d87b50d2e01840b58133038e16ac57680c10a2e14441cd8cf88183409c0608ad5041f143c548413384f604cc1078237204e4122107c13304f600542ca88568267005413d806102d6158c0cf90b101834d54320865b0f561c645bc804506121ea439087251b5a0ddc9fb8ebb067e04240f1820f018204ca00ac06108fa071c4d5806108fa071c320865b0f5645dc3d4816b002a0aec18784b48ad7145c3f1447d82d611f41bfc64106fd131e0e389aa896b296c2888bd688fb3ee400a9044877731ec6d68a4c86ff196c3d591771062425219ac5d310a909ee13d838082d305a426b42bb8a9a21f42b242b38c82196c3d5871916f229742888be68457206c11583350f0e3bbc1f287d084f73544083c1c700c103260fe83cf115d018603080c9020e273c27c8ca319021d147bc8eb1079e331c7748cc0820f032408388b91411041e083806109f20324320827b0cb61ed434b82b310ea374a159c745079e190432d87b50d2e3de475887f91dd221d4746427b819235147bc87451afe3ac41594235824a21da083c0c90c82359432d87b50d2e21d472240c9820e03244e2850f1391041e083806109f2032411a937d1d6229d211ac10700c213e4064937d0e8a0f3c11a8c7d263e321a11ac745079e3de48a78c991d49041e03080c909f221ec11a81071d621dcc5df8c87024a3e6c627423590f603240838773024a1d141e78235179233147cd8c56846b32647c2863d1799041e644850f1935032608387ef046a041c064864100c208bc13d865b0f561ec438c869f05760d643b981250b562de44de89a3136a22044d943599402143c50842bb845e1e040928b790fe909ee117864113620c2413d89e505ca0e8213dc2df0f0108d608387ef020e21ec51180150fe9041e320806109f2041c11a91750cb61eac38c827b0ee63ac40928b7912c63ac443d8bd084f7018406484f9020e08d4320865b0f6a1a5c13d82bb16c90d064c58ab4857716ac72f8da284f7032408382350c82196c3da86970f561c643c0812516f216a413d82bb08fa145c72f8de485772e0c2888a4684f721ec2e04235820e018427c80c90c8208d47588b551a96196c3d58725270e335211ac6411a761e040928d5d0cb61eac38c8b7917ca21ec2888aa4820f190432d87ab22ee041c43d886f020e04ae43d85e2820f1904083865b0f5245bc3d5871922ee018427c85910e8a1dcc1e7812512ba2de45fe8c411ef23e7c2ef8c3c820f0324320865b0f5645dc392810710f60e043a283cf12ba2d72083c6410cb61eac38c9177020e1d143b983cf024a25745bc8bea820f2f945ac856b1ac10326064836d020e08ac40d8808820f04ac0838517140e04ac32082bb061e14444ee41078256041c320899f05760c3c4cb412b84f6018427c80c90c8208d48ba865b0f5245bc1a0812b00d60d746788cf5052233ba1a0c641046a196c3da86970f5645dc1a0851710ea0d643a283cf12ba381a1acc341046a45d42888d068683190411a865b0f5645dc8ba810710de2a3a11ac06109f203240838235025624a211ac641020e08d432d87ab22ee145c1a08745079e25746a943418c82)))) (q (q (ReplayFast.packedGroup 6 0x1c023a8c3970e02111c27c888502b11b8633d93c48bc3128c2f045e9951215c419b83970276052c37084d50bd20f9c1df83c100461d443b68fa70b6617323b6c015072e111c90991148ea312641cb82c72316062400a84470e031dc48aa8ffd083a452a37dc015141917a662c85e88dc318dc58641e783ce2832306c63718b213522b8c1d9066f1ebc19b85b501350cde2b881cd066d0d9e2c48022866f15c41b383370d060894109860d04a60ecc1ba86e103fa2bb449c8ee5102a4b6440546e18b4a026a36bcad30a2237d2324c5cd0df518660e090a28c1b026c73b87d08ae315c41b38a888ae305242b845938a62164a2c4c5ef04a600222b8c09b027616242b883370446084c306862909aa0f7447d80328c1b0cdc19581630ea115c619b82130ae2032c0eb45bb8ba23a222c9c3f1227d16263f983370426026c1b3903302764f7c59a457181360d9c09d8b3507ba1d12201ce1d1c7d0fc630c8e48879713dc6ee4337a36e1a343f9809b1f4648ea198d025046e4184902904883d33d6414e409b8f5e026c1b382fa81530254047890d118d026e04d91d50151079e7b3908281370d9c0f48631065e08741b381e70d0607a4318833123fe1ef40f483670c62026a179c7450de6275a0f4c2f30d1a02a43298313066e0d540f4938312a609143a2813b0dfe1bcc368433781521a34329831302be13243a28ed923421f942b8936085e70d9c0f383cb03a21b5c179859301520cdc1128213044616241988805080618341b381e70d0602a41d982c70b82068c37083f104d5162605481e707960cdc195877287970c0c179c3cb043a0f2c0f380a906ce19240e886d705e60cc431b862b062e13b405482c7044a1f2c20285b885e7079c1798649079601641b381d10dae02a41638225042620142dc84038c9e1622179c64905e6079c0e9868301520374296938e8797079c0548403066f1fcc8db862b0c6e0d9c19b8683079612642c4c58909d9100e1798367066e46dc18a81e703a61fcc18b862b0c6e02a424c84ed01ba100c59a41e7821a079a2c9c3671d8619222c4c59300b20cac10985890b75164e2c7825887970d9c3fc42cd859a0e720f3c0a91d5a0f2c1b3855103ce16e49ce83670aa21a340fe80a907a21fc4035898d130e264c4b691611495164684491170676435a1e5c3cb1d5a02a2205c40b0e3e13aa1e5c3cb03ce1fcc2c885b887971fcc05483670796101438091c5062e0c5459a43cb86ce1fcc0548701238a193c3d78ef883cf0c0c0f343498c9e1fec2c941e78f5e0d9c34083b303ae032c8d480a903ce1a349c183130ca61db40af834909924ccc42e83cb251d1db6329875184960d520f3c3670d02079a370c74501511b5e24c92a102c11a86874802f08b916ee7c7888f006515ae3228786815321ec05444a59baa36542528dbc8a6b427401192370f36015228cc9fb13e212944fb40a98f5e0d9c05482fb81ea1e92143d091012a0f0436b426b8ee2206a10dc857145a128c50240a986ce0a1c28c868301521a348db83370c9218c418a91510436316440485cc843715ac054c519050e0d9c10d85350c92088c10982fb0606074c81986d7015209ac2dd85b30b42135c19586550de5183e4078fda8b770a1c29a86490fa114d610d85fb03fa146434182870f5e0d9c19c938312a60c4c09d91ff0c1e0f3c26988930aea1d0c1f3936104ea1f8417d830303a61a841da83c5077e066c776839304d618e406e8779069611bc25985470c0a146c29a8d9d0ada1dd48b78da10b7601b47ed8feb0dc23fd22ddc9ff13fa1db44fc45358b7614d41778e428a6b3f3c40f8fd91fc63efc7f285351fa516ee3b8881f0b75183e18987af09aa18a431786330496238229ac1b90ea1086e14383670c1e017429a864904360a1c29a86490a32183c02e83670426074c36b92450b9a0f048a88023075609aa29ac60f0aea146434188930f5e14d2350c2450fc5183e28c828709aa183c32490328c1f1a0c26a8629099618cc3178367117e0cac09d814b0f5e23840f491a30a6e3c42012c035004914d62dc824b0fc514663d783670a321a348db86310a6a4d9c340860f03cf079c1d9453586ce14648db8337050e1a34324853518b24f1c3f490608a6b15ac28cc7af10de1a8471791a90dda089428c81a30f5e075c06583670426088c36b83bf10351466125851906ce084c11187af05f6075c06586d710de0efc3508e2f23521bb414391bf060617ec1cf8339103614d240fc81f227121be3d781d701961f4681984d48d4316cc28cc6a10a3208942dc46a180d634da10dc21b07be1b5a143c7af050d155635085548daf1f4436b48578942129c505484b8c46129c6ee406d8832212c0b89085202201b4847484ba08244ac0369140883343640b8907a84cf099c20c4831a2ae3bd4070903e903f1074895481ba2563cec7f8480fa1a6107486b4809860616843ea4535a35214d43ef90088c1b183437dd18f0df51fe68db83150fa91fc646f88c7111a207c3f888a111a109fe856902904fe431a3f7c0cf03ad1fa632b806b0b711f8e1b383130ca22dba3efc8711b3245c46df45bb9fc6402c2dd90028d433d6c35047d5a7920eca3dec26b07651e96695808302960cda3c3c5d30bc11dfe89e91310b7643ca3b8c7711fde106c7f54771883e3d3a2c8d0330efe) (q (ReplayFast.packedGroup 6 0x117c172801506d600143208c0b0612196c43b87ab1bfa42c409287190e4a11ec99f81830e62166c3108f0b073511ee8de8b7688bf0b940e68014846b190411a43ef85ee00221e8c8bd1c210d9e9c581e50ffd03de07b82a6866f0bdc2cd85cb1d5e4a242f7845e85cb001419b847d02b20eec320830905c90cde23e81590a2e143c320830905ca2b5a196c10b15790bd64b183bb0a2e143c0108ae90ba22baa169c48b092e1dea143cf6d1b4509a68d384d6849307840ce8ef0844b2e046ad8e0d11823842111cb430a2e2902109c6f3029507ee014802b0ac10596178924b04d1052e8d082f482570f54060400582ca0c4c002824503f604ac3278351066e4d940028313066e193c12283511fc24bec0af814b12d507ee19b80050256193c0b28313048a0d4497d93a712061dbc3f583d0831347cc398413b84920b4c041406b8196020a002c87b000a01ac09d85b71d8e1d142d881650992135c2db939d0312084c2da81fa827700142648165062604ec2d785230cc62acc76c92e90e8904ee0b28005066e4e74189806b06ce04ec14385b8827713242a8847b0cce3afa002c1650446193400283130276051492c824b02ca088c1f7866b1125088e035832c800b0594189833723c21dbc3338213044a088c28c864d04960d449b280048a330594035939d06ce17a223dc2250ab2156c4e1876e86cf261c40988a910662444450894e86671b5c28b847a865b379c2878e2284371d0c3798560828300cc402811109d501ae035939d02c9035e10d851880d701ac2cd806b02ca08943b7814500d608940b285510cda035c8a685770b6216ac3b78313029e15640a5813b0665035e035822502ca1dbc0a2806b044a05943b7805b0aa2199c3358313029e0cdc09d83e1065a16ac76c80d713e6050206bc0d725fd0cce4e190c12346032c3f880830ae10cb63f58702807700ec9af42f3a0a2413a169c29b06a101ae0b2831300d60cdc09582878ca61d142da909d05e608ce97d802281630b4c3b5406b80d6059418980b10cae07ec1098233005602542b083671db108ce26484d7065a084c09d865306261d1414383670fc907ee2648313066e0fbc3338ed909aa0f142b0823f03f616e421e825881630ccc0b28313066e08cc058802726ca092c37540b18466088c10980b106660594578857309ae13540c4835992c613e41ac4233866e0ccc0b28af10cae0c4c3b783ef027619ac2ae823301aa14dc292455d847e07ec92c85b904b218a495a42338cae05943b78233031216e2292d2ff11f50cce0b28af106260cdc0a2833303fa136c26b83cf0b9e201c2b691770a4a1e5c5518ee515da09ec460880c88934b6440087b886630df434e41fb84e64cbc31381fa816301ac0b280b1066e07f45788449135508761e285608283050482a40b182ca2bc419b83130ede0fbc0a2866b0cce02c20a0d2470cb21ea48b79049204a2a4c79790690c4502c605881410ca63b6457b827b0e8a1bcc5948561265e08fc1a841418cae491c32c87b115da2a8c13d869f05ba45a4198849b028100162e78005261e470410e45259016144449f4449889219643ca87ab0f6a45dc34b87bb1d2e3a4c6948bab20d635fa224c61b0d1d0d7600a844686b70424292432989aa2acc38a41e79ba236542248db283130f744e141699c0a396a0b2c18902d205920c4c1e702ca05142d58329028a136a0b2c1e70b6a06240b281e70b560ca69b085e8843b1f94199418989b605960f385b503ce16cc8d381e7065205942d58337079e062410e83970e3e0bec37d421d93a6111c4d489e31e4a453c27c906e82cb04ec3a28165065208741ae83370cda079c2da814b072e19ac00a844706b60bec506435b81f2095c1ad80828a171d14717436d80a2020a194c5a103cd05a604081450ee605a20f3c329066e079c2db8316865316940f3423382961f720f3c233044a087419681e70cd616e4121c84d09ad08ce2ae855f0652079c28585af066e08741b682c7079e0e5c1b78145234e059c21482fb142a17dc3ba92c7138e28641198243270e26922fbc95d1e4a28ca285c21d06520d763358f628653079c19b8317872e0d720f3c1e7043a0cb419b836d0b4617a400a80d301aa142a0f3c21d0b460cdc2fb909d03ce469c2ae41e7802a111c1cb83290ee60ccc0b4831702ca079a194c3290ed917de2d183370c1a469c2fb460d91560cca2fbc745002a111c1cb81451d660bec50e45e98b9e135a2afc337043a0dbc2af8225065a084c11185e926c2259a2f4d3af0009157e2f4855da6f20cca194c01506520db433391c5029604ec2af87fb0aba468c069850a8bd30cdc10e836f028a0762285c5f501260e5c4c388331152264c4c6844710d5129606780d10bed087643d821c8853343c9d1838923623362195d1610949087610e814515110c5651d8a35261628c217dcfb72231090e4f789af085228e210ec24315120c54112821d04260cdc2d285b70b6a095419582fb0caa248c28587eb1ced142e26a862f05fe192422042fb89920bea197cc53208d0c5619783150c6e090c19b82fb8fd6142a121c2fb04860cdc3f54571897a004a1aec5ef002a111c74a911c84870cdc1cb85710bd21edc10e87ed06ba18dc318862b0296183426a90fb279a059c37081890b72090c49193eb03d21d8c12687511352) (ReplayFast.packedGroup 6 0x1c843d5872504f232e4690833d87120cde4bd8ac10ead0c3e7288dfe84e70b6c10693010f5245bc3d8869f05de09e41cf8c37109e214c0b68c37178e4c043d487210f561c9431e8bd907120c3c1394335a6021ec434f87ab0f1218f479443058a3a144c60442ef85b60b5216fc563136e26ec26484f909aa3c847bc83cf18690b56605933108f508361158681060608342e493e31f420b7c011420d85b60bbc106864116ce0b54998933d16a508361068bcc85df16d42b182db1e420c1417785a11da64c043d587250c7a0cd4852933d12f62eaa19acc11270e3f72177d3010f561c6428c82ef26190c1698087ab22ee20bc8528b4d244a2d0a177c5630a324dfc28990a5165d0b7e00485c10b4217e216dc1cd04550b5e8bc8ee685ab4cc45d9420da6622cf2040c08105ee0da414f85a5041909ce98b8aa90d8e0cf2115c0050455096e1c1869c845704cc23e42238e862be2099c1330283060c4d580050282088c56a85111bed088e0a0806f26021ed434b87ab0f5218f41158511044508ae5678a61151a153499c42239546439467c4141800a0502060c30d0181050623e85130a1e083c0a08df100fa32620a0c3cf06ee0c2c3a2822b05be136a037c06f073e0b5c16d406f83a2060c4d5822300de1a3434181830cae09cc17b83f704b6074c1ba839302821694923847d060a12c42a3851b1e36196c3d587a91be231548bb830b057505063298745263a1dcc1ee814d005a009c08881410f0a14b4521427384e60b549988b810a2e295a16ac06f0d1a0b52139c06f0d1a11f212dc68305ee0fdc0e9825b26b2096212dc2f70582020c14e801d2505088e0e8818313560cdc0c1806f0d1a0cd42d082ef0b6a491c111827304b61cba111d0a50a760d645bd897b04450d6698087ab22ee429428b9311149d0cde0c1806f0d1a0cd417782d518450cd62da8f3485df0c0c34185c908560da41fb81d302b32d84941406f83a20bbc0c1832d00de329c0ac432d800a11f2182c75b12e90bbe0028183229e11f40acc65b0f561ea48bb89ab02b237c418482ba85ab4c043d5827b26a611f2161d1b900460b0c3188b070c4a39f41ce42b3800a1c8a05ac1bd0169018e022806285374f6461d42878496472212dd177050e4d4c12d4287982e31149888c0484b72ebc5b89311170108de2648f60846738ac27b8a18844b174c2df419589060d6a0c3cee10329060e2cd81068153004c054410b8b1e276a083c5b1020e0cb411b86570b561a140c3810b0cae060c11b81070b5617bc11289f30a161f3c264865307be363c87f802300120a6c1f64225846e041c85882b31aa20df4701410b8cae08dc19681070b561a148e692470cb61ec434f81870216458c2b8847b06b223041cd41878b96229c94482328217041c11b832d239a16ac6fe83591aa2380c83490b0820f16c40c1832d0b56071c11b81070b960dc405e83670216491c32d87ab0f621e2434f8359030e39141dd8de8830f001411b92470cb61ec43d4916f06b21a7c19685cb06e202f41b383e503060f7c3e6818708be0cdc3e9823f21f2096c11287a3066a0df4674422598220bbc7ce8ce8830f491c32d87b10d3e0cb41b885cb030e48142e982d5053e096c1fc8d9f10aa37820c3c65b0f621a7c0c3410b87be0f94264865321fe2bcc1d04107865a16ac0e382370a72067c0028305248e196c3d587b10f121a7c1438359044a491c32d87b10d3e1a2c3d58789030e3c1c2e985ff08ea041c2a883351b3d041e08585531ebe16141de8501020d08961e882250777042c66941879b22378c42a850f030d0d666f2850f1c410a1e1ac8287247a0cdc2aa915c860b060c19685ab038e08dc32987450ee64c741ef909d02720e8401480cb01a61b441cc8083060a1bfc01183bb0ade3b621ddc34704b10e861ef8233098d0d6627c835907410cde6b483371a750cb611b85ab030600142e792470cb61ed434b85770b5600140c185cf0776491c32d87b10d3e1eac3c485e90a2e2b8c5708335065917a628b8ade8b9f3ac42ae457787c21354319938b04f62bb472f8aa28ae33ebc5fc455d9622156a2a8cb7b19fe303c6738d5486b3286c4d2888114010cde6b38d630db23532139ca8b143d079631981e509b108de2d8833705ee08dc19b83590cae07340c18273038a1f3c28583e507be1f343e9824d21f10e1e1f283df098d0cde11b835906d616ac1c385cb054e071419b89f303621dca1c3c2370306195c0e281cd0f9e27cc285877307ca0f7c09c84c70cca4a242b8838686b3001411b855103060d642cd855a8aa3060c0e8855d0aa10bd671884f31b4d08de17a82f7046e166c32f87ab0f12380c6fe839b2162177c2a98ecb08f5157e00d8147036d08de0e6859b046d0bd62cd82370306073417a866911f6157c94585768abf07141f2855f0ae30724041455f87ca0f7c63b825885eb08dc0e6836b07660dd4159cdfd1c063e341cd4237846e060c002855b248e16ac17a8aec846f16ac0c1839f03a22c4492386590f621a7c11b902512b60b5c1598de08abb1324329815d2325156e3b9931d09924e54579814c8aa30ddc1dd45258a6244fc89591391fe210743ef445f940213e46c3410f86e20bdc0e2810e8307060c22f82f88a332f042898bc68307117c0c180151f76096c320865b0f561c9479c90b08307))) (q (ReplayFast.packedGroup 6 0xb8e6d0854d1eca369a112c5a31b4a36840fe81831b3a15346d3863d26021eac3d88c990f121a7c2d08da3044a361a035c01900d50b7e0d9837285af196c980863f1b990b4e3ed8be0850f2d4459d427780ca023423c92c4849b0ab42c1418989ae136c26681888483210426c423182da00520f5c1eb000a08c211dc3591f2108361cb802283d33e043be41d38802193c9e6416389c213748d0412188e211843674119819e1da206bd2ef1f8101be156806e8027004c2d180d68027004c08c80d7002616cc1dd84d5234e12e40b185e88233035c1dd84d68027004c4f9824f048a08fc050811903a6051c09087dc83a7136c090d2170f3e149208cc24b0281004e00985b301af38bc2c940138026028412285b9049e093412581d901ae193411f81470ae609040ab81e881af0dc408c84b90a62035c8328eff0b1e1f7a009c2450b721934127823f03a618dc2b993a906fe051c25c864d048a048410680130bd10836398866b0cc1035e29884b901ae284c89d41d3848a0dfc25c823f049e17a426b81470fba058e90b87710a49028603680a104de47d40368163014209bc2cd81070aea1352050c06d0b6201b412280a102c701b40b181cd0a7601b20b1c5af1c5e16ac195867e8143092c083406f833a160a036c1630d0602842db81cd0906074c037826f066e2acc0a68111069e0d541ba83930c7612dc52183ab0a8e0b4c24992b5039a055c2da8125082609640fe806d08fa479c193406d862a3a540368ff480df058c05085b5039a074c03792cb02ae0a1c2e6406f839a074c34183f7047e0cf42db806f0665074e26b84db0c5213341f182731f61058e050816303a609bc95a41d3849e058a03fc07f12ce08fc13784d682c702842d2816303a609bc26b83ab18c1074e1268163814216dc0e985b504b207f40b18393082609bc26b823b002e4bac0e481b101ba14c4237820d04ee0fc4201910d248e403c68f8c531da2349a13bcff321b6442c82182ad01ce021c993423b83fa08ea137c629074108ee1ba91a903ae48a41f580fd20c214c4923865b0f5645dc11d910b2276450c8518f1b0bfa34d211dc40304761eec68f423b85ae146210fd33116cd074e0b1834b068602841d681d3043e055c143421f8b6a087c2e6917c843f46a40eb82ff01fa087c9db8638843f134c22041d382c60ea41c980a10b6e074c11f84d7024215cc8bd84da83a70e7c8d49391056a0a1c13785b504960fac952814107e216fa0b1c1631b0227d41a74163814210441a9823f09ae058c0a38faa82c716dc125814120c1028610f82450142074c0b1823b01420eac0e6821f048a09642088fe10daa13bc26b421f8142074c13b821f02c7469c04180510036058c36a84d8843f028411d81d323ba0eac13b85b90752073412c82df0b92087c922923485bf0eac12c81cd0446136c55080170da909de12580a123ba07340a0833284770b7c05081d30476469c041801b02c63f3211dc0a123ba08ec18185b884771a0c1fb81d3272608ec1a7825902c600b400d82308477090406e82d30b7212cc7ef40a1a3ba38bc13b819f06d60bc405085b90af21944122827321b20e4c1cf833907564424156823b25aa1c4c17180ed26ba1bba171d0d922120ab47f8825901ce0b8c13c85271eea40c2050c393033e0e7c18181c9221203740508ff101da4d7482090bd250a1b7490782ab21e9028623791090d0217ec1cf80a121ea4f8c90740a181ce017c0cf83390116028415582eb21b21c44387838f0eee1aa484589a1037241040d690a085e30b7c78c85b884ef4cac8ee8e2f04ee38bc8d481d7081e03f429242778ca209cc16f839305e209dc87a42f1848a43641cf833905e24b54389945903ae03bc88492ed208117a629885ef0aaa1f7c8a145cf81063d0c59545bf9fe6442c0738f01221643dc37e90be8b1f188c251884a8b0b13541ef88488aff18cc11685728aef3cfc675456fa1660fec42443ed8ca60fb22a8cd390ae64e2229dc5af066514b685b853d1f2112c62588b108a3b175c746451998a631ca19bc651066d034e51480d501a614cc94a44f78a9a174c3cc44b1899241fc43044838c6e0c6418d8ab309ae3eac0a6447ba01a4144140905687f3295409689ac87db0c6c94b438d828e45ec26c438b87160e3495743d1a18a39fa1ddc64d074318cc31b88e0873b3e2c792437795663eaa1b3c54b1d3d0d6e5b8820518090d662bf8f2486570cac73f86991ba90d468648e82867b016411843379fc2044492c4335863247b2034d34d00d10c3e049808f05450c16053855e85df4a0c99d835085bf091432893db24aa058a16dc09324bd09ce0168319047e49620b6c00502d908ce34093e2841b083430c9074841b06e40de908c82db0b6c70182ef04f208ac0b6823309ee071428989b5138a08344ec423385de08cc13c816d0a261434645820d19f108ce0b6851317822f4c1828866841b4c043d487210f561c9431e8389267a0cda0b6d3010f5645dc3d4863d05de083416d816d061e09cc11982bb066a40aa119c2730456158c16f81c5046634847d2897b1cf10b7e79088cb09f2049409f8f9b13bd09ce11581c505bd05b616d820d26021ea4390916f0f621a7c3d5872505de09e41cf8273061e0d6464688f911ea05b419e8cfa86b3083416d82ef04e60c3c19a93010f52) (q (ReplayFast.packedGroup 6 0x3c405b80c30d060e7c7a2800b0582014c86982791e820a6414b90cb25ce00ea078c075001602bc7a2801702d6002c03a80cb05823f6c0748683073e014c869847300ca0a647a090ad051e0a5c07840cb80ea05ac00b81d680eb002c0d8905300ea032a078d0cb240e431a03ac00b0362414c03a907b02de436204ec0f1075d01d600581b10ee601d203fc065002e3d0c12a90d1215a0edc02386db0e8e167c90e852b079a080c09a4075801605ac07681b1011e3d1403f816680a7002c0b5805301da10c40ab84da80a7002c065815720a500f602981b10e1a026c8da400b801600f4868816b002e10647a18fda8017002c0b58f4502ce09bc4fa400b807a43440b580170016058438f801b20a601d486c81731fb610c40414075a05205ac005807502c2009c06f80e521a601940b5871f20a600fc946909303420584080802d01fa433c0dd8251218e0afc04e40fd82c2009c1d5873d0dc9002e01e90d10016414c0b580171e86032e0658fda80170fb403a803d21a240a40b5801700b63d0c08d80fd0122024c04a9093218e4354005819f03aa05341d5831327a5002e7ed803701ca126c229800b0d6a437495d900121a6183c966411b9fb600dc02d849b1e8a0f0c1e283c1077e3afc86a90d30c1e06648da40fd80b648ac1dd40fba28e139a03ac03d21a205ac00b8f43007a434407d8005205203947a28fdb04b200dc03a805d0aea1a9c3bb90d9083205cc8298eed093246d42698653033e4b0c15940fb82d6005c7a180ef9fb6010621390d8807b40a4072816b002e11ac01e8413082a108c8698fdb04aa020c12b90ad003e432c1408041092a1ae486e926d05621d3a01ed02908d6010c07780fb007a03f404a90d507720f6207ecfdb08d6010c06f93810e0a1a9c3bb85150ea900f60778fdb2052179401e40fb81de3f6c865902909de11ac35a875d0d960104146827904fa42b416590dc81df40a407e801f009e42b423580fb04ae432c02086bb0bd60a3486e849501dd03f6814816b002e020c07dc43701df436478690d281bf11dc23a90dd058a436a063c46b25a502ae26a874504de460a04ec08704e24c1c13c90dd013a0af49a0403d8d5e4c2200bc01701a2033c15a80fb2052432c063803d0d6a033c06882b5205203d47ed80fd21ae02aca0190d10322435201ec03d20a6033c06882b5205203d47ed84b70d364b94065c17321b100f601e90db25d6424c0de8017019e034415a9029010e03d47ed803701f6432c07e90d7007a436c23a84b710620abc15590cf2816431a01ec03d23f9031e13c828104fa42b486381ed04e100f607e90d70196434401e80f51fb64aa4352923124b61b6c86984e320f6031c24f90cf21264d1c26e403d81ea032c86880fd21ae3f6c06f90d3007a111206fc4e30831032e07e90d7019611dc239844d21b9032e86c80df002e032c7ed811b083205cc1a2849920a5032e00b862b0c6e032c02880ef09da0efc3e6879a8237037c7ed80c7802e12dc06880cf056a40a497286a524b603bc83d849f2126031c0e4839881df005c1a2811b02c2073c90c40df896e03f486b80d1019e032c86780ef205203d43d08fdb21960abc86c80df037606fc849907b09c6434c26f92e50d4a48c445b92cd076a467486a44df82e61376975905281bf3f6c01b8087096e037c77a401789c203d47ed90d909ba03f486b84df21a214640b5841902e63c3482990d309c6005a28cc52d0196034406787a1219603d47ed84b71d6e09e4140827d215a149c86344df8a5a032c06880cf0f42432c07a8fdb096e137c75b8279050209f485690c700ba146226fc52d0196034426e80cf0f4203d47ed90d901fa435c7a2816b083205cc82980170222139427184df0de6217429290d28a5b03f423690d68a4b432c856803b266a010226ec0fd21ae436c26e853f21b1137686d80ef205203d429284dd21a9149607a8fdb006e03f486b8475096e1c1407e90d701a211ac0c890d08a3315d40f5403b9fb600ec85644ef8d364c22270c0ef205113767ed803701fa435c23a9345096f03f486b90d9084e03d47ed448988ca102a23dc1eb218d113680090d28857066c84944119d6e010413c827d215a0b2e16590c6881746e486a440188b243521afc2610ba60d7c76086950c361f1c3d143f1838a020a1f1c5a30b6625642f783ee87771f3422643ad93821caa114c14904510e86731850f1c150e3e16081c701d90e2e0028c1086eb122406e4373982a144c61c42f388f60bca1acc01d25ed0d4e7058e131f22385a1a0ced901410bfe0a3857285d71324325874509ae0f7c20593cc844b089417542f185c64d52112c2f11b3a16ac1788d9d0b5e0d046d18da71b4a08946cf93010f5245bc3d8869f05fe34ec29681cd1b350bfe17f8da6866f08840c142ff99d208948af837d240208946cf85df1b410bc61128d9f1b4e33a4178831505fe368a18ac37d0ded0bfe6d38ce905e22f742d98da485e333a418582251b4e457c6cf88cd119234ec1788da50cb6493c85287ab0f6207f45b287250d3e0da417f8da31e321d0421542ff9f32175c2ff9173071642e2178c2ff0b66368c1788da085ff33a41128d9f06d22d94102930d0e3a1a243dd42f1844a367c6d3867d22be40e482d8d8685d700145fb42e383fa060a112c5a31b4a0894171859b1b39) (ReplayFast.packedGroup 6 0x1c425d841300e61a94918843921b2434423f80c280e314e486c800720a63f6c01c800b00e21aac2de845921a2109427e40978d2201ca02fcfdb012e42b400580170bf6185430390cb21ba039c158932d0d5a49b496b805f05cd025e2ba805d000e10e49b0874312cd004607790cb012e3f6c063801100ba002c2ba80b50d9a09e413e847a81df094c008c011012f001c82980f9020641ec063801702fa3d0a008c0111fb6002c4c0401181de3f6c003905301f2004486b80e5007e025c005801704fe1f2403886a50d4e48c43bb845321aa03c424688b721a503e686b846d21ae03940039053007e002c0c640e18836038486940c7a1ae4344063842121b1031e86b90d10016001c82987550d6a1acc072897f0022031a078c413002e0384307861515f503be7ed90ad0016488486540e1882612a406fc0070ee5030e8dc90d2817f001c82981050016116486880b788fe46044bf405fa05209e403c4043885e435c7ed90d9084e089201bd2a9273e0482003c043000e017c83d4007806e434c02190d121b2001c21090d70e8a13542658432800f4bac84990d9000e14e40058609093d00de02190d121b200dc00385390016105c26a8117016e41ec27e876524b6127c21540b78086017e3a28eec8087436401b800b0086434c02f90d704ba40a405b90d5017e00ec7ed40bf80be435c21d91a6816f017c22c90d680bf010c86990d9083611cc01b80070a72005c02f83c121aa08f481480e508ca464202fd0d300be02dc7ed90d9083603e205bd0d321b2106c034c43d0449017e26990d321b2106c0038539001613f43b29231259a43548ce8f608087016c86c8037000e14e4005801700863f6c218808302f641ec02f90d700d213f43b2925b022602da021c04321ae017e2169189090e016c00b92510b2a12f2021c0432052122400590d9084e4b9435785eb0d4e1ddc07080070a7212ac23b847121ba435404a841101be432a021c01708aa00de01b81b12051010620f90d8806f030c7ed8037008643440cf8007001606ac849804120f61264776805f21ae046c05a80bf08ca040205ac0ef21ad017e0e380e100be14e4005854108b2436c86c90d5007602d428490d305521f5c243860a8083002c0dc80410a82436c24f86d324724bc42848400808304240dc800b0082496c0a84041a1ae3f6c00586a500824b92061c04321a2001c00b81c71e8502ae86e82b12195010e003804301ca038486b8fdb009a071c7a94043a1b20f3c0cf8f45008641ec0618fdb02f602aa061c00700160d5c0c590d721aa12142a084991dda194c93f91588087001c021819f01e21d2c35b80c3013e434c234840a81e3002c8d2849f0356424a061d2cf08fe435c2a090da817f4b940708184807b48c492d83f300220542003c1250016030c86b90d901e200f483d8069017e3f6c074800713ee051409f8bfb157213f43b285bd24b61aac24f92e525fa1ba40d44007800e434c07d83bf0186435c05f8fdb01d24364078803d20f601a400580171e8a14fc86d849308124bac849849f234a1aac97292fd205242b404781b102c63c3c0eb40fb817e3f6c06190d7007a41ec00590d125521a9492d8118817f03c48d34069884e02fa01ec0f121b2030c86b8017007a108421390d11fb6134c0bd85ce807b436406190d701e2001c86991ad21b614fc00589f7027e05ec0348fdb007a12a2034d0d521b636a408f92d0807b436406190d7084e001c86980f10016138c86d853f02f227da003c0f121b2030c86b800b07d2106c07e84c9000e044429f90db234e00f42728fdb205201a401d90d101f64352003c0c321ae03c483d80bf0016001c8d28119893e4bac8494111a1b2030c86b841b01e2002c4fb84fd02f616f40038fda81fb436406190d708360894078d0d90186435c20980f101fa434408c90d300d204448144119801610dc7ed92a90d5e17ac08c81210815044607e90d101e2104c86c80c321ae002c08890d3086e3f6c95486ab0b7a13f408cc53f21b6124c297411181fa030c1f4844102fe06c499540fd8826436406190d707ba10f42178fdb21a603e607c8157205103e600580f881e343640058017099203c486980fd23961d147a183dd1fb6055c814803b0203117486a40fd818603c4869841321b2435c005801708aa40a403490d107ba10f47ed80f9800e00ec2de90d509fa14fc8ce90da80d31b6c021846b00d103c621787448187005c06190d101e21d2467290d321b2105c11b822481e3030c86880f121aa0ee40058017082603e409f84552052010c23483d90e7e179491886af25ca3f6c21a92cd21a503e60618745001614c450990da81e31214061927f09a9030e21c80c281974d4427f40c3802e4bcc86990d900b6002c7a2811909721f9c86a86130afa40a401d80bfa34e3f6a05bc49f212500ee20f869125c9002e00590d700763f6c86c841902e6414c77684990ca602dc06184c9017e1bb2061cf450016435c01d8fdb083243640b990531dda126432980b7002e05ac08880c3036603162a28541099202fc2738f1111ba0ca2061c1d501364fd205bc03b1fb643640b9905308323bb400590d7230e0a6a03ac0050142059a01dc00b21ae05ac01d9053087e03e2029c14d022e135201dc00b21ae05ac062844a801701d400580af02d6005c03a80cb03aa))))) (q (q (q (ReplayFast.packedGroup 6 0xdac341805f0b3615547fc40718f561c640348cf519aa2d0416e80470b3633ba034c2e32619019646285ab066e017c2cd93010f621a7c3d5878911ce15547bf85ff0a7a42c46dc8dbb275a2da202fc8e719ea2dc46e9859b04c231a46e6405981d611d41d640579576015c3738d4080af33b44738dc706fa015c5b582dd265246ac39b85d70f5a370498085a31b89015e6e3837d11ce09e402b8dc5000a45cc5fe85dd0ba6493c7ce86bd1f35015e6e3837d1b8600142d18bfd1b820c2c321924d0aa63a6c3e186c50a0a36aa02ac54b0bae1f043e187c522ee1b0c34f8f25060210542ff40538c8e175c1c19202809713241bb40118992060c3b984d5026e0042023c5d72171010e0fe8140808300c47e5403f8cf2148a01ec3e10f020164029403b92fa264c2ef898680731eac38c832708f900de5be85df16f5005e64c8c1080230f7c69e400f8c7e0fd42c3400b86fa45ca003c42f242d00060038001016e10bc86840078016003c0038782801700040058409079203c2005c00f21a2002c7ed8001090e435c2118224801f003c000800b000e1dcc021400f8016000400b848700be12f2005c00100e210c400b8051010605f483d800720a6040c03490d5001e435c238808d0016400412a825721ba42b486582b101d617f44a08099038206fc86390db219e124c3ad400f8002001c03887731ea9000600380010022003c0be8126801f3f6c007800720a600e403490d521a6002c03b401180d243548698037259a1d2c2de80110a72002c27e90d8806f000420980ef0c1d004601b819f002240a40d681b521ae00047a2803b01d203ac7ed90cb256602747c9403b8002002c003905300d2435486992cd26921abc93a8fdb02fa00dc0cf8011205206b4849810521ae023403f40378002434c03490d5000e414c005803b21ae00dc8cc8fdb0c1e00e40748096806f00ec86b800121a601a486a8539006e0b0481480e508ca4d2c20980ee806f00ec86b806921aa434c23c8fdb0c1e00da01dc00121a601a486a800b007e14e486c803b007a05f47ed841f27664b3201ec0070ee6059a01dcf450076037c01e403b807e150486d90d90002434c03490d50016005c0be8fdb0076107c8148055019500fe000806921aa434c005801723323f6c86c803b083e40a4966874b0b7a13fc02a8140807b09bc078403780d243540039053001600e4074803700e6434435785eb095611949f5902880030004003905320f6040c03490d521a60ef423c8065011a010436993750eee3cb4228803d21b614248499229033e06b4814803f013e038c051852b219609e40ef825f219a431a022c4970bf100f6869806921aa41ec000804700821b4c9ba8f2d259a00f412a90ad008a141c849404580ca01a486a808d000e414c08183bd008a14ac20980170096015c0f880bf21ad015e0039053008a48743bb800b033e06b4098902903fe028a025d1f32452006c1f8404180d24354869907b00020ef423c803d000e414c0818065011a002c0a987d9093e4d1c19c90db2126433c12a90ad008a010422887590af6078c1c890c68083005c04886b100d20102023c00720a6040c03490d5077a11e400580170e8e1d2c9ba91a508a2054c3ec849f268e0ce486d9093219e02443588041872220b201ed07b21a601a486a800720a6002c7ed8039008200f496640419fb6003e02090d28003001c829907b00d2435486984790016000486884692052003c7ed8839008e1d8401ec74b26924694357883b250d003e0039053020601a486a84790016012c16084ad033e424c86c81b9082e25fc01e86c8800341ec00090d721a6005c02b902900f23f6c21d80ab21b6070400780e3016902ae2a08ce4801f01e47ed843b000e414c081806921aa11e4032808d0016005c943894124ee095c05590cb097a003c24590dc80f301a486a800b0076436202bd07b0002435c03490d521a611e4003905300163d1412e81ad212606e402b90cb00f23f6c01c80e721b2107c039803d0d4901e612e81b508760e3c30984b880af09740da80570c2e0ebc308918f09721e7c21d81808003001c829810300d2435486983bd00ca0234005801708ca118481490d100ae4fac03c84ad033e424c0dc80c301d6432c145829321b2431c856800103c61d32061c1b9000e414c08190d300d2435406186d324ee48e413b81930552142486d82b5092e437415882b721960a2c86340c38372001c829800b250d02fe20d90d88157185430380aa816f001c8ef4071800e136a034d1b9018e40a4038804b002e491407c90db21b2434c038800720a6030c84981050016067c05b90d101be116486b80e100d101c607c90db0186424c063902921b2110c7ed807101e6039c86b90cb23721d9c869841f0196067c05f40cb801609740a090d1019611fa07cd02f01e3001c26b40c3818e40a400b80c3033e066c00d9244818703c486b90d901f2436c247819121a2001c829800b241241ec081897f0d9248c496780c281f3031c81481ad018e40a422180f121ae0b04079cfdb01d201c2078c0c7205206b407940ef800e005c0be80830036014492e40c7800e031c22c84da818f001c82981a7002102d612b90ca80e3436486a800720a63f6c01c800b00e2435c21380730d5616f429f800b09f901c600390531fb600e40058017090a) (ReplayFast.packedGroup 6 0x23e99090b30926057402280930006194c26480ff07f6052c161928109ae055c91b40458126000c32984c9008a05743a2808f01fe1dcc02d83350add023e02280930e864d8443040458126000c32984c9019e011402dc029011e07ec4748638808b016c04a874507ba13243848773027200cc11f8044814b10bc276404580b602543a284c90e120f7402283bb265e4ad412c40958ee6132426a8ab3012901163b9804500b6000c06780931db207ec34693b7009607d43a2843d05ee0962022c0cf0d1a016c32981f90992199405e84d709aa2acc84e802b004602941c980dd07fa139c02280ad0011033e2d2805b80b61dca04fc65304363b6202dc09f00b6024c26480030cca031649289d6813f024c02d802d0b9216e202dc1f90126000c329874500b603cc0869196812b001401540938b624c7400184c90126155c76c855903f2172c11080bd1b19024e758862d045a166c588810d005f03d4041402d80ae000c32984c9005a057429180d306aa198c0f98860805b00b43318522805b000c32987450de63b643b984c9156607e4002802b0272015c1638523005e43f433481ef03ee07d41dd932f053d00ae016814c80074c7418d8319062618c432981f90992033c015803301261dcc3a2886120ee120c09292eb02ae469c9ca8387077e148c062819f1d5213b4273826b068e0d1406c85b906924c1c162829d000607f40f3891f244d024e18c802b0126218461280cf0a46024c04a85c9063200ac43081d90096495c2e5809f0bea16e418c831b006610140858348813f0c64049802b10c2495c2994095812600ac31881f9019e45fc49681db27e61e842bb409385ee18c40fc80cf0c6a194c26483b3069a464a015c1f90126027c07b8fbb03f2027c06a80f71dbe12fc756802b0626132407883e709b2049404a808f05ee0b6c48681fd1222240448f884681e3035426487450a6610bc48d409f805618c40fc80cf0ee61d141e7866f1e3a17247e580f90a3616dc2d2893501e2027a07cc29b1ed103c648a8f7f1f32174c4bc40cf863207e42648669019e1dcc3a286830a86246c49883bf0e1a1f343838253061d033e33481f9019e1f3418783b101ed033e33483190c6207e40158861019e0ebc07887ef27e615da078c4c909ae19a431880cf075e194c0fc84c903620a8c7ac80db01e214cc9cb40f1899209b2067c3190056218433481f903b203c40d880ce81e30c64015886103b219a40fc90e3095a033e0ee93d1019e03c207bcd85275d03ce07680f7010500be87e8032805b00b40af8653085e1342016c02d000a156c2cd92e0805b00b4013802f1091000e8789115220a40f4001909e81e34fcc15140ef89b6135477b82fe81cb193c26740e389b601444b340e1830e3f5205fcee11e49015e002805701c21fd402b80be81c316dc07080571816158c0b5867d0cc218a407740e180ae19f429185af183902fe0e88c0a80af03942d980bf00ae19f429185af1c6d02fe1e7805701c2477407185b3017e3d4459c40bf80ae038c8ee85b3017e152c2b183cf01c203c40fe85690efa1a4c1928c5c81e30bdc33e83690b6e198431485a323ba1d0c13487d481c70c2405f854b079e0384789832280af02fc07080e5079e038c02b81e91e49015e33e852300ae16bc1978e1b039a144456d4057817e03c47c887c50d3e175c2fd867d0a4616dc2d7805710aa377a071c0f101ca0f3c05f80f301f208ec07185c681f319f429191dd0b5e327a079c5af01e203941e780bf0cfa148c8ee8c9f0476171c29e8c9c81e316dc33e852301e238c433e85230bf603c40798225094e287c27a867e81e7071482480f183a219f43308629063e16bc077c1cd1541039633e8f62817f02fc2d1839a817f074433e86610c52073405f831f0b6e16bc55040bf800a168c07285af017e104c33e86610c5207340e88aa081d3001460f40e58b6e2ffa071c51b09361dea070c1250cfa090a01cc0390cbd031e0028c2a8093031c024850f0bc6378c07083cf193218f46f440e189b6446c0928c0719ee3e6c6f440c78092143c2f180c701c2071c22f40e18092143c2f180e1030608bc3c081fd024a301c19386930f6a4c046f440e18092032e2878dde8093032c06385e327da196c3d591770f52387c15d8c991d7a0c1c11c865b0f5645dc75e8049079e1ea415d854d0f1230646ed891726624af418684670255032e06385e3038e386c9f6865b0f561c640c1822f03fa032c3c08125064e3062065c183096a08541138d930fb9031e1bf80c7019603845108e190a1e0f2a070d0a9212a37f409e83cf193237e206fc89d2161032e289850d1bb5031e1bf86571c5e15c417a813f09b6031c2798224818f18f41e78c991bf2060c11780c383fa302c92790b0817f001460540b789924f3205ad30d216102ae75e8c1081473b6c114409f874205a4792877522de0d4c2878e6d047639c204ed3530e6a397a009c64d0cae16dc2d780130cc6198204cc6411041025e1f187a6812301547be407f8b66239a02cd3010ba640643d8851522e63dfc15785170d3e01642ff40778b5a1d1403b82ea80f30dc4182404f809e04ea03bc3e11b1d01ce33184b080e3036402fc5af00ca23f403885ab066e017a038c8fd00e2060c0fe924f127501c62d5833700e6166c2d588e700e20b5a039c33711ce)) (q (ReplayFast.packedGroup 6 0x6bc84b405d800a1eac02e806b18221eac39280759ed6227a035c00d011631a42cd878c80bb1c940028f7110b1010600680410f564c044614051801a02340458f2b260101063928005107a3dac443400d801a144428b88f0801b00340288803008219ec00685230fed014600685150a1a1ff2017c00510c90076044808b11460d8c45d400d801a2534017800d801a0072025c04b12c100767bb801c8097144c489400d81120234045804b06e201347d3800d051e01140d69098801b00341ed80458cf60142006c00d128e0dc40d5891c801b003404480872372011480e81cb2676405402e8869228e408481186df2035017633d8fc280a3508c7e1404d811a021c0458f15009a3b340228ed6809b48fc78a404b810e022c0258f15260a250a025c04b000a16dc026883d1086205c42280510b66217a028c0870116128c14182dd0f26180a026c2c700a220947d3804d1116221c02e870b08ae1b0439c8e5f11461e74343859d11324c443c6405d810e022c48488990506016e2d588a280a3014416f877280a32094448804d8112021c0458f6b1b9e1ca41028457009a0a0c2d788b4809b16cc2d789688097015c02040459ede47ca020c94d005f143c487401f8ea63daa00ec9330a1e23e200dc005043e00148528c0a80334a9c26d400982d6015c2d585b50b42002400c801b003a0dac78c810d060608cc00f84db0446248404f401f82d6035a00ec16b00ae16d42d080090032006c0b5855d01ad006e02b935702d6002400c8fc1021a1dcc03a40198b4216d42d580190346006c1d4801d039a16ac2da81a300360ea408683032596184c2e4801f059a096200fc2230a16398200ec3030d020d643ea928300560cf200dc5a10b6a16ac1818f191fae0dac1ac9395067a096412380db1ee63f2c1334019821a16842da83030d02006c9c9917d0032156c050401980324ffa00dc10d0b56006c96585c9067a00a40f781ed0681006e181825906860d2c1d4810d0b4216d42d58613047e043400d84d3099202849d480a8803718e410e84d4801309542da816b01da4a1407a8083003a09d47a191a700ae16ac00481a3049e0c0c00d8141003e00bc5928b7f174e0fe41eb905c805f209c179812d188d007e5858a5526c62a7200dc06b01dd00262da824f04aa16842d5802f003a006c00f8051009a01ec2b0804b0012181c24880ed00a2243402283a901da0144486855f0081002618180091e324e4c78284b30b1500260358303001202841d4805b068a3b6202dc65301b603b403586d500b613b41e3890d036e010202dd18506ea13c2025c2550b6a03b49428303005e007413a807b00d6093c025805b0726037202dc0b1069d012e18185b50b4200bc028801f01da095434086070c0a3ef448685f9008b3c641b5804182821b5a01dc0df181500c63b980270006132424c8745005a41b49ea803100061dcc24c8745004e00b401184e903e2469c135895a806316e400181f9041a17c2016c3bf1f95008e26484d70082009c8e691a70076000c0118015072e111c7f39119005a4ee451b8a3b147a2744213856a805b0e5c223849905f5008e02084c909aa009c01181490076000c016803107be193c2dc402d899207e4016838d0272000c9b5803309aa009c0878742808307e401391a700460524092803b000608cc00a8041072e111c88c8fe7084e184c88b40419a9237646428f971805008e8e68027000613247678625279a1a84011879b0e3e4a9c27582c30d620a5201dd1cd00061324325877300ae4f3401d839724e100ee3a291cd0ee6000c325805723aa009c291867b21fa01042cb8076805b06ac3b9402b8b920bf42bb40278006009c7bc803b000616dc015802d02da0cca01dc5b7000600ac016816d00763802016c02d0e8a0f844d5803b839a00ae0fc802b007617c42db80030e8a14e420980150b523a542f784fb0eca48c484e9137259a10bc897403b8006005401685b7000a1d141e7800307420dcc792877d0ee61a4c092889d16f2317a016c5b70e8a0f840028003099239d4539802d0a262f5465b830924a62eb2016cc8f24a623da013c745004e0f74264875f005a00a401d8145102100ee01d8773239a13243af91b48077473401384c9014a05043258332805b4734013814107ba0f841e7800309921dcc55b93e5026e3ae418e80ff0076016a013c003005600b401384c90ebe01148d08d08808b4734022815b026e48a40914045800600ac016802707ba2142013c3dd07c20f3c2648029004e3ae407f80450076261400a40458992011201dc64b007624444b6894f02ea261a022c14b000a0c72016d1cd000601142e0802c808b011400185c1072e07442994045885e13a40ad83dd00063ae4428402d8f364d3c11e875b053900ae00186650e8a4274011839700564734040909d00464d3c29a402b80061d1484e8023072e170426484d703a617e41f740038992024c022808f005a1d1402e83dd0006135c22e80230b4a0014108802b0096405c2c44003805a000c04980450e8a194c26485a5042500b60478045012600b405680bd018a033c11985b8819f4d7408640c5808a024c264903b0ca6000c047804f234202b41098ed903f61f7205ec0ad000a1572027c04f021902b604984c900060314022809584aa0432047c0932166023c588840513ad) (q (ReplayFast.packedGroup 6 0x309a03dce1b0b4e3882038c22b13550196210800c80a7014c2ef85d11d21017e74285bb1d0d014e28e8e8a801b003402988ea801b168c006405391de0194029805f001a001458c85b311ce025c5f082d30ded019600685b300ca01c447380c90f8245dc38c889d024a003426d85af079e3c9406c407180a62d0449d807f11ce175c2bc88db06e2017c006807b1f4d0196032807f11cd0196029800d00ca2cb49e5805300ca0c545a040658bae17ec2bc805f00ca01c41b8866f00f717bc7c3407194ea224c0064065801a19f433d88db062a234a029c06500fe239c029800d00e23a8c10283070616313c326844880cb001403f88e70bae014c321800d177e2f4403291dd17c1019616e8efc80a7014c03d80d9000a00348ca806480ff16cc0064053801a014c03f407b8b5e0032032c05717c1017e00686690a46089201ac0eb0069003647e8005001a0364118805f1822020c3d5917712ba0f3c3a2822480bf23f400680d90266017c47e800d01b2019431e82312662020c3d591770f522db44ae854d079e4af403d406581b21e440fe814101b200143c8835b00bf008c112400d91fa019402f85ab11ce001441f8c110102297c0068c04810307340028337163230442d588e717c20b7480c8c0480cb020403280d8810323f411880051106222404088e70b4203344bd88da810323f404187b10d3e158c00d808100060892040c08116d21a8c5b1408d9d1e30ac6998bb506cd022e021930c81131dcc1524061816a302a023c0e9008e38cc5c3820500c2358c0448e3d05ba38fc43f8d0a811316cc0238e33170e0e840029331183d011e2d7804680c3015c07483a118f238a40e89247039a342c50b8049253e2b72023c3a1000a307c1788ca101061eac38c8047261a342a023c1fd020d003e2eb854b0672020c0078f99008e403c8b987b1049a1a2c34f92d5060242dc23980eb00c1021e31b830720cd021616e90191821020e04180490cbd020e3a283cf0ee60494001865b0c3a186c9808083010a2ea42b2877d0d2600140018323164d021698080830022001490f93311279020e9808eb10022020c2878d968107197c98084f90a22143c56a91cd141d020606c801b16e101ee5a0800519e6036467a90a517a1013e318804f1e65016602e8eaa801b003402c4077801a1bc2031c00d00c501d6006819680e70034916406b801a098a030c00d05d90176006852a80b700341ff4051839a0502026c57f0b0a135a025c5a3185101066168b9526623962019ca910a2e33e2017cae70a2e37b2010cc090a2e2992008c0211ce200442db8db4804300bc0108b9900664cc472e4033802236d41f0844b05c600446da83270d261ed432d863f0b323992010c04b002236d43c8802727e2196c3d5878922ee1ea4104827912a237dc73580491a220aec1ea846706160302008c011009a39c2003c007081900460108e6f274a008473780110cbe1eac8bb85ab1cba4c446fb40218042010419c8005186201442cd80331cb90146008865f0f621a7c0288d7700b62e648b484a31bed016e19b85fb0cae104c2dc4041800a30c432b8cb500824d541718e5c80a300840e88e0280970cdc72e402180960134738800500224fb432e87ab0e3230c40108e5d030607f49868d1c804300340028c3114560144094812f009a39c400893ed0cba1eac8bb89511bee1e4498883d7244a0f4c1018e650af616843c78e6f094600847ae8289056212042f64051809a39c4002801127da19743d5917718623cf48f481fd0c3e060c72e89271bed013671282c71caa015c6bb85b31cde129c16782dd1732008c824404ba0fa3952008c04b1cba004451584f9009900460258e5d002201362d78e708023012c72e895500223892025c04b145613e427a8e711caa0b1c712404b809a012c65a404d92aa389419a886080970ce402080051862168c732854b00963c941e784d509b6131409281a4809739943ba877d0d261eca020c2311ce100ce65a80331ce24cc45cc80031c4900ce2098955112601cc712402f800a30c200fc00500ed00760928188801b0034482850f12890036006801d0a421e2c360895d079e1eb432f874500910076006802f003a0224045898926021eac3928363113d0076006801d0f161eb400f401d80661e3400e80510b3625c200ec00d005e00cc3c68089011600742ca897126021eac392836311310076006802f073e263c98087ab0e4a0072019c08d0116154c2e2402f801a00cc00fc65b001a18f4017801f001a18f4456401f801a18f400f8af5125d00ce01980410f56001403a89370a1e23fa020c05b000a1eac3928f6b0b5630aa019c04100661eac02e804b001a05b44b2800d066e0172025c369001a05b43c4808d0116170c4b8804d0d06012a026c04d1e39017602e88190f561c940458837262e207202ec061000a0172030c7ab0d7e022c043828503fa1c947b5800d02da060c44c405d801a05b43d586bf010e022c42c806103060032019c00d0f561e2402e852100664cc41c540338f56010402e872500d61eac8bb805d006601d63c485210e4a01d203bc00300d901d603a8c10806701340428089011a021c4a9868d2706085c0fe87bb0ace1e342a48033213e06bc81e40338ca20454174803280d7158c0448087011620747b5881712a61a349c181eb205a) (ReplayFast.packedGroup 6 0x12e1c1801101321c9c3e1929306c1011e0e280950cca0dac17b829f26760a9c0538663021a03cc1d985b5059209941f780bb0bdd01161c0827926622f941b78149031101065d58bb11746003c5d94039808200842ba8045008207f400284db0e8a04940248038808b00540228005039a302a022c02105e200540e682f88083060c010403d8a1e0042017cb7b2662303a010c015005e00840b6800d007a13e40448235139500f6010816d007a3d2c09280110ee6032a01ec16d19bd00be0e2802102da05040fe93551d49008604d816d1d690046017805700423574010802f0b6635cc0228d6f00fe00341638d6b094e16bc0088d6d26de171a019c3df07ca1f32010c005004200bc01985af184d00ce0028021005e012c010802f0b6630b400880330122024a019c02106fa2f5a010c02f0082004402383830c8a0c2401e802100664eec33d91cb098a013433b854d1bf9013601091cd005e168c2014033808200440238645061200f4010854b239600cc84a4047805e16cc01e8047004247347104047807a0134020802f1452004401091cd212a0f3c2d18d89008e171c29e8e18809b00f401091cd1935011e436823a8083008401e91cd00aa326c008803d0042473401781c700824c0c19785a70c450106010803d239a0104197930280830e0c01785ad001a4e6c2cb93d7073500f601785a30082011c008820511aa013401e8d18809b010404e8047808209e4008802f009a0e0c7cb8875024a1ccc3b9916f008e3df403d404d80aa0104008802f015a32b42eb8066808301340108023008242ac70c404d8082004418f802f10522e3402691b32606004c599404d80221dcc092919f168d01060268041171e00bc0088045172200f45ca80930bae152c3cc8b74808b168c0174041809a0104022807f8b6e00ba022c00d008a00bc2d9800d002201fc1c18cb1191613dc657407f801a01fc7108011005e02442d18d8880ff0b1c01740458022395c6558ded0c8a0e0c02285c91cb2174c2f04045805e00841b8839f1f4e01141064055808239cc026c5af005d0106514802e807b16cc017c011005e013400a80410bf600f4047803d005e020c3d58719009a015498681fd03062f746b64055807a001403f8040807b001402a802f01061eac8bb80410102025c01e8c08812f015401780830f5645dc4ae83cf0a9a1ea431e92bc8103015401780830f5645dc0208cf9007b489401e405580aa00bc5ee8d1680fb2f748584055809a35c2020c02f00820cdc02a807d000a309a03ec02f002218f40268055002a020c3d8869f0f561e2403e8005185a3ca4604407d871601560208279005e013400a80830f561e2438c91770f52004431e80551ae625247338e590f2215344ae8209079e37cc3108bdd07aa119c060858c80ab015468b804d005e004402a8cdb20320b846898041005e004480c863d009a005404187a922de1e8c3d8869f22b6430c0e1847504f21eac3c4879104063ca49da88ed1231015601780110c7a013400a80830f621a7c3d5878917ba35b46b88f291a9d0106017804d0082020402a807d16b62e4c00885d300162d1a03ec02f009a4cc46b6807d1cad015604b8011008200bc026801501061eac38c8081261a345c80c802f009a005404187ab0e320204986831f00822d1c16e8054812f0b8c0174081808200bc026800517ce304458f807d85ba40640084041808200146164041805e0c7c02082e3009a00bc00a80830f561c649868d1880ab01345f3930d19b501360268055004201f40e68e4a80fb01348408055804207340028c0b216200bc0b6804d005e020c3d591770f52004431e8dfd013e1cb200fc1c5003d01360178011000a01340618182809b0734010403d8b6a0032017c021007a00ba019c4c5079e147a017c005185e346c1858df50a2600cc72d8021033e2e5c102801106421c5c8b78721258e01340178cb2809b19141c491d325ea19d40ca833e805f01540088e01001a00840e38005185e00cc72d8b97040a346c4a7804d079e16d43a284d51cda18bc036802e809b00146178033009a396a02acdf50066396c1eb8005185e01365cb82051e9a346a019c033004200f60118e22806700845cb85ab1cda346c0088e69000a30bc185835f06fa35d40e68e00805f30bc6ba82dd10fd00860178333010228a40108a7b0a2e322a010c08100420284008803307061c6a019cb79024a0292017c22b000a11f4040853900fa00bc573818303fa196c3d58719064e04943b98ad6805f338401981410432145c0178a0311e60132019c5ab006600f404187b50d2e025c28b827b1cbe353a01ec2f11df500be002816b00aa00340548141007a00ba058c2051fd902b665585a7196102a6199809300ab015419980a9065a04b4040853900fa13e40218f3c815302a402a8aef000a29942cd813315cd02a656b80810a720154577807d000a13e432e87ab0e322994209816b0ee6156c0928b7914f5015604082c700aa2b5a052c67b04850156050808100aa19ec2918a290022394c64d40a180662a8a02ac0551452020202ac5b3000a2f140198be7185a16bc2d18c271852004402a8290813f153499b40978a2e37ca049c5b70019023e68c85ab1a2500ce0108057066600440a081fd249e00ca010c005004102065369398805f08ac017407f8b56)))) (q (q (ReplayFast.packedGroup 6 0x2c626401780162c9200ace0f0017002c172801501061eac38c800b000a11f4034820e801f014c02f400b801616ac00a400b8022002c0078939002e00e419b850f003622c4485801f1045003e00880150042060c11382150ae607f419b80170072020c3d58719000a143c2a8801d004a19440148069001e34047ca8d048053006c0028c2b17c62c6c0428c16804b009431c401d830607f419b80170072020c3d587190036001401980870e8a30ac608801d17c500960fe80390036013a010c183066e001497181e4803b00e404187b10d3e166c0bb80830f561c64002800e802f16c400ac0110036005404187a922de1eac392800b000a143c6a98cfd181a005c703401b804200a400d802506d6020c3d58719000a007401d40258022006c1cf904a803700bc0068029039a020c3d58719067200841cf8005028202bc0fe929103a2006c27c904121ea095412582531fe20004818910901ce00940b24029807200a4017c5b1039a01c2014c0390b62002c7394021804200e419b802700520734017800b125500be0058e268053002c19b89aa804300840e280430042074404187ab0e3200140304021866e000c002800b009200840fe80291136216c92789728053000c0028f8300d900861b482f7000a0b6c03686650c4a18c414f827305dd007e04187b50d2e397a00dc529261a1fd2005c03d0016158c00d816d01061eac8bb871900422bc40238029003e07f42b68ebd1c1202ac1e789070ca2021c017401f85ee011c16d801e805300a4010801b02da020c3d591770016132c26682f7006e0b6c03c8572806f07f44288ebd120d00a6014801b00160084023816d0ac6007a010c14103fa1e44002814103fa006c0b680830f5645dc055401b845608c404187ab22ee006c31b8307062600842318c108043020c3d5871924e5006e00d80830f561e2400585630cae00c401080491bc6174c01b8f068037006c04187ab22ee3af40fe814f182e020c3d5917712ba0f3c68280830f561c6446b402f848218e2010c021001608ac011802f1a9a00d60238232805f002c11580210ac6242c6ac816d008e007a010c02f00423412017c021005e38542d0897b1c1900be0108005182d00861cf93010f521eac8bb85630cae002c01880211bc615344ae8ebd079e07f40a080a3216218f495e8c0a80434c043da8697004243946804021a6021ea48b787ab0e4a1c648bb800b12ba3af41e781fd0282028c0108ea90b42004431784d91f2a049467f889d181d008668180171855006e6808d5717ba3842007ccff261a303a005c00b02da003c002801b05aa001404187ab0e320734608808b1699006e002800f001605b404187ab26a63042007c00b02da020c3d591771d7a07f4346800f0012008400d8141038a269a010c00b02da020c3d591771d7a07f4028400f801600840b680830f5645dc3d48005001e30ac5db863d005e15344ae83cf257a2d3a017c0211762003e010800f176600bc5a6400f801600840b680830f621a7c01a85ff001e1eac38c917712ba174c1e78b53113a04943c18b8a806b003c005816d0042020c3d5871922ee00d444e8125005e101c5d9402f801e002c0b680830f561c6498682090042227439291770f520ce42b1863d008a012c01780408097020c3d587890ba6478c01bd2150a02004201ac00b02da008404187ab0f1245dc1cf8b53169a3af49da9373203100be122800102ca179c3ab810500e9003e005816d000a0084593800f164609140008b15182205b404187b10d3e1eac3c48339073e456c9da803520310086005816d01061eac3c4872522ee4d4c010802f000a3044055895d0ba617542e882070402218c622824500022f7c779895f04c21bd423383b926ea01742278311031e0d92017c00b02da020c3d59353018d0086005816d01061eac9a980c7001600140b680830f621a7c30085ff01d61eac9a9878922ee0e7c60880ab12ee4c4a00bc9571e5e140c008400b802e002c0174017a662005c01e8b56802f002c017802101061ed434b800b006e2edc261800b0042020c3d587b50d2e00dc5a9805b002e08ac38c889d00960ce48bb804d0f2208241018835176e015402c87b10d3e01cc03385ff093a2e02033c00b176e17645d782450001016e1bd83a280ab0b641bc404d824a153c8ef8564809704a40e389ae808b153c39d92be806f008404187b50d2e0e9c005802101061ea48b78bdd169e003c5a582450c7a0ce417082d9008a47ac33983850bb600da022c02101061ed434b83a3001600840418bdd169e0b64170800f169609143d8869f06720e1433885ff08ea00de02d8000804300843df86e2804318f43208b3c802f01f45d0400b8b42005c0058010802f00849a980168017143c0228b81168600dc00540218ac61eac04185b50041011600b9331167e16844bd8b5e802f001490f804b008a16d431e800d07ae005a022cbdd17a500be1158005243e00bc0418c2b0f621a7c0078045001a013402580830f6a1a5c1be90df007a2c6a026cb15179e22045e940458096011401e8bd2809700f45f1404581061ed434b837d21be1694591402f90f630ac026863d005e2c4c5dd8331177900be31e8c2b005e2c5412d8bce805f012c58b802f008901365ef8bf322ea2f32017c0110a1e158c01091d50e8a3e941e78ee9005d) (q (ReplayFast.packedGroup 5 0x1a00ec5b70011006e2d78008802f015c00440159fce446403680672226485c888400f8b460022005c5b30013000c008850f0065000e0078023000600b40108745000a088a001c005001e008400b8009000601cc0234003801e00ec016800f00621dcc001800f0e8a00b400480170936002c01084c906ba0e5c2dc90b52232193c025805f279a3f9c12b900122010026007803b003a01cc0078005005a0074004801700160084001801b001e0024016800b000600f401c8037061220ac00a401b8056006c00f401d8006003c02c802106ba0e5c3b9871f0081006e01a802b181603840124017800a003c0218027001e00b400580030e8a01cc018921b003a006c0178029002e0e5c1d29037216a1854025401d801e00b43a283cf0ee6049401089d70016000c02491cd01ca007405f804e804f003c01f80590042000c013877302720584022402380460122026c173227100b63b9800f005a0122020d1a705f500b600780210b56010402384b9239a01640168045a11244e40b891a71fdd0106039800f0b56000c2cd8316807f4734013402d80061262013c00f009100862da8027001e000c2648773024a00b4758800b0b4a013c039800506ba016c02e8020805b1694758800509924ae4007800b009e1dcc0928027000601540268053073a02c4028400f8ee616bc32580030b6e003c05b802d0e89003e00185af0c96148c3a281430b6e198c00292de8007000c2d7800f007e051c024403f801e000c1f28782801f132426b800f02720122007c003001e1d141ef8041007e131a020c157234e117422d403f808a010201dd1cd0091003e7588003800a1dcc03a874500f2000c01f85b70b4617bc0079141097200b489e800d225d000e01d854b0a9a1dcc03a8745079e049400185a318223d445d5403b8ee61d141e7812500f215943be8693007501e6163807580061dcc00581250e8a0f3c008850f00723d4401b402980520e0c01740218042006a00ec01d06450086058802080e7073402b8048801b106c0064071883a0032036c41f001901a6211800c80cf10940064061882e003202fc4270019017695c839c806b0f5c006401d86160c2400e402b89420032004c5b501360da417e86810b9200d41fb800900b2073c0ac802a8017002c0b4405b8016023202cc00b14190156005837280a7002c1e8405180160a1a027c00b0741013600583508097002c5da404980160cca023c00b0655011600590ea8087002c70040418016244201ec00b192d00e60058b7e806f002c60a40338016379a017c00b17e100a60058bca804b002c5cf402180162ee200fc00b197900760058c5e8037) (ReplayFast.packedGroup 4 0x26032805f001a3fa41508fea800b000c01b80050a6e00b2002c005002600ac0044013802e00dc007801d081e006407a80128033005c009836d0031004e0188012806f0074005820a806b03ac03b4033a226003488c40138066004c02f800d1fed00ce7fd914900da4552009cffd00e2452a004c0130011005e00b90348063005c214402f802e076a016d3e9001100ae00b90fc8053005c7c9402794520022012c01724ad008e00b8396803f00242db80090b46001c0049139004644a403680611fde448c12b9107004a16bc12782551a5a000485d9131003e009c88b82d1059244f4879877f0b02401a00fc017227201b47f78023003e0ce40be83950b21007e89c806d1fde095c88380010046093437c91a5003e05f40bf908902a6418a013c3bd02fa05fc844806320c50096004913900da3fbc2d98257207e441c12a90bb049e00040f0819d1de217bc89e4023801244e40078021225201b40308fef224603b41b68257207e16cc1278255094a441c00090bb049244f2010c00f000d007e00f801d0042011483240218006007c7f78eed009a418a00fc009003e0ce40b585b726ba03b41278257217640fc000806f220d007e00480f502d6007c16385b702ce4a9c8448e9d20c5007e00b80091f26422489c816f20c616dc02240078006))) (q (ReplayFast.packedGroup 3 0x17c0078007000a0ce42e08009210a3fac12792da802300740078007000a002c00f84af090a00448968501224d004e00e800f000e44aa004c0030239001600e800b0416004c002816b003a003c00f800902fa09541278001002e42f484581e102aa008c88c4017803e0074006800f0012093c000800502fe05f40b5800b002e0fac2f98019006643bc84280b320bd005e00e800d001e0024127800104ae00140bf817d002605ac011800700660ae400b4019803a008200bc033210a44bc82f9103067606fc23b80348027001400e800f0016009c260801f001200a40bf824f017100260048ff100d201c489282a12255) (q (ReplayFast.packedGroup 2 0x7c003824f00521b52003c00d00e23fc2001c003000a007400785c1000e00c400a4007800a007406a801b234e038c3a184da8003002400e80130022017c032800f000e001423780d1223e3fac1b691a704ae093c0b5817d20be135c88180010daa421408180eb055a170403581bf2225002600e80130022) (ReplayFast.packedGroup 0 0x1000a00740058003004e009401791cb0972)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37520 : (runProg 6 (evenMask 217) (s37520,get4 s37520 0) p37520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h64 h79 h80 h84 h92 h93 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s37520 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4093,(R Z6859 u108 108),(R u1 Z3 1)⟩,⟨Z871,(R (R Z4850 u43 43) u102 102),Z871,Z871⟩,⟨Z1799,Z5360,Z1799,Z1799⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5736 u102 102),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u84 Z187 84),Z4360,Z7242,(R u84 Z187 84)⟩,⟨Z1088,Z4961,Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z5450 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3305 126),(R Z5851 u127 127),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z387,(R Z4532 u102 102),(R (R Z7688 u28 28) u92 92),Z387⟩,⟨(R u84 Z1225 84),(R Z5046 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2297 46),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3521,(R (R Z6196 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4707 u127 127),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1559,(R (R Z5267 u102 102) u127 127),Z1559,Z1559⟩,⟨Z2632,(R Z5646 u127 127),Z2632,Z2632⟩,⟨Z3786,(R (R Z6552 u28 28) u92 92),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4211 u102 102),(R Z6928 u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z903 84),(R Z4876 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1829,(R Z5387 u43 43),Z1829,Z1829⟩,⟨(R u57 Z2947 57),(R (R Z5793 u43 43) u109 109),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z270,(R (R Z4408 u93 93) u117 117),(R (R (R Z7358 u28 28) u92 92) u108 108),Z270⟩,⟨Z1125,Z4979,Z1125,Z1125⟩,⟨Z2041,(R Z5476 u43 43),Z2041,Z2041⟩,⟨Z3337,(R (R Z5870 u117 117) u127 127),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),(R Z4598 u43 43),(R (R Z7742 u28 28) u92 92),(R u65 Z431 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5202,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2415,(R (R Z5568 u93 93) u117 117),Z2415,Z2415⟩,⟨Z3572,Z6268,Z3572,Z3572⟩⟩,⟨⟨Z657,(R Z4750 u127 127),Z657,Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5297 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z5676 u43 43) u117 117),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3833,Z6636,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4266,(R (R (R Z6997 u28 28) u92 92) u108 108),(R u1 Z41 1)⟩,⟨(R u84 Z948 84),(R Z4923 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1866 u108 108),(R Z5407 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z3022 57),(R (R Z5811 u43 43) u117 117),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4466 u127 127),Z7533,(R u7 Z311 7)⟩,⟨(R u71 Z1161 71),Z5000,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2081,(R Z5495 u117 117),Z2081,Z2081⟩,⟨Z3385,Z6020,Z3385,Z3385⟩⟩,⟨⟨Z480,(R (R Z4633 u109 109) u117 117),(R (R (R Z7765 u28 28) u92 92) u108 108),Z480⟩,⟨(R Z1365 u28 28),(R Z5223 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u80 Z2489 80),Z5592,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3633,Z6404,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z723 7),Z4800,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5316 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5693,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3882,(R (R Z6738 u28 28) u92 92),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4306,(R (R Z7131 u28 28) u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z4941 u102 102),Z1032,Z1032⟩,⟨Z1925,(R (R Z5430 u93 93) u127 127),Z1925,Z1925⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R Z5829 u109 109),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4502,(R Z7619 u108 108),(R u7 Z335 7)⟩,⟨Z1202,(R Z5026 u43 43),Z1202,Z1202⟩,⟨Z2232,(R Z5516 u93 93),Z2232,Z2232⟩,⟨Z3443,Z6108,Z3443,Z3443⟩⟩,⟨⟨(R Z540 u79 79),(R Z4671 u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5246 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2556 u117 117),(R Z5619 u43 43),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3696,Z6476,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z814 1),(R Z4820 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1752 106),Z5340,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2837,(R (R Z5720 u43 43) u102 102),Z2837,Z2837⟩,⟨Z4030,Z6823,Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4102,(R Z6878 u108 108),(R u1 Z10 1)⟩,⟨Z884,(R (R Z4855 u102 102) u117 117),Z884,Z884⟩,⟨Z1813,(R (R Z5365 u102 102) u109 109),Z1813,Z1813⟩,⟨(R u116 Z2911 116),(R (R Z5743 u102 102) u117 117),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4374 u93 93),(R (R Z7252 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1104,(R Z4966 u93 93),Z1104,Z1104⟩,⟨(R u71 Z2012 71),(R (R Z5455 u43 43) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3318,(R Z5856 u127 127),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),(R Z4543 u102 102),(R (R (R Z7693 u28 28) u92 92) u108 108),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z5051 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,(R (R Z5553 u43 43) u93 93),Z2310,Z2310⟩,⟨Z3528,Z6212,Z3528,Z3528⟩⟩,⟨⟨Z609,(R (R Z4719 u117 117) u127 127),Z609,Z609⟩,⟨Z1566,(R (R Z5281 u43 43) u117 117),Z1566,Z1566⟩,⟨(R u116 Z2642 116),(R (R Z5655 u102 102) u109 109),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3803,Z6572,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4224 u109 109),(R (R Z6961 u28 28) u92 92),(R u65 Z29 65)⟩,⟨Z907,(R Z4881 u109 109),Z907,Z907⟩,⟨(R Z1839 u52 52),(R Z5392 u109 109),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2956 121),(R Z5797 u43 43),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z294,(R Z4416 u93 93),(R Z7384 u108 108),Z294⟩,⟨Z1129,Z4984,Z1129,Z1129⟩,⟨Z2048,(R Z5481 u109 109),Z2048,Z2048⟩,⟨Z3353,Z5960,Z3353,Z3353⟩⟩,⟨⟨Z443,(R Z4610 u43 43),(R (R Z7749 u28 28) u92 92),Z443⟩,⟨Z1320,(R Z5208 u93 93),Z1320,Z1320⟩,⟨(R Z2426 u43 43),(R (R Z5577 u93 93) u117 117),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3594,Z6284,Z3594,Z3594⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4777,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u80 Z1635 80),(R Z5302 u127 127),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2704 116),(R Z5680 u109 109),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3858,Z6656,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4278 u43 43),Z7016,(R u1 Z45 1)⟩,⟨(R u84 Z999 84),(R Z4929 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1879,Z5415,Z1879,Z1879⟩,⟨(R u121 Z3046 121),(R (R Z5816 u43 43) u127 127),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4477 u43 43),Z7572,(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R Z5005 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5500,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3412,Z6048,Z3412,Z3412⟩⟩,⟨⟨(R u106 Z485 106),(R Z4637 u109 109),Z7777,(R u106 Z485 106)⟩,⟨Z1384,(R Z5228 u93 93),Z1384,Z1384⟩,⟨Z2507,Z5596,Z2507,Z2507⟩,⟨Z3645,Z6424,Z3645,Z3645⟩⟩,⟨⟨(R u80 Z798 80),(R Z4805 u109 109),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1700 65),Z5321,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2813 126),(R Z5698 u117 117),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3982,(R Z6744 u108 108),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4314 u93 93),Z7139,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,Z4946,Z1046,Z1046⟩,⟨Z1931,(R Z5435 u109 109),Z1931,Z1931⟩,⟨(R u126 Z3201 126),(R (R Z5833 u109 109) u117 117),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4512 u127 127),Z7637,(R u7 Z341 7)⟩,⟨Z1206,(R Z5031 u109 109),Z1206,Z1206⟩,⟨(R Z2237 u108 108),(R (R Z5523 u43 43) u93 93),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3454,(R (R Z6132 u28 28) u92 92),Z3454,Z3454⟩⟩,⟨⟨(R Z545 u79 79),Z4683,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u126 Z1541 126),Z5251,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z5624 u43 43) u127 127),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3732,(R (R Z6496 u28 28) u92 92),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z840 65),Z4831,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z5345,Z1765,Z1765⟩,⟨Z2848,(R (R (R Z5724 u43 43) u102 102) u127 127),Z2848,Z2848⟩,⟨(R Z4046 u127 127),(R (R Z6840 u28 28) u92 92),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4114,(R (R Z6907 u28 28) u92 92),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),(R (R Z4868 u43 43) u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1817,(R (R Z5369 u102 102) u117 117),Z1817,Z1817⟩,⟨Z2920,(R (R (R Z5749 u102 102) u117 117) u127 127),Z2920,Z2920⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4387 u43 43) u93 93),Z7259,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1113,(R (R Z4971 u93 93) u109 109),Z1113,Z1113⟩,⟨(R u71 Z2019 71),(R Z5459 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,(R Z5861 u127 127),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z415 65),(R Z4548 u102 102),(R (R Z7733 u28 28) u92 92),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R Z5056 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5559 u93 93) u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3546,Z6232,Z3546,Z3546⟩⟩,⟨⟨Z620,(R Z4730 u127 127),Z620,Z620⟩,⟨Z1579,(R Z5287 u109 109),Z1579,Z1579⟩,⟨Z2658,(R (R Z5659 u102 102) u117 117),Z2658,Z2658⟩,⟨Z3823,(R Z6588 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4246,(R Z6978 u108 108),(R u65 Z33 65)⟩,⟨Z915,Z4892,Z915,Z915⟩,⟨Z1848,(R (R Z5396 u109 109) u127 127),Z1848,Z1848⟩,⟨(R u121 Z2960 121),(R (R Z5801 u43 43) u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4428 u102 102),(R Z7508 u108 108),(R Z298 u102 102)⟩,⟨(R u7 Z1139 7),(R Z4990 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2061,(R Z5485 u109 109),Z2061,Z2061⟩,⟨Z3372,Z5980,Z3372,Z3372⟩⟩,⟨⟨Z461,(R (R Z4620 u43 43) u127 127),(R (R Z7754 u28 28) u92 92),Z461⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z5213 u43 43),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3613,Z6360,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z689 80),Z4786,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1652 80),(R Z5307 u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z5684 u109 109),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3862,(R Z6676 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4286,Z7084,(R u65 Z65 65)⟩,⟨(R u84 Z1008 84),(R Z4933 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1894,(R (R Z5420 u93 93) u102 102),Z1894,Z1894⟩,⟨(R u121 Z3059 121),(R Z5820 u109 109),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4484 u109 109),(R (R Z7589 u28 28) u92 92),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R Z5009 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),(R Z5507 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3422,(R (R Z6064 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4645 u109 109) u127 127),Z7784,(R Z515 u43 43)⟩,⟨(R Z1389 u92 92),(R Z5233 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u57 Z2516 57),(R Z5601 u102 102),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3653,Z6440,Z3653,Z3653⟩⟩,⟨⟨(R u80 Z803 80),Z4811,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1713,(R Z5328 u93 93),Z1713,Z1713⟩,⟨Z2826,(R Z5703 u117 117),Z2826,Z2826⟩,⟨(R Z4006 u102 102),Z6758,(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4328 u102 102),Z7155,(R Z162 u20 20)⟩,⟨(R Z1072 u117 117),(R Z4952 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),Z5440,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3231,(R (R Z5837 u109 109) u127 127),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4523 u102 102) u109 109),(R (R Z7646 u28 28) u92 92),(R u71 Z363 71)⟩,⟨Z1212,Z5036,Z1212,Z1212⟩,⟨Z2241,(R Z5529 u93 93),Z2241,Z2241⟩,⟨Z3493,Z6152,Z3493,Z3493⟩⟩,⟨⟨Z555,(R Z4691 u127 127),Z555,Z555⟩,⟨(R u126 Z1546 126),(R Z5257 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2596,(R (R Z5628 u109 109) u117 117),Z2596,Z2596⟩,⟨Z3756,Z6512,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z849 65),(R Z4838 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1777,Z5350,Z1777,Z1777⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R (R Z5728 u102 102) u109 109) u117 117),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4076,(R (R (R Z6844 u28 28) u92 92) u108 108),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4195,(R (R Z6922 u28 28) u92 92),(R u65 Z20 65)⟩,⟨Z897,(R (R Z4872 u43 43) u117 117),Z897,Z897⟩,⟨Z1822,(R (R Z5382 u43 43) u109 109),Z1822,Z1822⟩,⟨Z2928,(R (R Z5789 u43 43) u109 109),Z2928,Z2928⟩⟩,⟨⟨Z259,(R Z4399 u93 93),Z7337,Z259⟩,⟨Z1119,(R (R Z4975 u93 93) u117 117),Z1119,Z1119⟩,⟨Z2024,(R (R Z5463 u102 102) u127 127),Z2024,Z2024⟩,⟨Z3328,Z5866,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4590 u43 43) u109 109),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5196,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R (R Z5563 u93 93) u109 109),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3564,Z6252,Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z4740 u102 102),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5291 u109 109) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2695 116),(R (R Z5672 u43 43) u109 109),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3828,(R Z6616 u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4252 u127 127),(R (R Z6993 u28 28) u92 92),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R (R Z4900 u117 117) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u116 Z1856 116),Z5401,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z5806 u43 43) u127 127),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z4458,(R (R Z7525 u28 28) u92 92),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),Z4995,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u102 102),(R Z5490 u117 117),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3378,Z5996,Z3378,Z3378⟩⟩,⟨⟨(R u106 Z473 106),(R Z4628 u109 109),(R (R (R Z7759 u28 28) u92 92) u108 108),(R u106 Z473 106)⟩,⟨Z1341,Z5219,Z1341,Z1341⟩,⟨Z2454,(R Z5587 u102 102),Z2454,Z2454⟩,⟨Z3617,Z6380,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z716 7),(R Z4791 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z5312 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2713 116),Z5688,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3868,(R Z6700 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4291,Z7112,(R u65 Z69 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4937,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5426 u93 93),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5825 u109 109),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4492,(R (R (R Z7593 u28 28) u92 92) u108 108),(R u71 Z329 71)⟩,⟨Z1191,(R Z5022 u43 43),Z1191,Z1191⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5512 u43 43) u93 93),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3428,Z6084,Z3428,Z3428⟩⟩,⟨⟨Z522,Z4662,Z7824,Z522⟩,⟨Z1393,(R Z5238 u43 43),Z1393,Z1393⟩,⟨(R u121 Z2541 121),(R Z5605 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,Z6460,Z3665,Z3665⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R (R Z4815 u93 93) u102 102),(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R Z1734 u42 42),(R Z5333 u93 93),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2831,(R Z5707 u127 127),Z2831,Z2831⟩,⟨Z4022,(R Z6775 u108 108),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4344,Z7209,(R Z166 u20 20)⟩,⟨Z1076,(R Z4957 u43 43),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z5445 u43 43),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3301 126),(R Z5843 u117 117),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4527 u102 102),Z7654,(R u71 Z367 71)⟩,⟨(R u84 Z1221 84),Z5040,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2262,(R (R (R Z5534 u93 93) u102 102) u109 109),Z2262,Z2262⟩,⟨Z3503,Z6180,Z3503,Z3503⟩⟩,⟨⟨(R u80 Z573 80),(R Z4696 u117 117),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1555,(R Z5262 u102 102),Z1555,Z1555⟩,⟨Z2613,(R Z5639 u117 117),Z2613,Z2613⟩,⟨Z3778,Z6532,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z856 65),Z4844,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1791 u43 43),(R Z5355 u109 109),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5732 u102 102),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4088 u43 43),Z6850,(R Z4088 u43 43),(R Z4088 u43 43)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4095,(R Z6870 u108 108),(R u1 Z5 1)⟩,⟨Z873,(R (R Z4851 u102 102) u109 109),Z873,Z873⟩,⟨Z1802,Z5361,Z1802,Z1802⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5737 u102 102) u127 127),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z189,Z4362,(R (R Z7248 u28 28) u92 92),Z189⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4962 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z5451,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3306 126),(R Z5852 u127 127),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4535 u102 102),(R (R Z7690 u28 28) u92 92),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),(R Z5047 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2299 46),(R (R Z5539 u93 93) u102 102),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3522,Z6200,Z3522,Z3522⟩⟩,⟨⟨Z599,(R Z4709 u117 117),Z599,Z599⟩,⟨Z1560,(R (R Z5277 u43 43) u109 109),Z1560,Z1560⟩,⟨Z2633,(R (R Z5649 u117 117) u127 127),Z2633,Z2633⟩,⟨Z3787,(R (R (R Z6556 u28 28) u92 92) u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4212 u102 102),Z6931,(R u65 Z26 65)⟩,⟨(R u84 Z904 84),(R Z4877 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1831,(R (R Z5389 u43 43) u127 127),Z1831,Z1831⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5794 u43 43) u109 109),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z272,(R Z4411 u93 93),(R (R Z7359 u28 28) u92 92),Z272⟩,⟨Z1126,(R Z4980 u102 102),Z1126,Z1126⟩,⟨Z2042,(R (R Z5477 u43 43) u117 117),Z2042,Z2042⟩,⟨Z3341,(R (R Z5871 u117 117) u127 127),Z3341,Z3341⟩⟩,⟨⟨Z436,(R Z4602 u43 43),(R (R Z7743 u28 28) u92 92),Z436⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5203,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2417,(R Z5569 u93 93),Z2417,Z2417⟩,⟨Z3589,Z6272,Z3589,Z3589⟩⟩,⟨⟨(R u46 Z659 46),Z4768,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5299 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5677 u43 43),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3835,(R Z6640 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4267,(R (R Z6998 u28 28) u92 92),(R u1 Z42 1)⟩,⟨(R u84 Z950 84),Z4925,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,Z5409,Z1871,Z1871⟩,⟨(R u57 Z3029 57),(R (R Z5812 u43 43) u117 117),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4467 u127 127),Z7540,(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R Z5001 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2082 u102 102),Z5496,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3386,Z6028,Z3386,Z3386⟩⟩,⟨⟨(R u106 Z481 106),(R (R Z4634 u109 109) u117 117),(R (R Z7767 u28 28) u92 92),(R u106 Z481 106)⟩,⟨Z1378,(R (R Z5224 u93 93) u102 102),Z1378,Z1378⟩,⟨(R u80 Z2490 80),Z5593,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3641,Z6408,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z725 7),Z4801,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5318 u43 43),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5694 u117 117),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3883,Z6741,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4309 u127 127),(R (R Z7132 u28 28) u92 92),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R Z4943 u43 43),Z1038,Z1038⟩,⟨(R u46 Z1926 46),Z5431,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 Z3195 126),(R Z5830 u109 109),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4506,(R Z7623 u108 108),(R u7 Z337 7)⟩,⟨(R Z1203 u20 20),(R (R Z5028 u43 43) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2233,(R (R Z5517 u93 93) u117 117),Z2233,Z2233⟩,⟨Z3445,Z6120,Z3445,Z3445⟩⟩,⟨⟨(R Z541 u79 79),Z4674,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5247 u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2560,(R Z5620 u43 43),Z2560,Z2560⟩,⟨Z3703,(R Z6480 u108 108),Z3703,Z3703⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4825 u93 93) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1753 106),(R Z5341 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2838,(R (R (R Z5721 u43 43) u102 102) u117 117),Z2838,Z2838⟩,⟨(R Z4036 u117 117),(R Z6825 u108 108),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4104,(R Z6880 u108 108),(R u1 Z11 1)⟩,⟨(R Z885 u20 20),(R Z4856 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1814,(R Z5366 u102 102),Z1814,Z1814⟩,⟨Z2914,(R Z5745 u102 102),Z2914,Z2914⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4375 u93 93),(R (R (R Z7253 u28 28) u92 92) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z4967 u93 93),Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R (R Z5456 u102 102) u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3319,(R Z5857 u117 117),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z401 1),(R Z4544 u102 102),(R (R Z7694 u28 28) u92 92),(R u1 Z401 1)⟩,⟨(R u57 Z1242 57),(R Z5052 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,(R (R Z5554 u43 43) u93 93),Z2313,Z2313⟩,⟨Z3530,Z6216,Z3530,Z3530⟩⟩,⟨⟨Z611,Z4722,Z611,Z611⟩,⟨Z1568,(R (R Z5284 u43 43) u127 127),Z1568,Z1568⟩,⟨(R u116 Z2645 116),(R Z5656 u102 102),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3805,Z6576,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4236,Z6965,(R u65 Z30 65)⟩,⟨Z908,(R (R Z4882 u109 109) u127 127),Z908,Z908⟩,⟨(R Z1841 u52 52),(R (R Z5393 u109 109) u117 117),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u121 Z2957 121),(R (R Z5798 u43 43) u117 117),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4418 u93 93) u127 127),Z7385,(R Z295 u102 102)⟩,⟨(R u7 Z1132 7),Z4985,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,(R Z5482 u109 109),Z2052,Z2052⟩,⟨Z3355,Z5964,Z3355,Z3355⟩⟩,⟨⟨Z446,(R Z4614 u43 43),(R (R (R Z7750 u28 28) u92 92) u108 108),Z446⟩,⟨Z1322,Z5209,Z1322,Z1322⟩,⟨(R Z2427 u43 43),(R Z5578 u93 93),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3596,Z6292,Z3596,Z3596⟩⟩,⟨⟨(R u80 Z679 80),Z4778,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1640 80),(R Z5303 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5681 u109 109),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3859,(R Z6660 u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4280 u43 43),(R (R Z7043 u28 28) u92 92),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4930,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1885,(R Z5416 u127 127),Z1885,Z1885⟩,⟨(R u121 Z3047 121),(R Z5817 u109 109),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4478 u43 43),(R (R Z7578 u28 28) u92 92),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5006 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5502 u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3413,Z6052,Z3413,Z3413⟩⟩,⟨⟨(R u106 Z486 106),(R Z4640 u109 109),(R Z7778 u108 108),(R u106 Z486 106)⟩,⟨Z1385,(R Z5230 u93 93),Z1385,Z1385⟩,⟨(R u57 Z2509 57),(R Z5597 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,Z6428,Z3647,Z3647⟩⟩,⟨⟨(R u80 Z799 80),Z4807,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u65 Z1701 65),Z5325,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2816 126),Z5699,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3986,Z6745,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4316 u93 93),Z7152,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,Z4949,Z1047,Z1047⟩,⟨Z1937,Z5437,Z1937,Z1937⟩,⟨(R u126 Z3203 126),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4518 u43 43) u102 102),(R Z7639 u108 108),(R u7 Z344 7)⟩,⟨(R Z1207 u20 20),(R (R Z5032 u109 109) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2238 u108 108),(R Z5525 u93 93),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3488,Z6136,Z3488,Z3488⟩⟩,⟨⟨Z546,Z4686,Z546,Z546⟩,⟨(R u126 Z1542 126),Z5252,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5625 u109 109),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3742,Z6500,Z3742,Z3742⟩⟩,⟨⟨(R u65 Z843 65),Z4832,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1766,Z5346,Z1766,Z1766⟩,⟨Z2850,(R (R Z5725 u102 102) u109 109),Z2850,Z2850⟩,⟨Z4062,(R (R Z6841 u28 28) u92 92),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4116,Z6911,(R u1 Z17 1)⟩,⟨(R u84 Z892 84),(R Z4869 u43 43),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1818,(R Z5370 u102 102),Z1818,Z1818⟩,⟨(R u116 Z2921 116),(R Z5750 u102 102),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4390 u93 93) u109 109),(R (R Z7322 u28 28) u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R Z4972 u93 93),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R (R Z5460 u102 102) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3323,(R Z5863 u117 117),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4551 u102 102) u127 127),(R (R Z7734 u28 28) u92 92),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z5193,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5560 u93 93) u109 109),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3547,Z6240,Z3547,Z3547⟩⟩,⟨⟨Z621,(R Z4732 u127 127),Z621,Z621⟩,⟨Z1584,(R (R Z5288 u109 109) u117 117),Z1584,Z1584⟩,⟨Z2665,(R Z5660 u102 102),Z2665,Z2665⟩,⟨Z3824,Z6592,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4248,(R (R Z6982 u28 28) u92 92),(R u65 Z34 65)⟩,⟨Z917,(R Z4894 u117 117),Z917,Z917⟩,⟨(R u116 Z1850 116),Z5397,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2961 121),(R Z5802 u43 43),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4434 u43 43),(R Z7518 u108 108),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R Z4991 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,(R Z5486 u109 109),Z2064,Z2064⟩,⟨Z3373,Z5984,Z3373,Z3373⟩⟩,⟨⟨(R Z462 u42 42),(R Z4623 u109 109),(R (R (R Z7755 u28 28) u92 92) u108 108),(R Z462 u42 42)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5214 u109 109),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5584 u93 93),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3614,(R (R Z6364 u28 28) u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u80 Z690 80),Z4787,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R Z1654 u92 92),(R (R Z5309 u117 117) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5685 u109 109),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3863,Z6680,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4287,(R (R Z7097 u28 28) u92 92),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4934,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1895,(R (R Z5422 u43 43) u93 93),Z1895,Z1895⟩,⟨(R u121 Z3060 121),(R Z5821 u109 109),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4486,(R (R Z7590 u28 28) u92 92),(R u71 Z325 71)⟩,⟨Z1177,(R Z5010 u102 102),Z1177,Z1177⟩,⟨(R u106 Z2171 106),(R Z5508 u127 127),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3424,Z6068,Z3424,Z3424⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4646 u109 109) u127 127),Z7786,(R Z517 u43 43)⟩,⟨(R Z1390 u92 92),(R (R Z5234 u93 93) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u57 Z2518 57),(R Z5602 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3658,Z6448,Z3658,Z3658⟩⟩,⟨⟨(R u80 Z804 80),(R Z4812 u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1715,(R (R Z5329 u93 93) u102 102),Z1715,Z1715⟩,⟨Z2827,(R (R Z5704 u117 117) u127 127),Z2827,Z2827⟩,⟨(R Z4014 u43 43),(R Z6760 u108 108),(R Z4014 u43 43),(R Z4014 u43 43)⟩⟩⟩,⟨⟨⟨Z163,(R Z4334 u43 43),(R Z7167 u108 108),Z163⟩,⟨(R (R Z1073 u93 93) u117 117),Z4953,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1984 7),Z5441,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z5839 u117 117),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4524 u102 102) u109 109),(R (R Z7647 u28 28) u92 92),(R u71 Z364 71)⟩,⟨(R u84 Z1213 84),Z5037,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2259,(R Z5530 u93 93),Z2259,Z2259⟩,⟨Z3498,Z6160,Z3498,Z3498⟩⟩,⟨⟨Z561,(R Z4692 u127 127),Z561,Z561⟩,⟨(R Z1547 u93 93),(R (R Z5259 u43 43) u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u116 Z2599 116),(R Z5629 u109 109),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3763,Z6516,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z851 65),(R Z4840 u43 43),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u43 43),(R Z5351 u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2874 u117 117),(R (R Z5729 u102 102) u109 109),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R Z4080 u102 102),(R (R Z6845 u28 28) u92 92),(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4196,Z6924,(R u65 Z21 65)⟩,⟨Z899,(R Z4873 u43 43),Z899,Z899⟩,⟨Z1823,(R Z5383 u43 43),Z1823,Z1823⟩,⟨(R u57 Z2939 57),(R (R Z5790 u43 43) u109 109),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z267,(R Z4400 u93 93),Z7347,Z267⟩,⟨Z1121,(R Z4976 u93 93),Z1121,Z1121⟩,⟨Z2030,(R (R Z5473 u43 43) u109 109),Z2030,Z2030⟩,⟨Z3331,(R Z5867 u127 127),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4592 u43 43) u109 109),(R (R Z7738 u28 28) u92 92),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R Z5197 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,(R (R Z5564 u93 93) u109 109),Z2401,Z2401⟩,⟨Z3566,(R (R Z6256 u28 28) u92 92),Z3566,Z3566⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4742 u43 43),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5292,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5673 u43 43),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3829,Z6620,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4254,(R (R Z6994 u28 28) u92 92),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),Z4901,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1857,(R Z5402 u127 127),Z1857,Z1857⟩,⟨Z3018,(R (R Z5807 u43 43) u117 117),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z306 7),Z4459,(R (R Z7526 u28 28) u92 92),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z4996,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u102 102),Z5491,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3380,Z6004,Z3380,Z3380⟩⟩,⟨⟨(R u106 Z476 106),(R Z4630 u109 109),(R (R Z7760 u28 28) u92 92),(R u106 Z476 106)⟩,⟨Z1358,Z5220,Z1358,Z1358⟩,⟨(R u46 Z2455 46),(R Z5589 u43 43),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3619,Z6384,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z719 7),Z4792,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1668 1),(R Z5313 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2735,(R Z5689 u117 117),Z2735,Z2735⟩,⟨Z3875,Z6708,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4292,(R (R Z7128 u28 28) u92 92),(R u65 Z70 65)⟩,⟨Z1023,(R Z4938 u93 93),Z1023,Z1023⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5427 u93 93) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5826 u109 109),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4494,(R (R Z7594 u28 28) u92 92),(R u71 Z332 71)⟩,⟨Z1196,(R Z5023 u43 43),Z1196,Z1196⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R Z5513 u93 93) u109 109),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3430,Z6092,Z3430,Z3430⟩⟩,⟨⟨Z523,Z4666,(R Z7827 u108 108),Z523⟩,⟨Z1461,(R Z5239 u109 109),Z1461,Z1461⟩,⟨(R u121 Z2542 121),(R (R Z5607 u102 102) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3689,Z6464,Z3689,Z3689⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R Z4817 u43 43) u93 93),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R Z1736 u42 42),(R Z5334 u93 93),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2833,(R (R (R Z5717 u43 43) u102 102) u109 109),Z2833,Z2833⟩,⟨Z4024,(R (R Z6808 u28 28) u92 92),Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4346,(R (R Z7217 u28 28) u92 92),(R u84 Z179 84)⟩,⟨Z1077,(R Z4958 u109 109),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5447,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3302 126),(R Z5847 u117 117),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4528 u102 102),Z7659,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1222,(R Z5041 u127 127),Z1222,Z1222⟩,⟨(R (R Z2263 u42 42) u43 43),(R (R Z5535 u93 93) u102 102),(R (R Z2263 u42 42) u43 43),(R (R Z2263 u42 42) u43 43)⟩,⟨Z3505,Z6184,Z3505,Z3505⟩⟩,⟨⟨Z574,Z4702,Z574,Z574⟩,⟨Z1556,(R Z5263 u102 102),Z1556,Z1556⟩,⟨Z2625,Z5640,Z2625,Z2625⟩,⟨Z3780,(R (R Z6536 u28 28) u92 92),Z3780,Z3780⟩⟩,⟨⟨Z859,Z4846,Z859,Z859⟩,⟨Z1793,Z5356,Z1793,Z1793⟩,⟨Z2878,(R Z5733 u102 102),Z2878,Z2878⟩,⟨(R Z4090 u109 109),Z6851,(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4098,Z6873,(R u1 Z6 1)⟩,⟨Z882,(R Z4852 u102 102),Z882,Z882⟩,⟨Z1805,(R Z5362 u127 127),Z1805,Z1805⟩,⟨(R u116 Z2905 116),(R Z5741 u102 102),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z194,(R Z4366 u127 127),(R (R Z7250 u28 28) u92 92),Z194⟩,⟨(R (R Z1101 u30 30) u54 54),Z4963,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z5452,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3315 u127 127),(R Z5853 u117 117),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4539 u102 102) u117 117),(R (R Z7691 u28 28) u92 92),(R u1 Z392 1)⟩,⟨Z1232,Z5048,Z1232,Z1232⟩,⟨(R u46 Z2300 46),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3524,Z6204,Z3524,Z3524⟩⟩,⟨⟨Z602,(R Z4712 u117 117),Z602,Z602⟩,⟨Z1563,(R Z5279 u43 43),Z1563,Z1563⟩,⟨(R Z2634 u52 52),(R Z5652 u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3789,(R (R Z6560 u28 28) u92 92),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4219 u43 43),Z6953,(R u65 Z27 65)⟩,⟨(R u84 Z905 84),(R (R Z4879 u109 109) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1833,(R Z5390 u109 109),Z1833,Z1833⟩,⟨(R u121 Z2954 121),(R (R (R Z5795 u43 43) u109 109) u127 127),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z287,(R Z4412 u93 93),Z7364,Z287⟩,⟨Z1127,(R Z4982 u43 43),Z1127,Z1127⟩,⟨Z2044,(R Z5478 u43 43),Z2044,Z2044⟩,⟨Z3351,(R Z5872 u127 127),Z3351,Z3351⟩⟩,⟨⟨Z440,(R Z4603 u43 43),(R (R (R Z7744 u28 28) u92 92) u108 108),Z440⟩,⟨(R (R Z1312 u28 28) u58 58),Z5206,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2423 u43 43),(R Z5574 u93 93),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3591,Z6276,Z3591,Z3591⟩⟩,⟨⟨(R u46 Z661 46),(R Z4775 u43 43),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5300,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z5678 u43 43),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3837,Z6644,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4271 u102 102),Z7003,(R u1 Z43 1)⟩,⟨(R u84 Z952 84),(R Z4926 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1873,(R Z5411 u127 127),Z1873,Z1873⟩,⟨(R u57 Z3031 57),(R (R (R Z5813 u43 43) u117 117) u127 127),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4470 u102 102),Z7546,(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R Z5003 u43 43) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R Z5498 u127 127),Z2083,Z2083⟩,⟨Z3388,Z6036,Z3388,Z3388⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4635 u109 109) u117 117),Z7770,(R u106 Z482 106)⟩,⟨Z1379,(R (R Z5226 u43 43) u93 93),Z1379,Z1379⟩,⟨(R u80 Z2500 80),(R Z5594 u117 117),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3642,(R (R Z6412 u28 28) u92 92),Z3642,Z3642⟩⟩,⟨⟨(R u80 Z796 80),(R Z4802 u102 102),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u65 Z1695 65),(R Z5319 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5696,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3884,Z6742,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4311 u127 127),(R (R (R Z7133 u28 28) u92 92) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,(R Z4944 u109 109),Z1041,Z1041⟩,⟨Z1928,(R Z5432 u102 102),Z1928,Z1928⟩,⟨(R u126 Z3197 126),(R (R Z5831 u109 109) u127 127),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4508,(R Z7627 u108 108),(R u7 Z338 7)⟩,⟨(R Z1204 u20 20),(R Z5029 u109 109),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2234,(R Z5519 u93 93),Z2234,Z2234⟩,⟨Z3446,Z6124,Z3446,Z3446⟩⟩,⟨⟨Z543,(R Z4679 u117 117),Z543,Z543⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5249 u43 43),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5621 u43 43) u117 117),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3725,Z6484,Z3725,Z3725⟩⟩,⟨⟨(R u1 Z819 1),Z4826,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u106 Z1758 106),(R Z5343 u43 43),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2839,(R (R Z5722 u43 43) u102 102),Z2839,Z2839⟩,⟨Z4038,(R Z6835 u108 108),Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4108 u117 117),(R (R Z6891 u28 28) u92 92),(R u1 Z13 1)⟩,⟨(R Z886 u20 20),(R Z4857 u102 102),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1815,(R Z5367 u102 102),Z1815,Z1815⟩,⟨(R u116 Z2916 116),(R (R Z5746 u102 102) u127 127),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4376 u93 93),(R (R Z7254 u28 28) u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R Z4968 u93 93) u102 102),Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z5457 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3320,(R (R Z5859 u117 117) u127 127),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z404 1),(R Z4546 u102 102),Z7699,(R u1 Z404 1)⟩,⟨(R u57 Z1245 57),(R (R Z5053 u117 117) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R (R Z5555 u43 43) u93 93) u117 117),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3531,(R Z6220 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z615,Z4724,Z615,Z615⟩,⟨Z1569,(R Z5285 u109 109),Z1569,Z1569⟩,⟨(R u116 Z2646 116),(R Z5657 u102 102),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3806,Z6580,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4240 u117 117),(R (R Z6972 u28 28) u92 92),(R u65 Z31 65)⟩,⟨Z909,Z4886,Z909,Z909⟩,⟨Z1845,(R Z5394 u109 109),Z1845,Z1845⟩,⟨(R u121 Z2958 121),(R Z5799 u43 43),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4419 u93 93) u127 127),(R (R Z7491 u28 28) u92 92),(R Z296 u102 102)⟩,⟨(R u7 Z1135 7),(R Z4987 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2053,(R Z5483 u109 109),Z2053,Z2053⟩,⟨Z3357,Z5968,Z3357,Z3357⟩⟩,⟨⟨Z452,(R (R Z4618 u43 43) u127 127),(R (R Z7751 u28 28) u92 92),Z452⟩,⟨Z1331,Z5210,Z1331,Z1331⟩,⟨Z2432,(R (R Z5580 u93 93) u127 127),Z2432,Z2432⟩,⟨Z3608,Z6352,Z3608,Z3608⟩⟩,⟨⟨(R u80 Z680 80),Z4782,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1642 80),Z5304,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 Z2706 116),(R Z5682 u109 109),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3860,Z6664,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4284 u109 109),Z7062,(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4931,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1888,(R Z5417 u127 127),Z1888,Z1888⟩,⟨(R u121 Z3048 121),(R Z5818 u109 109),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4479 u43 43),Z7582,(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R Z5007 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5503 u117 117),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3415,Z6056,Z3415,Z3415⟩⟩,⟨⟨Z487,(R Z4643 u109 109),Z7782,Z487⟩,⟨Z1386,(R (R Z5231 u93 93) u117 117),Z1386,Z1386⟩,⟨(R u57 Z2512 57),(R (R Z5599 u43 43) u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,Z6432,Z3649,Z3649⟩⟩,⟨⟨(R u80 Z800 80),Z4808,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1703 65),(R Z5326 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z5701 u127 127),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z4002,(R (R Z6754 u28 28) u92 92),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4322,Z7153,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,Z4950,Z1049,Z1049⟩,⟨(R u46 Z1939 46),Z5438,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z3208 126),(R Z5835 u109 109),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4521 u102 102) u109 109),(R (R Z7643 u28 28) u92 92),(R u71 Z361 71)⟩,⟨(R Z1208 u20 20),(R Z5033 u109 109),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2239 u108 108),(R Z5526 u93 93),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3489,Z6144,Z3489,Z3489⟩⟩,⟨⟨Z548,Z4688,Z548,Z548⟩,⟨(R u126 Z1544 126),(R Z5254 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5626 u109 109),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3752,Z6504,Z3752,Z3752⟩⟩,⟨⟨(R u65 Z845 65),Z4835,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1768,Z5347,Z1768,Z1768⟩,⟨Z2851,(R (R Z5726 u102 102) u109 109),Z2851,Z2851⟩,⟨Z4064,(R (R Z6842 u28 28) u92 92),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4120 u127 127),Z6919,(R u1 Z18 1)⟩,⟨(R u84 Z894 84),(R Z4870 u43 43),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1819,(R Z5371 u102 102),Z1819,Z1819⟩,⟨(R u116 Z2923 116),(R (R Z5751 u102 102) u127 127),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4392 u93 93) u109 109),Z7326,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1116,(R Z4973 u93 93),Z1116,Z1116⟩,⟨(R u71 Z2022 71),(R Z5461 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3325,(R Z5864 u117 117),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4552 u102 102) u127 127),(R (R Z7735 u28 28) u92 92),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R Z5194 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5561 u93 93) u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3550,Z6244,Z3550,Z3550⟩⟩,⟨⟨Z623,Z4735,Z623,Z623⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5289 u109 109),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u116 Z2693 116),(R Z5661 u102 102),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3826,Z6600,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z35,(R Z4249 u127 127),(R Z6988 u108 108),Z35⟩,⟨Z935,Z4896,Z935,Z935⟩,⟨Z1851,Z5398,Z1851,Z1851⟩,⟨(R u121 Z2962 121),(R (R Z5803 u43 43) u117 117),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4447,(R (R Z7522 u28 28) u92 92),(R u7 Z303 7)⟩,⟨(R u7 Z1143 7),(R Z4993 u43 43),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2073,(R (R Z5487 u109 109) u127 127),Z2073,Z2073⟩,⟨Z3375,Z5988,Z3375,Z3375⟩⟩,⟨⟨(R Z465 u42 42),(R Z4624 u109 109),(R (R Z7756 u28 28) u92 92),(R Z465 u42 42)⟩,⟨(R Z1339 u122 122),Z5215,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z5585 u93 93) u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3615,Z6368,Z3615,Z3615⟩⟩,⟨⟨(R u80 Z692 80),(R Z4788 u102 102),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1659,Z5310,Z1659,Z1659⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z5686 u109 109) u127 127),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3864,Z6688,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4288,Z7101,(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4935,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1897,(R (R Z5423 u93 93) u109 109),Z1897,Z1897⟩,⟨(R Z3069 u127 127),(R (R Z5822 u109 109) u127 127),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4488,(R (R Z7591 u28 28) u92 92),(R u71 Z326 71)⟩,⟨Z1182,(R (R Z5011 u102 102) u127 127),Z1182,Z1182⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z5509 u93 93),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3425,Z6076,Z3425,Z3425⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4648 u109 109) u127 127),(R Z7787 u108 108),(R Z518 u43 43)⟩,⟨(R Z1391 u92 92),Z5235,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u57 Z2524 57),(R Z5603 u102 102),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3661,Z6452,Z3661,Z3661⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R Z4813 u93 93),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨Z1718,(R (R Z5331 u43 43) u93 93),Z1718,Z1718⟩,⟨Z2828,Z5705,Z2828,Z2828⟩,⟨(R Z4016 u43 43),(R (R Z6769 u28 28) u92 92),(R Z4016 u43 43),(R Z4016 u43 43)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4340 u109 109),(R (R Z7178 u28 28) u92 92),(R Z164 u20 20)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4954,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),(R Z5442 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z5841,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4525 u102 102),(R (R (R Z7648 u28 28) u92 92) u108 108),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u84 Z1215 84),(R Z5038 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2260,(R (R Z5531 u93 93) u127 127),Z2260,Z2260⟩,⟨Z3500,Z6168,Z3500,Z3500⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4693 u117 117),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1553,(R (R Z5260 u102 102) u109 109),Z1553,Z1553⟩,⟨(R u116 Z2602 116),(R Z5630 u109 109),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3775,(R Z6520 u108 108),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z853 65),(R Z4841 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z5352 u102 102),Z1788,Z1788⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z5730 u102 102) u109 109),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4086 u43 43),(R (R Z6847 u28 28) u92 92),(R Z4086 u43 43),(R Z4086 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4199 u93 93),Z6925,(R u65 Z22 65)⟩,⟨(R u84 Z901 84),(R Z4874 u43 43),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1825,(R Z5384 u43 43),Z1825,Z1825⟩,⟨(R u57 Z2941 57),(R (R Z5791 u43 43) u109 109),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z268,(R (R Z4406 u93 93) u117 117),(R (R Z7355 u28 28) u92 92),Z268⟩,⟨Z1123,(R Z4977 u93 93),Z1123,Z1123⟩,⟨Z2033,(R Z5474 u43 43),Z2033,Z2033⟩,⟨Z3333,(R Z5868 u127 127),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z428 65),(R Z4594 u43 43),(R (R Z7740 u28 28) u92 92),(R u65 Z428 65)⟩,⟨(R Z1282 u93 93),(R Z5199 u43 43),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2404,(R (R (R Z5565 u93 93) u109 109) u127 127),Z2404,Z2404⟩,⟨Z3568,Z6260,Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4743 u109 109),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5295,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2697 116),(R Z5674 u43 43),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3830,Z6628,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4263,(R (R Z6995 u28 28) u92 92),(R u1 Z39 1)⟩,⟨Z943,(R Z4903 u127 127),Z943,Z943⟩,⟨(R u116 Z1860 116),Z5403,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3019 57),(R Z5808 u43 43),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4460,(R (R (R Z7527 u28 28) u92 92) u108 108),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),Z4997,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u102 102),Z5492,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3382,Z6008,Z3382,Z3382⟩⟩,⟨⟨Z478,(R Z4631 u109 109),(R (R Z7762 u28 28) u92 92),Z478⟩,⟨(R Z1363 u28 28),(R Z5221 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2456 46),(R Z5590 u109 109),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3620,Z6392,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),Z4796,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z5314,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2738,Z5691,Z2738,Z2738⟩,⟨Z3880,Z6725,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4294,(R (R Z7129 u28 28) u92 92),(R u65 Z71 65)⟩,⟨Z1027,Z4939,Z1027,Z1027⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5428 u93 93),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5827 u109 109) u127 127),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4498 u117 117),(R (R Z7596 u28 28) u92 92),(R (R u71 Z333 71) u79 79)⟩,⟨Z1197,(R Z5024 u43 43),Z1197,Z1197⟩,⟨Z2226,(R Z5514 u93 93),Z2226,Z2226⟩,⟨Z3437,Z6100,Z3437,Z3437⟩⟩,⟨⟨Z529,Z4668,Z7841,Z529⟩,⟨Z1464,Z5241,Z1464,Z1464⟩,⟨(R u121 Z2547 121),(R (R Z5617 u43 43) u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3691,Z6468,Z3691,Z3691⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R (R Z4818 u93 93) u109 109),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R u106 Z1740 106),(R Z5338 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2834,(R (R Z5718 u43 43) u102 102),Z2834,Z2834⟩,⟨Z4026,Z6812,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4350,Z7221,(R u84 Z181 84)⟩,⟨Z1079,Z4959,Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z5448,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3303 126),(R (R Z5849 u117 117) u127 127),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4530 u102 102),(R Z7674 u108 108),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1223,Z5042,Z1223,Z1223⟩,⟨(R (R Z2264 u42 42) u43 43),(R (R Z5536 u93 93) u102 102),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨Z3517,Z6188,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z577 80),Z4704,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1557,(R (R Z5264 u102 102) u117 117),Z1557,Z1557⟩,⟨Z2626,(R Z5642 u127 127),Z2626,Z2626⟩,⟨Z3783,(R (R Z6544 u28 28) u92 92),Z3783,Z3783⟩⟩,⟨⟨Z864,Z4847,Z864,Z864⟩,⟨Z1796,Z5357,Z1796,Z1796⟩,⟨Z2888,(R (R Z5734 u102 102) u117 117),Z2888,Z2888⟩,⟨(R Z4091 u109 109),(R Z6852 u108 108),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4100,(R Z6874 u108 108),(R u1 Z7 1)⟩,⟨Z883,(R Z4853 u102 102),Z883,Z883⟩,⟨Z1808,(R (R Z5364 u43 43) u102 102),Z1808,Z1808⟩,⟨(R u116 Z2910 116),(R (R Z5742 u102 102) u127 127),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4371 u93 93),(R (R Z7251 u28 28) u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R Z4965 u127 127),Z1103,Z1103⟩,⟨(R u71 Z2010 71),(R Z5453 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3317,Z5854,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4540 u102 102) u117 117),(R (R Z7692 u28 28) u92 92),(R u1 Z396 1)⟩,⟨Z1235,(R Z5050 u127 127),Z1235,Z1235⟩,⟨(R u46 Z2304 46),(R (R (R Z5551 u43 43) u93 93) u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3527,Z6208,Z3527,Z3527⟩⟩,⟨⟨Z606,(R Z4716 u117 117),Z606,Z606⟩,⟨Z1565,(R Z5280 u43 43),Z1565,Z1565⟩,⟨(R Z2635 u52 52),(R (R Z5654 u43 43) u102 102),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3801,(R (R Z6568 u28 28) u92 92),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4220 u43 43),(R Z6955 u108 108),(R u65 Z28 65)⟩,⟨(R u84 Z906 84),(R Z4880 u109 109),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1836,(R Z5391 u109 109),Z1836,Z1836⟩,⟨(R u121 Z2955 121),(R Z5796 u43 43),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z290,(R Z4414 u93 93),Z7377,Z290⟩,⟨Z1128,(R Z4983 u109 109),Z1128,Z1128⟩,⟨Z2047,(R (R Z5480 u43 43) u127 127),Z2047,Z2047⟩,⟨Z3352,Z5956,Z3352,Z3352⟩⟩,⟨⟨Z441,(R (R Z4608 u43 43) u117 117),(R (R Z7748 u28 28) u92 92),Z441⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5207 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2425,(R (R Z5576 u93 93) u127 127),Z2425,Z2425⟩,⟨Z3593,(R Z6280 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u46 Z670 46),(R Z4776 u109 109),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5301,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2703 116),(R (R Z5679 u43 43) u127 127),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3854,Z6652,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4272 u102 102),Z7010,(R u1 Z44 1)⟩,⟨Z969,(R Z4928 u43 43),Z969,Z969⟩,⟨Z1876,(R Z5413 u117 117),Z1876,Z1876⟩,⟨(R u57 Z3033 57),(R (R Z5815 u43 43) u127 127),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4472 u102 102),(R (R Z7568 u28 28) u92 92),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z5004 u102 102) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2105 u42 42) u43 43),(R Z5499 u117 117),(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,⟨Z3390,Z6040,Z3390,Z3390⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4636 u109 109) u117 117),Z7776,(R u106 Z484 106)⟩,⟨Z1381,(R (R Z5227 u93 93) u109 109),Z1381,Z1381⟩,⟨(R (R Z2501 u108 108) u110 110),Z5595,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3644,Z6416,Z3644,Z3644⟩⟩,⟨⟨(R u80 Z797 80),(R Z4804 u43 43),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u65 Z1698 65),Z5320,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2809 126),(R Z5697 u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3886,Z6743,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4313 u93 93),(R (R Z7134 u28 28) u92 92),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,Z4945,Z1044,Z1044⟩,⟨(R u46 Z1929 46),(R Z5434 u43 43),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 Z3199 126),(R (R Z5832 u109 109) u117 117),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4510 u127 127),(R (R Z7633 u28 28) u92 92),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),(R Z5030 u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2236 u108 108),(R (R Z5521 u93 93) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3447,Z6128,Z3447,Z3447⟩⟩,⟨⟨(R Z544 u79 79),Z4682,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u126 Z1539 126),(R Z5250 u109 109),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5622 u43 43),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3729,Z6492,Z3729,Z3729⟩⟩,⟨⟨(R u1 Z823 1),(R Z4829 u43 43),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u102 102),(R Z5344 u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2842,(R (R Z5723 u43 43) u102 102),Z2842,Z2842⟩,⟨Z4042,(R (R Z6839 u28 28) u92 92),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4112,Z6895,(R u1 Z15 1)⟩,⟨(R Z887 u20 20),(R (R Z4858 u102 102) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1816,(R Z5368 u102 102),Z1816,Z1816⟩,⟨(R u116 Z2917 116),(R (R Z5748 u102 102) u117 117),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4386 u43 43) u93 93),(R (R Z7256 u28 28) u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,(R (R Z4970 u43 43) u93 93),Z1112,Z1112⟩,⟨(R u71 Z2018 71),(R Z5458 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3321,Z5860,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z405 1),(R Z4547 u102 102),(R Z7727 u108 108),(R u1 Z405 1)⟩,⟨(R u57 Z1248 57),(R Z5055 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R (R Z5558 u43 43) u93 93) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3545,Z6224,Z3545,Z3545⟩⟩,⟨⟨Z618,(R Z4727 u127 127),Z618,Z618⟩,⟨Z1574,(R Z5286 u109 109),Z1574,Z1574⟩,⟨(R u116 Z2649 116),(R Z5658 u102 102),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3821,Z6584,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4244,Z6976,(R u65 Z32 65)⟩,⟨Z910,(R Z4890 u117 117),Z910,Z910⟩,⟨(R u116 Z1847 116),(R Z5395 u109 109),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2959 121),(R Z5800 u43 43),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z297 u102 102),Z4422,(R (R Z7502 u28 28) u92 92),(R Z297 u102 102)⟩,⟨(R u7 Z1137 7),Z4988,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2055,(R (R Z5484 u109 109) u117 117),Z2055,Z2055⟩,⟨Z3359,Z5976,Z3359,Z3359⟩⟩,⟨⟨Z454,(R (R Z4619 u43 43) u127 127),(R (R Z7753 u28 28) u92 92),Z454⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5211 u102 102),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z5581 u93 93) u117 117),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3610,Z6356,Z3610,Z3610⟩⟩,⟨⟨Z683,(R Z4783 u127 127),Z683,Z683⟩,⟨(R u80 Z1646 80),(R Z5306 u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z5683 u109 109) u117 117),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3861,Z6672,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4285,Z7083,(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4932,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1893,(R Z5419 u93 93),Z1893,Z1893⟩,⟨(R u121 Z3058 121),(R (R Z5819 u109 109) u117 117),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4480 u43 43),(R (R Z7588 u28 28) u92 92),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R (R Z5008 u102 102) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),(R (R Z5505 u117 117) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3417,Z6060,Z3417,Z3417⟩⟩,⟨⟨Z514,(R Z4644 u109 109),(R Z7783 u108 108),Z514⟩,⟨(R Z1388 u92 92),(R Z5232 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u57 Z2515 57),(R (R Z5600 u102 102) u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3651,(R Z6436 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u80 Z801 80),(R Z4809 u117 117),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1712,(R Z5327 u93 93),Z1712,Z1712⟩,⟨Z2825,(R Z5702 u117 117),Z2825,Z2825⟩,⟨Z4004,Z6757,Z4004,Z4004⟩⟩⟩,⟨⟨⟨Z141,(R Z4326 u102 102),(R Z7154 u108 108),Z141⟩,⟨(R Z1070 u93 93),(R Z4951 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1977,(R Z5439 u117 117),Z1977,Z1977⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z5836 u109 109) u127 127),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4522 u102 102) u109 109),(R (R Z7645 u28 28) u92 92),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u84 Z1209 84),(R Z5034 u109 109),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2240 u108 108),(R Z5527 u93 93),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3491,Z6148,Z3491,Z3491⟩⟩,⟨⟨Z550,(R Z4690 u127 127),Z550,Z550⟩,⟨(R u126 Z1545 126),Z5256,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2589 116),(R Z5627 u109 109),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3754,Z6508,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z847 65),(R Z4837 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,Z5349,Z1771,Z1771⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z5727 u102 102) u109 109),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4068 u93 93),(R (R Z6843 u28 28) u92 92),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4191,Z6920,(R u65 Z19 65)⟩,⟨Z895,(R Z4871 u43 43),Z895,Z895⟩,⟨Z1820,(R (R Z5372 u102 102) u127 127),Z1820,Z1820⟩,⟨Z2924,(R (R Z5752 u102 102) u127 127),Z2924,Z2924⟩⟩,⟨⟨Z247,(R Z4396 u93 93),(R (R Z7333 u28 28) u92 92),Z247⟩,⟨Z1118,(R Z4974 u93 93),Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z5462 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,(R (R Z5865 u117 117) u127 127),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4589 u43 43) u109 109),(R (R Z7736 u28 28) u92 92),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),Z5195,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3563,Z6248,Z3563,Z3563⟩⟩,⟨⟨Z625,(R Z4737 u93 93),Z625,Z625⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5290 u109 109),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2694 116),(R (R Z5662 u102 102) u127 127),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3827,Z6604,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4251 u127 127),(R (R Z6992 u28 28) u92 92),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R Z4899 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u116 Z1854 116),Z5400,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2963 121),(R Z5804 u43 43),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4450,(R (R Z7524 u28 28) u92 92),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z4994 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,Z5488,Z2074,Z2074⟩,⟨Z3376,(R (R Z5992 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u106 Z470 106),(R Z4627 u109 109),(R (R Z7758 u28 28) u92 92),(R u106 Z470 106)⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z5218 u117 117),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R Z5586 u93 93) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3616,Z6376,Z3616,Z3616⟩⟩,⟨⟨(R Z703 u110 110),(R Z4790 u43 43),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1663 1),(R Z5311 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z5687,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3866,(R Z6692 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4290,Z7107,(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4936 u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R (R Z1918 u102 102) u109 109) u117 117),(R Z5425 u93 93),(R (R (R Z1918 u102 102) u109 109) u117 117),(R (R (R Z1918 u102 102) u109 109) u117 117)⟩,⟨Z3071,(R (R Z5824 u109 109) u117 117),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),Z4490,(R (R Z7592 u28 28) u92 92),(R u71 Z328 71)⟩,⟨Z1186,(R (R Z5021 u43 43) u109 109),Z1186,Z1186⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z5510 u93 93) u102 102),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3427,Z6080,Z3427,Z3427⟩⟩,⟨⟨(R Z519 u43 43),Z4654,(R Z7808 u108 108),(R Z519 u43 43)⟩,⟨(R Z1392 u92 92),(R Z5236 u102 102),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u121 Z2535 121),(R (R Z5604 u102 102) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,(R (R Z6456 u28 28) u92 92),Z3663,Z3663⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R Z4814 u93 93),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨Z1724,(R (R Z5332 u93 93) u109 109),Z1724,Z1724⟩,⟨Z2830,(R Z5706 u127 127),Z2830,Z2830⟩,⟨(R Z4020 u109 109),Z6773,(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4342,Z7182,(R Z165 u20 20)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4955 u102 102),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),(R Z5443 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z5842 u127 127),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4526 u102 102),(R (R Z7649 u28 28) u92 92),(R u71 Z366 71)⟩,⟨(R u84 Z1219 84),Z5039,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2261,(R (R (R Z5533 u43 43) u93 93) u102 102),Z2261,Z2261⟩,⟨Z3501,Z6172,Z3501,Z3501⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4694 u117 117),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1554,(R Z5261 u102 102),Z1554,Z1554⟩,⟨(R Z2611 u122 122),(R (R Z5631 u109 109) u127 127),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3776,Z6524,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z854 65),Z4842,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u43 43),(R Z5354 u43 43),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2876 u127 127),(R (R (R Z5731 u102 102) u109 109) u127 127),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4087 u43 43),Z6849,(R Z4087 u43 43),(R Z4087 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4208,Z6926,(R u65 Z23 65)⟩,⟨(R u84 Z902 84),(R (R Z4875 u43 43) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1827,(R Z5385 u43 43),Z1827,Z1827⟩,⟨(R u57 Z2946 57),(R (R (R Z5792 u43 43) u109 109) u117 117),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z269,(R (R Z4407 u93 93) u117 117),(R (R Z7356 u28 28) u92 92),Z269⟩,⟨Z1124,(R (R Z4978 u93 93) u127 127),Z1124,Z1124⟩,⟨Z2036,(R Z5475 u43 43),Z2036,Z2036⟩,⟨Z3335,(R Z5869 u117 117),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z430 65),(R Z4596 u43 43),(R (R Z7741 u28 28) u92 92),(R u65 Z430 65)⟩,⟨Z1288,(R Z5200 u109 109),Z1288,Z1288⟩,⟨Z2411,(R Z5566 u93 93),Z2411,Z2411⟩,⟨Z3570,Z6264,Z3570,Z3570⟩⟩,⟨⟨Z652,Z4745,Z652,Z652⟩,⟨Z1606,Z5296,Z1606,Z1606⟩,⟨(R u116 Z2698 116),(R Z5675 u43 43),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3832,Z6632,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4265,(R (R Z6996 u28 28) u92 92),(R u1 Z40 1)⟩,⟨(R u84 Z945 84),Z4922,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 Z1863 116),Z5405,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z3020 57),(R (R Z5810 u43 43) u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4462,(R (R Z7528 u28 28) u92 92),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),Z4999,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2080 u102 102),Z5494,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3384,Z6012,Z3384,Z3384⟩⟩,⟨⟨(R u106 Z479 106),(R Z4632 u109 109),(R (R (R Z7763 u28 28) u92 92) u108 108),(R u106 Z479 106)⟩,⟨(R Z1364 u28 28),(R Z5222 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2459,Z5591,Z2459,Z2459⟩,⟨Z3632,Z6400,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z722 7),(R Z4799 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z5315,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5692 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3881,(R Z6727 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4303,(R (R Z7130 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1030,Z4940,Z1030,Z1030⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5429 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5828 u109 109) u117 117),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R Z4500 u117 117),Z7599,Z334⟩,⟨Z1198,(R (R Z5025 u43 43) u117 117),Z1198,Z1198⟩,⟨Z2228,(R Z5515 u93 93),Z2228,Z2228⟩,⟨Z3441,Z6104,Z3441,Z3441⟩⟩,⟨⟨Z535,(R Z4670 u127 127),(R Z7843 u108 108),Z535⟩,⟨(R (R Z1469 u30 30) u61 61),Z5242,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z5618 u43 43),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3694,Z6472,Z3694,Z3694⟩⟩,⟨⟨Z811,(R Z4819 u93 93),Z811,Z811⟩,⟨(R u106 Z1746 106),(R (R Z5339 u93 93) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2836,(R (R Z5719 u43 43) u102 102),Z2836,Z2836⟩,⟨Z4028,(R Z6814 u108 108),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4356 u117 117),Z7232,(R u84 Z183 84)⟩,⟨Z1082,Z4960,Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z5449,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3304 126),Z5850,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4531 u102 102),(R Z7682 u108 108),(R u71 Z370 71)⟩,⟨Z1224,(R Z5043 u117 117),Z1224,Z1224⟩,⟨(R (R Z2266 u42 42) u43 43),(R (R Z5537 u93 93) u102 102),(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨Z3519,Z6192,Z3519,Z3519⟩⟩,⟨⟨(R u80 Z583 80),(R Z4706 u127 127),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1558,(R Z5266 u102 102),Z1558,Z1558⟩,⟨Z2631,(R Z5643 u117 117),Z2631,Z2631⟩,⟨Z3784,(R (R Z6548 u28 28) u92 92),Z3784,Z3784⟩⟩,⟨⟨Z869,(R Z4848 u127 127),Z869,Z869⟩,⟨Z1797,Z5358,Z1797,Z1797⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5735 u102 102),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4092 u109 109),Z6858,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37520 ok37520)
