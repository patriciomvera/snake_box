import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s28407 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12214255640) (lf 155653) (lf 155653)) (node (lf 11437512784544503578662) (lf 8633941017687197483062) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930389) (lf 138001460822078) (lf 136904298930389) (lf 136904298930389)) (node (lf 3490077) (lf 122058944790596) (lf 3490077) (lf 3490077))) (node (node (lf 1155211) (lf 864791188308672552) (lf 1155211) (lf 1155211)) (node (lf 106115691372703) (lf 9371846814931498893376) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348696) (lf 9127460872) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391835) (lf 909834882237677636) (lf 3391835) (lf 3391835))) (node (node (lf 10330573011789929414664) (lf 126455380754476) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1035937878814244998) (lf 1035951066443415638) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742765) (lf 111060070252556) (lf 7315742765) (lf 7315742765)) (lf 1105960)) (node (node (lf 88859811120685952352403462) (lf 136352327729216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1827023) (lf 1130512368188047382) (lf 1827023) (lf 1827023)) (node (lf 1693419988264583256) (lf 8191102048734865047574) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1144014369366392843))) (node (node (node (lf 1204363) (lf 981886979388424216) (lf 1204363) (lf 1204363)) (node (lf 7010591510958326464662) (lf 1026920777310191670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350171) (lf 76974940848136) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522861) (lf 7010528450110397169700) (lf 3522861) (lf 3522861))) (node (node (lf 1302667) (lf 105558888153128) (lf 1302667) (lf 1302667)) (node (lf 2621505) (lf 8265096218100487585864) (lf 2621505) (lf 2621505)) (node (lf 15772442819) (lf 8191102041038283653128) (lf 15772442819) (lf 15772442819)) (node (lf 3539301) (lf 999917871512141912) (lf 3539301) (lf 3539301))) (node (node (lf 156136825372692) (lf 864785692227010604) (lf 156136825372692) (lf 156136825372692)) (node (lf 44535120437257) (lf 9372063002007264231514) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007715) (lf 93468420816916) (lf 1007715) (lf 1007715)) (lf 11543830572)) (node (node (lf 58827831861283) (lf 128657088397396) (lf 58827831861283) (lf 58827831861283)) (node (lf 1744981) (lf 137999044902938) (lf 1744981) (lf 1744981)) (node (lf 1007725) (lf 93468823470106) (lf 1007725) (lf 1007725)) (lf 981894679258415176))) (node (node (node (lf 11074084997) (lf 1117009263874179096) (lf 11074084997) (lf 11074084997)) (node (lf 11585104751532957909018) (lf 7379562422871689527354) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761941) (lf 7969660047360073564168) (lf 761941) (lf 761941)) (node (lf 3375425) (lf 101166210678822) (lf 3375425) (lf 3375425))) (node (node (lf 10134659219) (lf 1053958868151468072) (lf 10134659219) (lf 10134659219)) (node (lf 14161633475) (lf 8634085142770878251080) (lf 14161633475) (lf 14161633475)) (node (lf 1099004218327990436) (lf 7453367386077380771848) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375481)) (node (node (lf 14966841503) (lf 9150638997438796218412) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 1130488177992351752) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 101165002719252) (lf 2056371) (lf 2056371)) (lf 14228185172)) (node (node (lf 59926403915789) (lf 125359358771296) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106587207) (lf 2007144) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114587327) (lf 999900282681540634) (lf 17114587327) (lf 17114587327)) (lf 123154631229526))) (node (node (node (lf 1122313) (lf 819749693805658152) (lf 1122313) (lf 1122313)) (node (lf 12953559213) (lf 1144016568389910586) (lf 12953559213) (lf 12953559213)) (node (lf 105785658223678075989245982) (lf 6125012661583527231496) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293515) (lf 107764488208452) (lf 3293515) (lf 3293515))) (node (node (lf 14228299908) (lf 1035953265466703912) (lf 14228299908) (lf 14228299908)) (node (lf 125907571875973) (lf 8265123246295321624660) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755017) (lf 972852293282758664) (lf 66527500755017) (lf 66527500755017)) (lf 3359103)) (node (node (lf 8338730055520019054755) (lf 12482953274) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13557596300) (lf 16442884116) (lf 13557596300) (lf 13557596300)) (node (lf 8523800679) (lf 90170020102166) (lf 8523800679) (lf 8523800679)) (lf 16644104312)) (node (node (lf 4228243495) (lf 7822257256844736544822) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769431) (lf 1130507971483648042) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211535) (lf 11140726822) (lf 3211535) (lf 3211535)) (lf 1117015862219309152)))) (node (node (node (node (lf 548883) (lf 14227767320) (lf 548883) (lf 548883)) (node (lf 105015777091751) (lf 8043681236124437119030) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866671304) (lf 1130525565549002822) (lf 123159866671304) (lf 123159866671304)) (node (lf 3260711) (lf 13288407110) (lf 3260711) (lf 3260711))) (node (node (lf 1155085) (lf 1026920777309929512) (lf 1155085) (lf 1155085)) (node (lf 140200551866551) (lf 1026926274868330560) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709958095064) (lf 6125057697579801018376) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277151) (lf 107759119499332) (lf 3277151) (lf 3277151))) (node (node (lf 6107389979) (lf 7379517379178834346028) (lf 6107389979) (lf 6107389979)) (node (lf 44535120453701) (lf 1053967664244621398) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925327) (lf 7453367388276404027404) (lf 1925327) (lf 1925327)) (lf 102263909990440)) (node (node (lf 1035927981061849222) (lf 119860189937736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 137998776467478) (lf 1728595) (lf 1728595)) (node (lf 136905708437688) (lf 7305766419586253045782) (lf 136905708437688) (lf 136905708437688)) (lf 981886982677020730))) (node (node (node (lf 1597587) (lf 954873077803057176) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651826838) (lf 9150566945342316298294) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 5534689829625983565832) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473719) (lf 101166076264484) (lf 3473719) (lf 3473719))) (node (node (lf 1695903) (lf 1144019866924613672) (lf 1695903) (lf 1695903)) (node (lf 12953559225) (lf 9150539933640156676168) (lf 12953559225) (lf 12953559225)) (node (lf 59930162520133) (lf 765686710423339016) (lf 59930162520133) (lf 59930162520133)) (lf 3457383)) (node (node (lf 1302559) (lf 900814489246040108) (lf 1302559) (lf 1302559)) (node (lf 57730333810761) (lf 9150621011627589025888) (lf 57730333810761) (lf 57730333810761)) (node (lf 111830139851395718072385586) (lf 108861583835156) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 94567328825388)) (node (node (lf 102815948431523) (lf 15033172054) (lf 102815948431523) (lf 102815948431523)) (node (lf 102762974708232082422267924) (lf 16845717546) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056381) (lf 111061009776666) (lf 2056381) (lf 2056381)) (lf 1117002667811340360))) (node (node (node (lf 13221601413) (lf 128649974693912) (lf 13221601413) (lf 13221601413)) (node (lf 103916399648923) (lf 8265006138411358617658) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305045) (lf 6124994647185017716744) (lf 15101305045) (lf 15101305045)) (node (lf 3522881) (lf 891803992664358950) (lf 3522881) (lf 3522881))) (node (node (lf 10403111059) (lf 123151745466408) (lf 10403111059) (lf 10403111059)) (node (lf 11953868501719538221060) (lf 8634103157169387765832) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13208400238713586335814) (lf 882780300735184904) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3473785)) (node (node (lf 2886000675) (lf 116560447045686) (lf 2886000675) (lf 2886000675)) (node (lf 14698537163) (lf 1130507969201946632) (lf 14698537163) (lf 14698537163)) (node (lf 9224480056518695862450) (lf 8191246162823429537812) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 14630838362)) (node (node (lf 12684992683) (lf 139653010145376) (lf 12684992683) (lf 12684992683)) (node (lf 52232641470535) (lf 137999715794980) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 909811792493494298) (lf 3195139) (lf 3195139)) (lf 128652189450326))) (node (node (node (lf 79791760605864921497911300) (lf 12885426216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 69823350956091) (lf 9371954898024021098554) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862815) (lf 7231817306008113594376) (lf 140202833862815) (lf 140202833862815)) (node (lf 3342673) (lf 972886383511928902) (lf 3342673) (lf 3342673))) (node (node (lf 84023517438318590189256710) (lf 1144040757645852712) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125908377182341) (lf 8412724220483030745172) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738601) (lf 7453160222693544607756) (lf 66527500738601) (lf 66527500738601)) (lf 3506559)) (node (node (lf 125905692565637) (lf 126456320278586) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 1130496974890811412) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 108861718052886) (lf 7986798647) (lf 7986798647)) (lf 837769595577647158)) (node (node (lf 1581201) (lf 8412553067204515938358) (lf 1581201) (lf 1581201)) (node (lf 66526426882073) (lf 1130525563669954602) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326223) (lf 12752191550) (lf 3326223) (lf 3326223)) (lf 1117018061242564708)))) (node (node (node (node (lf 1138821) (lf 15301640216) (lf 1138821) (lf 1138821)) (node (lf 135802102669479) (lf 8633977046484216512566) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454554312) (lf 138003608223824) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3522857) (lf 852048) (lf 3522857) (lf 3522857))) (node (node (lf 11611021453) (lf 1144014369366392872) (lf 11611021453) (lf 11611021453)) (node (lf 1144019871287689398) (lf 9371954901322555981888) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 6913040483) (lf 7453223270889304653832) (lf 6913040483) (lf 6913040483)) (node (lf 3440993) (lf 108858631127110) (lf 3440993) (lf 3440993))) (node (node (lf 120409073901723) (lf 8264961094718503436332) (lf 120409073901723) (lf 120409073901723)) (node (lf 48933703852103) (lf 1144050653250650198) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114685671) (lf 828744804740546580) (lf 17114685671) (lf 17114685671)) (lf 119856096297000)) (node (node (lf 57727112241161) (lf 128656283091016) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107586627) (lf 765696606900404250) (lf 6107586627) (lf 6107586627)) (node (lf 1040507) (lf 891795194960723990) (lf 1040507) (lf 1040507)) (lf 1053944576715079738))) (node (node (node (lf 872488965) (lf 1026930672914726936) (lf 872488965) (lf 872488965)) (node (lf 136352328261814) (lf 9371954895824997842998) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224362949183415074970) (lf 6124985639985762959368) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440955) (lf 7453376408669798318116) (lf 3440955) (lf 3440955))) (node (node (lf 5435957257) (lf 1008916274136809512) (lf 5435957257) (lf 5435957257)) (node (lf 5033746499) (lf 1035937872303800392) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 909828288926007304) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457387)) (node (node (lf 4228112407) (lf 8265096202707324796972) (lf 4228112407) (lf 4228112407)) (node (lf 119310502125765) (lf 9371981942711529554020) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007251) (lf 122055723565076) (lf 2007251) (lf 2007251)) (lf 12214919222)) (node (node (lf 837764100167843978) (lf 16643981398) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510599237829) (lf 16845881406) (lf 121510599237829) (lf 121510599237829)) (node (lf 137455329837244) (lf 6125057707475405668378) (lf 137455329837244) (lf 137455329837244)) (lf 1008922874092453972))) (node (node (node (lf 73735) (lf 1144034160575987736) (lf 73735) (lf 73735)) (node (lf 102816351084699) (lf 7822320309438543102010) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034775) (lf 7231799291609604079624) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211591) (lf 909828291207708714) (lf 3211591) (lf 3211591))) (node (node (lf 14161240211) (lf 139646433148968) (lf 14161240211) (lf 14161240211)) (node (lf 14295802051) (lf 9371981927318366765128) (lf 14295802051) (lf 14295802051)) (node (lf 15504007367) (lf 891787499989942280) (lf 15504007367) (lf 15504007367)) (lf 3219847)) (node (node (lf 11476967587) (lf 125356540198966) (lf 11476967587) (lf 11476967587)) (node (lf 15772377291) (lf 137997836746760) (lf 15772377291) (lf 15772377291)) (node (lf 2040053) (lf 81370840432660) (lf 2040053) (lf 2040053)) (lf 15301927012)) (node (node (lf 103915460059277) (lf 139653278580836) (lf 103915460059277) (lf 103915460059277)) (node (lf 103367511432038939215151174) (lf 138001058676774) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3514795) (lf 91270471270436) (lf 3514795) (lf 3514795)) (lf 1008926172627337306))) (node (node (node (lf 900799099506311300) (lf 14630469672) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 69823216705591) (lf 9150639005135377612858) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708908190) (lf 693629116385280008) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473749) (lf 122058139484240) (lf 3473749) (lf 3473749))) (node (node (lf 100065692762246) (lf 102266124582956) (lf 100065692762246) (lf 100065692762246)) (node (lf 56630687899719) (lf 9371972926716181774420) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355992207901063921738) (lf 7453178237092054122508) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 1138712)) (node (node (lf 125355399856260) (lf 109964048269376) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 1130514567077117972) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 122055857782806) (lf 16712130743) (lf 16712130743)) (lf 100064886964278)) (node (node (lf 12550856883) (lf 9371783759039157452854) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865737) (lf 138002266783818) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293463) (lf 14497022040) (lf 3293463) (lf 3293463)) (lf 1117021359777448042)))) (node (node (node (node (lf 1138823) (lf 17046683672) (lf 1138823) (lf 1138823)) (node (lf 100617327796375) (lf 8412670160794827784246) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 138003608305758) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260715) (lf 6272640672762163413028) (lf 3260715) (lf 3260715))) (node (node (lf 1187979) (lf 981886979388424232) (lf 1187979) (lf 1187979)) (node (lf 1581121) (lf 9371999937318829768768) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 7010510420318724866056) (lf 15772459235) (lf 15772459235)) (node (lf 3391845) (lf 111057654382666) (lf 3391845) (lf 3391845))) (node (node (lf 981886983952621706) (lf 8264979109117012951084) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 48933166964745) (lf 9371972930014716657754) (lf 48933166964745) (lf 48933166964745)) (node (lf 139653682086094) (lf 7453178241490100633620) (lf 139653682086094) (lf 139653682086094)) (lf 136348502523944)) (node (node (lf 1333122667058069512) (lf 119860995244116) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 14295916691) (lf 1130512368456482842) (lf 14295916691) (lf 14295916691)) (node (lf 2089211) (lf 8191327228716233981974) (lf 2089211) (lf 2089211)) (lf 1035933476740448320))) (node (node (node (lf 1409392645) (lf 116554004594712) (lf 1409392645) (lf 1409392645)) (node (lf 16644571321) (lf 9150620988537844842550) (lf 16644571321) (lf 16644571321)) (node (lf 6241869909) (lf 7231790284410349322248) (lf 6241869909) (lf 6241869909)) (node (lf 3244351) (lf 8191327236412815376420) (lf 3244351) (lf 3244351))) (node (node (lf 1204243) (lf 1144024264971190312) (lf 1204243) (lf 1204243)) (node (lf 15235326147) (lf 8265123239698251857992) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304034852) (lf 101164197412872) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3391859)) (node (node (lf 12819095707) (lf 8265123224305089069100) (lf 12819095707) (lf 12819095707)) (node (lf 972888033719779464) (lf 9150639029324633423974) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023635) (lf 747678908983590932) (lf 2023635) (lf 2023635)) (lf 12886007872)) (node (node (lf 1053944578863022218) (lf 126458467762266) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9003002018649834406036) (lf 2056272) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902398014) (lf 828755800259641370) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1117009265149542484))) (node (node (node (lf 1122439) (lf 1144037459110920216) (lf 1122439) (lf 1122439)) (node (lf 9224218816401005428890) (lf 9371846811632964010042) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690001951) (lf 7969669054559328321544) (lf 53332690001951) (lf 53332690001951)) (node (lf 3342663) (lf 972881985465417790) (lf 3342663) (lf 3342663))) (node (node (lf 116558232961156) (lf 1026943867054456872) (lf 116558232961156) (lf 116558232961156)) (node (lf 15369576645) (lf 1026937269984608340) (lf 15369576645) (lf 15369576645)) (node (lf 1108012517094375590) (lf 972852292208951304) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3441021)) (node (node (lf 12013854883) (lf 139650191573046) (lf 12013854883) (lf 12013854883)) (node (lf 13624713357) (lf 16442818572) (lf 13624713357) (lf 13624713357)) (node (lf 8523817079) (lf 6125012669280108625942) (lf 8523817079) (lf 8523817079)) (lf 15704342535)) (node (node (lf 103915460010125) (lf 136355146301546) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106603593) (lf 137999850012710) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227913) (lf 122056797306916) (lf 3227913) (lf 3227913)) (lf 1144034161448697946))) (node (node (node (lf 106507) (lf 15704342568) (lf 106507) (lf 106507)) (node (lf 96114251522628260181950494) (lf 8043681241621995257920) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144036915530023070) (lf 12349145096) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3424599) (lf 122058139566174) (lf 3424599) (lf 3424599))) (node (node (lf 48929945346069) (lf 11543429164) (lf 48929945346069) (lf 48929945346069)) (node (lf 98531217821735768159698950) (lf 1053962166686400598) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442795) (lf 12349177868) (lf 15772442795) (lf 15772442795)) (lf 123154362794008)) (node (node (lf 56628003282983) (lf 123158187999296) (lf 56628003282983) (lf 56628003282983)) (node (lf 14966972619) (lf 16845553686) (lf 14966972619) (lf 14966972619)) (node (lf 1144050661371723958) (lf 738672809240461334) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 1035927978913873974)) (node (node (lf 12550824083) (lf 8043645207327418089526) (lf 12550824083) (lf 12550824083)) (node (lf 53332287234073) (lf 1130512370872401982) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195163) (lf 12751536190) (lf 3195163) (lf 3195163)) (lf 125351036780568))))) (node (node (node (node (node (lf 286725) (lf 12482723864) (lf 286725) (lf 286725)) (node (lf 11437512784544503578646) (lf 9150449851752004452406) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762026697) (lf 138001863278660) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162407) (lf 13154189380) (lf 3162407) (lf 3162407))) (node (node (lf 1269899) (lf 900819985864507432) (lf 1269899) (lf 1269899)) (node (lf 140200686117047) (lf 954868679890862144) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457348688) (lf 118756383326216) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440987) (lf 909834883848290372) (lf 3440987) (lf 3440987))) (node (node (lf 1261056275853262856) (lf 128654404042796) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1035941177416278150) (lf 1053965465221333078) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315693613) (lf 9395896332) (lf 7315693613) (lf 7315693613)) (lf 1138728)) (node (node (lf 127005875298467) (lf 139650862661696) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396644407632502259728) (lf 1130514567211335702) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988130267224) (lf 747680008495218710) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 900822189384204346))) (node (node (node (lf 1335435) (lf 954868679756480536) (lf 1335435) (lf 1335435)) (node (lf 9076653869361651925158) (lf 1035927976699150390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 6124949611188743929864) (lf 121510733439131) (lf 121510733439131)) (node (lf 3359031) (lf 855785095276511268) (lf 3359031) (lf 3359031))) (node (node (lf 1695883) (lf 1026926274868150312) (lf 1695883) (lf 1695883)) (node (lf 106115691421881) (lf 8412670170690432434248) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442787) (lf 747672311913824264) (lf 15772442787) (lf 15772442787)) (lf 3359079)) (node (node (lf 156136825372684) (lf 8043645201829859950636) (lf 156136825372684) (lf 156136825372684)) (node (lf 57730333745221) (lf 8486529217773582450784) (lf 57730333745221) (lf 57730333745221)) (node (lf 811091) (lf 12349243412) (lf 811091) (lf 811091)) (lf 11543863340)) (node (node (lf 90067113590792198824411146) (lf 136353669906516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933972254741) (lf 16845668388) (lf 48933972254741) (lf 48933972254741)) (node (lf 893021) (lf 12349292570) (lf 893021) (lf 893021)) (lf 1008916276754251848))) (node (node (node (lf 13221568645) (lf 119852807929880) (lf 13221568645) (lf 13221568645)) (node (lf 11585104749883086422042) (lf 7822284280641524072506) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305051) (lf 666607518621007880) (lf 15101305051) (lf 15101305051)) (node (lf 3408193) (lf 7969849215037097885734) (lf 3408193) (lf 3408193))) (node (node (lf 10403094675) (lf 1117009263874179112) (lf 10403094675) (lf 10403094675)) (node (lf 15235375299) (lf 9150593976835685220424) (lf 15235375299) (lf 15235375299)) (node (lf 134155788124324) (lf 882780299124572168) (lf 134155788124324) (lf 134155788124324)) (lf 3408249)) (node (node (lf 999903581552459926) (lf 102266795671606) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 58829979639883) (lf 16845438984) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 882786896194338836) (lf 1859795) (lf 1859795)) (lf 14228217940)) (node (node (lf 1351139264859291684) (lf 126458870415456) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 48934106587159) (lf 2056296) (lf 48934106587159) (lf 48934106587159)) (node (lf 1148555360443547838) (lf 8191210137324945391642) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 125353654517846))) (node (node (node (lf 22541666230281) (lf 954857684640038952) (lf 22541666230281) (lf 22541666230281)) (node (lf 105565801365676) (lf 8265123232001670463546) (lf 105565801365676) (lf 105565801365676)) (node (lf 123710025195727) (lf 6272586614173472079880) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342667) (lf 107764488405060) (lf 3342667) (lf 3342667))) (node (node (lf 1237015) (lf 1117018059967332392) (lf 1237015) (lf 1237015)) (node (lf 15369674949) (lf 8634058127770183745620) (lf 15369674949) (lf 15369674949)) (node (lf 66527500754985) (lf 999873891047030792) (lf 66527500754985) (lf 66527500754985)) (lf 3383707)) (node (node (lf 1351717) (lf 119859250413626) (lf 1351717) (lf 1351717)) (node (lf 14765605004) (lf 9933119508) (lf 14765605004) (lf 14765605004)) (node (lf 8523800663) (lf 91269531746326) (lf 8523800663) (lf 8523800663)) (lf 16644137080)) (node (node (lf 12953428113) (lf 837769592020877366) (lf 12953428113) (lf 12953428113)) (node (lf 53332287348761) (lf 1130512369530224682) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244303) (lf 122056931524646) (lf 3244303) (lf 3244303)) (lf 1144037459983581280)))) (node (node (node (node (lf 548899) (lf 704536) (lf 548899) (lf 548899)) (node (lf 105015777091735) (lf 8265042165009354391606) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354476007636) (lf 138002265931850) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309863) (lf 13556645962) (lf 3309863) (lf 3309863))) (node (node (lf 3020038157) (lf 1035927976698888232) (lf 3020038157) (lf 3020038157)) (node (lf 140200551866527) (lf 1116998268757917760) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101313244) (lf 828752500516749320) (lf 15101313244) (lf 15101313244)) (node (lf 3318163) (lf 972885278631592004) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 7822239236948668891180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933166964805) (lf 1144039658134208598) (lf 48933166964805) (lf 48933166964805)) (node (lf 2089191) (lf 7453376395475658784780) (lf 2089191) (lf 2089191)) (lf 109960223064104)) (node (node (lf 126456052375686) (lf 123158724870216) (lf 126456052375686) (lf 126456052375686)) (node (lf 5839167571) (lf 16845586458) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521802424) (lf 7453340372176197894166) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1008908580441292858))) (node (node (node (lf 1597603) (lf 109956934729752) (lf 1597603) (lf 1597603)) (node (lf 9076653868811560468630) (lf 9371927874227233570870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 5682263782215928414216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522871) (lf 101166076461092) (lf 3522871) (lf 3522871))) (node (node (lf 927828394321723526) (lf 954873077803057192) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 106115624304824) (lf 981894675970048072) (lf 106115624304824) (lf 106115624304824)) (node (lf 59930430971973) (lf 855785093397463048) (lf 59930430971973) (lf 59930430971973)) (lf 3359083)) (node (node (lf 2080595991) (lf 8412616112101741101100) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852041) (lf 9150639026026098540640) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023669) (lf 111060607123476) (lf 2023669) (lf 2023669)) (lf 981879286095626284)) (node (node (lf 129204227498147) (lf 15301640278) (lf 129204227498147) (lf 129204227498147)) (node (lf 102762974726248130400518164) (lf 2007224) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007261) (lf 10335420442) (lf 2007261) (lf 2007261)) (lf 116557292945492))) (node (node (node (lf 11074183301) (lf 136347495612440) (lf 11074183301) (lf 11074183301)) (node (lf 103916399583387) (lf 8412580091001303466042) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843421) (lf 6272568599774962565128) (lf 1843421) (lf 1843421)) (node (lf 3547567) (lf 972868784883367974) (lf 3547567) (lf 3547567))) (node (node (lf 12013723795) (lf 125351037157416) (lf 12013723795) (lf 12013723795)) (node (lf 13490495683) (lf 9150611991234194735176) (lf 13490495683) (lf 13490495683)) (node (lf 13208400238713586335782) (lf 891787498379329544) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3506553)) (node (node (lf 3422871587) (lf 12214517814) (lf 3422871587) (lf 3422871587)) (node (lf 15772278987) (lf 1130511267736879112) (lf 15772278987) (lf 15772278987)) (node (lf 991349) (lf 891794097059708948) (lf 991349) (lf 991349)) (lf 14630871130)) (node (node (lf 11611234445) (lf 126459138850916) (lf 11611234445) (lf 11611234445)) (node (lf 47834326425623) (lf 90168208719908) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 8191264180520473935898) (lf 3318163) (lf 3318163)) (lf 136348502523990))) (node (node (node (lf 79791760605869320014209030) (lf 13422362664) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 69823350956087) (lf 8634103149472806371386) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612367) (lf 7453178234893030866952) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375445) (lf 999907981276201030) (lf 3375445) (lf 3375445))) (node (node (lf 84023517546408279781031942) (lf 1117021358502264872) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8412670170696942895236) (lf 8486511196778003169364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139051561) (lf 6125012663782550487052) (lf 57731139051561) (lf 57731139051561)) (lf 3539327)) (node (node (lf 94569074278532) (lf 128655343566906) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 134702523645972) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 111060741341206) (lf 7986667575) (lf 7986667575)) (lf 900819990092513334)) (node (node (lf 12886311056) (lf 8486340043499488362550) (lf 12886311056) (lf 12886311056)) (node (lf 53332287332425) (lf 138000118644778) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162391) (lf 13289062470) (lf 3162391) (lf 3162391)) (lf 1144039659006836836)))) (node (node (node (node (lf 1204357) (lf 15435874328) (lf 1204357) (lf 1204357)) (node (lf 135802102669463) (lf 9150485880549023481910) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 16845176912) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 122060286967896) (lf 3162411) (lf 3162411))) (node (node (lf 11610988677) (lf 864793387331960872) (lf 11610988677) (lf 11610988677)) (node (lf 1144019871287689374) (lf 8486529200181396406336) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7181475939) (lf 738665112659066888) (lf 7181475939) (lf 7181475939)) (node (lf 3490145) (lf 8191327255104513048646) (lf 3490145) (lf 3490145))) (node (node (lf 120409073868947) (lf 8412535047308448284716) (lf 120409073868947) (lf 120409073868947)) (node (lf 57729796874311) (lf 8412724223781565628506) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772475599) (lf 8191029990041315360788) (lf 15772475599) (lf 15772475599)) (lf 123154362794024)) (node (node (lf 57727112224777) (lf 136352864600136) (lf 57727112224777) (lf 57727112224777)) (node (lf 6107586579) (lf 1130496975293464602) (lf 6107586579) (lf 6107586579)) (node (lf 1007723) (lf 891795196571336726) (lf 1007723) (lf 1007723)) (lf 1116994971498381370))) (node (node (node (lf 1409359877) (lf 1035937872303685656) (lf 1409359877) (lf 1409359877)) (node (lf 136352328261814) (lf 8486529194683838267446) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956382669815962) (lf 6272559592575707807752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3473723) (lf 891802893152731172) (lf 3473723) (lf 3473723))) (node (node (lf 9731940489) (lf 1026930672914726952) (lf 9731940489) (lf 9731940489)) (node (lf 13356277955) (lf 1053952271081717832) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 101164197216264) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3285391)) (node (node (lf 6375596055) (lf 8412670155297269645356) (lf 6375596055) (lf 6375596055)) (node (lf 110514274869385) (lf 9150639028225121796196) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007219) (lf 9932963860) (lf 2007219) (lf 2007219)) (lf 12214951990)) (node (node (lf 1053936882281627786) (lf 17046683734) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121510599237781) (lf 16845946950) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089087) (lf 7010501423015074758682) (lf 2089087) (lf 2089087)) (lf 1026937272601968724))) (node (node (node (lf 188423) (lf 1026943867054456856) (lf 188423) (lf 188423)) (node (lf 9224227824150620029098) (lf 8043681238323460374586) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701915) (lf 7305586267904576503816) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227975) (lf 101166479114282) (lf 3227975) (lf 3227975))) (node (node (lf 1220629) (lf 1035947767908483112) (lf 1220629) (lf 1220629)) (node (lf 15369543875) (lf 9371999941716876279880) (lf 15369543875) (lf 15369543875)) (node (lf 15504007335) (lf 909801896888844296) (lf 15504007335) (lf 15504007335)) (lf 3375485)) (node (node (lf 12013838499) (lf 126456051843126) (lf 12013838499) (lf 12013838499)) (node (lf 129207314768067) (lf 1130522262853320712) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007269) (lf 8191327227616722354196) (lf 2007269) (lf 2007269)) (lf 15301959780)) (node (node (lf 12684992677) (lf 128658296356966) (lf 12684992677) (lf 12684992677)) (node (lf 103367511432038939215151126) (lf 1130507971215212582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 12349374500) (lf 3547567) (lf 3547567)) (lf 1026940571136852058))) (node (node (node (lf 109960827576454) (lf 15033172008) (lf 109960827576454) (lf 109960827576454)) (node (lf 69823216705583) (lf 9371999934020294885434) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144037465621479582) (lf 90169080578056) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3490133) (lf 12348883024) (lf 3490133) (lf 3490133))) (node (node (lf 100066162565254) (lf 105564659515436) (lf 100066162565254) (lf 100066162565254)) (node (lf 98530627489893313900199942) (lf 9371981933915436531796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355992207901063921706) (lf 90169349013516) (lf 13355992207901063921706) (lf 13355992207901063921706)) (lf 109960223064088)) (node (node (lf 1026915284114751620) (lf 116561118134336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 137998642053140) (lf 6375989323) (lf 6375989323)) (node (lf 17114783975) (lf 10067181590) (lf 17114783975) (lf 17114783975)) (lf 981884783653765174)) (node (node (lf 12282388643) (lf 7379562420672666271798) (lf 12282388643) (lf 12282388643)) (node (lf 48933972287513) (lf 16845832272) (lf 48933972287513) (lf 48933972287513)) (node (lf 3424537) (lf 14899675230) (lf 3424537) (lf 3424537)) (lf 1144050654123114616)))) (node (node (node (node (lf 1204359) (lf 954863182198259736) (lf 1204359) (lf 1204359)) (node (lf 105015642742935) (lf 9150539923744552026166) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961242) (lf 5460866824533992112136) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309867) (lf 828753601907441700) (lf 3309867) (lf 3309867))) (node (node (lf 1187975) (lf 1053944574500093992) (lf 1187975) (lf 1187975)) (node (lf 21475369022) (lf 9372062987713613070400) (lf 21475369022) (lf 21475369022)) (node (lf 15369789635) (lf 7305658325498614562824) (lf 15369789635) (lf 15369789635)) (node (lf 3424613) (lf 999917870841004112) (lf 3424613) (lf 3424613))) (node (node (lf 981886983751221386) (lf 8633913990591875072044) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 57729259986953) (lf 9150621008329054142554) (lf 57729259986953) (lf 57729259986953)) (node (lf 958563) (lf 693635711844433940) (lf 958563) (lf 958563)) (lf 136348770959400)) (node (node (lf 1400875) (lf 123159530176596) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 1130514567479771162) (lf 14698569923) (lf 14698569923)) (node (lf 2056427) (lf 972859989864153110) (lf 2056427) (lf 2056427)) (lf 1116998270033264704))) (node (node (node (lf 4630814725) (lf 1008922871206674456) (lf 4630814725) (lf 4630814725)) (node (lf 1531963) (lf 9371981917422762115126) (lf 1531963) (lf 1531963)) (node (lf 761947) (lf 7305577260705321746440) (lf 761947) (lf 761947)) (node (lf 3277119) (lf 972867686445547556) (lf 3277119) (lf 3277119))) (node (node (lf 1543675923) (lf 116554004594728) (lf 1543675923) (lf 1543675923)) (node (lf 13624729795) (lf 8486484168583169130568) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 7453340364479616499720) (lf 125909316706469) (lf 125909316706469)) (lf 3424627)) (node (node (lf 14966579355) (lf 8486529189186280128556) (lf 14966579355) (lf 14966579355)) (node (lf 110514207752328) (lf 9372063010803357253738) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023603) (lf 891813891221798932) (lf 2023603) (lf 2023603)) (lf 12886040640)) (node (node (lf 1417261) (lf 128657491050586) (lf 1417261) (lf 1417261)) (node (lf 9002984002601856041108) (lf 16846094424) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1720444884831944766) (lf 891813891624452122) (lf 1720444884831944766) (lf 1720444884831944766)) (lf 119855827861590))) (node (node (node (lf 1237127) (lf 1144039658134208536) (lf 1237127) (lf 1237127)) (node (lf 9224227823600260169882) (lf 9371900854828492554298) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909938767) (lf 8191029983444245594120) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195211) (lf 999903583229689918) (lf 3195211) (lf 3195211))) (node (node (lf 14228299922) (lf 1035951066443415592) (lf 14228299922) (lf 14228299922)) (node (lf 13490495621) (lf 1035944469373567060) (lf 13490495621) (lf 13490495621)) (node (lf 66527500755045) (lf 999873890375827464) (lf 66527500755045) (lf 66527500755045)) (lf 3473789)) (node (node (lf 15235080355) (lf 105565599039546) (lf 15235080355) (lf 15235080355)) (node (lf 14832722061) (lf 16845471756) (lf 14832722061) (lf 14832722061)) (node (lf 8121147495) (lf 828747003898052630) (lf 8121147495) (lf 8121147495)) (lf 15704580202)) (node (node (lf 846771849111306380) (lf 139653681234026) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 66526426882133) (lf 1130525563401519142) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293449) (lf 11006705700) (lf 3293449) (lf 3293449)) (lf 1026943869671735392))) (node (node (node (lf 221195) (lf 16643981352) (lf 221195) (lf 221195)) (node (lf 106115691405495) (lf 8412616123096857378880) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 104462731952136) (lf 1843297) (lf 1843297)) (node (lf 3490135) (lf 891820483728162884) (lf 3490135) (lf 3490135))) (node (node (lf 48929945346057) (lf 119858310889516) (lf 48929945346057) (lf 48929945346057)) (node (lf 127007083520195) (lf 1117012562409111638) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772246187) (lf 104463000387596) (lf 15772246187) (lf 15772246187)) (lf 126452897726488)) (node (node (lf 56628540153895) (lf 125357211287616) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695947) (lf 1130494776001740822) (lf 1695947) (lf 1695947)) (node (lf 2039929) (lf 7010510428015306260502) (lf 2039929) (lf 2039929)) (lf 1035927979182309430)) (node (node (lf 837769598262853778) (lf 8265006136212335362102) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769369) (lf 1130514569895690302) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277083) (lf 108864805060676) (lf 3277083) (lf 3277083)) (lf 139646432772120))))) (node (node (node (node (node (lf 548869) (lf 12885426200) (lf 548869) (lf 548869)) (node (lf 11437512780695877238806) (lf 7822320307239519846454) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930377) (lf 1130514570432561222) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211559) (lf 13288210502) (lf 3211559) (lf 3211559))) (node (node (lf 1400971) (lf 954863182198259752) (lf 1400971) (lf 1400971)) (node (lf 140200686117023) (lf 9150539929242110165056) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401323098192) (lf 122054918258696) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3490139) (lf 972885277557784644) (lf 3490139) (lf 3490139))) (node (node (lf 1261056275853246472) (lf 136350985551916) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1035941177349128326) (lf 1117015860944044118) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925351) (lf 118756651761676) (lf 1925351) (lf 1925351)) (lf 100064618266664)) (node (node (lf 100066766635142) (lf 116561655005256) (lf 100066766635142) (lf 100066766635142)) (node (lf 1513254010252492816) (lf 137998776270870) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 136905775325369) (lf 828755799991205910) (lf 136905775325369) (lf 136905775325369)) (lf 954865384912748602))) (node (node (node (lf 1597579) (lf 105558888153112) (lf 1597579) (lf 1597579)) (node (lf 9076653869361651925142) (lf 1116992771199778870) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 7453115184498247565320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408183) (lf 891813892295540772) (lf 3408183) (lf 3408183))) (node (node (lf 1302663) (lf 1035933474257109032) (lf 1302663) (lf 1302663)) (node (lf 12953575613) (lf 8486457146985404858440) (lf 12953575613) (lf 12953575613)) (node (lf 8634112179769926238370) (lf 7453250292487068925960) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408231)) (node (node (lf 1279072873453092876) (lf 8486367059599694495788) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 48933166948361) (lf 8634103170363527299168) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 104463537258516) (lf 811059) (lf 811059)) (lf 837764098019508268)) (node (node (lf 90068884478223274941366282) (lf 139652204838996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400632900) (lf 16443031590) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1711434936395595868) (lf 107762474844186) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 1035937874518523976))) (node (node (node (lf 10000375941) (lf 123151745466392) (lf 10000375941) (lf 10000375941)) (node (lf 105016045559963) (lf 864793388808405050) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853205) (lf 5682272789415183171592) (lf 14832853205) (lf 14832853205)) (node (lf 3440961) (lf 7969876236634862157862) (lf 3440961) (lf 3440961))) (node (node (lf 12013707411) (lf 1144030862041055272) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 9371954905720602493000) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 7969876220142187741192) (lf 1892455) (lf 1892455)) (lf 3424633)) (node (node (lf 1335331) (lf 105565330604086) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 1130493675550572552) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 882786897804951572) (lf 1859763) (lf 1859763)) (lf 1106006)) (node (node (lf 1351139264859242508) (lf 128657893703776) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 52232775721031) (lf 1130496975964553252) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 882790194729222170) (lf 3162371) (lf 3162371)) (lf 126452897726550))) (node (node (node (lf 40134926082057) (lf 12214255656) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564735) (lf 9371927876426256826426) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 828747002958528520) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178833) (lf 909835988728627270) (lf 3178833) (lf 3178833))) (node (node (lf 47832447000599) (lf 1144039658134208552) (lf 47832447000599) (lf 47832447000599)) (node (lf 14295801989) (lf 9150566961834990714964) (lf 14295801989) (lf 14295801989)) (node (lf 57731273269289) (lf 5682263784414951669772) (lf 57731273269289) (lf 57731273269289)) (lf 3408255)) (node (node (lf 55528357437477) (lf 123157785346106) (lf 55528357437477) (lf 55528357437477)) (node (lf 120959836651660) (lf 16845537300) (lf 120959836651660) (lf 120959836651660)) (node (lf 8523800631) (lf 12349259798) (lf 8523800631) (lf 8523800631)) (lf 17046757502)) (node (node (lf 1581229) (lf 8043618185729653817398) (lf 1581229) (lf 1581229)) (node (lf 66526426882121) (lf 1130514568553513002) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260687) (lf 11140923430) (lf 3260687) (lf 3260687)) (lf 1035953267949748324)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630469656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135802505339063) (lf 8412616117599299239990) (lf 135802505339063) (lf 135802505339063)) (node (lf 136354006204616) (lf 1130525565817438282) (lf 136354006204616) (lf 136354006204616)) (node (lf 3408169) (lf 122059347443786) (lf 3408169) (lf 3408169))) (node (node (lf 9887652990688889487364) (lf 1053942375476805672) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 140200551833759) (lf 1144019866924793920) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101296856) (lf 7010501413119470108680) (lf 15101296856) (lf 15101296856)) (node (lf 3375457) (lf 999906876395864132) (lf 3375457) (lf 3375457))) (node (node (lf 102815008776339) (lf 819749695953223724) (lf 102815008776339) (lf 102815008776339)) (node (lf 57729259987013) (lf 1117019159478976598) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892559) (lf 5682272796012252938260) (lf 1892559) (lf 1892559)) (lf 116557292929064)) (node (node (lf 22542605918217) (lf 125357748158536) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107603027) (lf 1130493676758532122) (lf 6107603027) (lf 6107603027)) (node (lf 136905573990584) (lf 8191210135125922136086) (lf 136905573990584) (lf 136905573990584)) (lf 1026922978950807610))) (node (node (node (lf 7158066364012550996100) (lf 981894675969933336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 136902151184567) (lf 8412724203990356328502) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 81372987424776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359035) (lf 7453367401470543560740) (lf 3359035) (lf 3359035))) (node (node (lf 1140957193) (lf 109956934729768) (lf 1140957193) (lf 1140957193)) (node (lf 1597507) (lf 1008916274136924232) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 882806691161735176) (lf 57731139018789) (lf 57731139018789)) (lf 3391851)) (node (node (lf 4228112411) (lf 8486403088396713525292) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874249) (lf 9372063005305799114848) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056437) (lf 9932767252) (lf 2056437) (lf 2056437)) (lf 1026915282369413164)) (node (node (lf 129205167038635) (lf 15435874390) (lf 129205167038635) (lf 129205167038635)) (node (lf 119311307530437) (lf 2056376) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007229) (lf 118757591285786) (lf 2007229) (lf 2007229)) (lf 116557561380948))) (node (node (node (lf 13221666949) (lf 139646433148952) (lf 13221666949) (lf 13221666949)) (node (lf 105015911276715) (lf 8486367067296275890234) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810645) (lf 828744803935240200) (lf 1810645) (lf 1810645)) (node (lf 3178821) (lf 8191327237512327004198) (lf 3178821) (lf 3178821))) (node (node (lf 14161207443) (lf 126450683002920) (lf 14161207443) (lf 14161207443)) (node (lf 117111478853827) (lf 9371972920119112007752) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214755541699262988326) (lf 7969885227341442498568) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539321)) (node (node (lf 6644097059) (lf 119858981978166) (lf 6644097059) (lf 6644097059)) (node (lf 14698504387) (lf 1130512367248523272) (lf 14698504387) (lf 14698504387)) (node (lf 958565) (lf 909808493958610964) (lf 958565) (lf 958565)) (lf 15033491552)) (node (node (lf 103915460059301) (lf 128658162139236) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232641372183) (lf 137999715991588) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 909811794104107034) (lf 3350935) (lf 3350935)) (lf 136348770959446))) (node (node (node (lf 110510650499205) (lf 14227767336) (lf 110510650499205) (lf 110510650499205)) (node (lf 34638576148527) (lf 9371972912422530613306) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202699612319) (lf 693629114774667272) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391829) (lf 108864000032838) (lf 3391829) (lf 3391829))) (node (node (lf 100615985488019) (lf 1144042956669141032) (lf 100615985488019) (lf 100615985488019)) (node (lf 1630279) (lf 9150593983432754987092) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 828747003226963980) (lf 66527500509225) (lf 66527500509225)) (lf 9060024344)) (node (node (lf 125355869642914) (lf 136351925076026) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465223) (lf 138001058529300) (lf 5436465223) (lf 5436465223)) (node (lf 17114800375) (lf 10066984982) (lf 17114800375) (lf 17114800375)) (lf 900819990360948790)) (node (node (lf 1466419) (lf 8633913996089433210934) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 138001461477438) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227927) (lf 13557497930) (lf 3227927) (lf 3227927)) (lf 1117019160754192486)))) (node (node (node (node (lf 1335429) (lf 15704342552) (lf 1335429) (lf 1335429)) (node (lf 105015642841255) (lf 9371846809433940754486) (lf 105015642841255) (lf 105015642841255)) (node (lf 51133398212635) (lf 118755511042136) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195179) (lf 14496366680) (lf 3195179) (lf 3195179))) (node (node (lf 774698310208405636) (lf 954865381221548072) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1144019871287656606) (lf 9371972915721065496640) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7181492323) (lf 6272640657369000624136) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 972886378143219782) (lf 3514795) (lf 3514795))) (node (node (lf 837756402512576650) (lf 8486322023603420708908) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 44535120453641) (lf 8634085152666482901082) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114685647) (lf 7010456383720266088468) (lf 17114685647) (lf 17114685647)) (lf 126453166161960)) (node (node (lf 1333122667058085924) (lf 139651399532616) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 14698586323) (lf 138001058578458) (lf 14698586323) (lf 14698586323)) (node (lf 1007707) (lf 909809593470238742) (lf 1007707) (lf 1007707)) (lf 1144016569262653498))) (node (node (node (lf 2483101701) (lf 1117002666804314136) (lf 2483101701) (lf 2483101701)) (node (lf 16644513974) (lf 8634103147273783115830) (lf 16644513974) (lf 16644513974)) (node (lf 1810525) (lf 828743704423596040) (lf 1810525) (lf 1810525)) (node (lf 3522875) (lf 909817291662245924) (lf 3522875) (lf 3522875))) (node (node (lf 1187981) (lf 1035937872303685672) (lf 1187981) (lf 1187981)) (node (lf 13624713411) (lf 1117002666804428872) (lf 13624713411) (lf 13624713411)) (node (lf 107598678058756990325784612) (lf 972878683709308936) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3482023)) (node (node (lf 6375858207) (lf 8634031084182186917932) (lf 6375858207) (lf 6375858207)) (node (lf 119310502109321) (lf 9371999957110039068772) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056439) (lf 738671709728833556) (lf 2056439) (lf 2056439)) (lf 12483354682)) (node (node (lf 1053944578930204810) (lf 123159932829786) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 119311307415701) (lf 16845979722) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884832141406) (lf 7453223280784909303834) (lf 1720444884832141406) (lf 1720444884832141406)) (lf 1035944471588290644))) (node (node (node (lf 319495) (lf 1053965465221333016) (lf 319495) (lf 319495)) (node (lf 9224227824150620029082) (lf 8412616119798322495546) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690001999) (lf 7453160220494521352200) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260743) (lf 891806191687614506) (lf 3260743) (lf 3260743))) (node (node (lf 5704458261) (lf 1117012562409111592) (lf 5704458261) (lf 5704458261)) (node (lf 125908377182403) (lf 9372062992111659581512) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781927) (lf 8191264170624869285896) (lf 16577781927) (lf 16577781927)) (lf 3391869)) (node (node (lf 15235063971) (lf 128655075131446) (lf 15235063971) (lf 15235063971)) (node (lf 8634058124478159274122) (lf 1130525561388253192) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007253) (lf 972858890352525332) (lf 2007253) (lf 2007253)) (lf 15436144742)) (node (node (lf 11611185293) (lf 136354877866086) (lf 11611185293) (lf 11611185293)) (node (lf 1777753) (lf 1130512369261789222) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 111061680865316) (lf 3383707) (lf 3383707)) (lf 1053962168901124186))) (node (node (node (lf 109960827576452) (lf 15301640232) (lf 109960827576452) (lf 109960827576452)) (node (lf 96111964126363120197550110) (lf 9372062984415078187066) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9371954918371161129118) (lf 91268592222216) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3539285) (lf 999917876880851032) (lf 3539285) (lf 3539285))) (node (node (lf 819742003734659206) (lf 109962706092076) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 98531217785703672605851654) (lf 9371999948313946046548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355992207901063725098) (lf 91268860657676) (lf 13355992207901063725098) (lf 13355992207901063725098)) (lf 116557292929048)) (node (node (lf 125355869642884) (lf 12885606464) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989319) (lf 972858891627593748) (lf 6375989319) (lf 6375989319)) (node (lf 17114783927) (lf 6272631657866327261206) (lf 17114783927) (lf 17114783927)) (lf 1008906381418037302)) (node (node (lf 12282388627) (lf 7822284278442500816950) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865689) (lf 138003608961118) (lf 66526426865689) (lf 66526426865689)) (node (lf 3490073) (lf 1507432) (lf 3490073) (lf 3490073)) (lf 327704)))) (node (node (node (node (lf 1335431) (lf 100061329932312) (lf 1335431) (lf 1335431)) (node (lf 135802505322663) (lf 9371900852629469298742) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357895706) (lf 5534653800828964536328) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3375405) (lf 7969741127546529169444) (lf 3375405) (lf 3375405))) (node (node (lf 1302673) (lf 1144016568389681192) (lf 1302673) (lf 1302673)) (node (lf 21475369022) (lf 954873077937373256) (lf 21475369022) (lf 21475369022)) (node (lf 15369789603) (lf 7453232278088559411208) (lf 15369789603) (lf 15369789603)) (node (lf 3457381) (lf 118754235842640) (lf 3457381) (lf 3457381))) (node (node (lf 8043618172539877081226) (lf 9371783753541599313964) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 48933703852101) (lf 9371981937213971415130) (lf 48933703852101) (lf 48933703852101)) (node (lf 1007735) (lf 90169885884436) (lf 1007735) (lf 1007735)) (lf 139647037456424)) (node (node (lf 58827831877675) (lf 125358553464916) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569875) (lf 137999044706330) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 90170288537626) (lf 2056411) (lf 2056411)) (lf 954873081494143048))) (node (node (node (lf 9463472261) (lf 1026937269984591896) (lf 9463472261) (lf 9463472261)) (node (lf 34638576050203) (lf 9371999931821271629878) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321749) (lf 7453151213295266594824) (lf 6510321749) (lf 6510321749)) (node (lf 3309887) (lf 855785095410728998) (lf 3309887) (lf 3309887))) (node (node (lf 1812111379) (lf 1008922871206674472) (lf 1812111379) (lf 1812111379)) (node (lf 14161600707) (lf 9371927884122838220872) (lf 14161600707) (lf 14161600707)) (node (lf 134155788370116) (lf 8191210127429340741640) (lf 134155788370116) (lf 134155788370116)) (lf 3473779)) (node (node (lf 12819095703) (lf 9150611975841031946284) (lf 12819095703) (lf 12819095703)) (node (lf 118760746303624) (lf 1130484879457419272) (lf 118760746303624) (lf 118760746303624)) (node (lf 2056419) (lf 101165002522644) (lf 2056419) (lf 2056419)) (lf 13422878792)) (node (node (lf 24741897609229) (lf 136354072559706) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 16443490398) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783967) (lf 909828290133966874) (lf 17114783967) (lf 17114783967)) (lf 119856096297046))) (node (node (node (lf 1368199) (lf 1144040757645852696) (lf 1368199) (lf 1368199)) (node (lf 12953559227) (lf 981886979388653626) (lf 12953559227) (lf 12953559227)) (node (lf 69825364451415) (lf 675614717875765256) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244363) (lf 104465953521726) (lf 3244363) (lf 3244363))) (node (node (lf 116558232961156) (lf 1117015860944044072) (lf 116558232961156) (lf 116558232961156)) (node (lf 125908377215173) (lf 1053958868151484500) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498697) (lf 74773770665992) (lf 57731273498697) (lf 57731273498697)) (lf 3506557)) (node (node (lf 12013887651) (lf 109963645616186) (lf 12013887651) (lf 12013887651)) (node (lf 14832672909) (lf 1130512367516958732) (lf 14832672909) (lf 14832672909)) (node (lf 8121147479) (lf 7010456384819777716246) (lf 8121147479) (lf 8121147479)) (lf 15704342539)) (node (node (lf 3154468903) (lf 139654620758136) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603545) (lf 137999850209318) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178765) (lf 12349390886) (lf 3178765) (lf 3178765)) (lf 1035951068658057312))) (node (node (node (lf 352267) (lf 17046683688) (lf 352267) (lf 352267)) (node (lf 106115691405471) (lf 8486403099391829803072) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690018385) (lf 108860778528776) (lf 53332690018385) (lf 53332690018385)) (node (lf 3539287) (lf 7969885260326791331908) (lf 3539287) (lf 3539287))) (node (node (lf 48929945329673) (lf 123156845821996) (lf 48929945329673) (lf 48929945329673)) (node (lf 927851487757353094) (lf 1144034160575987798) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1126029114627145898) (lf 107761535320076) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 126453166161944)) (node (node (lf 88858040197222780681601030) (lf 126456722931776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966972615) (lf 1130496975025029142) (lf 14966972615) (lf 14966972615)) (node (lf 13872496543863466164312) (lf 7305658333195195957270) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1053942377691824182)) (node (node (lf 1499191) (lf 8412580088802280210486) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 138001460625470) (lf 66526426767385) (lf 66526426767385)) (node (lf 3391773) (lf 13153992772) (lf 3391773) (lf 3391773)) (lf 11543085080))))) (node (node (node (node (node (lf 286739) (lf 13422362648) (lf 286739) (lf 286739)) (node (lf 101717107957927) (lf 900819986804178998) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867454554312) (lf 138001997496390) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227943) (lf 118760544075846) (lf 3227943) (lf 3227943))) (node (node (lf 1663115) (lf 981884780365135912) (lf 1663115) (lf 1663115)) (node (lf 105015911309471) (lf 9371900858127027437632) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025212121) (lf 9127657480) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211615) (lf 999906875724660804) (lf 3211615) (lf 3211615))) (node (node (lf 1269787) (lf 139649520484396) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 1035953265466703958) (lf 1646665) (lf 1646665)) (node (lf 2089195) (lf 828755799320117260) (lf 2089195) (lf 2089195)) (lf 100064886702120)) (node (node (lf 126455045701766) (lf 13422477384) (lf 126455045701766) (lf 126455045701766)) (node (lf 12396644407632502259728) (lf 1130525562327777302) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 136905708437720) (lf 972878684648833046) (lf 136905708437720) (lf 136905708437720)) (lf 102263910219834))) (node (node (node (lf 1335443) (lf 1116998268757737496) (lf 1335443) (lf 1335443)) (node (lf 9076626847213796245654) (lf 1144014369366655030) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 8190984947447971807240) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424567) (lf 909828290805055524) (lf 3424567) (lf 3424567))) (node (node (lf 1695879) (lf 1116998268757737512) (lf 1695879) (lf 1695879)) (node (lf 12953575609) (lf 8634031099575349706824) (lf 12953575609) (lf 12953575609)) (node (lf 1876069) (lf 8191120055436793167880) (lf 1876069) (lf 1876069)) (lf 3424615)) (node (node (lf 156136825323532) (lf 7822320301741961707564) (lf 156136825323532) (lf 156136825323532)) (node (lf 57729259970569) (lf 9371972933313251541088) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 107762072190996) (lf 679987) (lf 679987)) (lf 900814488306286599)) (node (node (lf 90068884532267569981440010) (lf 14630469718) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974726248130400632852) (lf 16845684774) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056413) (lf 108861986488346) (lf 2056413) (lf 2056413)) (lf 1053952273028038728))) (node (node (node (lf 11074117765) (lf 125351037157400) (lf 11074117765) (lf 11074117765)) (node (lf 103916399648939) (lf 8043645209526441345082) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810651) (lf 82472499068936) (lf 1810651) (lf 1810651)) (node (lf 3506497) (lf 7969885243834116915238) (lf 3506497) (lf 3506497))) (node (node (lf 14161191059) (lf 119852807929896) (lf 14161191059) (lf 14161191059)) (node (lf 55531042054213) (lf 8486529204579442917448) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 8191237149027105013768) (lf 57731273252903) (lf 57731273252903)) (lf 3449251)) (node (node (lf 2885984291) (lf 109963377180726) (lf 2885984291) (lf 2885984291)) (node (lf 12175256455500754599946) (lf 138001058430984) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1728691) (lf 891794095449096212) (lf 1728691) (lf 1728691)) (lf 1138774)) (node (node (lf 11611234469) (lf 136354475212896) (lf 11611234469) (lf 11611234469)) (node (lf 48934106488855) (lf 1130507971080994852) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 882790196339834906) (lf 3187075) (lf 3187075)) (lf 126453166162006))) (node (node (node (lf 79790579942186610048679940) (lf 12482723880) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35738356244535) (lf 8412724206189379584058) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195679) (lf 7010456377123196321800) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244369) (lf 108863999836230) (lf 3244369) (lf 3244369))) (node (node (lf 84022336846697872777953286) (lf 1117019159478976552) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15369543813) (lf 9371927890719907987540) (lf 15369543813) (lf 15369543813)) (node (lf 66527500738633) (lf 5682272791614206427148) (lf 66527500738633) (lf 66527500738633)) (lf 3441023)) (node (node (lf 125905692565667) (lf 125356808634426) (lf 125905692565667) (lf 125905692565667)) (node (lf 14765555852) (lf 1103472078591655956) (lf 14765555852) (lf 14765555852)) (node (lf 7986798679) (lf 104463671476246) (lf 7986798679) (lf 7986798679)) (lf 17046790270)) (node (node (lf 1417361) (lf 8264979114614571089974) (lf 1417361) (lf 1417361)) (node (lf 48934106505241) (lf 138000118448170) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293455) (lf 111062083518506) (lf 3293455) (lf 3293455)) (lf 1053967666459263076)))) (node (node (node (node (lf 1106053) (lf 15033171992) (lf 1106053) (lf 1106053)) (node (lf 101717107859607) (lf 8486403093894271664182) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007624) (lf 138002266128458) (lf 136354476007624) (lf 136354476007624)) (node (lf 3457321) (lf 13556842570) (lf 3457321) (lf 3457321))) (node (node (lf 9731940485) (lf 1116992771199516712) (lf 9731940485) (lf 9731940485)) (node (lf 864796144299327646) (lf 9371927879724791709760) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1859683) (lf 7305649318299359805448) (lf 1859683) (lf 1859683)) (node (lf 3408225) (lf 972886377069412422) (lf 3408225) (lf 3408225))) (node (node (lf 120407194820755) (lf 8043600165833586163756) (lf 120407194820755) (lf 120407194820755)) (node (lf 40136939708425) (lf 1144040757645852758) (lf 40136939708425) (lf 40136939708425)) (node (lf 2089167) (lf 82473304375316) (lf 2089167) (lf 2089167)) (lf 9060401192)) (node (node (lf 57727112241189) (lf 126457259802696) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107619411) (lf 1130494776270176282) (lf 6107619411) (lf 6107619411)) (node (lf 2056315) (lf 855766399552307222) (lf 2056315) (lf 2056315)) (lf 1035930178205564986))) (node (node (node (lf 1089541) (lf 1008916274136809496) (lf 1089541) (lf 1089541)) (node (lf 12886417590) (lf 9150593966940080570422) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956933029609626) (lf 6051198663690790535176) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391803) (lf 882795693897973796) (lf 3391803) (lf 3391803))) (node (node (lf 5435957261) (lf 981894675969933352) (lf 5435957261) (lf 5435957261)) (node (lf 4765294659) (lf 1026930672914841672) (lf 4765294659) (lf 4765294659)) (node (lf 59930162274341) (lf 891813890416492552) (lf 59930162274341) (lf 59930162274341)) (lf 3441003)) (node (node (lf 6375596059) (lf 8633977040986658373676) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745161) (lf 9150621013826612281444) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007267) (lf 118757188632596) (lf 2007267) (lf 2007267)) (lf 1116987274916986924)) (node (node (lf 129205167022243) (lf 15704342614) (lf 129205167022243) (lf 129205167022243)) (node (lf 117112149942421) (lf 16443228222) (lf 117112149942421) (lf 117112149942421)) (node (lf 1810621) (lf 10335617050) (lf 1810621) (lf 1810621)) (lf 981901276328181844))) (node (node (node (lf 13221798021) (lf 1008926169741606936) (lf 13221798021) (lf 13221798021)) (node (lf 105015911211163) (lf 9150449853951027707962) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 7010438362724686807048) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 972868785957175334) (lf 3162439) (lf 3162439))) (node (node (lf 12013756563) (lf 136347495612456) (lf 12013756563) (lf 12013756563)) (node (lf 125907571876035) (lf 9150620998433449492552) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400238713586106406) (lf 8191246156226359771144) (lf 13208400238713586106406) (lf 13208400238713586106406)) (lf 3187075)) (node (node (lf 11208532131) (lf 123157516910646) (lf 11208532131) (lf 11208532131)) (node (lf 15772246211) (lf 1130514566271811592) (lf 15772246211) (lf 15772246211)) (node (lf 958549) (lf 8191264177221939052564) (lf 958549) (lf 958549)) (lf 15033524320)) (node (node (lf 95119232770189) (lf 136354743648356) (lf 95119232770189) (lf 95119232770189)) (node (lf 65426780905495) (lf 1130496976098770982) (lf 65426780905495) (lf 65426780905495)) (node (lf 3449251) (lf 84669375315994) (lf 3449251) (lf 3449251)) (lf 139647305891926))) (node (node (node (lf 79174032212100) (lf 704552) (lf 79174032212100) (lf 79174032212100)) (node (lf 34638576148511) (lf 9371981919621785370682) (lf 34638576148511) (lf 34638576148511)) (node (lf 1144037465621479630) (lf 8191047997842755108872) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3424597) (lf 111063023091786) (lf 3424597) (lf 3424597))) (node (node (lf 86871553228934) (lf 100067101294636) (lf 86871553228934) (lf 86871553228934)) (node (lf 56630151028807) (lf 8634103163766457532500) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925227) (lf 7010456379322219577356) (lf 1925227) (lf 1925227)) (lf 1105944)) (node (node (lf 1026915284114751620) (lf 139650460008506) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 1130512368053829652) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 118757322850326) (lf 16712130791) (lf 16712130791)) (lf 954863185889493046)) (node (node (lf 3959873587) (lf 9150422830154240180278) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332377) (lf 138001998348358) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277079) (lf 1507408) (lf 3277079) (lf 3277079)) (lf 1144040758518464614)))) (node (node (node (node (lf 1597573) (lf 16643981336) (lf 1597573) (lf 1597573)) (node (lf 105015642841239) (lf 954863182332723254) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 138003205652568) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 14899019870) (lf 3244331) (lf 3244331))) (node (node (lf 81605370723245044590002182) (lf 102260353220648) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1144019321196298398) (lf 9371981922920320254016) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15504023779) (lf 828753600028393480) (lf 15504023779) (lf 15504023779)) (node (lf 3375461) (lf 999907975907491910) (lf 3375461) (lf 3375461))) (node (node (lf 981871590588432522) (lf 837764094462738476) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 57730333745223) (lf 9150593986731289870426) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114652879) (lf 7305604288900155785236) (lf 17114652879) (lf 17114652879)) (lf 128652189450280)) (node (node (lf 10920940888539839889416) (lf 14227783764) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14295916739) (lf 1130507970409906202) (lf 14295916739) (lf 14295916739)) (node (lf 1007675) (lf 8191264178321450680342) (lf 1007675) (lf 1007675)) (lf 1026926277485690944))) (node (node (node (lf 4630585349) (lf 1144024264971190296) (lf 4630585349) (lf 4630585349)) (node (lf 136352328261814) (lf 9371972910223507357750) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321755) (lf 7010429355525432049672) (lf 6510321755) (lf 6510321755)) (node (lf 3211583) (lf 90166933454884) (lf 3211583) (lf 3211583))) (node (node (lf 1187977) (lf 1117002666804314152) (lf 1187977) (lf 1187977)) (node (lf 14161584323) (lf 1144024264971305032) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 999900281473581064) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359091)) (node (node (lf 10671579287) (lf 1026915279752052780) (lf 10671579287) (lf 10671579287)) (node (lf 118760746303684) (lf 9372063007504822370404) (lf 118760746303684) (lf 118760746303684)) (node (lf 2023651) (lf 8191102047635353419796) (lf 2023651) (lf 2023651)) (lf 12483387450)) (node (node (lf 8633913990596238000266) (lf 125358956118106) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9003002018649834406084) (lf 2007120) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1720444884832141374) (lf 828753601236353050) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 1053958870366240852))) (node (node (node (lf 581639) (lf 1117015860944044056) (lf 581639) (lf 581639)) (node (lf 9224227824150619963546) (lf 8486403096093294919738) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701911) (lf 675614716265152520) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293511) (lf 891817192172601406) (lf 3293511) (lf 3293511))) (node (node (lf 10000416900) (lf 1144034160575987752) (lf 10000416900) (lf 10000416900)) (node (lf 14295834821) (lf 1008922871206690900) (lf 14295834821) (lf 14295834821)) (node (lf 15503777959) (lf 909801898499457032) (lf 15503777959) (lf 15503777959)) (lf 3416479)) (node (node (lf 11476983971) (lf 136351656640566) (lf 11476983971) (lf 11476983971)) (node (lf 14832722117) (lf 137997836943368) (lf 14832722117) (lf 14832722117)) (node (lf 2023543) (lf 6051225692985136201750) (lf 2023543) (lf 2023543)) (lf 15436177510)) (node (node (lf 12684992653) (lf 139653412798566) (lf 12684992653) (lf 12684992653)) (node (lf 53332287348821) (lf 1130514568285077542) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178761) (lf 118758262374436) (lf 3178761) (lf 3178761)) (lf 1117012563684425818))) (node (node (node (lf 1138699) (lf 15435874344) (lf 1138699) (lf 1138699)) (node (lf 96114251527134608856825886) (lf 7822320312737077985344) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144037465621381278) (lf 93467615510536) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3359063) (lf 118759604682840) (lf 3359063) (lf 3359063))) (node (node (lf 13745439023113) (lf 116559775957036) (lf 13745439023113) (lf 13745439023113)) (node (lf 98531217821735768226848774) (lf 1026940568519524438) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288167125515646877738) (lf 93467883945996) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 9060401176)) (node (node (lf 1368103) (lf 119859653066816) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 16442900502) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 828752501456273430) (lf 16577781943) (lf 16577781943)) (lf 1026920779927552054)) (node (node (lf 12550824099) (lf 864791189785149494) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 16443179112) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522841) (lf 111063425695806) (lf 3522841) (lf 3522841)) (lf 109955994943512)))) (node (node (node (node (lf 1597575) (lf 1116992771199516696) (lf 1597575) (lf 1597575)) (node (lf 135802505322647) (lf 1008906378532274230) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584816600607743361050) (lf 5682227753418909384712) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3391789) (lf 747687705076613156) (lf 3391789) (lf 3391789))) (node (node (lf 1695889) (lf 900825483422728232) (lf 1695889) (lf 1695889)) (node (lf 21475369022) (lf 8043735289215570313288) (lf 21475369022) (lf 21475369022)) (node (lf 15504007331) (lf 7969741112153366380552) (lf 15504007331) (lf 15504007331)) (node (lf 3506533) (lf 122052770775120) (lf 3506533) (lf 3506533))) (node (node (lf 1812111373) (lf 7379562415175108132908) (lf 1812111373) (lf 1812111373)) (node (lf 57729796874309) (lf 9371999951612480929882) (lf 57729796874309) (lf 57729796874309)) (node (lf 974947) (lf 91269397528596) (lf 974947) (lf 974947)) (lf 139647305891880)) (node (node (lf 58827831894059) (lf 126458065109076) (lf 58827831894059) (lf 58827831894059)) (node (lf 981901281160872082) (lf 1130525562596212762) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2056379) (lf 91269800181786) (lf 2056379) (lf 2056379)) (lf 109960223178824))) (node (node (node (lf 10000343173) (lf 1053958868151468056) (lf 10000343173) (lf 10000343173)) (node (lf 11585104751532957909034) (lf 9372062982216054931510) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 794717) (lf 666607517010395144) (lf 794717) (lf 794717)) (node (lf 3350935) (lf 972878685722574886) (lf 3350935) (lf 3350935))) (node (node (lf 1812127763) (lf 1026937269984591912) (lf 1812127763) (lf 1812127763)) (node (lf 15235342531) (lf 8412724213885960978504) (lf 15235342531) (lf 15235342531)) (node (lf 134155788370084) (lf 7305793433487435923464) (lf 134155788370084) (lf 134155788370084)) (lf 3252619)) (node (node (lf 14966579351) (lf 9371972904725949218860) (lf 14966579351) (lf 14966579351)) (node (lf 118760746287240) (lf 1130485978969063432) (lf 118760746287240) (lf 118760746287240)) (node (lf 2056403) (lf 972878684514615316) (lf 2056403) (lf 2056403)) (lf 13422911560)) (node (node (lf 59926403964941) (lf 139652607492186) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002018649834291348) (lf 16846143582) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114783935) (lf 101165405175834) (lf 17114783935) (lf 17114783935)) (lf 123154362794070))) (node (node (node (lf 1630343) (lf 11543085096) (lf 1630343) (lf 1630343)) (node (lf 12685107373) (lf 1026922976333447226) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451407) (lf 84671522357256) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260747) (lf 891820490707484740) (lf 3260747) (lf 3260747))) (node (node (lf 116558232961156) (lf 1144037459110920232) (lf 116558232961156) (lf 116558232961156)) (node (lf 117111478853765) (lf 1117009263874195540) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273498665) (lf 8191327221019652587528) (lf 57731273498665) (lf 57731273498665)) (lf 3539325)) (node (node (lf 15235113123) (lf 116560715481146) (lf 15235113123) (lf 15235113123)) (node (lf 14765605060) (lf 137998105182220) (lf 14765605060) (lf 14765605060)) (node (lf 8121147447) (lf 8191048005539336503318) (lf 8121147447) (lf 8121147447)) (lf 15704612970)) (node (node (lf 4228243499) (lf 7379535399074901999670) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348809) (lf 138001058709546) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162383) (lf 111061815083046) (lf 3162383) (lf 3162383)) (lf 1053965467436007520))) (node (node (node (lf 614411) (lf 837769590141796392) (lf 614411) (lf 614411)) (node (lf 140200686117051) (lf 9150485886046581620800) (lf 140200686117051) (lf 140200686117051)) (node (lf 12986944728738600517712) (lf 111059801817096) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359067) (lf 891820485338775620) (lf 3359067) (lf 3359067))) (node (node (lf 1261056275853262868) (lf 125355869110316) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8486430125394151096454) (lf 1026943867054456918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742821) (lf 108861046964236) (lf 7315742821) (lf 7315742821)) (lf 136348502523928)) (node (node (lf 88859811084653856798556166) (lf 128655746220096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695943) (lf 1130507970141470742) (lf 1695943) (lf 1695943)) (node (lf 1693419988264583272) (lf 7969741119849947774998) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1116992772475125814)) (node (node (lf 34638307581975) (lf 8486367065097252634678) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493385) (lf 1130525565012131902) (lf 123709622493385) (lf 123709622493385)) (node (lf 3473693) (lf 118760409858116) (lf 3473693) (lf 3473693)) (lf 900814488306286616))))))
set_option maxRecDepth 524288 in
private def p28407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16744434a2b83222f0a4f2c59d0b32167c515826913c93fbe5da8eed17653fb62f2863b8d6618ea5d1cba91fa22e8a7f5c0b117713fa67d0813903fe2ec230dc68b0c353f9e0608fdc9fcb012c7754fe382923f8c13a823d17413f8e2cc859b1fc318e435f860703023f7e26285189fa305447e840f180b603c27eec05b027e03ba7edc0810b36167c0e581b48c07180c04b4fd982a205aa7ebc5e1012d3ebe0428fae9fab3ec41504fd3816a07aa7e8c59b0b3e02140e381b69f9f009c08d4f69829e3da27d2c2a717592eee7d28bba9f9b15ec11a4fcb8af608e27e4c0bf01cd068e11e81a29f8f10dc1c7845108353f162288b268c1f01f40d141959f36065430786c89f37152c7cd4119810616742cf81eb013a04627d3c0830b3a167c7d34fc384d20a6a7e0c5a90b36167c0dc81da9f5f166c2cf8fae9f7f1b94317c6d70c5d3ef635986189f232e2c2cd881502ea2d965bc80f71f222d927ddc1e502d53ee602580d69f6f02c45ce4fb5971a3ece05a81d503d53d5e04080b503aa3d5a7d8c6c50c893ebe0ab81b89f5b205406a89a09f5715fc7d4c5a50d861b5c36a460f8d6a183a7d3c01302353e965bc80fb16853dd604e80a51ee93e8e02d80c101e13e860ba8b788b03152c1c683f5087216022e8c5d10ce53e7e77e84809f3b16642cf82a705213e6e2ac857e9f331b94340c6d70d013e5e22e89ae8d8b1b1c3624f958bce025a762c17517292a6633d86950dd119b636b866c940306e45f049ed8532166c2cf8a0113da3b1251ec0550b36167c7a3817d1efe2e4a500c5990b3628041338271153128062cc859b147a09a450049ed84d627b22dcc56308ae16e27c9c4db1d7905d609b81749f23020c2ce859f0186046a5a0c1ef04e20902370c6e30dc23cba239c4731681173605985cc9e8702740508f429f0f3e1c5bc4f5d812e3d7430a46138d9e184a7c7c59d0b362f947768be29f1b1afc3034f8b827a082c07945d98d7e1762079c05b01e53e2602980971ee203aa316c6e30c593e1e0958b8a9d7f14a42d28ebf0d6d17562ea85b89efb152c2ea8f2e9ea314a47a886968c0b01f402a81491efa06943028f6f8da2185232cc0551ef9195e1be8f788c07177c36785dc8b9b020401e80948b97196404b85cd0bd1171e301860b0b8e172c2eb86571edd3e162f180969edf3dbc0344f83812e0bd42f18f818d7e194a7bfc14503713df60a4817e9ef70ac41e682f89ef316742cc84789eef009c0dc4175810605d2604ceed18110006033800101cd3dd601f806e9ee71afc2f64f718bda1afc2f14f6f800a0bd27b6c07b00fa2e4a7b5c0811e853da602e820903093d9e35985fa9ecb167c2cc82a704120a427a9cf530c053d8e09580e69ec31b3c3014f5f8da217e2327c6cf0c9d3d7636885e09e83150429a805b00ba089c7a04f5b813a07aa7acc0b300dd3d5e02380949eab17bc304c6b30c1117ae07380670bd63d4e36785d69ea31b8c35b4f4f810a06d276bc0871dad3d3637286ad8dae1ab27a2c60b012e172c2f341758b3e16747a2416d82da00540ba4f4b8b3e16747a4c08302310cd619a8b4e9e8f05240be4f45819204727a1c04501293d062cf8599014a0a5a79fceb30af93cf602f82b306013cee00b802b02d53ce62db85d58dc21754369c6d30b493cde2cf859d0106047275ac5591d6918ae2aa82d7089a0eda2e9c5d30c55056e0ac815b0a91161e2a884030b0d16061d386730b0217462e886ca9e6b15542d84f33858a0d9a798c55b09c215f2797c5591e2d3cb62e3866507093cae2b382f107a13ca621f84809e4f05041494f258ae21544116858a9e471a4c2e8864705393c860aa802c9e3f15942dc4f1d8c82188e37186229e3719b436b868e9e3310f42404f178b2216e278ac54b0b013c4e22385b09e23039410146bb8d7614a2337c6c70cdd17d62e885f48cff1b8c33f4f0f8cfe1b8c3604f0d8aa2161a2e7c5cf0c4e080a785c66b0cef1b8c33b4f098b3e095412b81f703653c1e78185489e0b07a40554f03804e00a42524f0182be06ca326c56b07c6171607283d287271134171835e85930e341c982c9001a193436785c49dff111c1a8835e9dfb1b1436386909df7154c25e4ef98a9e0f641c583a49def054c0a88ee69deb3b9c779c08502a206ca0e6c151039a06c2778c27f04a93bbe02c80b700dd3bb6043837705760d52775c0c101ad33367758cd906263332775cedf19ba0c5c6654ee981ae009c0b842598b3e097c12c4ee78b3e0962772c09d013e11c2771c5991dc309842d84edf86520c4466842fd80be0bf276ec6b30bdd3b6e2d2869b0d8e1b620aac15302aa152276cc05f06ee0bf276bc37906a93b562b6846e9da7017c2c3856f06093b461c080aa9d9f031c1cf4d4988960d8a689cd531a260f1c6a44ecd80b201ba765c44b06cd1636202858c9d9315442c64ec78aa215b42c54ec58b32166c2cf8a72969f016405b807088e72d3c20b8b5488df11cc054846e9d87169414d86d50dae190a760c55f07f6160275fc6e30da53af62a5857f09663aee36186998dae1a6275cc44b0b613ade21b841a9d6b15fc2db8eb38d823ac637186e09d5f152c2ae83e90b013ab606881169d57152c2af85809d530e5c1cc802c9d4f165c0f78267047d3a9621b859508a20e3c20c4ea382f606522bec54b0af9) (ReplayFast.packedGroup 6 0x17c77684c5179a176c6078bdb17ba2f3c19681df047a025c53285df0d9e29743328457070d303e096888700f601440f080970bc21b4432d8bfb065a0d1c6074bfb80a228f22edc5db174d2f362cd859f010a06d45aec1e70155176e005812d00f601440f080970bb617840c8818d0da2303c5e685f90c2a00247e88bea800b179c002837f17f117767ab8362800b179c4438051025a0da4051807b0b36167c1bd837f180a2f540f080970bbe178436786d10bba17e430a865b068e00140048be31fb606d45ae81bb0119179e1768bc90bce2f4c1b6888700f60dec5fd82b11eda29542638c009edb194460cc6d10cb60d1a5c4c0510bc61afc3298f4505e5179e1bd812d06da01ec02885a71712025c0ef81e10bce2f3a5c4c37b014e0c541b68887023601442f085e30da21afc2fc86531e8a0bcc5478f6d16f72e242638bdb079a2dea5c4cc19079a2e227b6c0ef025a028c03d859b0b3e009c05c81b9021608f45d44f4585622ed2074c0971ee203a2156c2ad05623cb46054f41820e16642cf8f871762086c14b4f2d8b3a166c604c08706a9300e02e80aa96bf2d7c7ed8be6979314f429a85990b362e8a5dcc0870b3a166c1aa82b5003e02ac05a8eca976714f429a85990b36146432b84d896b701442cc859b0a3213145ad8c129747136428c48879746221a5d6c11b1ef12e8e2ce859902360e0423c4b8d9eca2fca5b2c051012e177c3678665062a0e12443c887177d2d6e0c885da94ab0dac02882b114a92a3e0288a55862a0bd251ec0971e5a177a515c0b506cd287e78282a71e81221e20b859d0b362ed444389f1810e0dec00f835493db169c1b14887882e046c2d3859d0b362ed4043837b06aa0ad41b386b9816a02aa334c60b180d046e7f5811a8bd33ebc5ef41458bd2025a08dc11b028a02a425ec60b176512b607b80e882370bb40a28faf023602a405080610b4e14b42ce853d0b36167c334837506e20db46088be7173a304c605814106360d545fe82b5047a0cec25e8c0306ce29542568f57179119a6054859b0b321464262814502363ebc7b681290142014435c888718260c543348384910f1ae4054859b0b321464262811b028a3ebc7b68129014201442ce831b0cd2221c17a82ad05620d545da48879eda04a432986bf0bc6025c0ef838517cd19a62ce859b0cce19a435f863f0ca617a417a8097055a0ac40ef835517c91ae65d881451eca2eb2305c5990b36287a004c1df047a0024005810b068a069a1c1c3cd1f110d0e2ef8096828b2e9c1a18bbf023605145c541779eda2e4c0a485da828b28ac0bb80a90b32166c28c84c5025201442ce807b028a3fac2ed837306ea3fba0a2c0a10b36167c0a28149070517ae1b98c0a82ef05dc09e8ba703c22ec22f2cc09181905de0bb8b788bb73d140bf434382ee04fc5bc4177825201445d38177068607840ff85e50d72176c05685eb16b6181c7ed86bf175218e444345db825207fc0f085e50d7201442f5860b0c0e1a2c35f85db0c7209d411e8ba3006a2ee403489e5865a2f0a43fcfed012d1ae608d8b8a8bcb07fc0f0811b025202a4028818d032217945c68fd11fc62e4a2f2c18d03fe078409480a900a216642cd8ba3029208f47f0827486872ec42f28bbf174e046c5c58a2b1f4a0d0a1c1c1b9175105de08d81770bca0e0c5c545e582822ec21c1cba7145605dc5df8299174e02a405085a70b3a166c2cf83430706179403d8129015201442cc859b17fa02c41b780970bc61afc3038fdf02fd182636b86b90a510e0e0ee8be103723f6c015835506c50d0e05f8ba700a2169c2cc859f052207f41a1838303ba2ea42f3cfdb06c50e0e02880bf06862ed41b9807b025217ac305868b0bce3fac04b4343825202a4050859d0b36167c7768355176600ac1e681b901d62ea42f781dd0c123d1a0bbcba701c6046c2a0853504ca07fc11589e513da05dc5c58343070616642cf88910f0309a443f4383832230621a1c1ff03c201ec1a18bb3177204a4028859d0b3202c418a836d012e177c367846f0cca11ec1c3434380f604a4028859d0b32166c7768bb508de0d0c23d8bb90162025c2ef85e30d9e1afc33285ed0c0e0e0c7e480650bd505de0ff89e503c20a642cf89f102ee09a45474177823604a405080510b3a16642cd87811efe0f34228845b173228c47768b65012e178c35f8d490c0e05dc51e4f7f8b32289a5b2c11b1f6d27c64f281090b32167c4f88a8f88ba278a523c59d0b32167c4f2826704d629924fcc59d0b32167c4fc8a8f04e2291a500c051031a00d40334887847a09d22f2c0a10b36167c0a28149140105de08d818d1f69046e0bb80a90b32166c7d78f7f0bca046c1b783750a32135c60345e580fa2ea208dcfaf175205d45b28feb1efe221c7d08139025202a405280a100a216742cd859f0236009c01480b906aa039c2f786b30bca195404b81df030e2fec26284d71ef62fe27bfc13b177d287e26b8518910f221c0bbc177174d221e0fe80a5014216742cf8fcf030917ae050859b0b3e3d1c0be8f7f1751000602880010d16182c0be8007000617aa0bbc13b02ee2efa000c0510bb617c4000417794563fa40ba81390a8214d40bb822b0b32221c4488fe902ea04e42a0853502ee08ac09d85a708ba114c2458a1e910f28ac7f481750272150429a81770456)) (q (ReplayFast.packedGroup 6 0x178c5b786bf01ee17b4073834503fe2f520cfc00507020d541bd8369014600347f5811b0b3a16642cf819f0a5a2e6c606807d03be05d408e8b8301720f3457e8a5d055b09c47c4419f85e63ebc002838106aa0da405380a31fd6046c028859d0b3e0ab40ba811d004e02e40618187098a29540cf865503be1acc5f48b7d16d217bc1e684ac855b0bcc7d7800507020d541b48feb1726077c15642f3800a0e041aa837b06d2028c7f5811b0b3a167c1798bd70a5a2e6c60681e100fa0e0a179c00507020d541b480a3023616742cd859f0b9205d408e802703720bcc0ef81e1179d0bce158807f062a3fac028819f012e178c35f865316f60bca2e4c00507020d541b48feb171e07840cf84c717410036002811b001a02b67a58b96801b001408d80331fd60034002811b0b9202b43058f4b173102b67f5800d0b9202b40ef807d000a046c0288bb306aa179404b85df0d9e19947f589e5070917267f5800d015a077c03e800500a20db418a8bad06aa28f2019cf4b17390036002838106aa0dfc1bd8369014e028c05681df00fa046c028859d0b3e025c2f186bf0bda00341a28033173a0e1c0ba811d170a02e406183cd095a2dca1a2c005023601442ce859f173205d408e8b81004e02e40618b6f01ee039c0fe81848067001408d80510b3a167c1568b9b181a05d408e8b830172030c1e684ad16e10036056807d03be00141c0835506d2014404b85e10da217241bf837b014600342f48bd90b96302a006c07d000a3e4408d80510b3a167c5cc8bd5180a04740a483450172030c006803316dd17a6002838106aa0dec1b480a3023616742cf82ad173630345eb838382ea04745c180b903fe0e0a056c005023602b47d78f4b1725163e32785d6815b02b4002811b0b1e2f2402f82ed179a3e3c5f38bcf17d601fc1b581e1065a195c1aa8bfa8b1f02b400280a306f60e041bf858f097a14b41aa81e10b9502b605680b116bd172e03f8369000a014404b85e30d7e194c1568b9d070e2f4c0ba8f7b170912f6002811b0b3a166c2cf8b99097a2f8a2c7c005023616742cd859f171e12f45e7452d800a046c2ce859b0b3e2e6c5f284bd9eee04721aac131026a2e1c0ba8b9e855b01fc5b2419f80a201fc2e58a54800b2f0c00240639ebe1942002c005016202b4443859d0b3e2ff45af823d11320014443859d0b3e018c4104009948e27e2002c11b000a00241b4819f0cd2067c1b4837106ea16742cc8c1118162ee423a419f86d216742cc836d06d6179423a860b17723012004c0050236067c1568009000a19a41bf8c06855b00240028b8d001200147d7807b06aa01442cc859b0a322f9c2628bfd055a304c0ef831b1f050e1e1c08c1086ab00240028faf110e014403d837b18162ff45f382b103be025c60c85e08013001408d8009033f04b47a04009833e001400483551eca2eb45fa4355833e0e1c08d85990b3e0a4c00488870b4e16742cd844f091614b450f81e50faa0674395419f833e002425e8004833f067c5d841b58102021c1b1419f800a00242cc859b0a3213147d7831505da221c03d805100c216742cd859f0bd62ea404b823d036a1e24529835505960cea004c00500123d940cf837f17dd0e1e0028f650bd1067e00480051eca0e045fa8009000a046c2cc83810b4e122c1328f411f5e221c03d80510b3a166c5d48387012e14b40cf8b1f162a115c57c452d8b3a16642cf8a6514c6115c52e438786f62ed42f086d10cb6221c03d82b1068d00260028faf110e01ec028838106f60dfc296838717f22f8c60281df012e178436885f90c2a196c004452d825a04bc5ff438780f601441c380970a5a163c0ef8bec8b1f00147d7852d17bd0e1e2968315070200147d785df0d9e19941c38bf506f60c545ef8bed110e16742cc859f171208f422b8a648a5b0dec1c080051f5e0174443807b00a2163c04b850d0316061c107814f0a5a167446381df16fe30043888bc6918f16745f58b7d178a1c461e68193118d17ae5d881df1751163e002831500ba06d4262818b041e2efc5bc83cd171114b65ff81df17d106d62f186bf0ca63d145474005823600141b481b51792195c2f541b586d20db47bc85e4800b06d40028ba70b3e046c2cc8293054e0994443852d0b3a14d42c78a1f0b121f6438887d70322152c75a4bc3823616642cf8fa5052506d608d8599000a167c14982a717e600141c08bc306fe167c08d859905260a9c0da8bee978704bc5df41b5800a167c08d859905260a9c0da8bd096b707747a341b5800a0dec051859f0236166414982a700f62d6c0ee81b517e20ac45e18a54836b166c2cf84c703ca06d45f54bc3910e01ec7b64b5b823616642cf829703fa014404b85e30d7e194c3038b5b151e002c0c04b5b898e2f0a002c00517fa001408d859d0b322d6c1b484790bd70da42ce859b17923bb42f58c1096b704b403d800517b6046c5e4805f179a2f645f381e102922d6a004c009068d2f6e096800500f601441bd837f18162f6460382b103c2025c2f186bf0ca62f4c17a831b18252f4e2638c128bcf19442edc6d10cb50016002811b0b3a166423c8381000b01ec2f380050bca176c5ff8bd317f204bc02f811b179a30045f0832d03ba2fea2f2c59d0b360dbc1b585e48bb70014096888700f6046c028859d0b32166c2cf8bc90a32) (ReplayFast.packedGroup 6 0xa9c7d981eb0376042c3028f6f098a3f5c1b482ef060638c22ecc1911f6638d2000c0011b510c1601380d685e706446e64037855216c2000cdf71bbe298c000818d006e07740a4823d034e185c7b982f3060a35ac7f28dd4806f3d5c6ea400193ca0002017c1dd00fa015430b8f6f0bb23e347eb806700d619641b4803700620c1c17784c51a121aec68540019bbe298c00089ed1bee07740a4823d068a069c18286170bb200ba4f6cdf703ba052403e8055047a069c30b8f6f1eae17647c68fd71402019c035865906d200dc18382ef098a38b435d8e30800327b46b581dd000207fc6fb4a638c6e36a250fc36f1b9118de50f863718fd291e52381ea94bb126477d4a55827a0a9c105828e8c6f025c31b830494a704ac6b5417d83ba052403e80551f0a3e547c6861b02f9291e0dd810a943f02dc63f49f9886e182a4f6c12d0256362a4f2c12d1bed231e0eb8eb89133075c2d84887852a07c4773487f82823b42410c50901551cae15c82ea842f087c10b85488e230df418146e3893213f236fc37d05f91b7622683b883033d540c046db83b216c236cc62d0da51b5e2a885b08dab0acc15646d1803a05aa367c1491ec2184c0bec17d034e07f411d828e8d8f11342d846bf9c160dbc2e08e0c8d7b05540b9460380a23d4c30146bb85660bfa35bc5c1052917ee3018f550bf51ad609e80f28d67082c11746b18c920a7215cc2b9056e152231bc03f1d9917560608f7501dd08a606080ee84433dbc31b419f844214ec1144079826a067a03ac07900e90e462c885d485930e4416445c780ae171a0bbc05502ed068e03e81a28d570dcc7bd46a98b223df2353c5911d691a8e2a88ed28d3b012c774460583ba181234dc597168111ce00284728d2b012c0b546938b223c7a2c6c32b1dbd13de2cf8ef080d315442c6405180a201a2033c05100cd01ae028806a89eb164c27a44f38b2613da278c59309e512de2c984f0883b165420e44198b2a106225ac54d096906962a684b682fb01540be410b80fa069203dc07b02150bd602b82f485f3015c17c42f780ae0bda0c0c055030105fe02a817e81d7014c07540e780a6039a1a3c07f068d0ea62a783a88757153c1d543a78a9e0e9a0d3c07d034d15fe2a5857e8b6b16442da423f8b2e08fa20fc595083d106e2ca841a8d17165475b42438b2e090a120c5970481160e2a58582874b153c1d245b78b2216da2ddc5910b7512e62a684b88963153425844b38a9a12ca344c6c70d751a1636386a68cf31b1c33c46278d8e189a2f9c6c70be5192e363869a8c731b5c31c461f8dae187a2fec6d70bf90d0e36783428c93192c32446358c9618d2310c64b0c41184632586108bef192c2fb467b8d2a1a4a339c6950d0919a634a867a8ccb1a5433946018d2a1802331c6b50d61196e35a86a88caf1ad434e46078dc6181a329c6e30d55193e37186a28c7f1acc34445a58dbe169231ec6dd0b4918e636a85a48c2b1b6c2d2460b8db21692294c6bd0a51181e35b852884eb08f409681df04e9180e02a8b5a8bf702fc0298f628bf316547e345b98b2216e22f8c56f0b0d17be0428f00839b02140e644bf8aa612fa0c2c05d0309062602e8188830f01740c3418b80ba062a0dcc085037106c604281b0836702140d941b7810a06da12ac59f04a9170e2cc85c2877315541dc442d8b3a10b227ec59b09f910be2ce842e88631674218442b8b3a10aa17fc05f05fd03d602d80f480e70164039409581020252077c05b01dd130e2a984c28983154c26043bf8aaa0efa1ddc55507750ede2aa83b6877b15541de407180b201c22c4c5510b11162e2a8858a84b7167c12d42578b3e095a129c59f04a517b60418eac822f020c08b411581060452219c59d08650c0602f83008607017c18145eb8ade3c322f4c2bb1db117960208b4e8bc700145aa45e1800a2d4a2efc00516a1172e0028b4c8b9300145a5452d800a2d1225ec005167d12b60028b3c88b700145a44387800a2d5a017c05500ce00bc06b4383987a047c6124355894200b21a2c0c1060b340408f8d2a85e704b402a81ff1f9109ce03d8272833f0bcc7c480eb08be17c40cf827885e7117422d887f04f10bb602280d6855b017c18242738216069c7de85fa833f1a2c31e417783c204b411e8f4704f2181c35f863880df18fc331403380663e9c02c806f013a3d2a0bac005168d047604e809f08f1046e1898f8282333d740d340b980b2010403840ad806627b404bc03d00b23d62046c0411ddd01d6301808c806700145a1400d808601d2004c0ab004203ba002c00d001200cc08d85990b3e0a5c1048005172900ce00480050236150429a85990b3e0a4c14b82a71d8a089a006c11b1e950026002811b015a001408d8033012e046c08e80b9001a2f2400486570bc90036002811b00ba182c6018f051732079c08c40098b36166404b8519098a00347f58005023601442a085351792017c32b8bcd1e0a0d54004822b02ea2e3c5d081e1032205da05cc2ed01722f2208ec5a7036902e6002805d0236300c78281e702322e2a04bc00d1fd6001408d859d0b32167c051836906f60e041aa8097033e2e741c38c0b02ea047403f8b8501720f3457e8a5d04e60ab204bc00507020d541bf8369014e028c7f5811b00a216742cf84bd173201f40ef8175023a025c5c080b90186))) (q (q (ReplayFast.packedGroup 6 0x1c5e75586c3173218e2383c43f07da152c2cb87170c721b0c75587068e2f021c04286e30a021c5a5f1c08100220214011817103b52f861ff83b68f0f3aac1f0878697bf021c04285010a061e44371878c97bb110c2d84bdb889206d25ecc54b04e21a9a3bbc77704e21faa5d8cbd9037a2ec46d94bd999ce33ac0ff8cee97af154c2d84bd58e9608d25e9c70302ca1d4a5e8c19d0db12f3e24984b2974302145d08bcf023e34825e7c081010a33da5e6ce211aea07fc70c4bc3871a0e9a3a5c023030a2eb45e187330022026476686f1176a1cdc381874b02122f340728746979b020c6ac8c4502f601943ab85f10e7d2ed60438083088a2ed25e1cbc317931bc406a8742978f15ac7884bc380460614010801101ae2f0a5e2c38b07ba0e9a5e1c09900223b343818bbf9a3e30b40c88d32977311042b580e507ba03541e98f0b074d2ed61ca843097670044011816a976336c40ff8d56975b028401080f49723020c6cf46d98b2e0214041824317221b625d4c501033a090c27886338cc618ca5d3c6150cae12c25d0c085010636825cfc7d904e21dca1a2c34509e12e7608487d49737165c31c4b998e4614043af4b838b2e2e0a5cac55f17292e5e692811f19f5173e2e786e6972b080c78a85d38ba61b325c9c087010a1404281877d0dc61dda5c7c5d1074d175e2eb860a948f291c1d24b8d8a9615f436186990c7214842594b89823e34125c3c157030d2e1628f852307a12e0e280819d0da618b411f4b8182ba057c2a44b7f9d4a0f842288b7d8d022dee347848096f3053c0c340e9817e03a25b9cdff08fa38025b8c139049e04525b7c5610b6d2da61bf83028dc31b843604b659d7615fa5afc49303492d6e2a58fa91d552d5e7cc841a96ab08bc2c54b53809603725a8c67b0c7903a602980e8969b013c016460f828e06f43074b4b8aee15225a4c137019203d252ac37714a92d1e13d81f104a52d1624884b296870e2c1eb83a69683193c34b4b3f89022cf633d86e8963f19bc3734b1589d215f257ec449076d0386061811481b7038400980da95f3150c77d4a8f872a18aa532c395076d298e20089ec94ab0aec17f4a538962192c3574a478cca18f250fc453140310dc24049ed888a0e541dc49e5872a0ef2367c59b0b611ae6223855906a21ae421546bf872a0b8c1de46bb88ae0f8424046b9889e16d2359c66f074919f630a866309e51876329861c8cb30b8c260463b835a096231bc3d5091118c633786308c33111c1a8842a8c2f127401646138ab23c5436086059d6216d22fdc4530839176633286cb1e29175e33783a68b1f156478a4529893a126c016445f872a10aa213c25f0b6108a621c8228883f3ec414e4369848a16c21aac3db04e90d1633186148687099414e42f3893212fa13ccfa90af909de0d6825284eb3ea478a42738bf21a0c3628f148477124c2794229871a107a0d3c01302d505f62d7835e8293111c218413585660cc417e41338996196c294410b847a09e205ecc09056a3b2a03ec0bd025601f205ec0bd1aba04cc6e140bd826204b409a8d5e80fb04bc0968d8c80a30bd42c7805080f304dc064811480cf109c2f640558a920554016849b02e500be08a8f4901a210aa000cde70002019c01780019b52298c6ef8055000101ae251835480ab07740a4805500f201ac04e8129028201f41a18ded1f2a0a9c2eb406b80f202f4085822914a60d0c6f682a700d605f2085c0bd1fce01e40ee814914a6042c0a481dd00fa01547ca861b034e08ec6f682a70b820a4a085c36914a635ac35f80bf1bda0a9c1498479047609da03cc0bd13ca01e4085813f05e637da085c0bd00f227940a480551bee050c085844f0292077411e81a70c3218ec30b8f731c1635ac1b680bf01f607fc13980eb04ea09e42b1838f07a20a84324867c80f308a403c42f3829201541a1810a80f327940ee814900aa01f46fb823d02160d1417980bf03fe09cc03c8e0c868b05246fb89e500aa042c0a481dd047a069c30c863b06d235ac05f81ff04e609e420985b308f109de2098272817b01540a481dd017a37b42ec86b30bb227946fb810b04ee04fc1a1ce0b06de383213bc3690bb2016c13b811f1a02020435c427786d2176402d8343068a3f7205ecded054e0a642ec89e51bee08f408585fb034e04fc30c863b04ee0d0c05e827308be38321a1c3431a9917ee14c805b047a042c0d383690c3218ec13a81fd01ea0d1601086b9068917666b580f71a55175e30d8a4686870dbc6a742f39b2a0dbc6cb4119857e0af42a4410b80fa077c11e81188063112c1af4001800200c4033c0b11c1500c6000802f8c6e31ac04b8cf1015e3722000cde71bbe298c000802f068633c4179803100ce175c6de814903ba184c08581bb054e3d6c3674343805e0d0c0c68db51b7a0a9c7d94343805e36f40ee82a71f6636d450083430bae04a4367434383ba01f402a8a010bae0d0c3678a1f0282372a017cded005e04bc09482a714a6383410586b6805f00bc035c1911c1d00be0358ded02920774017810b0376069c11d82a714aa07ac04e86cf051e175c0fe80670bf600c4674406b80d637b2177c05b027a02aa035c06b0bae07740a48613021606ec05a82a703d501ae500806b0bb20a9c302406b940201ac17786059eae389a177c307016a07740a4807d00aa) (ReplayFast.packedGroup 6 0x1bdc37a82c5071610f41d2866d16f51c1638286ee8c6b140c31a46e98dd21de633d8f288e1f0c541908e5e8e0b162c00d800f0fce1c1420180dd0e021c3c3bc805d00b6358c07b8b468ef3017402c801b001e03743c48c308e1f1f9c2c587050806017c02c833b058a1ed438085850f8a1c3c380818f0036003c06e805f00b200743ee8789187630bc15384c702e230dc3ec81ff0ef11f7600d800f01ba016c02c878918511c3e02d80590e1e31723e2c05b032235cc387c01b001e0374387805d00b234e407b8ca28e1f1c3c00d800f01ba016400e87c50fb205c464380f7031a34d23e2cbef0e1d1ed62c583d50b12155c2b78be7179a2f443da84c71cf11ed63bc87b50fba1f1421e838b01ca1fc23f3c571045a1622382ca530e7a2fcc382831500b20c4c643470580be017402c8b9319363344382818f0fce323a382c05900be016c3828c529727017c02d832d00ca2e4c6c947a380be01643d18e97065a333a5f9ca5300b216245f38bcd0f470c541898ce28b17017c02d80590f462fcc2c58f25067a3c34379876b17ce1e7c0728d988b172fd43d1822f0b152fd62b88f0c97e71e8c5298bf300b2320a5f9c05f062a381a5f8c38b07491e8e02f8059067a1e8a5f7c73102f61d525f5c0a7014a11da3d1cbeb0f461efc1fc879e8f470f8c1f387a297d71be437983df0ded2f9e05380a517cd2fa602f805b00b2337c62d83c7199d162e05380a51cea162c5f3c56d08ed2f7e69180f71ac92f6e2ce8f1297ab01646424bd180ba016c02c801b001e32846c080f701ba34da5e6c05f1cd52f162b8858897630a6c5cfc6490dd52e762638c30972708b43874b839bc632140c88e1696a31e2437747878f0e1c825a3c05d00b22efa529c70100ba01646408de1032238423f8c3d31e160e923f3c00f003a3eec11747e38df61bcc17886f68e1f1bb4382c70f01ca1c123efc05f00ba13943edc2f11c911f6602f805d0fa7125c26c47cf9e3a0a723e4c5430a8e05823e1c1b9036607c43e0c25f04a91ece09b80ee807b00f43d9433580860cd23dec15b030901ee20b807a81d704ac05f80ea8f730b0c2a447b7802a035a3d9c0b300e11ec620f85828f5f18543d6c663096d1e5605e8d488f2709745a34791868212da3c5c81101aa26723c4c0d50e811e1e3a881650e01002602d80088f0b1b0c34c84b08efb167c12e85b08eef156c2be4775807e2d3a3b9c4030c551dc624984b08ed315d414185c28e9715642be41cd839a1b8a399c35106c91cbe24b8efa8e53294c25b47258d2e194c25b42cf859e0b8401647238a0605940e2437384d60a721b5c1e5000300043a587930a961da43928bdf09061e2c3c3836b0d8618e42c885930f2a141c3c8436b887a10dc3c28bb50f1105be2c480a30ade15b428c8087010a0daa074c44101aa2f12000c4830002021c040844d06c5000607480010f721f8421e872f0e662eb4050808701020044042802301060d8c22387d702120dcc3f886e30a0e1fa40b78297030a1c6c0b28bb117991c5e21e854f03de09c45c1463582ca12e2000c0010e2e2f5431a80a30142020c3de84710e4500060438083089e0004223842e80031c5c5ea87290f7a1b640438083010a000420b80831b451ca63de8729010a020c0ce81091b711dbe3de87c108a61f3a3b6c56f0b111c5e5ea80a30142020c31a84710e2e15b414b876d1b82396c0848b9e8edb1db43e884570fb11db6228845d0fc51c8e0848dc08e2f2f542c4470785d60d8236cc023030918d65ea85890146028404380830a7215b423b8432837f2d4424040e981d206fc3ba8483889606d20dfcbad17aa1c8c0748483176a06fc5ed87d0837f152c04080850046020c21d810903de165c6dc8ced1ab606fc2d28635048207fc0c28db6890706d439180e9089610d40f7855f0a96165c04380850f62111c3e8838d02120dcc3ef86e309fa1f6c24785031d7d0dce0f7850117a109b633283a481d31c8c2a58597087e1c1c0748b930ede1b4c5da867f0ee604242fc877081d31c1c21f87230a96165c5ea8bad01d2140c31c86c304da3aac1f087ac84db2eb45ea87230e0e152c21f859701d2140c31c86c30b4a18d40f78bb504da09040848eab07c21ef2136cbb5175a2f54391870704da0dcc084848286e72ed45d68bd50e461c1c13683730907141c5cf437384e209945da8bad17aa1c8c383826d087e152c2cb80e90a061b4c33f847b0146028404380850bf21f3c23885c306d714dc27e426d8a9610fc2cb80e90a061b4c33f81ef0abe09b45da836b0faa2e742fc87c886d7165c28186d30ca60674137c49309e109b62cb85030da6021c04187b7033a124c36c860702120e240a487ae81d3157c21f854b0b2e021c0408077010a020c38b863d0c7219ec3618ec11e2a0f8407487c90dc61f0a074c1ef087e06745c18db91b0a341c728826f04da022c074836b06e6120a38bc0870102021428087170dc61edc22682e306c91c5e23d80a30142020c3d987e7176a141c3e984750fd604242298dc08e0f10fc391854b0b2e2f541f687070e2e157c78a86c30d8218e475885010a061f9c28387eb0eee16da38bc3ed087e152c5c986390d863c542ae87708e0f021c04286e307da10fc2a585970e0e1c5c04380850dc61df40ce8e5309da138c3b6877b17cb125c5ccc2d91df5)) (q (ReplayFast.packedGroup 6 0x6a40cd83410f821f0c0f6853b0b86050c0718dac849b302416082c31b62167c77683a3049a36a21d1c1a90f821f0c29d818517450dbe1a0819b06de153c6048029002e037c15a83a29b6315b46d84db398120ad40e583669b63167c2a4824d0b8536362cf828b1b1936865d7819b1b410e8e68589a1137627144e689db0746114c0df8dd9095e38025bfc9bb138a27645bf89ae9b5b2ebc6d089a112fe27144ec895513b60e8c1358b94845300e460482b50586167c0cd810704a2093c0e581c7017a13046d68228962b0a847d8857e845300a400b80df056a0b0c1608341175e0d9c2d585490aae36844d089bb138a21e44e689d904520e8c7878b149b5b302416182c10aa201d46d4c5490ade14626d3c67f0d1936866a789b71382273c5bf89aa9b2f26644cd89a316fe265a2c0c0d50b01365600b81709b1b170c29585b09b173bf42c14d8585e213226c0c5b9167a3c62094c2c71df100e601c8447025210b26b5c6650d961d2a6b4c0e307a504a629884470b3a04a26b3c54f0c7a199479983a49abf0b6c1b34d5d87da356e20f8eaa9ab30b9c6a6c16909812ef616c833a80732ef401c4cb58d8a3e6a5dec44709152ede34486ae975f152c2a789a282af18e43618f9a807300e4223859d175e055c1a0819b1a992ebe01c8349010e1d343a84ba5898e303a33ec5930cf92dde2c886390d861d2a39ec6ed0e792dc61f583ed15952d861f683d70f951ace22b89ae86df26744d081c98a9a353a01cc6b303920dbc01c4b5987d60f5c4c3436f802a06e20e4c09d0372009c08a41578aa604a60e485b080eb15b42e140398692072c22386b30b3a072401c405387c220e201cc0870b6206ec5b880790372007401381570156037c0948b6116b200e45db8bbd175e2ddc5d280af06de014c0f080748d67072c22383490b3a066c043825f0b621acc3a8c1e71ab11ace1a08367058a154c2a887410ea2326c65a875b0e8a124c279838b0d661aba6a6c9c11a5635344e24d59822202aa6abcfbf0b6d2dc65b88139003602aa6a6c54d1a99353e2c98d4d89fe124c33e4d078ab209d25b9cfa90b050e8e1ea8d0708fa2dcc1d18d309a0f341c6fe4d398ab2157c4ac4d37939e13fc4ec4d3592fe13fc4bd4d2b8b2e164c4b547bf8a9e1d6c3b085930f7e09d2692c3eb07da264a685c5910b26276a684c6c50e95341e1d18d2c9a0b0f8413a4cb587da0fbc40b4c9b8ea213fc3ad478589b61e12085c1df021512f62a28cb4825f0c6c25e407b825e01ea399c4470e652ee61c58bb88bf710dc2fd41a383be068a355c0570d551a9e2a586a697c311245f0415982b2326a605c13b18152d7e27f8b5e8f6703243d94b4384d61a4a35bc1410d6d172e21e8b4289ef097427b4473814a016402f85cb0b3a029c2cc847308f2178a2f7c13b00cd13e627c85ee9a030ad41de4cff885a151c7734cfb86fa04d267bc53b04a533c62e88eae99df0ffc2444ced829e0612675c1f1044533a62ae857c99cf10042f54ccf89be05942818b44832f137c0b28503032e2d14306c6990c193336013801302e132d612a825b04be17ba2e3c0b50b8d326e1038188991f15dc1138c7f8a8a136262ec547044d2e265c48dac98a72f7c65a4c2188920ee22c6c31517cd05360a68ccc8633053466e858d19c1053618c814c98330e542164c1382760382608c5490572127c0164c0f8ab23cfc2da4297852e0a5412e8ee6981b055c0d94c0b86f210a423a4c07829e0622602c0490129300e1ee83e307d22bb2600c073169e027c00b82fc8f0b156c24887850afd1efe1f683db0f7d2ffe22683bc97fb0e241d24bfb88720e341d24bf982d613025fac447022d2fce00186fe97df112c2464beb8cf6191a368c1d30da12f9e6fd83211c092f4622383628da3003c3684bcd9df61eee2a183bc8f6b0b8c39744bd86261ed2239c44f014e029402d8059003e006c2ce84bd1e5a3cdc1e684730f752f0e2e8858297270bc47234b858aba3c5218cc319062a0c6c74e4b7b83a61a52370c6e11f35294e2b68f0c9133167423c47f1970a13223f1c43917851f7e6f783151bd505360a6832b065a3a520a6ce8f065e3a420a5c14d0296181a3eec57d0fb3181c36047c58ba215f23dac30d19851eae24984ff09651e8e24b84be8f1312442584713861e3a22386c30f1cc11c166d3811f19fd1bee1ae88988bcf15642da45c783ae07aa2c5c5e7068d0db61348f2e82ff006c00780d6813730b4028cc21023e317a005c70f195d000e2c586ed0006100c39e40038006026c00586fb01ee162c1ea805f00b2006c007840906760b14028817f01ba2d1c386417f87160ea4336868f1e31014600d800f01ba2d1c389400b8df6026c00180f70dda162c1ea805f00b21e7c3df840306761eac162843d09023c6c1d540038df61bb452980b1014e029402f805d00b635c46b98d691ac611dc0c8836d098e171c001870502fd000e005800300a11c160f085c11acd1bee05280a700b2321423b8059190e017c63e805d18ea131c28587548ddb294c376805f065a1bd618a8e088ddb017c02c8c87062631f204dc7890b32162c37a83070e0a154404d805f00b2142c37d86f708121f8c22685b10dda07ac27287df03a633440c68e328f13294c37a8beb0f451be62b685888deb162c1ea805f00b21be437984030676) (ReplayFast.packedGroup 6 0x140447f46b387da270a28dc4090bd50716223848b03890e8e24a8d84838b0e8c22381c50aa61df47008973068223dc68589a11336140421f82a10c861ab431c851b096d185e26184bf05ce185a0e2c3a3088e38041a088f713422674359850103891ace0b2886c838b124c39281c48cd336cc57443198cf619a433285630716115c18c4055888e167c02a43a3888e122c1d146379c4e19d21d1c59f1c02111c0438dd90c6e015422085530efa153c1a08d0b074625c4479897f0a0218f430a86650cc6382c4be872f058a396a1d1cd0b0b3e380422383a3010e376431b80550882154c2a78349069a0d045fe8d670d66271c4e2874d0a0218f430a86650cc6382c4e187a30bd615bc39783d5058a0b9c1d2802d07120552359cb590d66264443c88150542019406a8d818c8a17cc08246b39a1611042a7844706920d0428086b29acf241447e88f507d63574477826b11f2115c6c04d5d8ae234262048f0c97fb342c220854f120e27244ed89950a020fac359c6150cc612dc28c85230f463d5c6b345cd87b60fc455643a3810e167c70084471bb218dc02a84410a9e342c2e68bfd074627144c5850107e22ddc276887287473804043859f088e376402a8bfd0af60e8c4c884070d661e8c2f485e502990e8e28083a297fb15ec22088fd07da101c68445cd9a16154c2a7859f120e27244ed89950a020fb431e860b1aba199436281f11e62275c24b85771df615241628bfc80ab0b641b38efb0b9a15145de805f00a91ace4e2899107da274c79886cb0cf61acc78c43a38ab2153c1d14d0991ea17a447c845709023a4c74d86910626342202ac55305b20d9c77d84c30a8614dc0238054948f153c5234d5d8a9e25644e4855f074710f41d141c5892613fc5af82c506ce022425b861d038918de70086368f8719d42fb81048c6f11042a784470692021c6858e311206276c4e685030c721b946f189550c6e27642a8877d196a25fa31bc4410a9e342c30586c50eb6111c31b897f0efa14c4756842c8c6f255414c87c31d5618dc6ae4de3939a140c220854f0b4a19242238de313b215443be82a112fd378e3ad84471bc625fc5fc8ead82223c126f1cde30916271272dcef912e9394e2a8877c9ca30d046fb40ff81ca19d42fb80fe9c6b0fc47554e319a16110422383411c6238d468584410a9e167c4e888ff12f6140412e86d7139e156413a83f5102138c61a08e31088238d62a78df69c6311042a788ff0a0238b62d28e278c920a82710c5690a9a136c7d54e19880a3c323d7c593139612543d74d978ab6365a3dcc2c10f7138361ed83ed15fd0b0e01580170585382e24a84b697f309740f8827b04a90b0e16182b517f1380600f843f1bfe007c21a848b133537fe220801e8eef136c3bb4dfd87b626a26f3c64904be0d0c1294d5d938a25fc6ae89549bc715641f68db49bb30e74089842c89ef14ec27b4d9789b615fa69ac2891a0f15d42e147c38f86276a443c4e910f11efe22b81be8393273c0e489d886b70cdc021833c853f0dec28c401f8f7e007c1ad8357053e02a460482c31df50a7e3df89f1053d0d6e683801e853f021c1bd8b5c803f007c3df81e513e2097c043829f06b6076c6668d351b2e221c054813918123bdc6ca4887822e221a6cbc25304ae07dc6ec81709a6b097c67b828b0a1e2d7267bccf70b850a7e245829e99ff13fc31c4b7f820e1072354c999133a25cc4a4899b134626844d2845309fe09ac354429f853e097c00f8b7f027233fa5bfc25f16fe094a14fc25f003e0a7c67fcee716ff14cc213429f8b3e097c36b801f0f7e07941a081071bb2045c01481f91812094c28782651b2e007c1a0854f16fe0a7c4e089c9138e26d44d484ff0ab2379a14fc02702e2076c0448d35024633fc14f4d358a9e25dc4ba89831a6a378a6fdc2530272045a3dfc4470f7e341e2a984268f7f111c24587be99ff17f43214c9b8b26124c27f8b619db612ca3dfc25f088e007c67f81110692021c3df874116b91efe043801f0692097c2238cff02221efc3a68b5c8f7f167c12f84470dae2ebc3df8d0b1bf61d9464d876116c2341a6fdc01f04be021c1a484470ea233fa3dfc59f04be111c36b8349010e36342858b5d09161efa6fbc593092613fc3d747bf8e82326c3b087550ab61efa6f6c6c30d023a92470c4ed09c223826f5c44d0aaa109e2cf84269bcf11741c84de38b2a18e437285b89a03021c01680d71a01378605482949bbf120477e857c95ef115c57b4dd98026005c08b80a91811375613086d69b9b0ef46e5c0c301ad37262a5854d139d370e22682d71b6e030c1de4dc18b3a36f62268555084d36e61fb8b768f531bb43d44d5b84d6356a3d3c6ed0f4d36de22682d701ae0ef2682c55d1a092fae5f582a09b6b3f5478a4db387c22b6211dc4ff047523b627488ec996b159413585b6807300a400b80dc803f007c01c8cb49b63302416182b51df536b62e1857512a936a60af8151097d36861bd8c08996b0dec0dc802b18112e8e65a86e6826f04dc06481168f8709ac4aa43a387da09d20abc59102ad0dbe1ed89ae803f0dec00f4319874a0f44184847e849b2d64114c3d9135105360a68318803f00e40f280871812007c16182b50452072c0e38b5d017a13046d985ab049a071c1a083a3051636841b743a3981200a400b80df056a)))) (q (q (q (ReplayFast.packedGroup 6 0x5540b545ff83e20a2412a436983e20a2412942ed8b3e00b40fb8c10838b115c79441218cf21a0a00fc01f024227c2092cb0307d22152090c01f088a122c0e2801f088a0e542168107024a15542cf85ff0dae109c1228075138a240c4e68d0b13b610fc281854d0c7a180409080d313da0f543df89ae838b007c2228395085a04942aa8dc305da142c1b485570f4e27344ec899113a626bc24881c4824310fc09047a78a6e1d461718efa85db049400f8395088a10b46e187a70692376404382ed138a1d4448189db139a27646e489910a0610fc6dc4e7b8a061e12176c395088a0b8c1de82ed06cd361622484010911049600f812513e110661c7841895ef114c57b49f193e211341bd8c09005600a400b82c11a010496092801f0aaa0e54222842d1b0a15b41b44d85803e0e54222842d0aaa04942cf85b104921dcc6ec80871cf615bc6c282e50e7a304273dc3490a31373613585b89b0b3ab46e645ff888a0e5417184c300aa3732092c01f0bfe007c2268555084e39ec4e381250b26241428089bd086e0d046c28dc90da619fc75289b09e3315dc24f85489e2311742298b049e0310fc21d8b169b73139c6dc4e7b803e37ac73d4ed983663b9a73dc01f024a17fc2a58593068236143928d371bee152c69b86d30cfe26dc4e08ea5135534de21f843b1369227e2aa844d0ef909d62a582748f5f139c44f47ad8ab6157458742798a9609e218bc32906460c5c73d47298a8a094a354c3d50b0517fe226848a83933aec2be4125824a072400f8395088a10b4083808706820d2417183bd0e5e034c3b089d50ea2125424589051b82140409087ad0bfd04960e4801f024a0e5422282e3076e0f54397842d1b86168c1a0848b087e270c3d784950d5104960e4801f0e52164c2a5863d0c020b8c1ca8445077a034c216810702491ebe4e18f3113150496092808906cd1ca639481c886d3167c1b485c28e53140400f82e30e5e0e5422283b707aa10b46e187af120223d424a855b1e621384364865b09920bc447c41c9803e1ebc3948395088a10b40838341120a122c6e089cf1a6e37242c9860b0c7a072432586010242048c06981bd077a0b145af4e51892a0712394c7af1ca2007c22285a3087e3b64780801f072a11142168dc309120e5422283b7058a124c1a0898b09ce1ca2780c395088a10b46e1848b092623f44c584e71e02272428589c31e17156c0e289a89e030f54249874b0d861a642598edf82ca21ca76cc48b138139463d787251ca1370e16b8dc31d5b0ef402283669ca3152c2c983410c161b146fb88111d5e26aa6e0c43f138d1ebe6e0801e80ab11141ca804f00960ef200fc7af1342015400f8d851ca1007e76f801e9ca31ebc02a8999087626746c6c54d1ca12d4e2a8859f03e215c42a4401f8f5e01541a0801f1d5a36342a9877d03ca112c76c8999134a23dc4cd899f0a022d4a77ec5010c71363600f8ead0f5e01541a08999134626944ce84ff0926389c4cd84531b192d4e2298b5295c310ec21f8ae09db3125c77d837b05a630226a7cd4f15d5363625b8f4d0bcd359e0f8825a96cb13fc5b287709a9f0f8456d4b7f871e2b7a354c6c30d5a12da00fce270f5e268c02a89990682266c00f850b133e1aa476c899c8d53365c36186811d4a265a00fc0550f5e26644cd84370d52007c6c246a98f5e266c02a8999134a114c4d18559086e2ebc2c98341133a13fc1c88d4f0d5218f4132819b03e219cc5bf825a96a7382c7a68ebe8f5f01545a98ed90f5e2d4c69a850b1b1a359a77bc5030c713ab602a8d8d1d5909b63b8826d0d3d3bc61c58afa8f5f2d4c02a87af1db336346c247af96a61ebc6c6c05513e2021c12f8ed90a1e36345ae4ead84ba09fc67b837b1d5a30226f6cded0af93b6e76d87709ddf274c774c4e310f10fae1f582c707493b7e2a884271db310d400f4ed388961df2762c44b084d3b0632586449d7f15842da4eb788ba2bfa75ac1651d7937fe27488d696a701546ff8d8516a53ab601581b296a72d4c02a8dff0882153c1a089bb1a16276c4e68903071a140c369867f1f2e106272dc027036538d61f68a2c9c63035440c4e278896122a700c44b09112d4e220854f068237dc2c984410a9e01541a0801f1c021b4c33f8d85088226dc4e8838d16a61062700c7251b0b0b0c6d04b5388ba26aa390c4570b6919be2068488838b0bc427083e50e41015633781c5088e34d42858dd91c02021c1a088f71342267c4a48501092a15a425b86af0c961a145a9899d00aa26144cb82f1099213944364b538a16267c667886c8cdf0714223850b1bb20d241a68e010b3e021c6c2855300aa16c452a866f1a6a142c4c889af0eb625544e983d90ad60bc471380750c2e0a2c1228b53015602d471888789c4f276479884e10d92196c2678de382f621e2390cde31e2919be22084470b3e154c2d8850b14aa37641a4834d010e0d0439085010b26153c30586150cde198c25b848f092a26b44c78ef9058a3bea390cd350a161c8448088ef11ea23e424a82f11c4e241403a8617051609145a980ab016a217c718c70509ca352a713c5691c6a13846f1c6c90cb613226c2c1c51c0236126d9c4910ab63e4a6c2cd350a161ebc6b3c9d312aa240c4e6816d10f2062c0b28bfd89be05ec70f47af8882153c28583410e4a37dc3d7472589fe) (ReplayFast.packedGroup 6 0x412c82685750e6215cc3aa8557040a14946be84caa097155c2b987550aea1cc41e6904b07c23c54364865b209d41460f78200a09f133c6bec4e30e01193682485750e621d1402f805d00b641343268d7d01ca1bba326c74d208a412482685750e621d141f085571e2a1b04311864d0a4e0f2c102464d8e8a155c822874d07c241242ba87311e2a1b0433b864d0ddd41362ba87310ae61d54825c17b0e0141263a687450eca115c822904787c2184a822c74d0ec21d14001856d08ae1d92821c2dd1df5410607b8c86a07f02c40814b8f971e15f281ec0e51b0540ee361866d17e140e602f805d00b615dc8088545045509de12f82768f771eec2605037858a0cea81ac2dd0e5d40ce26b8186821704b4085503188963f427f3c4ff1fcd09be27f826e9f9311347e4502f8b322f5a570c44115c11dc627f877094e716445394a65888a299277bc0411e412cf62a68ef688ff11fc59e8f16a047110c811502d88d2122a20fc41f0afd40ae22590298b3216c2813c50f015540961a4842a850b0a14055502388ca122a78dc25d1e354086040808706c9407e0418087086140761068548a037126c16a8efaa03309a44ae50178c920dca80ac5450a6e0892809c4d50a9140462bb84d8953712740b384be947f28fc54d4e3b9c7633840c68e4ea01f266c5fd89b4a01b06e40ed421384261522805c19d038540262278f1697bf2f7c63c4a738b2e164c53950078b2e25ba802c2d5072e0ef2801c083010a3b9a800c38b15553ffe0a082549ffb02640f54ff589da13844744ff388ee10ba796c043169d3c7e24c84bf1fe63c460278efa9de33acc0f54dc3813e07aa641c2c31811054e2a281531b85069e01381a696ef152c5bb4b7f9a5e35bc58bc0f719052bee7fa890495cb3cb40564a759e222bec22b8b16947f29d41338a3e82a3126427e815103612b461a6835e82ef07fc0bb47df8fbe31e24f7cb7f1de22b924efc5390f4d22e62bb8a4f0a9120964f78824912709a44ef488195a2138c45c478191261e044404f1d9e3e3c727fdc2271ff303342a44ff7813a0a4a7fac96d033a27620d8c1b109f93fce24c84fd1fb212fa527c1f3149d3ace04f8518949f07d4016489384d609c44494a038ab23aca412ca4f04e2280a411c82310493cae1c7845d1e553fbe270886a93c7113c41f484f8a8e088a422c26904d6278a421c843109e117442243df96b20f7a428c85108a22132521c04d01b927d6521827113e927be135826913dd189e31386e69fdb031406385489eab07d41114ba385e239aa594c8dd02f62ca2542c26910cd2a0e11c8f548f5b15fc7cd87ac907f2e8c2f348278b7e1522412c8271509208e41183db10460fd4412436f86de20fa411ca8307d2208a7efcfef1fda0fcc1ee8ab495173f7c6a4482795160f744134add9fbe0d8a41cc3f107fa20e241fcadd07d220fa7f8c2c71db53fbe56f884107ce2aa27f6c83507b2212a7f5c33d06b63b327f4c09d05293f9e24984b68b8b11742e24fe58ab21b942db4af58b22164c57a45c5871e17127f1c22f0b113f862b88e189f073e0c3694a998ac62a642da4fdf86f202f27edcb9f0b6d3f5e2b78e189fa310142464b7f871a2dfa429caff07d2214a7e7c3e107f6211a682c54b1a093f2616b835e91bf13a446f4fc785a20ef254cca9907a53efe293841a9d7713fc0b28eba9d6b124c27f8eb49f7b03946b24bcf89fe2f3a139c3e104e504861c781209d6b13a475a461f8c3e190a4a0c50309fe250246dc4db09d2236a75dc4e9179d24d628184ff12692f3e2be8ebb179d1c8e0448722824315ac072845102413ede356834104750486090841a96af158c1c7845d16ae3c5a7ccc0751f3211c27dac40914a53ebe11786f896fb10dc1f18b7d1d493ea65d885b89087114c22b88429db7164c76d4fa78c1a06627d2c17b032d24ee24a893a9f4305ec2654f99870201d2090c12107a53e5e1bd87b918113e562f986448687113c1a180749f27023419d4c9b8a9a326a6e1cefb009e05aa417c59f1b850f7e1ef8a9d07c620a2114c229155a0f744174eb39e2a3acc2db42738aba09ca7c8c0cd01e13e3e32182a09f1b18e47c4c6e51ef93e1e1a082c506bd3e0e33f841a87bf0f7c1fc88389eff10247644f7d8ac61c827bdc44f04ca01d27bcc2cf1df53dde10482529e8f3d1c2184f758ac22ac27b9c02700560e7a7b8c09f08ed3db631c86e50b693ab613f8eac9ecb16442c98b3a8f8b15743e28ef886ab15741aa4f63889e170a7b0c2c50e5d3d761c6868a9a4b143c2384b4b8aa6125c5a54ae38b2a164c57146f38dda1bca576c1f704a517362e68d251e3e21046018ade8b9b2bb42e68f5c95db2b5c57683e515413d7656183d916093d662ac855f0ab628ea7aac0ef033d3d4e1ef89b09e9b16542c989ba9e97157c2ae894a9e8f0de423b4f459e8a201c1f189869e8b0fe41ef880a9e833d044df845113653d0622b8453134d3cfe79f880f07d226a279fc3fb07c2202a5b9c54b16e53cde12a8257010a07da799c083010a095a78fc3fb07c20fdc4154f1d9e3a0fa41fe8aac9e3b20bc1f2884483ef07dc0fc802c9d5b095c0428eac89ef13dc6dc4f1b84fe0aaa756c27f1e11370e12984f989f215226dcc27f0b85304629c83ad1e192c0e5d885b690ab11742f347a789b218061bf82fc82ab)) (q (ReplayFast.packedGroup 6 0x7aa03ec4c5010e020403b808501061fcc3eb87cd078e0f3c1e68cd5184e31bc6538371056204ac20a84d3090632843f081dd017e11fa03dc0070046136481c84d9000e142c83885890a1601bc03187f30fae120c3f08453196d01be003850b010e020c03784330a72150c2a384d920e216243b1406f8a16120c84040578a16028c0508057090611da031c50b20e5015e02b80a1004203ba02bc4c518fa021c04080250022020c6228c1d18b6315420b837505620d1c32e8f8105f20bd408f83c5060e0c346148c5918a20ed417540078a1631f402b8087010201dc04280830ec641fc5d68c4f0e0e01f40318c45183a312c62d8c55082e0dd4158834703be08f4330865f00de186c7b3814500f6022c00381a2817f015c057811a80c741fc5d68c4f190a15bc2628087004a0044042808306ea0f340318c6b194a08f40ef80bf05f20bdc157830719820bac5da8d710edd02fe041808718d602146528081184a19447b7860f19221a741c14063898a020404186ab0ca23d7c031858b183e08f405f807a80c71aac32a863f1dba0f341ba8131010a020c63180bf082e03ac031827108c1162e26286ab1f020dd4098805700ee020c0ef858b1f0a02bc6364c4f898a021c0418cbb18ce1c1c627858b19791c1e04380810ade009400890811fae35c438350818146028423b458b85620dc420b858b0d5541fe04180851ace1f9c63d87670e6e41f6134873aa0f741d41b5507984d632aa83ac085010641d283bc0850106097c12b507584ba095a031c0850106318c6258ca70d56018c03d50738146028423c5071814202140418209052d41be3f484df0e3541b62d782d906ce3d5c2614e3f892e126c1568e3ea0d700ac01481faa0d3103c53247bb889a0b8c3dd506780520e6c3e5c1490f9610aa0e4c1c90ee1072e12f81cb1dce04e405541a984be41940d48aeca0cb00b40898f36a0c70d24231842a8dc7021404386e29a9b0ba46a65061893a059c32c4fdb84d23f6c7e1505f887e18e282ec8731382059447e505b82ca23da82cc1ad0f25415e08489889db713fc76d441f8abe107a5b8cabf16e22a8a82ac0a91da121661fa88468bb7176c1a34851a03e11c2421c84310a22162828c5770455412e0ce82429f4315a47d0425184a217bc417504582ca1eaa212c28d01dd0b061608425181140ee2aa8ffb8446089c09e8ffb01dd304e0a48c13085540e610a8184a06f0ec42044fff889a0b8c1db45d384e2157c2718f350ba63e6a7dec13b1ffd3d8e223842a9e6b05ec8284e598aaa167422285b09caf114c2f34e3f85b22ef404684c29c0f110c08b4da595ca0ad40564d318ab22d9211fc27103de08fa67cc54f10112a5e6988cf8818f030c063842c949b395c2638e3c909f14e442749ff952e293413889fe877f11341df4da3973e0dca6ccc54f088218e26b8c4011e1933f66d2811f19f935ae00b80709a63047c6d14d1382ca273a677c95102ca23ba60cc04102a91b6636c80aa8423062c0c3821102b52fce7f680d697d3112479a4bd59aa20c546a54b958826045a5c6c2a50b61281e2af855d140d28060f782408f9704ec08a47c3827e03ca3b2c0411df605c21bbc80f1016115c40c42bb86ee0aec156476186a205223a6c44308ca10b23a4c451140117462e88b848e8b060c0b54735887e06fa398c44919dd0eae22080d507551bfe1c583db1ad60e9a37bc54d171a147c28e8b608c471f0c1d545cf889a0d9a2e5c43b0c710ece52983d5068718e40df8643068508161ed903b0b1d080e02d8f37019200b20c0c5650b9e1a4a0a5c15b031102ee2228c188007000c3a240a79c7e07fc72c4003800606040fe80bb0e9a016c37783e301ca361c5298234800706042b581fd017608143a680a5014e000c22785c304ca1bbc072873d08061d04101828f0296189433680d50b95080e102874d1b721ce437b829c814f1bbc20583d5030202ec31180a70ec21d340728eaf040a1554365867b0dfd052e2e18db904ca1cd40f78202814f1d3405380a5088a0ecc238874908a2052a37fc77d0e6a07bc5ca8f2904ca3d8a311c1fd04663ef20c0c181089e000c3a686ef07c6412c3b04181817606043b4873083031d340c086ef0c461ce415086f78e7a0f8c02f80590c86191433686c51d5e1d842018741087a40dc5f846238e9a0f8c02f805b1ade0f3470341818e9a000c0c086ff07c241245c2418181761d341f180030ec21cc42ae87691b6a1ce205dc74d01760f540c08745170a1b2c33d81c50ec90786132903883031d143a687610eca115c001414b80b62f5469880f71ae1039e2b185cf0b7102ee0bf80a7014a11dc3a6805f00ba016c3b285910f96152c2ac86230b1e1b0475886f708ae16e45f48e931c9a3664689904503c20f2c5d280bb026203dc073814b03011bde311817f00b601645bf86f68c47188c3e5c74d0eca41543e5845707c62fca3e5c2050f9541563b2817f014e029423b820520aa1f2e78687caa0ab1d3402f805b08ae000c5f48d991a2603dc37f50538aaa1df2311c6230e99413e5cf8fc2a09b39dc73484c71c7d3ef602d8fbd0e61412e75790498ef21b2a822c05d00b639340ff8d989afb06742794755888e10b2326c1090bf1188e1f083fb0ded1496222877c840b1d143a6864d209241141f085571e2a1b24360865b0c46) (ReplayFast.packedGroup 6 0x27fc135826913d5106e6f88c7901f6359220ac825147d0f3e4fd827114910f1e07d80fd1a1d0dc612f8370878b1ff406a88f68753025c1b343a786fe40cc26b802b05590e4645583ed11610e360f2855104722eaa1c2c37f05590e0e58684e911990dd61ed8aae8327063c7158e41031a32e20c7c1930322063c64541939c36064c64b437184b204e412942f782a605b2158c2b11ba2064463942b18326063c63a429784d209ac4f3428f84d6224a110ca1d14b6099c543415994c2289c1338a8c804b0094786859b0aa205642d8844b088e3b520acc509004a3c3429c85070b5e123476a847702761d82012c2b10a0a1424227873d0b360f540128a5d051e100424386d7052e164411085b50dca1bac32482f702b21f9c1ba837112b90dd67e1897086e315442138a2b03d505660ac880685ef2a7455782f7167a24a417cc1d71d950bde21c8eff1555056622785b50dce19e4372869905ee1e745528aa3140a171454f846716ba056217bc38b153203944a342978a0e2652147c0250a0e3bfc23742218ac63dd20acc927199e22aa0a2cbeb09010096284873d0a0e00940ac813b015602d41108c0b028908860ac813b004a1424283829708f105667968509004a0b141ea82b10a0a113c283828f0802121c0ac829708f204fc0a08221106620a441b882b105a159c17b42218b36141c4ca83d505f208842c48bdf0aae034c2da86e50cda2fec80083a884430f5417c85510b0a00dc11085b50dca1bac336864917f60a8453c42f9954a2a7454f8567071e16d454c86eb01ca192450287e70ae208ac0f88a771f862942147c507051e11ba110c5610aca2a9455d8a0f17f61f9c11581f10cea29f41108a5685ef16d458f8bfa851f40dc14742b185ee3cb4282871105620be41a3c31b0626320217cc5050e220ac47088315190d0bde282871105620a9409782f51d120c3c66e42f5862a0c24664414597a211d2012c011004a1b8c0a282ea85633824152823c855f0c7c74742a5816e01ca11ec23d18f90a5e39e84671da202d41a88d48851f0d442188c11081108f61968e0482b3166c5bc82f302b2062400a802b05d505662a885710b12061c0ac80150e5508863248fc2841f0e2c1ed83a683bf0e340eec0d5074d0016002857b01020084008808309061bc406b874f07f606f40ee875302e604c420841dd800a13a438141bd971234ba0d1c3ff091905ce22682e3204105be6d18b428263021c04082d906c100160028762825b028c050808701063fca075c5af06c5001600280a3004a03ac156412b865a0c9c6a140eb800a028c04380810bd604d41b040bf84ba400a03bc54d1bed014621f8ec2800f0c6c5f34005800e00140408021002202140118763025a15c4381819102de04ac36b81db0b123c340b880d700ee01445e48d1e80a31c0c0c8812d0ae205bc0958589000a004401080d70dae3c3401180850102076c0b880771722014403087d301d6020c5da84030216042418d87a080ef004401080d700a2021c04080770046020c0c3820f0412131439783b117921cdc5d0817319ca346468a8d1b1a2e34341b882b10262077c05f4173974208f40408b96825704ac7fe416f8e0604ac04c81eb03a6004401080d703260204041814799e6367408f8d1c828b028c0508bb5080211c2096c16f045e04ae3f3836b01421f9c042808320ea09fc14b853b054e162208dc38f083501460f89002800f001c03e87570022008406b8023030e0142075c78f0e1213945de8782815f021404181f104b10146040808300a22e740854019823e33d2003c007003203ac3b1872f092e40442bb84c50146021c0408077004a0084008808501061624104820715ca2d2c60880dd179230dc60d8c33187630f46158c3f025a077c1b882b1017d006600380af003203ae04c801117ca01c200cc0a30142006404c811b025641dc36c80ea8257046c7fe802320ea0614075411b86d6028c050801901320a3c36c87d30a1615bc3bf82310f3641e43f940af800e02bc04c8011010a008c04181eb20f60dac1528ee702d6151425f40af82360dac83b827f015d046e00386e301461d8c7f1856d0a31042e3828d2881d7028404280830fa6022c2b98296815f001c37180a30a31022e29d8c7e800f001c03ec09900223b32037c0850106018e1448d66800f01f4037800718fa1d5c83784c70b6607f40408011010a008c04186f9030e05c46448c9518c2308c0a381bd00c6326408582210345018e2d9820b0b8231240318ca080fb01bc00380a100fa022c3f687ef0f1e1f9c149879904d2004401181870e2a05c464c818f1919022e03e806f000e31f4263808b09be1c6c05080230fce0a4c0c3871f0e1241f464c408b8142008c3f487eb0f1a1f9c149879704d2061c64c407d80de001c63e8011010a008c04181f104b205cc3ab84c700fa1cb45e98187191101f626f870280df001c0378c7c80f709c41c8406f80de131c3f287c7098e1dec05080870102008407a807b0dfa039460e8c5506e20ac417a8f810cce315c057838480f713ac38a406f8046062463a4063810631840958087193a0ac41b883cd082e11842ed868680af021c04284fc800f028404280830a16001c02b853b0aee0a5a02bc06f00c6015c00382650a1631f40508099010a020c03d8545052e01f43f3829304b2))) (q (q (ReplayFast.packedGroup 6 0x25fc09489c5087e039c3ac875d135e181c28589d30ace12440ee844f08b2115403a8265053a191432385f30d0a19ec242887909be132426583cd05e205e481f8a3c83bb142c4e986e90252271421f80e71e521a3c348866d0d0a1c844c8858713420e2c0ee47218922159c1788a608c0f26bc09489c501ce276c22b85630c0d1ba603d897f025227142b6857113b6255435ec45702dd133e2b48f3480f7133c4ed807b12aa159409489c5135e2b5c22b86078dd21c8203dc07b139a1f9c4ec875b13761af430389908d7b04a44e284cf13b6114c35e475b899e276c03d89cd0fce276409489c514ee111c5eb906d132226bc22b86bd87ee133c4ed8a7d181d1a0e0c38b79093a12fa267c07b139a133c303c1e50d79133e28589d3135e159c56b899116d20bc430389d909c23cc436486c10cb61fc4267844f0ed2378c4aa46078a16274c3f388790316295c4aa407b80f6039e56b89ae80f72aec09489c5135e01ec68589db03ca240c59e8f8880f701ec4ec80e70ed2142c4aa89d30922136c3bb86c90cb63e8443c40e78eb61d7c30380e703ca240a303cf4d08da11ac78240e78a0601ec4ec89af0aba2aec443827880f721e44d7807b0c0e3c6c07346078c0e274c40a807b045a25540bd80e50d06039c2b68db90f86062c6bf4683902a08b44aa80e50c0e274c0bd84df00f616140738db90f86062c6c140e78a9a2aec09489c51a16039c4ed46078a9a2aec09489c50a16342c4ed89af01cf115c0f281bf0a06240a03dc129138a25ac03d87e712aa205428589db01ce26ba03dc9d300f6159c4d7407b80f61f9c4aa407b935e25ac0f789d3092234ac2a68a770252271403d82610dae181c34486830c9a111c4dd460787162df203dc96b03de07f44e984911a5615442a684a714ee2aec09489c51206140c03d89db0ada21e40b6817b02ca137c66786970c9e181c1c4838b0296268470e8403099a0bc44c8407b88ae01ea3ecc7d90eed039e07280e6970b3e7c5c24b7d93420e3c3f789ba969b15bc3e98ced0f452d0e19f86d506792c7e083843095bf0e246b4875495bb100c5474ad7825227141f1881481cf09c40f780e6863310f418c4abb825210fc4e24a99999e3b041504a9783de2f1a066c40101de03040668c20951b10ec0848f828baf153c2eb41578a96055a543c4911f4129f62768878841f110406a8cf1041d29de2cf859d00662e2c4b58109137520e67d88fc2825304a471346058bde0842094c12913b2113c225848d07aa29dc225848d07aa0e0409489d9089e119428589bb135e18144e989a11dd210e441c86c30cda1a045f8841914f30b141a0803094ef184c4ed4605889204a44ec844f0eb61d7c24683d507fe264453b89db0a32303c27387b5139904a622789af17de100420289a1132229e428589db14fa181433581291df23d844e646058ac6181253ecbef080211044d04a7997de121c3ad875f107629de2328469204e02d456e4a6f8922298626e84c894b702445454a5789ca05ec724483b8702146241ccce9135d1af62a98b99124e0b642a1853d0a6e127460c833b02d6011c35540558b3a0e5402a86bc90570bac0248d48884b15d41118425044d20a62a6854f15450f7e1ef83e510710f7e1ef83e907ea2a721efc82907b620aa114c3df04522a8441d83e715ad294622683b6949341ac08c4a3f876a036a51dc15b044d0d0e21e854f0b2e0d0a515c55f144f152c7d54a1d8b2e07bc3044a0f8e06150c3b046eb8dd63c5a4ffc3e1170916e613485b880d701ac27e41ff9c36388c0ff8d7693fb0e2c2ae8b8e93f70fa43cf49f78a8a07d40f98f788f6f1dec2528f030f6d27ae1ca835118260ef24f3c4ff1fe1249e16c84c28fe3159c33b864f0fe1237e79786e50c5e1a047df8240856b0de415a48cd82320bf2449c0270056185c1754841933e0354409482d86ce111c6048360904b15cc2e147f384ce09c454045218c16148425847ef84c239623f6c11906011fae42289f68fd329d459647e587da09e2251c4a30e051f862cb82748faf06b412f81da8f9b381c81447c7889a1b5a3cec2f3009e29723cdc2b11bb6321c0c68de48f3326dc43888fb199e26e23c7c5211d791e362ae89a68f070d9c1b182b5856a30222ebc4410bad1dfe60690508baf03542eb477b8052005c06b476f81aa26621f7cc0307de0fd41fd8ad68d671acc6a7475788a22df21f7cc03160a300c1f78ade80a7014c42b884107ae212a07ecc530eae344407e8c4c8eaf03ec07c8c3480a7014c6fe883a80a70fb402947558a72151c112472d8ae21cae3d982248d3b017434e41c9872a15644f683bd07aa0b140e4471f85ae0efa11fc19d047d1c6e27488c88e2b237c5934709828211da383c1ad09f91c1601684a3035e1c0e1a884fc8dfb151429b82228dcf036c5ef46d98186045a355c3611dda111c1b3469d829e186a0adc15b030d1a1e0218ecc8cf30dec31f466789321302209c413023919863aa8c088cbf134c809465d8f82303412d465580560e12109c1f5019a084a328cb8103710e7e02e82190a920ae40668ea9073d032e0658ff88c7f016405b80aa8c370ae45a642c186f20b02307c3fd07ee20ea2edc3f507f62ba22c5ca971a45135e4ff8a6f04ce28ea240ca37152a099c536447f88fe27f41388a4a88ff09ac13489e888c3) (ReplayFast.packedGroup 6 0x291c1c5898684db0b14136463190520374394871d0fce142c4ae8631153e2a8c4558a05154a1bcc3bb463192ba1ca438e87e71312201c4c383dd0c611c764c2876b12ba26244c5810916b21c723bbc49103de15a40bd84df02651dae3948551089640a41318e270e7b000c24184690a0e296c813473989fe01ea394c705130911ce27f84728e3b2aac22889868e33025400b8ed68e17140c27f892e8e0b26343b9850700f613fc06e89931b321b0c380c77714ed18c64a389870c623dec5dc46318212077c3188a008de70e3c54e46ed89d2136c45a46d19d1a3a0c20b8dc6848f154c3688539048d1b460018351093213f40d787610d7e3bfc12582e705a641920f0c3951dfe0b4417281e08d7f000c3b081130c320d44127806b10fe023c5e840dd81ba16444ca466f835a1ca438344f790563bfa242c447084d091e00186e309323c4c1238efe88e7141c03d42478e060b9c0d782470ec90ac622184650cdd037628380dc83c3000c3b081130e0905fe22286be81bb164c03d40cb888a1004232848880bb20d4425405b9b7214ac12e84f7022604443e64059872a186200ecf230909006e06580ee80071c04001873c801f38e466f818d1c99000e001805b03ca112c02d847300ba016400d800f003a05ac06b8acf03260ffc1548b5117ae1e1c5b38eb881b30f745f8405f888a279202dc00308e6016c5f4805f0036003c06c8b51168d016e02f80dd00ba016c02c817f0da22d1c158899081bb000c37980dd080a2b3a02fc6ed0e16000c471805f080a1c6206ec23901b902960728d6e80bf0294376805f00b20784285833d0f490786052879f0e3a02943768acf0f521bcc3d289fb0dda1ce46ad8a0303c21daa3cfc6ed0bd62b3c3d240a5965e294c38e80a5165e294c7868571052a1bb439c805f00ba016c56786f30ed61e7c13580e51af636242638d8e965f238c38c4acf80be016419e48e39f960372377c3e1170917461ed85d10882238a06ec0dd0ddd1d062058df081bb016c02c801b001e1d041d080dd17bd1d063a0873d159e0ffc0014acf80b6016420d40a7814e361a565c3b514851f761c587dc91cf112424448e387b62fc20d1c44903451c4e38988e3165e13ac56748e389ca137c5654713916e238c26e88e685eb0bd466e87131d2116362a2853b0a82151c3de84d885eb163417a8cd0979307bc4a74bc78f861ad403a4bc385c611345e64bad89be3a8a5d0c49d029e12fa08fcd03023e34b25c4cf41171226d2199c3331e790abe18682ae973b3a2c74a83091d39010602085e4972f3a4c74d83131d412d5e0848b56971f097c12943ef9d520ef2029c3ef00a501065c7814f00822de23b2c59d0a920e6e1ce839b005901060208171092e1d925c8c3db07da23225c7c14f00820b640b84b8b810a3b425c4c9c908ba26a2593ceb7164d2df62298451156d1b1e2aa86c68bf309fc1e9c25d04a5050e228838f0bf20f4c08380e30285286e7ee822a942f007c22f447d9c2211f470a481f90fa0594483481d93660f6c4d2481b9036285c40f83db1039285e1ee83f51449206e40d8a1707d2286a5b7ca4f20390b2e16587ec906b3c7456183e310692c862258ab586c6276605a8940859f276454d82ce90973c744258ab507f22c124a0c363180a0d7a49ec941127a14045994b1783a61e8a1ccc39901ad2b5e7ff85430cb12b462ca859712c52af608489ba957725dc084895a8f07153476d468b8b5e1e0a120c62f0d020904293868a939b27343614a59851e296255cc5c30cf6113c7944aab9eba369c79449df93be263c53ec4ed10ed29de285898e94c309a414e43eb89ce2f0c1f54a3d847237c251dc4951f41237e22988de93bf138c7f7429d853a3ec47cd49d993b23bea4edce3113491ebe3d784e909da29ea3d7c7af1145276629481690985237e084843b11bd1dbe3b7880c93a7200c06a895e939b19b43f149c5902e03544d1469b92b61a6c4a249bb84ce28024d7ceb116dd26866998991a08235ca4bfc54f12e525ae01e8f2d06cd20e641c858e890308e451d447f88fe12021e8c38f08ba0f424aaca75164110e67998f0883bf10e40ef431987b20c621f5c43d07d50bd618982f492070d3483348158a02402a297c5431029048e21f8122879b14bc1e64679810e19e2470c44d1f8d221e221906288bf111422f487980b23bda136c4ff04d920561cd89de8b8b158c2e2424d860e09323f8c0f9162d1fb62238ad08ee70f7c7ef475f84ba3ab23aec1f31e311d6e27388e08eb3023c6af472185660af41de46e995562af422b8ab88d0b097479b46458a9626f2303c04b1e41116606b80db009a299222ac4291dad107e29c8c5c8017002c73343cd8a6e151429e87ec83bb0fec6c58f2880f7181c03d80e713b2142c777407b81ce276409489c5135e0f8403d89db08ae077203dc129138a10fc07389d9135e157409489c507c201ec4bf8ddf089e0f344b587b100f625fc13282671b590f3609489c500f625fc07389d9135e0f842ae8ddf089e15f4365867b0e9226ec69a801f12aa107c13285c30a723d8a0eec0e713b204a44e290490e9505e63b985390b0d039e07389cd02f21ba44d74179825201ec40a8f0d135e21e40bc899108120194171901b09861cbc18085e513a60bc463e4179924e0b640468fb30d560cea073c81500f6)) (q (ReplayFast.packedGroup 6 0x7c40fa8e271e4e067c09f8a82952b15ec11c850d0a1615dc0028223044e099409e80ef199a2fbc31f83d5031e280c43e48a1914213a454448a9915213a454a4aa590d213a44bd4aa38aba2a8658584e911a129de159860094d711dc09d843094b329642bd8239081e3c746f84a5997de142c45783d50302184a44cc239044a04fc44c801a948322bc0d084ed09ce2bdc46c4a0783e233ac45fc72b0cb90a3e45f8a0709d20a3a503c8ad07b622aa392c72500f5280605a8a8a872315ec45f8b7109d20e4245fc4ed09ce0fc445f49f38c0e0ef2497c3fd156d24b645a880907d2265a45ac3db07ea202a457c99509ce274241ec45d06d912ae2ae8275095608123f9c3810ed11fbe28187be8fb3165c59e47a188762d5a3c4c3e907b620f23a6c3ff151d1c9e3d9822a8cff03740288a7a8cfb164479c46338b22164c59a46318b2629aa316c457208d18866e68aae8b4b251c16485a50f9e163c36186c10c5e25741388a0101ce415a2d2c7730592251c4ae827114050dd6220843f15410b2601d8994851f0dd455142299ab629ea0d0c6e908a611745564181889e389a073c2711d6218b4349844f01ce2802090c0e508ba0602073c1070175015602a89f300aa1fcc520405594b2099c1478a14807700ec02a87e7045200ec02a80e704ba39642b686050a0e36e4318813b03ca1d7a073c507045200ec09085a50ada166443581a101e615541ca80cd02da23d445a89470592039a090c229007618144ae898b128e10fc09046058892100424645a5807608a402a859904c21f1a090c9871312201c7a28120859325744c3880701ca06746ba40cd970206da02ac03b0ada08a41648055051234d42858507019a149c0f882890ada15542cc8f99072a2d4c78180ef04560844112452783e204fc09d82b18cba08aa066c1f1051215b42aa8599080211a476380cd0456181432e4129826e08aa02ac03b0ada08a409485550592111421380550196263447a89710a061534117852701ba22c43fb88ad07c60ac2239c54d174d04a6094803b0ada08a40b68b5507aa1004283898d11ea1c2c2a6822f08e6149e0b28dd288e7037445888af115a10762288734859304a4114803b0b32098c3e34129845200ec4c681290a0e25c401d854d01ba262c7a285a500f506862368075027202ea094c0cb0e7a361203fc27f04ba15d403f8768807700ec4c9407f84a21e4a01dc4730076097453b403b931a00ec55286208077152c23980dd025200ec3b4844f131610fc31e867b00ba3ca201dc03b025226342a584730452037403f895d131610fc369862d128e07bc47a8989072a1114283807b0926067433e824306822c7a03fc2290fde262201dc98d0a9611cc06e895d0c66141c3b4850b089e0794084843b0da61854546867f0c5a195c2918527083a090c03f803b175201ea01dc5230e4e24bc49681a109b61e24164803b096518ce4c680dd0876251c2858e21131d04a64c6847312ba1d3409487690f422a9a094c2290fb2251c0f78507025218cc4c447d98aaa112477188f48e9b11cc3a68483154d1d364ae898d128e281c3a6838f130d1d3628581ef0a9603743e787d9131d18ce0ce839508ca1d3422f81070682090c319823a8fb312443ec4aa78ed2143c2348728954b16641148473153f09843634a9d8b3236f253bc8e30451296e21f8a26949f098c2d8447388e6201a502c4e3158d27ee21f898a91c71664363447388e601742078a3c88e711cc81188e288e7264c4c684730a9a037431c86c31d5e365c2858ab093ef06741374121821204823d0c4650f41279634b865304dd2646063845891c710ec4c448cd887e282a45cc44d0aaa15247cb83ad06bd03ee6398dd701f6358245ac165131900061418001050920a623485c28f9f264c3a4c80707d2261a391c2670f9e2a5a382d06b11991bce6d9898e8c6334946dc45d78716175a02dc46500b508a611489848b4b13fc158c7351ef60142114c63104520ac21f7c165199e1a843088bac85631c142a882b10c6220a44c683ef088e109c2d286218a0e1c2a2d2c447088203742d2862111ea1bcc16283670e4621aa1f7c50707de13fc07343ef8882037431c868f1316261c3a489888007000c1f7489380062e2a3b2c0030ec90e6e001839a8c0f000c30342cf80060b3a342c0030d0921fe0018b6e80d7000c035484b800627da41ac0031125208600188208c37000c30d41cb8006072a0d4c003035120ae00188b88a53000c29447cd800641523d4c00315d90a1600182848f4b000c813479f8006293a0fbc00303ed1e1e0018f3685db000c17646178006185a3bbc0031a011dae0018b5c8e53000c782471d80063b42055c003015500b6001802c8e03000c75446318c6215b42a882b10b32389c232870103e2141c7cb8031057220aa380ce27089e261c4038bb9128d18c64038993041e261a28dc4651a690d0e06a8806856326143188447131a0ac41a1895d0c6220a42cc90230a36375438e89870e02263a38ec4091e491c062b3838b10d6124406e88f5128e333c0f78f50868726144c6895d0c620ac428390231316261c39c897107ae0d0a158c6310e022a8c2838aa709fe0ac4550843f0e391c063188507056220a42e6898d1326110406e807b09fe182c36287008e3b2a8455480dd1a0a2a72379c50301ba) (ReplayFast.packedGroup 6 0x22f219fcadb09c622ea020c04100da15ec19f437f9d66025219fcb990a6e14f42a182d914ba2f94002884b0aa60aac24080d708160cfc19b80970d55035e06b8bc285572e6429b853d0a860b6452e892717ca154c0f2851918320dfc5de4281977a011c15d836084470eb42a440d78182035c025821a843f1514376421b800a130c25f82e90a51060e2a2863080833c7410c857b008228f206cc5e51e5a130a020c041030601b410c87191e3a1c5406c821b1e5a17842a98037088e2aa210dc7191e3a130c77d849d1f76036c3d9804703790366036804104321c6438a81e50502060c06c84bb1e3a3cb42f0800505a60b9c3cf87b30aa61a0c0d38ffb01de14e410f813f055639d42d7842d17110366002806d03ca0a0416982e70f3e3cb479e82c50e3212fc41a85370446099410d81931fca053445588ad0fee19b41ba80d88447061c111428189863bec24e81870dfa0a040d380ee8e330b8c57c8ffe8e2b01040c18f1d043201b42a98715054e036c38c8f2d0bc200dc5bf84471086184a38ccefb0a8a14dc24e818704551c560f2800501b61c5416982e70f3e0e7c29b84bf034e05ac7ec8ba10f26067c14081151eae06f238ac4c31df6054c376c537073d1ac6416866186f60d8230bc4c305a6185a318c153097d0e7e341822683073fd444040418af601b439787a3009e125c2bb8553000a0b8c16984070b9a1e9c3cf818300821d942f0846f16960e7c5418e128bcf3c0c7f645e38aea0a3441445db8f222c822eac78910b22b622e3c29f164114fe28187e089a70f545f744d1800a20841c68ef0883f16442a586390dca179a1adc4db10ed0cf61ad833d08ae107a1adc8db08ae0d6a1d7ca9309c6228a1c1c383075d127e2cb8630867b0cf446c406d80da11e623c89cb09c621d223cc4db08eb13a443b441f9196138c58343bf964e2c4a1d7c8e509c62cc21c8c7b717e50e0e26d84e911d10d6e2bd84db07050cf62718b2285df1acc27184db0bb61fe20b0c75b0dda1d6c50288b281c724a455988ad1d762aba036c06d01b6038a036c06d02c2038a168c0050a1a1ca20b0c50d03d2058414081e5000a11341688f4306cd0b4622685550aee01341d782d11b4a1e7c01b865f04450ad61ca84451825058600280aa81c701b400281e50a0a07a428680ab01c6112c245846715161c6459040e380da07a4002850d015614140f280e317f2044410a40e380da143428281e501c6142c0b088af0722184c22788af14e6290422383910b1e1b142bd84110a96240c17e82b506ea2634385860a82c301b40f480050a1a02ac14081e502da1414071857b0aee00142058feb05f60e9c45082db0f3e058411580ed00590b7e54a8274856b13b42738b9711b2115c4654293813a027c23a4225813a3dc2071c57701c6017c1df8bff0a7e150c2a385051171058624f8160842b07c413d821481c701b40f28505044a038c15a844d03d22502071c22501c63cb403685550a160a4c4738a411e3a178c73a844d006d0a4e112806d0a0a07941d882d103d214346048940844b038c28588af13da0f54112844f0c250896222848b043315ec207421597f21e4c09b877e82c3060c7a78160801315dc11280ed0011038e38f80e30aaa15dc10a805f1f922ffc29f85470a0a3e5a10ac5550aee001416682df075a1e7c2a4850d1b49050e3fd84e910b5038e2a182d717fd01b652c85c70a16143403680e30282171c285857b14b201b428680e3034604fc2278a95047215dc0cf9015044a1d541d385410baa0f5478a86130d961de438a40e388f21d3423b406d8af629642e3850b152a143411c85550aee0014071826502860bbc0c184d3042a01b4149870104320d6a149c0050cbe3d6c0ba8097011a3f02036c555000a0a4c055859f0a921c0416f806d06750bbe0a1800514b215ec28680e304ca142c54a8239191e0bbc10c80b70679050e002857714b2171c2bd850d01c609942858a9504720bec1d384d102863fdc1778227083e1e7c555821987aa3c5450186cd0d6222a20a1c59f03e240ea071ca590b8e15542bb86610306134c1d380e30b3a0e5422f84450a9207d43bb82df07520cea071c0050aee29642e3857b0346141411c8661117e0e9c0c1850b152a050c380875505be0d6c071833b07aa018478a88970d821b2c33b85f515be040c42141438aee29642e3857b0a1a068c3308505047222fc1d384d30a162a5410c82250a8207d42ea83d51e2a225c36186c10d0219dc554844d0e2a213c0a18dff1631213e00280ab0eb236da415c0050ed517562aa8005066e0d6c166882a8433155410c865f0b4e36940ba85d5077919862bd8a590b8e141428682390aee088c0cf884f01161ecc17d866095570b7c555833e8cc319847e44aad8aaa1c044154aab807e0eea554cb890c251c6e46284e915e119a638d8aa309d219a2551c8bb07c222f238dce0d07b60fb438d48a1867e025c416489795422284501826914be13a444b45c78b8e15ec205823900a637c2541cecf16fe210a44cc28701551b9e04b833a8b8f296428585050a1a15dc2bd823915060e9c2698e27089e2fbc1ea84870c261b9c7938bab113215040fa82190b62171c40c8aa3066a3b2a551c33b14862f7a373c005117e086c0a0863f0dce206254ac559154522fe0f888be950715ec11c850b152a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50e2ae855f1441038e13a814301c6113416b8fc906ce0aec37342dd85ba130a13ac14304ea038c17d85af03ae0b5c1b342fb808209d40f2850b067e0a440a180e3206a0bec2bd823117da1b1a19fc27504be167c363814285df136c23041cf95ee0efa09ec13f027a170a0bac55f0ab628ca0a1c2750286027404f882a82870ebc0a183d517de0cfa0a1c04102860ebc13a80e30a1e3d6405481e5052a0dec49382d9173215140e78b8f06aa0d241778174839f073c330437b828602a413a81e50a1e0ebc26880411eb20e0c2e3837b0c610ebe286814285df135c501414381c6107c13a8143075e079417784691c4d0bbe28582ee8287050c0718be50a31050e13a85e10286167c12f8621071a3ae2310c0410af608dc3348740841f1dac0e383708287050c0208d3905f618820a1c71b1542083c0a146218af6280c2db8bb1104517860f28274821b097c01480130f0e043405544d780821184271878088eb007c21743af800a1e92177c2ef075e11d42ad8db488c3118426b458d8a6616322e3c3af00820bbc78a86c11d6211d427184db196a222223ac47513950a7e08584c70033347c00c8d9e84eb0a7c07182750957143c20f44798b2e164c44d441f924e0b645cc8f57093620b2097c55b025d09d613a8478853f09d42e3829e87a72aec34d43af875e0cf626d84e911490a7e0718275067a0a7c7e4433d87a609d419e80e30a320e0c1bd8354867b09d4071851906f60d5419e861287a709d419f437f808e0dfa1aac92705b23d5c1b042fb808211fc1aa84e911520bec133889086eb140459a435580821e04274847e85f722742748a6c85a324d4499850115dd09d60718be504e90a9e2c985010c1509d613a80e3054e13a41688441087e26741ff89c085a30b7c5f7843f08822ba2153c0e3054e110421f886d07fe21ca153cbef05be110421f88bc84eb1c9415382d10abe038c285835504ea0f545f782df0cd10b46020891309d22182153c2a70a96142c1aa86390c860b4417d84e9054225ea17dc54b154a0f4c43e42df85ae3f2454785e085a3010443284e912a10a9e153850b06aa038c28681e916b60f545f78feb05f619a416b88a0854f0b44285835501c601042bd854b0da6194c153881b0a160d5416f42a7913e3f241a082a686ab16442c988ed0c650b460208a3509d22232153c07709ea06744f4412f8aba157c51140e393be038c3da812f054e038c2aa80410af616942cf825f17d20b441aa85a3086a1df41ba43558082038c153812f05a20d542bd85a504be167c5f4805d0abe037413a8f150d823ac439c803b159a2afc3108a7a85a300ec2bd85a504be167c5f48a0d142223345058a1509fe107c2278453142e2822097c0e30f6a04ba114c2b513d904be16884d309560a9c02082d1007604bc3bf8229159904be097803b141a284450a84930b1e1b0c35685da89570b44071844900820a9c2bd90530b490b46153812f06aa0dd416843d384d63b0a1bac03b01ba152c45787af04d60dd4274805111610dd633f8abe85a301041684355854e01042bd85a5113e038a168ca0d09d21dda097c70b125614045644007800e04bc65f831f19950a9e3bc87b501c50a3e5d0816a84fb15642db40e381c621b4276898481c7038c1f883db130d038e071850b008209f4276899512e2356c4a3427d808221f44348d5b10c9054e03d850111ed038e0a981e5130a038c397850d02a60b14285827d08960b44153835484fb0dd44c382051329054e0f280e302a609f4276850b0082231444288c110c622542ac82711aae08fa13ec1e501c60a3c0a9c7a30e5e013c2a9877d04ba069c7ec81531dea0f4c13e8bf4851f13b402080e30a161cbc432828f16420b4422583590a1a0a9c05e435585a63024590428f80f6217c43e88670e2e21ca071c50b051e0104071835509562b3450681e5045112ae1aa84ed10e90d5627484e7115622bc27380dd130e110425540e381c61de44c640e389ce13a438580411a7203742a588ab01c611041aa477f89d2139c435477989da139c43a47778082220c27388888eb70b8c26142238aa612ec11147558aba156c4d6474d85a63bea37ec09106c50b562ba8a1b0ed101b624b87d305661e9a020c06d00820b6437e404180da01043a685071df6126c28782d48e9b01b449386fc8e2b04fc11546fd8082142c4ef46ed888210fc4cd42d59eae20b2038c2d500e11786776833685d3102c5a142ab97222a8a10fc2a30b6101c624b82e9155901060368041073e01c20bac17509c62c74579858110b905d646287fb0b02235a038c06d00e205d40f58be51d66086e24c8b9882eb01b4155807081af110c1534071808201b42bd80050bc2112480d821b0f3e035c54d870103ca079c03882390dda05d45f48b4b030e00143b581d3043e12fa376c4490702122a06bc06d01ae1782153c4670915086e00982e90dda086a06bc2e301ae3bec39782a68563030406182b08ddb406c2a980051df6150c29e853713e51aae18d8313187d087e37e813d043d0e7e2a9844b073e18c41bd851905e6074c36746319a9202b4463439f8aa61cbc2868b1705a62b9475c42a7893a061c24c85370a8a0e7c11582a71de11786020857b090310345f743ad92ca09a44bc433f89020cfc1f083ac89030fb41ed8b0109c623221d6caeb09c6) (ReplayFast.packedGroup 6 0x246427f905e91933e6c36185910a9a140c82f89648d7f112c2548f9b0d86208c03d42db81260b6c399466f86a21c1c33785430d7d216621d843f12711ace488890b121e0fb450f44a98a0a23242cd8f9b0d8616442a688d904c21b1c46584a915c218e2254c8d911920984465859b0d8e3e6c3608eb10d92196c46d88e10d66395c254899a8d670aac42c86b289533e6c361866d0d823ac4364865b1cae2fec4e1887309523e82470c9b9150e21c246dc94f1cae2532465cbdb0a62232a46cc8c91f361b0c2c8854d11b218e469b88cd0dd923662818f9b0d92196c4778901150e217a464c1e50a0a16447cd86c30a9a232431c8699094e10ec3cc88d786a22c82466c3951197278c30c48c98a0a140c2bd88ef1196227c46448cb9202217c2e988f09193112c3be83c5046a036c5b548c78052045a290c17b1395147e4e6874a8a3b152c290851f0a3a2e9a462c50500f51bde5bb881f0ded14962aa85950b2e26fc292896e848f1b8c123485989be2a1a023c44b008d1fae171885881db07d407644a18aaa1faa1a7c4a1069d00260fa8008849f092c12742478b36091a0e4c44503910ac60fc82b085ab0a0c16a407f80fe2fe21f5c3ed07d5072e05a81ca910b11144c889ec90930f14281878a862f0c5c5b947dd833a2592387c54b07b61f721fdc5550e1d049609283e107f62122291c5231f411c3e2cd870e8cc319844428a268f7341ac3dc484d8106021c21747c587e21f121b6cb8906d920de77288928e4f07c4393825487d321341f483e5106d2136497884c9183258445fcfc312e922ee06d85931f5a2dd2230c3c51a81067e7aa8fdd033d056669c8a2680ab056402a82f108c11f0609487c091732e1c7bb48b385e6038a0e2c3e3038903b62ba80ec9163001c19d803a87530cd41d448af888e40a2456c0910f49187e14680aa875316bc1d440ed851a03b411541c38386187c14d48ab93ca1eaa28ac515015522a60f7904a914b05943f448a382f640f20bfc17f144a159c51c417f8ad215ac586400382fe000a450cba1031122761788a5691370d440e6489794ba038a3f2c43f0fc9225621f8b2a91230bc418e488d99fa349a0d2c1a516be124459c48898b2e164c53847e19e9204e409d85c289a3102c2684099810e02644a040578fc2015a1a9c02d06a601aa442c51f0fd1123e24781b09087110442147e18a86407a1e7c7e106bd0a5e4dd88851d4d099e1338297079d22160cd8107141d220e229816e91032f5462146d99db2218c36c45cf85ae173a431c1b30fed218602680451d95175e1ee85d6908b094c14a87f784a604e47734221844205642e884148fd7113436744b394aa0c04188c02b062111fe4d7866a863b12442648b4109650c5e51587f684cf29a4548826714610c4625081b082b305643f58271108a2912185c5911ed90abe157831706163a241888e7e855f2e741578e85062639f2185c31d06163a42110c22113ea09a413589e085df11fc177841490bb16745ee47e98a9a2d8237acfc516310d3e1a784fc8dd33d1c216446994ea1fa44aa845116210ace159832285d73cf40a642b385660baa195cd5508d2338200cc01901350ca620b8cd6864b1bd47084323864a1ba419783230652330a192c6e906560c9418e8cdc865733241958e8890b700a417546e98dd2216c18f832119c1216e66c83271d39214e24e84c08033051c0c68018824309c40f7812080bb214c02e485994a205cc38048539e3a214a42bc44d06c91c3e2248ee08e1b391c72283091c951ba67458e85065a331217ac12f04f10ace159814c834306843748b7d1589001e00382f4861f0c841878d908e171c2c386832d063e32b2386ccb90642398a005c00b0e1e1c3465948539ea6215c1f38b04909f0194080484b8cda03a21d1c56307451c3e38783091959211e2a689e6844f061c113470b9ce632cc1938e608007000c3dd40478e16122a001c17305c611348028367008e000c8308095013e30241c9484388762b9a41ac3fd07ca211a414c43b137d2096220843b1331208e34c86ad0ee23e1c7f3471785ae1c5a40dc1f10dce1e7a3fdc55d1ca11fe62ae83e104f11fde71a8a188a4315fc36186c50d3214823f6c50116e51f9621d8b1285f70bec4cb83e113351f8615d83388f9b10ec4bb47138b261c4a3dbc5930a9633fa3d7ca010e391ea616287828f1f3d2c51347898b26289a3c0c2d30fd91dfe76b801e8ef305ec17884cc8eef1404396474d881e2b5a3a0c17b12f91cc607187308e7b1fd40b287fc8e6315ec11b8df48e5b10fc5b9471b90d2059447943ad875a272238bcbe102fa0b0439847138a02417a293c43b10190436010810c850f0a1c29345a58af61692000c27f00011c2e232873c82c3058438943d18ac60f42330c51d0cc1194e01186528cdf097c33746e7888e240a310c09f0c411b4e24d874c84a30e5c470424f849e09421a2c59306891a6e116872c8a431534290467f887a1f920e5c081039519a671f8b988cc316843c74653802a20d2318c44713d5080e7998202835341dc0d4462181461f322f0cf330f51171e1fe83e51091135e7468e97061e338a268c0531ced11a607b8d9a883f10fc59243bf887e24421d7cfcf10a50e0e21f8a6686f70e3c22e8a8c86ab09fc412433f929e0fb44a442fb87da37f213ac43f1459)) (q (ReplayFast.packedGroup 6 0x5a430b47018a8635343804279982a09e2387c0db1aaa3a5472789db174a2102294c3511e3d0af638882bb06020af421542818aa62f9416c892717321b4c0d385430a7a14dc2948879050110762ca841c8e07140418546fd888e0d443e546f7926e140458446bf8aee1cbc3d1806d009e1d12273c9c501b6139a359c79f04451a6e1e68f3d1df518ae0f8872b04a917ee0c38f7302b50b4e16982e70f3d17d62a7899c8b4b16443f745a18a0a05822c0c43f11b914fe0b288f48a4b00ec540451590e2059447d44f78b221efa274c77b0e41139e3b484691aa512a600d8f0301dd123e0f8827b0d362fe2230c77b04a1117e2008f2487a30b1c1e843d389ba22421e8c2f10ace2fc4338865b14dd0efe0f8827685df15d4177435b888a0d6a1ccc1f1051209da086c89902190dee226835e86e718643818761044a04ec449435b872a1ba219fc44110110cf62c8880310160dec406430f8aea0a2450342ef851233aa159c62b07321c7a14bc35109ed099e1ca823f88d64092114c411056508860158d94840b140c45241cb8882257a044c1090bf5016e02d87310a0e016c39885050396022427484db000a016c398833d040a222c4eb89b91ab60f545f788831385081622383510cde2ad20e5c05b0e62141c02d808909b6072c39884e7094e169410284db044214142bd82ef13ae26e44b488df1385088626d873117de14141ea89d71ab625f2102c4db06a2111c2828fc906be267c16285d11359072e398850512a5048e12f81ad0fae024c048834f010207dc3fb8514821f097c0d687d7069e020404981f70bc237840e5408980b61cc4283805b021e022469c857f0d821b3475886490246078615089828247192409182a11cae25da091c979020332d44a7408980b6043c0808731088e14941a885051eb215fc36186cb0bfa19ec0f0839508be08a43b0844f07aa041c1b1808902463ca44e441238dc2048c13341e180b6043c39885051eb215fc36686490d8618bc08085251dfe0b142bd82210e6207844b78983052e25620f0c6ed11821b8410284571335043e080805b0e6214147ac844b03c201ac087857e84670bc41f283d0821f1b0475886c30c5e043c119823f196a2af44b7423f92b2250c41e894a84670f4c4c141e184be06b42138533108907460d68844821f1b0475889bf129a32d44bb406b8906112c1a884a91dfe0d8c024809103a2283c035810f10410406080805b02b3141c398412d858e2662080c05b0e6234e408081590466241c226857f0d861a64281823f077e04b40f0423382b2016c69c81010afe1b3432486c30e6208cc19f88ee8467164459e88cd1a6d056602d8d390e6205641878eff058a241c28189a5088214720acc05b1a7204042bf86cd0c921b2c33d815904661acc19fc37311e508ce398844706a22ad20acc5910a060562080c2330346016c39882330942098c24181e10202241c11fc57f0d8620a411f410180b61cc424184a104c607847cd86c11d6219dc19f850502010cfe7cd86c11d621b0c2c8805b167a0cfc65a87cc867f10ec4a64101867e0404484433f86b60f9419f435b924232d4486433f867e32d449189251e56248219fc90f122a3cac486423380b61cc446b8233061f210c2bf86c3120e08fe59e823b8b2a26fa119c57b00b61cc446b85911f3620943618b3d0466036c2304101996a247a073c181107d016e02d80e309d214141ad405b8476016c22685551dc6040411f84ff0b26039c187423b80b6227c7a5823f09fe040402d833f089a13fc2c98a270afe2d9469b86c3058a0e543568bff04760d04609433f8b26296c3ee88fc861f272469c8a5a8203016c2268555047e13fc2c980e702020984771885d1a7220a4513410180b6227c11f81011e9615fc36186ad16ca13fc24982c50b26289c21d90230062258c47d83411af9040602d823f01ce256469c84ff0b26129c2bf8b65144e1b2c16288290bea0e5402f8a65110e26cc5f080d307aa0b2440c8fa30ef6039417e830f0201016e11f859309fe016c19f41598dda056202dc48f047e13fc2c980e71e9614fc4d2805b104a289a29fc23f1e96110427f8788891f123c11f84ff0b260cfe3768a2b067e1cb44a7448f847e13fc2c985810a7e408c247453f8abe08fc249859301ce14fc4d24581847e13fc2c9894908821e3a29fc96f03de1c3c4d94525888e04b433744a9888e0d445ed85310856052409d86fd104108fe0f2823e891f20943c743bf889a0e541a886310f960b14013848f096108fe11f807b01ce3d2c28389070a06149444f8a27105218c428282c51cf6275a11fc0e7047e01ec3768507139226941f685830d860efc48385a116790efe4e483ed0ded08fe11f80e700f63d2c28383bf137e20744d2857d0d8619b44ed87e2877f167c12e8eb90a62120c06b88870e5108fe073823f00f61bb41df855f0a0e27244b78907134a0fb429f43bf91de0cfc4a1894f0a06165c396423f80f6235c4128f4b15a2289c28187fd11ee160447d40e783ca12a435f80e7077e129c464823f10b2232e392815681cf1afc25480e7077f227c4658f9b0d8616442a686ed0c71039e7cd86c30d8216442a688c9047e232c6cc8639077e039c21f89309197129c392423f9f361b0c31785910a9a140c82f807b047e253a464cf9b0d8616442a688c91236) (ReplayFast.packedGroup 6 0x9c6068349010a111c00f82c1028204fc2338519112619e439480b517de0d9c09a84d9202215bc14a80f50e6208c440f819303fe223a0a0c59d0b8216f412a85ad0a9104fe400880d06a2111c1a6801f0582113c0d9815d004e005460683490682066c2ce851902821ba43848fbd027e1a142d6905117021cc42ab856f127a36dc7b286ed047a18541858663167609bc59b414182be05744008c0d033611dc400844f1f7a050409f825d20a21e9c39885570ade24f46e489dd0b6a0c2c37288950d5a13d2406cbd11002111c4ec421d843a056a400c25f088e16741c685b08f8b014c69f4789863e30e238bc0d5129116a645987c48a3701ec0718b6488e70ffc430871e88bf1574171889707c20d041c944598f62160c1328ab90d95032e0228dca80ef13bc03b80e3102e0f4c40780cb05610f4e45c9031100d032e27f85930a9a10fc22c407787a601dc1e980cb100213fc2a680bd103215941bb830a87a7032c21f88d9101d032e2d785ad0196205c22f843f0876203c40683d3084e098440188050e8a408c40c445f8196205c27f8157056302f440c40cb89fe164c277854d01960ac440780bd1032116631c86e51efa202a158c4ef019601de27f84930b2601dc53c8472819715c42d685a9094e0cfc21f843b101e203422f8401072a032c531845910320ac43c443d391b213bc19f87170876203446d880b100e13fc131851b10320ac42b183d310252366277833f0876203446d88051016200402d856b102e032c40c826b11b1236e03d85af0b5a09843be87fd1006067439e88aa856301ec21f880f100a236c46c826504d609a440088030aee097c3fe833f11aa205c53184010562116246dc563101523662d785b710461b92378c17b0316377222dc17b1bb902f622d80bd11b6205a22dc45b02b2205c7d7845b90021bc428588130b3207943fa818b02f6377411a82a908b6294c46c86c710220a0420448db8de2142c409855b0aea0104283807b092a15fc36186cd0d5a192446d81e503d21da43fe87a50a020a1c278819d1005236e1508804817b02f440787e714a620141ea88db051a341c22788df97d63ca246dc0bd0fce2014283807b0de2143c28588130fea1dac3fe8f8f0a0212542c9880f0d321ab466784b710220d041c98cf90dda0eca05ec6f10bc6143c05580b51a92408c28380bc88b7154422581fd08b620642cc856d0df200dc7f1445b83fa236c2cf8535100638642c48271054a3e7422d48db901615ac0fe855108960cc4402877d171a07a401b88031fa201cc3b687f5031609c40c848d99002204c253818b0fea1cf40b68bfc87a71cf41e948d580f63ad43fa48c984ca09ac1348801077e200a460c4971df604d45a6427d84fa1d1427882651006066c42248bd8af6141407182390e6215dc402850b10323e6c3608eb104fa1d141328a0710050afe0468efb1f260afc3f848b989d61fd2452c18b1c3d22462b78fe2910714dc7f1474584d21d12147c56f0f460a3c441433184d62c0a147cf0d0f461cbc24b82e106620a3c26c488b8a16062a3dfc86f02ca23e2028c8eb0b26014446e447d88fa385a387c9d5082a293472e46e1882a37a236dc3810b8214622faca6b08dd17962f284be8b43121c36d44fb804a1be41c0876d0a31139e15d8fc8891f11a402d81ce8183030456543d7974206121a9c0410dc10d0e1a1898486970d2c1b140ad8da616742cd8da101590d1e604835e8483114c0848240864b044c1a94323888e2f5a0e1c26903850c163c5805b13890bae175832285d30efc4b3427b87ba0f5c407423d8a9a17d20d7c015060904de1928347047902fe3c984fb03e202fc5fc8509026e044439441378a0a07a409b80971d9a010c1b0413784f60974284879317f207c405f8821027606bc0c38137045614ac4459059091e166c75c85a10d8e0b1436a80db00a6102c17484e7078e05343df45a184ba1e4c0d781870a12222c283848f0b361b1c029840b05d2139c19185a106060684387488ba0b23c7c27d8792903f21ec68989048d27207c4e84627881e410c205437586ea24fa149cbd11a920a4a100c5650402189c34948839e76125c2b78ced0f4d16e682785b8899f09c426748799536143c0c380ed81da1daa393c1f111721c9a42dc25f153615c40c3872690b309941df484583e22e3a421c0e302ad20f62a6898c906740644b8483182d2059c0164829845e15c411c4325864a321a0c8ccab1c7a064472e41f783ee096a413c26305ee096a2c6c2110cbe081c2c648158e3625ea024c04f0092403229fc53f10d51ffe6588cb7082e31923fbc49109be1fa237acb1b145205ec46a41cf8dea073c58547f1870a0cea3f7c0e30ab2289a1f0c3e11bd918760ce88150c3a09ba383c63b0a8a1c1a21ec3d708ae10f43eecb3f1ef90dc62f48f3d06bd0d3e12f859f0aa619bc24c81ad1ab20d3c2f081f70c760dc40e885ed104d1c1638282fc803704fc00d47d78d823ac472b46f5839e1bd23e6c0f101e6004c04e8ecc878f2dfc1e387cd0fe2311a3e6c3c71859046608c8384823f0f741f188bc8217004c42d40f79a5a320407b8d6c8137026c08f831502151efe41988311cf61ffa3c7c3030602027c6b544e989d20c023c4c1f51e0d1d1602086a68e5722340858309023f047c6d54721808211a2388ca9b005a))) (q (q (ReplayFast.packedGroup 6 0xbbe28582e70e5d0ac607188fd00f614042c982b10dda34dc4e0807b092623f44b2819d0a0211141ca82ef0d5e13cc1a082b5077a26a4162855d0a350bbe071807b0d8a192c3b882c50d5229920e4c0e311fa01ec4b2819d13920bbc2ac86ed1a6e0c944e081c90afe0ad47db86c2864b23f417786ed1a6e0e544e480e300f6140417380031ffe0ad41ea83410e961b0c3568e0b0e5e270a187c0571a6d0b9e47e89c90af60b9c03d80e30a020b6417186ed0b9a2dda177c07b0a02210c4e442e7858a27242ac857b05b20b8c4c586ed1336173417385d9201d0b9e1a88247135205442d442c392ca079447e855b0082141c03d819d092a13c435786c51e7e15f215ec3d50af6249c56b85cc84db0b042ce84470dae294c1d480bd10e60f54283807b0a16270c28789a9057a262c13d866913361bb416589c107161fc426f826c857b0c1c272806505e20af466842c18b3a111c36b856d0df20aa47f142bf94ae0bc44d442b1944e15744d44067851207c441780670bfd0a6e287882a852b154c771420b9342082c6fc42939aa20c846a2427d8da61c4213dc5710b0d092616c8be5057d089e11c8226843b100c4de840307fe271c78083d50b2a06fc22889b0840f015c3bf41ff8932410a05ec0bd00ef2064124821d03fe205c13d820703fe205c1e9844b054a0e1c36b807700f60094713427ba062081a124c249102e07fc408808b101e2064316880a8493113412488110ea21d6c5e1853d093a2dec36b424982f2206413d807b0a0a092213dc54d09fe01dc3e38e590b3e0cf2124c8071016113440984dd05e209162748e08843b204404582078dda202440785b310160ddc13d87dc80d33864414806883ff15ec0ff824903fe15ec12288130a1620640f2820683ff15ec0ff8207056107fe158821d03ca07fa12ac733072a017c0658760849708e41874249902e091445e8812848b01ec24984ff102e016c12288051b2e1b0c36086ad1d6202f440c827d040d091640b807b092613fc02d8d970d861ab4278819b0f26200c4fb81e50ff9081e40b85590ffa235440b8207100a1ff402d80411f361b0c05f88030fb20cfc4668526840f1ff440b855911aa081c10ec4db0a0a204a103c299102e3e6c3668649100a016c1038fc31005081e0208f9b0d8616443fe8b3d00ae149a0ffc80511921a9a0fbcecb012e0f3a0bec56d1c321afc28884970a2e15b470c86f91e1a15442cc84bf0e5e04d403682090b1a01d416085a11a91057e78884be82bb1404421414783e21f02045c1472046112c8168e270906022c3d7414797de389c241844b0116154c0ae903109f61b4c1c0858505fa14643e987a30e5e23041038147034e369434e415d8896154c0ae80ad0b610576045815d0f4605f40af8eb3124e3dac3dd848082fb075c0afc15d124e3b2c171848082bb389c241844b011605747ab836315160de406b8057028e1ca4131415d9c4e022c2a9885d1eae2a2a0a3c1d3015a2f5a0a0c5611605047602b8262822315842b38b10811712642a9844b0d9e022c0eb8f57016a130417380948117154c22586e30b360d2c04580ab205a0e7c0f580371c4e126476582e317322fbc27d840c8117112c1b183511c4e141c08e406393aa233c17888b680a3014445340579002111c2ce804d02da069c2a98bd7048e41b402b884d003e11d4215817d0492091429c869d0b8601b40ae4057888e01342ee8057088e1674026880102da2f5c2a9877d048e3cec1a484551de6209c2e0870880af2004026816d048e3cec590805708aa007a02bc801009a1674223816d16422f5c2a9877d048e11d4232846308ce0b0417b8ef30a32209c5a58294809b0134123804d00ae044c041861680af013402b844708ea111c2a9877d097e1adc25e4057888e01342a9877d0b3a2f5c49387a31002015c3c0806305c60b9c088815d01161194177813f9aba08e2088c04d00c60b9c3c08447036a16742a987a310020d2400f8455058214640f882890aea13e40fb4063809a1e0422381b50b3a2f5c3d1880102fa13044298349003e11540888eb30366018a088c8990979022e4268dd9085e10ac016824b0f91015e223804d0b3a1e8c4008b8700ae022c0888d3502b904463d185530bde111c2ce815b0aea0572045c04d0f4620042238d670512057202bcb870aa60b0c00f8455058208746b3404d8b3a04fc02b880d069a007c22a82c10282013404581f11ace197c10e408b8282007c160818b09aa1ef2026c447027e015c406801f069a11540a0877d100201340a3808b0e623ebc40f408b900204fc02b804d088e20341a6814702be0d24088801f0e3a11540a0877d1fd2146412d81f701161d642f44147888e04fc02b880d003e0d3422a81410efa200440a844f1ace0994144869305362e7c2dd404d82be111c09f8057101a007c1a68455069207fc0268d6705120d9c23b8bef147e051a026c1ff088e04fc02b880d003e0d3422a81410efa200408883670d6e07dc026814683ff200409f8057101a111c00f834d08aa05043be8fd282bf111c09f8057101a007c1a6845502821df44008f5a8223111c04c408f8e7a204202bc44706a2015c50784a30a0e13f419281110a862084215808f052505767598940828316b42998ee6827f20341a8813f0852007a09fc801101a0d440d9815f02ba) (ReplayFast.packedGroup 6 0xc4496883505a500c64968031024a171c169c1a30e9100c60188f3e83ef097c2ff83691a6a04ec41b403189fe24b40fb833d07aa038c0ab8783058a2bf41cb803103460fa2018c50f181200c20fbc3d5067e0f54071857b03ee2a3c02e9023069507de22383d50af6014c3b99023103a0b4c2ea82d917ca07da169c593067a0b4a1a5c3d5072a29945478fff058a1d241f48d3110690cfe1b785c7151e1d2219ec4d3066310fc0e4428182620a020dac44b0a0e122c225902d036a1e948118a00864b137c451430f80f6038c3d542ef8da60882176cf0d10523b22173c0410afd0b7e23082e3040e0dea169c4ff0fdd0b0e06a886c857f106c05e42b589321d42158c1011ab909b6080826c851f18dc074426d8812100c3da869b01b221ac171800684cf00dc3ef425b8eb62f0c0f2824d834e3ee2124c55d07c104462ad8110847f111c133417f888e08fa097c12f02fd091e1ed89fc848715947ed422da02e19d2111c0411f3508560e38b8e83bf1b8c1a741d1965228ba0e4c02503ca01620e1c899077d016602c89c30a0a07244e3873101c6070c03d8059138607443da89c11e3a13fc2c9858316e61b0c69b86990ee20b1483441d18aee271c4c580250e9e1bb44cd85cd108e160c4e086c30aa6125c39787a30cda356416282d302ce1d9480741c980b2270c0e1898b039211343da80bd138221cc4b5806509d6321a0e4c059138617ac20481c380f6164c02c89c30386270427f89a9039217c44cd85d70179072602c89c30a16272403d81c3138213fc2a6859312f2271c0718f9b0d86366431c899b1a6e0b7c02b83d5107225920e1c05917ca270a02cc05910e6139426f898b13820406124892680ff14dc5cc4059898a25e402c89c900fe271c3d686c11d620404262807f00b2271c3d686c11d6227244bc8ebf0e8a259402b8b8882930994422407f80fe262c26289a916d20bc4704407f82f201fa094c25f03a1016602c856d0252262c2c3807f80fe02f2094c05904da34dc26289a905e204a44e081c30292266a0e1c24d07a10526183844d048904a601284c50e9e04a436988790e2104a6262802515360624183894f10e605ec4d48b690fb503b607682ce80ff266c06d80d51a65016628389c700b21bb42ad857f0d8601fc4e0807b09561254785898a80ff152c283807b0b2633fa02cc9c70ab6152c2cc802500b227042488d970d861ab4363825f12ca141c03d851b09fe0b145cd8d3700be1e4415a4059804a16643a786c720c20b8c8368701081e2942012c07f0292270c02689c70a0e27242b0802505e61e7402c897916f20bdc7ec83311606253c13283ad0ae2096c123812880b301fc01282f3009a271c0a487e7180e253c0e1898b138621cc0bd81c9017900960ef81491386070c4c589c109ba01344e3807f004a141c37689a916d20bc474b80591711077e0a489c30386262c4e084dd092223f4281807f0a0e27242c8905d0fd1070e02689c700fe141c4e485910292270c47e8873038609ec37682431382417428187f6838701fc10d88730292270c4a7817b138241740b684df11490526282807f80f601344e3807f138605244b281c303be153414789c0838723f40ce804d138e15bc2c48501045a25e410a89c10f46142c0b181c31391085647e8edf0c39077e03f89c310e601344e3894f03be266c2f889a9051e262c05e89c120ba05b403284eb01ca324c3e68d7883bf05244b28bc9129e01ec03f89c311fa01344e3859313520e2c2b5828f1382124c34486af13ed052603f89c30292270439782c5009a271c24b815f0e9e1e8c2cf85eb07aa15bc47e807b0a02164c2a881a705ee3cec176822307121bb4523899a829301fc4e188fd00ae34dc28589c900f6164c02689c7029208544bc81b7967a3e3a0a4c0bd00ae26d42f583d50ade16244a7822f113e266c0ef866b0cee17144d4407f898a01ec47e88730562262c272807f029225940ce82bf20360c044d482f11caa36a40db42bf80f6125447e85010dda266c2a78344829301344e388731316139403d84c511fa015c0a486d31a6e27241808561057e266c2a78b890e050afe22682e308de2e244b584d680ff21cc158898b09ca01ec4e0905d00fe326c1878964856321cc03d804d138e090c4e0905d09be326c0bc86ec84871d3c14041c9860e139403280d91945052628786691316131436982ff04da15b40a48d35050e11c20a4c873098a253c0c582be80ff23f40ce84a710e6417426f88aa809b23f417789c300fe2704281814900f60ac42c984db0ab636cc5138163009a34da03fc07f0293141c0e4407f83920bbc4e1855b11fa01ec07185930a0201fc51384351a6e0474817407f85de270c03d849501c6154c0e4855b11fa12ac121898b057a15f436186c90292196c03f894f10e61de44d4424381c601ec0e482ef1386156c47e84ab048605243618f1d0af9090e4c5855303920bbc4e1857b00fe227c4a788731e76301c2e689a9080e0c040bd8b9282931ab431784950a02164c2ad854b12ca0b0c5e4819d04861824279810702120e241a08149136907264e4859105de270c2ad88fd0392270426d85030f0a289c16286ed1a6e015c31882b0839327242c882ef1386156c47e82e7112e297403d81c90a020c3c51342ef8a160bbc43988fd138227242ac8eb51189)) (q (ReplayFast.packedGroup 6 0x2e404743979f7a11c21c9c40f1ffd0dee3d2828d06f311b4683436594fe2b0c56a8fa9130d0d1e03d89010a020d1c03d859301c600c45b94347811610fc01243438aea010422c43399082036c5df432b83ca063a188c59513f10c3e1178f7e85ef022c20442e78df20ac40f2822e85ab3ebc118410b8462042a159c74112890ac6025808b05620a047da42b18502012c158818f0a0e022c2e68407056608d473b42b381c6264a158c50b031e012c283808b060e1a6c7da85cd080e0c1c11a8e771cd2038c03180e309ca27520c7c18f0116012c158418f8566063a006c0b9001a13020c7c57505aa060c0c7826d851a1c54683418f84da143c31f828105aa022c35f804b0b9a141c0c781a705d621ac4c980e31c75063e14082e701160b5435f8b690096173411c842509a239a417b8041031e018a173c50f0e5209b616a8021176609b425f42d59742142c0c342b38116012c140840684db151416a8ffc8427022c13641558ae615b44ea85750462301c6ee85bd06720aca025c2e30aa6084c02f83950ea2130c29b804b02a9084e283850f19060e4a0aac59902a902963da850b052e1b2c5f2808b03920b9c2bd84070b9a125c2a980410d7e39dc60b827d014a084c152832b00ed0b9e3a387430ece0c6439f423b852e1b0c020854b0c72055c11d4297852e01042c182e70ab615747cd80310a0a2c3a14bc2e70a161d5207cc1171cb603e2111c99504e22572102c205094e00ec4ca82230d9a192429f81e5054225c2102c297094e00ec4ca82230d8608141a38505061d0a5e253803b008226544c283df0ab22f3c03d83430a3e2624035835100ae0c4414b434788921554020857b132a23d41fd842712e21f3c41987b0861f140c37942058d320c3a096c08b04be40bc10281f682170cc44ea409b8136142c28a809b0b660dbc4dc88fb09ba140c5a286a10c2221c40cc80650179026e283809b0b32154437d804706ca042c2268379015211841a3410b8b66142c1b78999021616cc1b782c71c05042e27584dd11a5026e2d9804706ca0de403a80a906de026c085837b025a22321bdc10b007220b2085c85708c2302204dc5b3008e0d941bc8075013a142c1b783070b32129c79e837b0d8e042c521800d013501d609c813b00e90dee023836506f202a43454365894e020404380050a0e1f445f187d50b5e10fc3d4836486f3143c3b541b98ca23dcc0dc43778802003a1b7c9bf0a0e0c964df836f06ee00ec4de83790fce2f1c285888b136e269c05e894d10e20c944dc437980f60de427f89b686f315b42c38e1900f6164c4bb823d0dda0ecc02c4377820226221b7c98906de0da40da89b703ca047c47d436f86f20dbc1bb89b715a2142c4dc855b1b2e1b0c283807b09fe289c21a882286f315ec283824b0e610dde28380e286df26241b4c21b09550d3e28282ba869b102c3e2434b88d611b4394433993aa1bd40e884510663289422d88ce856739e42638e6a855b324c71b83151c650aae3e5854309f903e67a48117002603e2151c0910f2909de11c807e84e7408c029407f81b601fa112c277035a09946f386ea840b17fc2108d34835f140403d419784e63a9408383410e0d047e02d80410a06047c0b283310a3a0b1402083310392065c1558b730b2a165c438805710cd065e0cb88710b2a1fe4437419794ca0f545b985931dfe01ea08fc05b0082140c198866081f7284c53f816f15a903e62f088c704ad03c614886e0811f2f7c05e407f938a348a030c49109be081201fc08f0f160f140b282c2804f2dac5b685b0801f2fbc01f8027007e025c030800f017a07241f1807f027606f203fc00f007e294c237822508ee111c343837906bd00fe792800f0f8602f41e38061017a0724792800f03ca01fc052816d0f8600fa052c71901b5003e00784470b3a072444280db0dae018476480bd07c60a8c03a8e1308ae276c697400f80c202f40e481e500fe3c940078fa301b606bc34a8ad7004e00fe1f180fb014a33ba013c03f0ee9003e03080bd03920f8c00780971c262e242b68db90fc206f2007c0611d9202f40e483e303ca01fc79283c71f1603c403a8027034e2e240c2800e81e70df4351407f80c202f403f80f307c60f9c43582b308e60722079cf2510ca3c94030807f01e603e405280bc81f33e4436e40f39e4a018405e8fa3014a3c94432407f80fe018405e811f0586036c697407f817a0184792886d10ca2ee42278e0080c321bc2f580f900fe01840f2816c807f036c01f82b280c3079479280f300c2252c4d688f91f4a26aa079cf2501f203cc0c582ad02f2065a156cb491f46006203fc07f1e1903ce04b80f901e6065c38f80450565065e06d83c7017903ce04b8f250aa203c40798013005202740548095055a2b9437d833881f302f44c389ad1e4a01940cb894b02f60d2c796878f0f9a062c38680f91ac50d2e0698f2518ea062401380f1078d065e4c38065135a3c940cb82a5069606bc0c4834d02f6252a1a6c987193e0fe40e4434b80ca13946214197930e0d2c4d68f25129605ec4c38065032e062c6184197930e019479289ad129605ec7d1834d11f2065c04589aa869b036c2248bbb1ba90d2e796803d00e61dd45a7878f013a004c3958e0709190cfe53286ec867b035405e42d38e2e02f2092caf520462b8a018cf3f0116) (ReplayFast.packedGroup 6 0x15b42ba857313aa0e7c0c580c59bba079411840c38ada24142b989d510f6030c3258ccf0562273a061c56d120a141c153807a8003079400040b980f6140442f80b381c601ec1a38a3b11dd029e2ca85ca80030ac400040998702170a000c507036a00042d98099060e0dbc2ca854b014e0a5c0f286c3039210dc3928638814f00040da850b016616cc04c830706de016c0ba80e3006215f40e486c30d02029c4b340b38002097413f81e501660d54288875f027603e2059c1e504fe097400085070ebe03e400081e50a0e00c43af80e30b660264183836f0b2a04ec3b48e2700b61f9439282f48133079401d850b0132016c4a889cb031621d45b4889d1355029e32689aa813302642bd80a7002e00ec2308b4f0451029e01d850b0fe602642bd82ff014e3cb420782ae814f00ec3f9850b05fe15ec04c840f029902665538087164101362cc87b9181100060268447000211b405380990695029e1308be303c61e92026c507009a111c771884d0a6214ac0bf85c303c60a12026c447014e015c3b4805b0002127c0719023085a1c9402640a78a161da402b805b0002408c08384470e4a038c01881750afa1b0c356862f093e013417a842b04ea107c1c18341115224ec25b404d872a1bb418b40018172408c2bd840b0172000481186ed0aa615ec2cc84471dc63c4c139877d1136038c45d80a7009a02cc47b824711f102ce071877700f5029e07186ed078a1fb47d64001a04602e437685530af622cc2238ee304e6036c00082d908221e8c1798d5510823eb41e2855b0a0209e2000c553088e02e42bd8273204613042a1853702fe030c00085c3014e0cac3e140a7814e0cac7e640a78982125c24e80db0af640540c480a705a60d32000cee30b320a0c10f80010d6a0afc05983668187408c20540b9888a0a54025407f8b3a154c08e8f1280db040403640718b223e32036c07104b601b2038c06d05ee003a036c0b900da01c43418ba10d7e1cbc3d182e102d501c6038872f092e042a038c0b90ae23c341ea806d03063d6c04582b10aa601fc04681a71e7603bc115826503d63fdc759859f093229743ce80710a920b1452186ed0712084c19c80c3028225cc23f83a48187276c5df407f80da370c158807e817302e44418efa8173022c16c82e3061d02966a38c3b065a352a03fc2f30a3101b6036807f0a6e04040458d0880ff04040f282ed0ea20bda038c59b0dc61aca036c0ad0f8e0b8c261844d03b1007654d808b026200740028011077a385200ec173080d00361eb81e5003e08c4398855300e20a4420a806d17ca125c0f282311cba022c1b281e7001a32ac0c8832f065a160446e801d114d01b6148841517da1c3c2bc8a4900d901c60f282311bba0794398850b075901b614883850e1d006e00d80710116154c5ed846e8037142c00d808b00da1884238406d80e2154c457401b803e2a6c0c38071205e006c0f280a1015211b41368db10e6201fc0ea806d09760d82036ca9b030e16640f2808b0aa63bec36a81550a921c041b4806c80ff2a6c261835d201901c60e984bf011616bc3d185431076143c0f381d700e211b434540718a1e21443d2406d85ce02e200dc545097e074c03680710a1614ec36d8a9b0a8a061c00f815f097e079404585530036023403f80a50f3e067c80d813e814b1514045822f03f60b9c05e80c50c4e03f203fca9b0a16061c28781e501da3ebc1678231018a023a038c06d0a1e022c2a980a1115e11c200dc5450a76150400d406d811611bc2a08322803f007c06c808b00ae11ba00fc01f097e3bec07d807100fe01b429d825f20061434107407f803e12fc03f82ef014902e611884070b9a41344ea40a584be057c25f81c70bc101fe0f2807f01b2378428c407f81f6007c77d80d90b3e022c2a981f100fe029480d82b705722d4c10b820d080e179415f40a583e202bc0af84bf0b3e154c41880a504b2034406480c310fe3acc05c40a5838e12fa03fc1f1003e085425f40719536061c54d8185097e3bec2cf8a9b0aa602bc0f88577014a2d2c038861b01a219747b4876d00fd042e286856f0bd604d426c40fb9732007e2a2801f171e071c4938545003e125c24d85370a8603642cf81e50aa6056c08580fb10b63f8a085c1e50e62015c0a340fb83ca097c8018a9b0116044c4ea830104be080c0d4822b08d208c40858ba301f5044e009827c803f007c06c81e5025a3784089808b0aa6109c2cf81a1047237cc3908df4834314dc0458f0d020235741d884c302d2027c76685371e1a154c24b854302b6022c24d8d5d06020ec4003886b03422e0a089c25f0a8a400c24b85370a862a6c0f2808b1cb210cc08987b3059e3574113412d892e146406cc25f07a203642a285372006143c09685c305161daa096c25f01160e5a06cc3d103ca04b4398808b07be0a2c692801f0a163bec04581e5025a1cc41e883df0a1e1b541458a9b030a16cc14d876b010604c406c8df50e9e08c423e82131b5e2e0c09b8e0f082e0c921efcefb097e0794045850b07be170c28786d502a90f7e12f8f3302be12fc0458ee507a60bbc3c343d382761c721e8c55309090f3e4ee856113023f6c4b643c7852e1b047588f7d0e8a25d20ecc1d906cd09b62ba826c87271c041c943bd87aa1fac2e643b3856621a21d6c9d5073f255c0bd887a8173)))) (q (q (q (ReplayFast.packedGroup 6 0x1fe0688f5914ba0b14045807f1e2a01a436186c10cda3ac40688bfb1336395c4d24183804e05f480d81830eb62ecc0d382b5030a150c29e85370c0e000a0c2c75102f9060e0be857b056a00320bfc501120d05f602d8149829205d608e895082e71b0c0b1c0690a96029a0afc0270ef9052601d802700b625440a4800113a221d4276844b0efa2f644b341498002274443a84ed1f3607241fb86cb0cf62f644b38057143e01a209cc03b02721384272887a827300ec53e89d4825b1b8c33740e58e1204e4216400b801600ea03bc2c7007501a605e8069029200ec03b81a313320fd40964069829200ec03b89bd01ca01a20aec027084d05260ae89bd07fa04b607289770f1a36d204dcc41007a2d3c039848d037a004c04e8e0680ef04b403689b7013601dc4a689bf0292072435e89a680ef04b403689b7013601dc096857100da26dc04d89bf0392057c01d8587134e10f44cc415f825a0576438806d136e0c1c275806502b30a94643414981ca25da096c0e512ee07244de81490c8a039469b896302b21cc403d8f4d052e1b0c31c812d09fe007c4db415982b2253428389bf171205ba0accfd5052d05264de81490a0e26fc5308243008225320a4c0e50e62038c53089bf06de0fdc1a14103804e3b4a072c1e50292039408189bd052e1b0c34c81c902b201ec04585050f31056608189bd000226fc0f288fb029207242ac808b136e3ad44384155804e3b120a4c47b01ca040c4de800100822e240ee80bc825b01ec28088fa82071f9c072c0e5137a016c4db81e511f6253408189990116072400089bf0b22157c098812d0cfe140403d83ed0afa1b2432d86c30cda34dc4388505137205ec0a4866702c606520a4c2c50a460e920a3ca5d06ae3c7a096c03b09da21c2081c001137e227c3da89631372174c43840e5801e0f54096803b020610044a680bd1332269c3b780e901ca19d443885f7109d040e4d38103137e026c03689b6820704b401d800f07aa07244a680bd038a039434885f302060194438412d860e04b41b7413f82ca0662098c92717322f9416c86d309320dfc358412d801e100c2028999039210f44d3412589de057206ec57b01ba141c12540dd8b66047402d80dd0e6104760fe805b12f607f4398850703fa016c4e8826b0abe2c0a06ec507146d009e06e8551004e08d40208bc0804f2fdc020802681bb15442a98555071a05b440f80db138a2d9a04fc0a9013e2082013c5ab0aa616b42a8855501b60c14013408984d23b0a01dc08901ba00ec4c7811d132a0b2428b85eb02fa230208ec987011200ec4c780dd023a339c4c2411d81ba112c0928971023a251c05e822d01d1049608e89470b660224729822312ba02f454b884b0c49047608e89710fce022208ec987023a261414780bc823b00ec4c7808919ce037609281c9017a261c030c1c50d1a3ac47be403b80c2079406e803b00f50376044806d131a037443584df0d4a04b451d894681bb0224036898d0a9a00ec08e80dd0e7218e2096c1250ac200ec030811d011201b44c6883d092201ec27f8345025a19f40cd8148825b20cc33e403b80760492085c2650cf900ee01d810b00c100ee43589870532018401d845708ba0164035898880770a642b080610076251c096895d1066413c78b403b811201b441e898d0532018401d81fd02f609ac089820112ba07b4094412d83e20892030c08900da047406e898d10d6018447a4125932a00ee044806d0075047604489fb088218144c24113892209c40f7856102f6137c26782010c4a18a450e865b07921332044c9930112044c4c6820500b5044e0458088820f05cc8308392811327ec4c98089020e152c06e811d052e1b0c0898638823b264c04480e301ba251c2af8a27022706bc47a4107820e2634044800d003e0794089840f0e31044e4c982970d9a1924068899512e23f0c4ae41078112264c2a580dd094e016c01d82970d821b1475889fb0c1613fc5608ad31efa261a044c089131a264c02d8089131a264c0838205022607244c982970d9619ec35d8986822727ec0898992820f02244c981070a4a01044c3855d1629041e0f289930112041c47a4113840a2632083c98d040a047a044c993020e044c045850703760a5c3608eb10d861a043368499132a27ec08e80890cce196415e82c5130a0e945fd83890d72262208ec08b0392141c4ca82970d823ac402b8e571311022604581c90a0e26540a8895d06820d4404489888227264c08382970d9a1924020850711ea26540f289711f860a7442c895c820f041c0898507128e23d44ca80fd04862572089c10711ea042e0f28970820f264c28382b50376251c04585cd039226542948eab0fae262207ec1e503be0032052c8810d56029207dc2a519250346283807b01a2141c07d80ed052e1b0c37687b681f7141c07d801d81da15ec00dc18f003600742878d07051a1daa07dc50701a203bc07e81c907da03ea07ec0010a0e038c06880ef133625cc018845881f7000407181c908b225ea07cc3f10c1d0346811854b01f2034414b86c3011603ec283882505a2049431c40fb81a2022c14b86c301f2408c28387251e9a366207cc48301a2143c28385e320460a8c05540ef818616f471340ed80021cc2061c0c30aea034600081588193124424a8b3281871bb42b68baf0186) (ReplayFast.packedGroup 6 0x5cc0048055052e1b0c04982e3112e029c2a581e501fa01ec25086670c620734034886f068209220b9c0d1029721f408fc0a70c5a21ba053c1c90116024e0168874810704c402a405f89322e6402a405b80be01a2027c25f03e2015c0d68dfb0c75010e0578509038500b608f817300b2029c02d8041005a020c0d0844706a2015c0a585070a0a01e4009809305b61bf4155873300760e245c3804f00860fac172857b05f6101c71d886c80f3166c40d839b0ec218641b980791e4e14dc0a7822a8343016c08f80a702e600b4283819780d2016414b86c11d621b0c3408e57030326cc0cb808482e7029c2cd802d01e2075c01680a700b6141c282875500d605cc2d1829708960d8c1a0806903021b0475886c30d0216d420c89b2829706ac251411f83ca00b2053c02d03ca068405388e301a1029e053805900b60a5c361869900f613fc0208771058a164c08f80570e5a052c1ea833e823f0a5c362811f00d1029e0d0805b00f613fc05341a180b6010414b86c30d3201ec3b882c509fe00b42c9826100621cb417c8058823f152c1888058810b25bc32689b281070a5c3608eb1005a020c04280af0a0e120c3b387370e76283c1b6402d835e06a4016805b008200040d38503023e01ec0ab81a1037a10ec03441a191ae06820d3c1a900f6141402d81af037223dc0de8069001200ec0d382970d8219dc48082330f7d06f602088cc8373016c0d381af0b220a5c3618d99095e174447c41a78372129c02d82970d861a6402088f7037a0b142828eff120201a45a28849034d06f602d82970d861a6402084b50922141448041b9835e016c14b8041119a01a40d188f8835f00b40008907005a016c0d48041052e1b0c28186990002129c349807b168a14144eb41a9805a016c14b86c30d32010400084a70f561a4c2ac805b00820a5c361849309fe164c3568a5b0bb607220b1c42b00d100b602d82970d9a1924016847b023e058c13181a9035e113407088f31f86241a0d7c1a902c6098c471805b052e00b423d811f02c610fc365867b123a1aec48b41a9805a11ec08f816311e200b423d811f01a2241c02d802d08f6047c14b86cd0c923f0c479414b8a9618e40ab9006805b058c25381c904c6112c0a5802d0e49052e0b1826300b6029e14b86c30a96052c053417382e60a5a0b1c4a701ba058a0d3c66d116a1f8a0b1c05702c601a20d1c6c11d6221520b1c16300b60a5c3608eb1120e215447c416380ae016c14b86c30a06058a053c0a700d10686412823a824f0704093419f80760c041574195860e3ebc5b4806d0b320aa415280b9076222c20c8c0dd04c603820c4c405001d03fe1ec803a81d3035407483dd01fd061602b806882730fe450f412b81c620fa07cc44b01f10296483887d12b20fbc4eb404780da2fbc20080db1c4e101401d804702da04e40958cfb014a1e2c0bc803f09d60ab2095c16d01b604ac3c58179007e13ac71b8c93064238ba09cc3a90271060e6348417198105e616187f4825705e40958789187d05e61498c42809b10d47e880090dd9009e013804c82eb009c0dc416b804e179a033c02700cd0466013811882b7009c3824153804e12a20a7c02702b5053601385fa8297009c42e40cd804e033209cc027205504860138210822b009c1274101804e052a01bc027006d03e60138ee081e3009c75c40cb804e0ae205cc0270b6102460138548801305e408080090172024400080f8812300240d180b900b6050c04887e5075e01a416b844d091e3c5406586c2817302f400481a3017202440348fc9068203c428589d5046a062c6ee83310eae0742078c0f10eae26c2086c1c912da19344d840f980b605d2078c965145e2c140908b2c81c3009c81440b98346024405c846f00120384234889f046e37ca070c027089a02e4048800900b61df439881ff023a1f940e78a2d0dde2882065c68106be0d0420c89aa818f27fc78781968173118428380b88123024428580cb151e0ffc16b805f0012173c02b80e11e86079406340e181c20d6a065c2d704a9031e398823701e102461ca82d700be11342e7809706760aec0658430808b0a5c3608eb10392117c72b89b280130b5c2e780970012139c19d402d804e1b3a004c00905ae11341af84610a0a3682004c027008a173c0488093089a0b5c810835f0b3a2a3c02f839515ba0b2c1a483ff0eba00b40868a9f0472002430f80c6808b03e416b84c3022a017c2e78eff0346167406580451e860d6a022c027008a15d42858390822b04544f88fc8822b0b5c22685cf06be025c1a7833a81f30a040b640e5804e293a063c3951e4e039405d80c7022902e61038fc880ff1c2c01d405582fa00ec045818301a203e4376805501c6160c364865b00fe125c68580b916e502ce223806880ff01540be857b001a038c0c1803b011603e405987a30e5e069c02785e5058a05ac0a7813900fe160a09cc03b00ae111c29787cb080e17a40a640b382fa15ec02a800d01c6060c068803b011603e42a58f590afa1b0c364865b039201ec07e8713016503f6389885e817315ec00680b880ff1b0c33686c501f2152c0348bfb1336054c188405582fa060c068857b093201fc0f280fd1df61414118829102723cf472e80551cd901fe282802702fa297424c859b030600ec04580f91e7a01fc2f2814704cd)) (q (ReplayFast.packedGroup 6 0x142c0da818b056200546dc850f0b860994145863f045e01460b68589032637240538050802b1704037802b002a094c08a878680df141c01582070b5e09747e9836280cf141c2ba8d35050e019c2d780cd00de15d414480990a0e34d414380ab016a00ac1038362819b15d4144850703e2142c0c381b304561ecc6b340b996860bac01d40858b3202e40678ee708460212064c0690b2a038c00080c9025e03345db826e819f0a2c21c813b19ed025629c83b70185021608b85ed019e0372022c50701b2097c5f1402798ea311c63b8c5f02ee31ea00cc0450ada162411780450ada142c00780190b0e00ec0ca858880330114007856d0b12141c042850f004e04041b587e10a16062c03681b50b3207940f480370e5204f4204801906ba025400b87f0803305b406d8361026a006406d80bd10ee0a7c4d04101812e0cd41b040dd9e06024201cc5070ada01b4285859902d62b2c01c87f0818b1664080408585820116285818b0a1601140f2810e808b141c28580e300f6031424a804500aa00c406e856903de14040428baf008213c435786890716017a042c031005a142c07181030012012c0b0808502da2292087c0e30462040c6ee410d81de170a084cdeb03ca03f2021c1e70246010c087402580120092000c001139d041e000810c81930004064410380020e7a07ec00104ed03b600083ce81cf000410e40638002018a028c00100a1038e00089d481c3000440f40dd80022bea068c0011b81033600089ee818b000444440bb80020692053c0011279024e00089c4810b0004689408380023c0203cc0010ec5017e00089b080b300044c04055800225b2022c00112ad010600089a2806700044ee403180022412016c00110f5009600088c280071d6c006850b02ce05a417780030aea1e7c7758226803b0e540344001803a00040128031006600b44e88753052e1b3432489ab008201a433781e512ce3f0c4bd4041852e1b0c340802d087611741a9811b04ca0424174401d804a07940008025006600c4045801d025a065a00ec08b039200c400e862d078e258200ec0310066007404581c90002009454d84991ab21b8c14b86c30d02060403c80688067141c0004031804a00740008093005a00cc06880310082272c3a9895113a219bc2e989668083017c0004031804a00042cd80690062022c0e4801d0002166c01280690062228401980d1012615ec020895913ae05ec062404182e60002018c02d02922544004811d01a2267407c89d103520722012c01d012600b402289cb008201544a88009023a03444ce89d10ba6259c081805700620092020c045005a01044d58059001203444ce89d108821bfc1ed859110922dca02cc02d008a26ac14b86c10cee00744e5816d008200042bd803b07ca0bc428389d11e56016403483cd06a23a54590840e80b300ec1f28f2b00d20d4402b8eff119a194c0d8404580020bcc045802500b2000400e80410a0e1eb436686490d823ac40228057017e01a472b81e0808b01040008507003a022c3d686c11d621b0c340802502a20d440348085000205441a881a08083000400e8093005a010427180451395016600080458a0e020a018c1a900d10076282800180b200040538030800301a405d8059014e00740008044817700cc02cc0010176016400e81e5010502ee02c801d03ca0a5c36186cb014e1bb4000854b00f602ec09288f7039204c401d831911f102ee03d8d0b1dfa241a02cc0010e620a5c05d80cd00b23f544ad40cd8e620a5c366864903c101660538731078e0162063c009020d02ee05d80a7003a0004063801f00ae01a402c807b035205fa063c01d0e620a5c366864905be0a844b940bb80021cc414b86c30a9602ec11d863900ae29ca05dc0a70e620a5c362854b0dda0724188803100d1029e045801c8067002402a4031803a00241ca82191ffd0076018801d000200b406e817d0066031c03489d1014e02ea063c2970d8a00b4319854b0876031c1ba860a818f038c016815703461bda019c01d0002038c01980690876232c0634033817a000400e80dd018e00c41ca803302fa0a5c364865b089a00ec0718093005a019447f89ab00f60e8c4e5857700ae03344b3896b033a32a206ec0090063007400080310e4a0a5c361802d0c660372018c001003a038c018802d028615f436186330e4a03766cc899c803b007400080c7805a2742053c44f0255007600e80e301cd00760e4801d014e01a42ce80e3018e098422380b8818f3e6c36686490d9619ec01680c7117e297a063c43f0d75029e07187d71f3500760718f9b0d823ac40d34001803a03b4068800101ba029c22485e30a1e408c07084830d1622b413140a7803a00b405380d1164a2bfc004850b00761fec59140a7803a0344053803101da0a5c36186810002038c01680dd018e1e5c5258a890c9a01a411f81e70c3e0de405540c78aea1162053c0d100960344000844d0321024e04980a7018e052c0c780ec818f141c0a540a7812606ac10d81ab01fa029c049812d00d2031c08f88d1073201520b9c06908a6184c1fb8172835703f400f809283530fb42c786cb0cf6287a0d3c0570343395c034417389322e6401d40fd812605cc053800905c600ec02a889707ee03f443e80010aea116443440fd82e6002402a82970d9a19244338fc310d2) (ReplayFast.packedGroup 6 0x22c0038001018e014a003c00900b2001c000805305c60244011801b00120b7c0724007800e000402982b505bd001e03c805500be09a43d04001801a00042a680030066001c004805f00b201d42b1844f0615005e289802a8013005c02981e50f6a0024282800700f60004070802d00a2326a015c44d003a00ac2fa80638056009200bc1e5002e09340314017802e022c02982dd0e99018e00b8bc300a5009600e8080802f000407180530742005c26f802502c1005e00b81e501c205b407181031149005e0f2816d01c2038c00b80bf012605842598e33006a017a00bc1e5014e05b407080e30006044400080bd0132005c0498161169e324c02e8063063902660f2816d01c2000c04980bd02c20c04719806300ba324c759807281270024029c0db0126026420580531a5d026604580fd03ca05b4070803701b63472041c0830ffe01ac7358dbb082e399204bc097195a01ac72f4097807601a46574095803e0572048c0b300560d7a046cdcf1d3e105c74c408599a6105c66d4083810639ba01bc037010a023407c80370116024c01f816d012216bc4b582a90eda38a4645837100d63892048c0f1011b00dc042808b0036169c2cc8037010e01cc209848a810f05e43c58051070d02160c48092806f0ddc06982510012022c224848b0dbe0214004837703ca022c224896b01c205b42968036810b07944b580e102da3894645806b1c5101be671832918e101960378e051c220194640406f810a01ac0378c86810b31f40338e08810739c420b8dbe8103008c0b1407d803a008c1dc40759c4e01d42c88079800600ca03ac1c9001a417c7c7403b861200ea037c313007501ae18a803a80d30c8401d4067865a00ea032c31b00750176032803a80af139401d405189d600ea025c31f00750126186803a808b0c9c01d404187e600ea01cc3e7007500d6178803a806310cc034402b86a201a2011c44500d1007e22180688037167403440198146027a00ac0af03850046393862a801b00440f280310a0600040068003006614a40a3815f003100460018033001a016400880310a060004045821b0392005402e88de8023000c019800d002201ac0aa80188023016408481c9000600cc02a85b900bd003603c807b0a0213fc0018031000200cc05681e50022003400c827d01da0e740fa8b4b01c50066034801903ca00c42818501000201ec04581c9020e086c01d86810d1e04e405e40198b46015402c826916ae017a00ac45700bd004603d859304be167c001801f006600046e484ff000e18e4347805700d203c46f581c900a6287a003c43b00d20344003800900221b9c1ca888705fa00ec21a896b002a08e43ef4015800e0e540688887176a035c394401188760612003c44100810016003803a8007141c00a8019000601b400d4003802a0064011800500221f9c0b681eb1eb602dc00a80190aea141c0da87e7047a1bb400180690b2a142c2cc8725029a3e643cd82650095009e716897a804325cc0db88f6802300140da80230dda141c28580e300f600040708011193500160da8507000600540108015003215d428780230a0e000c2cc8175000a025c046868b03b5001600a801903ce15d428780050c3e000c01185990a1605343b5826d03e601d409e8f0d036a1024183850702ea16cc01c80270a0e005428581d302e2088402487f0804f07f43cd80bd02f2009c6908d1f01ee347405880350c0500160018023002a00642ba81b50b12028403e8f9904ca0012011c507002a00640da80030a16008413d803b16d20a9409b402180d200046e4807b010613fc2ca863d0ce6041a008c4df0059000e00a80190aea142c2cc850f00460e545da850706f60274001863f0e52079c0a78045047209ec01d8b69026d000e5da801900da063c0f28002800b004401080df000a082c05e4023802a00640118507031e00ac03d800101c2015430e8030805706d400a80190aea141c011818f0056143c033846d0c7e01441ea834b089e1bb428585990812054c01c81c9017a26840a2886912fa137c4bd4067802a00642ba8023031e341c037820900cd01be0b6858901c2374a033c0150032143c0158d07051a18fc011818f02da09943b48507036a1e6c392823d0dda11e4025cec310d101160b68589032600b2011c0150032008c015c081010e2f42011c1e70a1e187c1bc876a802b00540ae80450a1e1dac1458023088a11b40864023836a0054022850f0ed607dc14581e70a0e036412f81e50a1600ac077823d00de008c11781ed07a6162412b807b03360322015ca9d002b141c0da8015018615b40258dc9014e00ac03380e7081d019e0da80150186141c2de8a16805700ac028c50b0a1e02e2015c0150ada01e4287863f005609747ad402b802a16fc0288507036a030c025856d014e000403d853b0a16218c129802b033609bc357864b00ce0b1407080ba80cf0cdc0cf4051836a0054061853b0a72141c2858333012a29941dd85af0caa1b6200ac50f010a3ff47ad863f036a141c033850b002a151c06280851eb63f4c28782b103f2015c08b868b0872099416a8050810b141c13f875f1b7207a483a83d2802b142c2cc81190a0e00540d985f903d602dc7e982b10a16166445880cb040e129404880eb010901be0118fbd0f49008e2e1828b0f49005601180670a0e))) (q (q (ReplayFast.packedGroup 6 0x26cc2eb89a4801b001c012854d0006141400d83d500f613fc010806d003a072401386ed1a160224015896102ba06fc00680b2805715340384027800e0724376890709ee23e2012c051017a01740ac4021894e06ec0b2816d0042014407d802380ba02f2010c00700061414685801d00da1bb40db401d800e020400e804f0042002402a8503004a01b437681c90006010c0388022804b0164010800900aa0074027805b0922137c66786971d62193c0018043004600dc7be84cb039201d404540218042002402a4021800e0164012805f00ee0074027850300fe12e43508611017a01740cc401d80060024021805900aa0084282805b0ac2009c00e800700b20154282805b09be124402f802b007a19c432b865b096a132c0c680bd01b60a9406a8c428057001c02f802316d200aa00ec00700b20154010850500b6137c24880430ac21644040803900d2018c29d8053010e007403c813303de0132013c0070a0a016c021808100be01dc011803900d2018c29d805300f2044c0264021800e015403d80590042014402f80770ee21a7c3328043007a006c013805a807b001c02f83d508822fc40114027800e015402c805100be01dc3b886970c9e124c2b080270991008602180210073001c02f8067039210f40114031800e1104436402b81fe00aa017c87d150a0162005c00700160f1200bc017088200ca015c0351d2900a666887751a95009e01a8022803b008c1c7838b00be018403e801d1f46009c74a83c31b25009e1e583c11b3500060908000804301a4009c063001f011c000400b804206d40078009001600cc43e85910882004a005c001037600240b68085004201bc05e800f0016036c02e802702ca26740208d810541009e1528c2e8043003c00580db00421bb40048b63037605b468e82a1036e190c01385fd024d004e1508643167a21d2007c0bd00be002c06d8001010a011c02c8013005201d402e8c43001e3cb46a2402980de0092009c1c9004610f400180428017023405e80130a0a3eb4280859302f206ec010800b001201b43c5803f00ba00bc7d39044802721040bc800915321e2a005c6ed1c59000600080450026002c7d1806100560242009c00b0056004c00580450f9a37bc5a487c31f22025c060802906b2162a014c0830061004e1808303005202a407a400b808a024c030800b007a1dd40398b4f007202740098b950b15002e015804501260184047877b076a0c0400540938056036c048cd230122210437882d28123036c0bc8d22811b0cf402f401f889e117400f40218a9e00ca002c0050041009e0028026811700141594087800a0eca042c005105100065e28000810300144bf407f800a1c6a03cc005025101d67f0800080df3864000406d9fae0002035c0050d6d01a6786800080cf101400040638ae20002030c4030001017e002897280b700144be4059800a21a202ac00512f5014e0028944809f0014479404d800a256a024c52112a1011e002822e804b0014000805100da25ea011c00512e9007e00f8488803b0004011801d076e0b342f580f305760092022cec90001010e002898280733cb43ba805a800f000400b8003000e072403689d1136602f4021844d0071010e1f1843f0a9a000c2828d0b00f613fc20e8735089e36340124039800a000400189b3017a01b44e8898313ae21f426f8a99120e05744b7872312b209ec01a8244802f001c0e4801700c202f200bc001000a01b40e4843f0b6611342c88975135606dc2a688f902ba25847e1808904d2190c32084ff04823ac403d801700c600dc8044033932e00e40198043133600144b986bd1291010e00189a48067000402389a50072252401c8997006615344368043133e0fbc08988f702aa257a021c00511220002019c033000100e64368001008a266c0368039133a000402389a5000a25cc02189970b22158c22e81b711ee02547ed895e80730014000804513363f84023899712e6012401c89db13a6158c7ed40398002011c4d2800512e602f44af803900ba012e0828f951f850126000806d133a0004022899b1fc201b40288bef0092121c0ae905b02da376a024c0011fc2014470b4045800a25cc4cb82a10c8e19ec05e8003038a2692021c0010066000405e886d086a0134028805d12d6321a01dc005009e333402140378ac2158c4d6400f9802003c6a5804b1a8d003e024803b1aa10016000800f00da000405e80051356267407487e712a100ce036899c805b014431a400f80020114002800f01b6102401b844b12d600b407882a90eda34f41b88032808b0004001854d001e0f54002818903ca1f9c37681c9017a036c0228997134a169447b4045894e05b406a80450f7e3472022c43d01d22562019cc3500d634ea017c00100a201b43c5402d8002001406d806d000a021c2564005800200140078001080629dc796806480571db400040058002003c20182a50002003c20180050b0a01fa002c001001e100c01685af0fce09740198005015217a41be8025005e00aa016c001001e100c01686c6806700b40ad8004805b0e1c2e4804b0bbd00ae015802d0066014c022808518d9014e74084171b8900ce033804b030500b601680670096331a016ccdb008a3a1a015c06f0da201a4046401b8bd60002006c45108a626ca004c06d0001001e30280018002) (ReplayFast.packedGroup 4 0x4400489d100ea01bc4a880490a7214d4700826b000201ac7214011800e003c0e4800b000a002405e805d0f16036c04d400f800e0014004899d001b000c4e8843d1355002e00380050012267405e83dd135500160038003001a0014028800b134a275c03b8491001e02f402080110ce2195c25885a313b6188a008c00700060eac4d2400f800a008a005c007000a014400680bd00ba003c00588f7133e0044667400b801e001405e805d00a2003403b80410026240424880150962168c0058622802b02f434f86650755004e028802d0023183409f400f800a003c05e805d00a200340088017000e02f44cf807700820074253878300f600ec420804b12d100460038005001e02f402e801d00a20044009826504d200cc00380bd00ee01043c1807b077e274c311401382820072008c561003a3f6c003843502ba072a002c00f000e004c2c88011003a01d437681c9000a06dc21e88f88027001c253801102da00340018693120e02944eb850300ea124426f86ed17961fa2008c01100ce2fba008c0bd000e0724376800d0a9a007400780130036164401b801500f613fc044802b12c2097c0858010802b00dc0e480070066006400e81e7002a3f6c21e89608037001c00e8003134a0a3c4d9400d80061414685807b09fe02f400680070006)) (q (ReplayFast.packedGroup 2 0x21bc002806700ea219400f816e800b001c000800310fa21bc436843d0391000600380050002002c004899d139601b400681c88017002c15280648017300400483a70c0208843cd4001800a131400781c90002019c02b80bd001201744d58035000e00245b4878b0051000600781c9036a13140058005003a) (q (ReplayFast.packedGroup 1 0x158c006803117e219ac7588155005e16da006c007000221b4437838b000621f400580ff0b22002443a807710be140c2208a468017000400e800310fa) (ReplayFast.packedGroup 0 0x1c001800900160004436887510fa01dc002886f01fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28407 : (runProg 6 (evenMask 217) (s28407,get4 s28407 0) p28407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h76 h78 h80 h84 h90 h102 h104 h107 h116 h119 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u55 := (R u119 Z2825 119)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u24 := (R u88 Z1182 88)
  have good : Claims4 f s28407 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1363 u28 28),Z5439,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2280,(R Z6596 u116 116),Z2280,Z2280⟩,⟨Z3456,(R (R Z7465 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5089 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1585,Z5597,Z1585,Z1585⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R (R Z6788 u16 16) u80 80) u104 104),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3735,(R Z7803 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z5203 u26 26) u90 90),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1815 u107 107),(R Z5797 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2781 62),(R (R Z6940 u16 16) u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨Z943,(R (R Z5350 u26 26) u90 90),Z943,Z943⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6208,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7224,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4367⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4818 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1388,(R Z5475 u107 107),Z1388,Z1388⟩,⟨Z2325,(R (R Z6716 u16 16) u80 80),Z2325,Z2325⟩,⟨Z3534,Z7503,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5118 u84 84) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),Z5665,(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6815,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3783,(R Z7849 u116 116),Z3783,Z3783⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z5238 u107 107),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1831,Z5837,Z1831,Z1831⟩,⟨(R u57 Z2942 57),(R (R Z7070 u16 16) u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4190 u26 26) u90 90)⟩,⟨⟨Z1041,(R (R Z5378 u26 26) u90 90),Z1041,Z1041⟩,⟨Z2136,(R Z6288 u116 116),Z2136,Z2136⟩,⟨(R u62 Z3181 62),(R (R Z7295 u16 16) u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4484⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4866 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1470 u30 30),Z5509,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6744,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3614,(R (R Z7595 u28 28) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z415 65),(R Z5153 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1703 65),Z5689,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2611 u118 118),Z6857,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3858⟩,⟨⟨(R u71 Z751 71),Z5308,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,Z5968,Z1871,Z1871⟩,⟨(R u121 Z2960 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4274 u26 26) u90 90)⟩,⟨⟨Z1095,(R (R Z5397 u26 26) u90 90),Z1095,Z1095⟩,⟨Z2191,(R (R (R Z6342 u16 16) u80 80) u116 116),Z2191,Z2191⟩,⟨(R u119 Z3257 119),(R Z7359 u28 28),(R u119 Z3257 119),(R u119 Z3257 119)⟩,(R Z4596 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z5058 u84 84),Z141,Z141⟩,⟨(R u126 Z1541 126),(R Z5558 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2427,Z6766,Z2427,Z2427⟩,⟨Z3668,(R (R Z7743 u28 28) u104 104),Z3668,Z3668⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z5178 u84 84),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1754,Z5761,Z1754,Z1754⟩,⟨Z2674,(R Z6879 u116 116),Z2674,Z2674⟩,Z3880⟩,⟨⟨Z859,(R (R (R Z5331 u26 26) u90 90) u107 107),Z859,Z859⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R Z6110 u16 16) u80 80),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u57 Z3029 57),(R (R Z7188 u16 16) u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4306 u26 26) u90 90)⟩,⟨⟨(R u7 Z1146 7),Z5421,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2248,Z6460,Z2248,Z2248⟩,⟨Z3384,(R (R (R Z7418 u16 16) u80 80) u104 104),Z3384,Z3384⟩,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1372,Z5446,Z1372,Z1372⟩,⟨(R (R Z2290 u76 76) u107 107),Z6644,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3503,(R (R (R Z7472 u16 16) u80 80) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z247,(R Z5096 u84 84),Z247,Z247⟩,⟨Z1592,(R Z5619 u107 107),Z1592,Z1592⟩,⟨(R (R Z2501 u104 104) u128 128),Z6793,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3754,(R (R Z7810 u104 104) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u14 Z609 14),Z5210,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1819,(R Z5803 u107 107),Z1819,Z1819⟩,⟨(R u120 (R u119 Z2854 119) 120),Z7010,(R u120 (R u119 Z2854 119) 120),(R u120 (R u119 Z2854 119) 120)⟩,(R Z4136 u84 84)⟩,⟨⟨(R Z967 u84 84),(R (R Z5355 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,(R Z6228 u116 116),Z2083,Z2083⟩,⟨(R (R Z3119 u116 116) u128 128),Z7258,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4839 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1392,Z5486,Z1392,Z1392⟩,⟨Z2336,Z6731,Z2336,Z2336⟩,⟨Z3577,(R (R Z7526 u28 28) u104 104),Z3577,Z3577⟩⟩,⟨⟨(R u71 Z331 71),(R Z5126 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u88 Z1643 88),Z5670,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2566,(R Z6827 u116 116),Z2566,Z2566⟩,Z3789⟩,⟨⟨Z705,(R Z5249 u107 107),Z705,Z705⟩,⟨Z1835,Z5845,Z1835,Z1835⟩,⟨(R u57 Z2948 57),(R (R Z7075 u16 16) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4220 u107 107)⟩,⟨⟨Z1054,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1054,Z1054⟩,⟨Z2160,(R (R Z6304 u16 16) u80 80),Z2160,Z2160⟩,⟨(R u126 Z3199 126),(R (R Z7301 u16 16) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4506⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4872 u76 76) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1479,Z5514,Z1479,Z1479⟩,⟨(R u126 Z2386 126),Z6751,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3619,(R Z7616 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5158 u84 84) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1734 u38 38),Z5694,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2634 u55 55),(R Z6861 u116 116),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3862⟩,⟨⟨(R u1 Z823 1),(R (R Z5317 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1899 102),Z5996,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2964 121),Z7155,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4282 u26 26) u90 90)⟩,⟨⟨(R u88 Z1104 88),(R (R Z5402 u26 26) u90 90),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z2200,(R Z6384 u104 104),Z2200,Z2200⟩,⟨Z3319,(R Z7383 u104 104),Z3319,Z3319⟩,(R Z4608 u107 107)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5075 u26 26) u84 84) u90 90),Z164,Z164⟩,⟨Z1557,Z5571,Z1557,Z1557⟩,⟨Z2437,Z6771,Z2437,Z2437⟩,⟨Z3696,(R Z7750 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z515,(R Z5186 u84 84),Z515,Z515⟩,⟨Z1758,Z5768,Z1758,Z1758⟩,⟨Z2681,Z6911,Z2681,Z2681⟩,Z3885⟩,⟨⟨Z909,(R (R Z5335 u26 26) u90 90),Z909,Z909⟩,⟨Z1977,Z6124,Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R (R Z7195 u16 16) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4316⟩,⟨⟨(R u120 (R u88 Z1228 88) 120),Z5425,(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2252,Z6484,Z2252,Z2252⟩,⟨Z3390,(R (R (R Z7444 u16 16) u28 28) u80 80),Z3390,Z3390⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1376,Z5450,Z1376,Z1376⟩,⟨(R Z2294 u76 76),(R Z6680 u104 104),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3515,(R (R (R (R Z7481 u16 16) u80 80) u104 104) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u102 Z289 102),(R Z5101 u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1601 u87 87),Z5637,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u57 Z2509 57),Z6800,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3760,(R (R Z7825 u104 104) u116 116),Z3760,Z3760⟩⟩,⟨⟨Z641,Z5215,Z641,Z641⟩,⟨Z1823,(R Z5816 u107 107),Z1823,Z1823⟩,⟨(R u119 Z2862 119),(R Z7043 u28 28),(R u119 Z2862 119),(R u119 Z2862 119)⟩,(R Z4160 u84 84)⟩,⟨⟨Z980,(R (R Z5359 u26 26) u90 90),Z980,Z980⟩,⟨(R u57 Z2100 57),Z6245,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7273 u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4408⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4843 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5493,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2346,Z6735,Z2346,Z2346⟩,⟨Z3593,Z7546,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z341 7),(R Z5131 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1672 1),(R Z5675 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,(R Z6842 u28 28),Z2581,Z2581⟩,Z3806⟩,⟨⟨(R u7 Z722 7),Z5270,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1846,Z5856,Z1846,Z1846⟩,⟨(R u121 Z2952 121),(R (R Z7079 u16 16) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4254 u26 26) u90 90)⟩,⟨⟨(R Z1070 u87 87),(R (R (R Z5388 u26 26) u90 90) u107 107),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2173,(R (R Z6316 u16 16) u80 80),Z2173,Z2173⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7307,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,Z4564⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4882 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1490,Z5522,Z1490,Z1490⟩,⟨Z2402,Z6756,Z2402,Z2402⟩,⟨Z3644,(R Z7646 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5164 u84 84) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u102 Z1743 102),Z5701,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u119 Z2651 119),(R Z6867 u116 116),(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3868⟩,⟨⟨(R u65 Z843 65),(R (R Z5321 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1905 102),(R Z6012 u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7165 u104 104) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4290 u26 26) u90 90)⟩,⟨⟨Z1110,(R (R Z5407 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2210,(R Z6412 u28 28),Z2210,Z2210⟩,⟨Z3337,(R (R Z7398 u16 16) u80 80),Z3337,Z3337⟩,Z4624⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5080 u26 26) u84 84) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1566,Z5582,Z1566,Z1566⟩,⟨(R Z2449 u107 107),(R Z6777 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3712,(R (R Z7760 u28 28) u104 104),Z3712,Z3712⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5194 u26 26) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1773,Z5778,Z1773,Z1773⟩,⟨(R Z2740 u55 55),Z6926,(R Z2740 u55 55),(R Z2740 u55 55)⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5340 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6148,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R (R Z7199 u16 16) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4336 u107 107)⟩,⟨⟨(R u121 Z1274 121),Z5430,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2256,(R Z6548 u28 28),Z2256,Z2256⟩,⟨Z3428,(R (R (R Z7449 u16 16) u28 28) u80 80),Z3428,Z3428⟩,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1381,Z5467,Z1381,Z1381⟩,⟨Z2316,(R Z6704 u116 116),Z2316,Z2316⟩,⟨Z3522,Z7489,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z318 71),(R Z5107 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1606,Z5649,Z1606,Z1606⟩,⟨(R u121 Z2538 121),Z6809,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3776,(R (R Z7835 u104 104) u116 116),Z3776,Z3776⟩⟩,⟨⟨(R Z649 u78 78),Z5228,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1827,Z5827,Z1827,Z1827⟩,⟨(R u119 (R Z2877 u87 87) 119),Z7062,(R u119 (R Z2877 u87 87) 119),(R u119 (R Z2877 u87 87) 119)⟩,(R Z4182 u84 84)⟩,⟨⟨(R (R Z996 u24 24) u28 28),(R (R Z5374 u26 26) u90 90),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u121 Z2119 121),Z6268,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7287,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4859 u76 76) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5501,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2354 62),Z6740,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3609,Z7561,Z3609,Z3609⟩⟩,⟨⟨Z387,(R Z5137 u84 84),Z387,Z387⟩,⟨(R u65 Z1695 65),Z5680,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2586,(R (R Z6846 u28 28) u116 116),Z2586,Z2586⟩,Z3835⟩,⟨⟨(R u71 Z745 71),Z5285,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1866 u104 104),Z5864,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2956 121),(R Z7105 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨(R Z1075 u87 87),(R (R Z5392 u26 26) u90 90),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2185,(R (R (R Z6332 u16 16) u80 80) u104 104),Z2185,Z2185⟩,⟨(R Z3234 u64 64),(R Z7333 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4584⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4888 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1498,Z5531,Z1498,Z1498⟩,⟨Z2408,Z6760,Z2408,Z2408⟩,⟨Z3651,(R Z7737 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5172 u84 84),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u102 Z1750 102),(R Z5755 u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2663 u116 116),(R Z6874 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3876⟩,⟨⟨(R u65 Z851 65),(R (R Z5326 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1957 102),(R (R Z6042 u16 16) u80 80),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3019 57),Z7175,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4297 u26 26) u90 90)⟩,⟨⟨Z1119,(R (R Z5413 u26 26) u90 90),Z1119,Z1119⟩,⟨Z2244,(R Z6432 u104 104),Z2244,Z2244⟩,⟨Z3353,(R (R Z7408 u16 16) u80 80),Z3353,Z3353⟩,Z4648⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1579,Z5590,Z1579,Z1579⟩,⟨(R Z2453 u107 107),(R (R (R Z6783 u16 16) u28 28) u80 80),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3719,(R (R Z7766 u28 28) u116 116),Z3719,Z3719⟩⟩,⟨⟨Z550,(R (R (R Z5199 u26 26) u90 90) u107 107),Z550,Z550⟩,⟨Z1791,(R Z5792 u107 107),Z1791,Z1791⟩,⟨(R u119 Z2758 119),(R (R (R Z6936 u16 16) u28 28) u80 80),(R u119 Z2758 119),(R u119 Z2758 119)⟩,(R Z4022 u76 76)⟩,⟨⟨Z924,(R (R Z5345 u26 26) u90 90),Z924,Z924⟩,⟨(R u71 Z2018 71),(R (R Z6176 u16 16) u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3069 u107 107),(R Z7213 u116 116),(R Z3069 u107 107),(R Z3069 u107 107)⟩,Z4350⟩,⟨⟨(R u121 Z1280 121),Z5435,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2260,Z6576,Z2260,Z2260⟩,⟨Z3443,(R (R (R Z7459 u16 16) u80 80) u116 116),Z3443,Z3443⟩,(R (R Z4762 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1364 u28 28),Z5441,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2282,(R Z6612 u104 104),Z2282,Z2282⟩,⟨Z3498,(R (R (R Z7466 u16 16) u80 80) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5090 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1586,(R Z5608 u107 107),Z1586,Z1586⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z6789 u16 16) u80 80),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3737,(R Z7806 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z5204 u26 26) u90 90),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1816 u107 107),(R Z5798 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2790 62),(R (R (R Z6941 u16 16) u80 80) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨Z958,(R (R Z5351 u26 26) u90 90),Z958,Z958⟩,⟨(R Z2052 u38 38),Z6212,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7225 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4376⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4828 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1389,(R Z5476 u107 107),Z1389,Z1389⟩,⟨Z2328,Z6718,Z2328,Z2328⟩,⟨Z3572,(R Z7522 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z326 71),(R Z5121 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1633,Z5666,Z1633,Z1633⟩,⟨(R u121 Z2551 121),(R Z6816 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3784⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z5239,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1832,Z5838,Z1832,Z1832⟩,⟨(R u57 Z2945 57),(R (R (R Z7072 u16 16) u28 28) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4192 u26 26) u90 90)⟩,⟨⟨Z1044,(R (R Z5380 u26 26) u90 90),Z1044,Z1044⟩,⟨Z2151,(R (R Z6296 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u62 Z3191 62),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4486⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4868 u76 76) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1472 u30 30),Z5511,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2377 126),(R Z6746 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3615,Z7601,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z418 65),(R Z5155 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1704 65),Z5691,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6858 u104 104),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3859⟩,⟨⟨(R Z754 u80 80),(R (R Z5313 u26 26) u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1885,(R (R Z5972 u16 16) u80 80),Z1885,Z1885⟩,⟨(R u121 Z2961 121),(R Z7147 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4276 u26 26) u90 90)⟩,⟨⟨(R (R Z1098 u24 24) u30 30),(R (R Z5398 u26 26) u90 90),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2193,(R (R (R Z6344 u16 16) u80 80) u116 116),Z2193,Z2193⟩,⟨(R Z3260 u128 128),Z7367,(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R Z4600 u107 107)⟩⟩,⟨⟨⟨Z158,(R Z5063 u84 84),Z158,Z158⟩,⟨(R (R Z1547 u78 78) u90 90),Z5559,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2429,Z6767,Z2429,Z2429⟩,⟨Z3670,(R (R Z7746 u28 28) u116 116),Z3670,Z3670⟩⟩,⟨⟨Z493,(R Z5181 u84 84),Z493,Z493⟩,⟨(R u102 Z1755 102),Z5764,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2675,(R Z6881 u116 116),Z2675,Z2675⟩,Z3881⟩,⟨⟨Z864,(R (R Z5332 u26 26) u90 90),Z864,Z864⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R Z6111 u16 16) u80 80),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u57 Z3030 57),(R (R Z7189 u16 16) u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4308 u26 26) u90 90)⟩,⟨⟨(R u88 Z1222 88),(R Z5422 u107 107),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2249,Z6468,Z2249,Z2249⟩,⟨Z3385,(R (R Z7420 u16 16) u80 80),Z3385,Z3385⟩,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1373,Z5447,Z1373,Z1373⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6656 u104 104),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3505,(R (R (R Z7474 u16 16) u80 80) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u14 Z261 14),(R Z5097 u84 84),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1595,(R Z5623 u107 107),Z1595,Z1595⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6796 u28 28),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3756,(R Z7813 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z625,Z5212,Z625,Z625⟩,⟨Z1820,(R Z5806 u107 107),Z1820,Z1820⟩,⟨(R u120 (R u119 Z2856 119) 120),Z7016,(R u120 (R u119 Z2856 119) 120),(R u120 (R u119 Z2856 119) 120)⟩,(R Z4142 u84 84)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5356 u26 26) u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u57 Z2086 57),(R (R Z6236 u16 16) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3120 u128 128),Z7259,(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4840 u76 76) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1393,Z5487,Z1393,Z1393⟩,⟨Z2342,Z6732,Z2342,Z2342⟩,⟨Z3579,(R (R Z7529 u28 28) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5128 u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5672 u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2572,(R Z6839 u28 28),Z2572,Z2572⟩,Z3801⟩,⟨⟨(R u7 Z716 7),Z5252,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1836,Z5848,Z1836,Z1836⟩,⟨(R u121 Z2949 121),(R (R Z7076 u16 16) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4224⟩,⟨⟨Z1056,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1056,Z1056⟩,⟨Z2162,(R (R (R Z6310 u16 16) u28 28) u80 80),Z2162,Z2162⟩,⟨(R u126 Z3205 126),(R (R (R Z7302 u16 16) u80 80) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4874 u76 76) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1481,Z5515,Z1481,Z1481⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6752,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3620,(R Z7623 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5159 u84 84) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u102 Z1739 102),Z5696,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2635 u55 55),(R Z6864 u104 104),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3863⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1900 102),Z6000,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7156 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4284 u26 26) u90 90)⟩,⟨⟨(R u88 Z1105 88),(R (R Z5403 u26 26) u90 90),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2204,(R Z6395 u116 116),Z2204,Z2204⟩,⟨Z3326,Z7385,Z3326,Z3326⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨Z166,(R (R (R Z5076 u26 26) u84 84) u90 90),Z166,Z166⟩,⟨Z1560,Z5573,Z1560,Z1560⟩,⟨Z2441,Z6773,Z2441,Z2441⟩,⟨Z3707,(R Z7751 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z519,(R Z5188 u84 84),Z519,Z519⟩,⟨Z1762,Z5769,Z1762,Z1762⟩,⟨Z2682,Z6919,Z2682,Z2682⟩,Z3886⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5336 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z6130 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),(R (R Z7196 u16 16) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4322⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),Z5426,(R u88 (R (R Z1229 u84 84) u87 87) 88),(R u88 (R (R Z1229 u84 84) u87 87) 88)⟩,⟨Z2253,(R Z6488 u116 116),Z2253,Z2253⟩,⟨Z3422,(R (R (R Z7446 u16 16) u28 28) u80 80),Z3422,Z3422⟩,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1377,Z5452,Z1377,Z1377⟩,⟨Z2295,(R (R Z6684 u104 104) u116 116),Z2295,Z2295⟩,⟨Z3517,(R (R Z7483 u16 16) u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u102 Z292 102),(R Z5102 u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1603 u87 87),Z5638,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R u57 Z2512 57),(R Z6804 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3762,Z7827,Z3762,Z3762⟩⟩,⟨⟨Z644,Z5216,Z644,Z644⟩,⟨Z1824,Z5817,Z1824,Z1824⟩,⟨(R u119 Z2863 119),Z7050,(R u119 Z2863 119),(R u119 Z2863 119)⟩,(R Z4162 u84 84)⟩,⟨⟨Z986,(R (R Z5361 u26 26) u90 90),Z986,Z986⟩,⟨(R u57 Z2102 57),Z6248,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7276 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4416⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4844 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5494,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2347,Z6736,Z2347,Z2347⟩,⟨Z3594,(R Z7550 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z361 71),(R Z5132 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1689 65),(R Z5676 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,(R (R Z6843 u28 28) u104 104),Z2582,Z2582⟩,Z3823⟩,⟨⟨(R u7 Z723 7),Z5271,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1848,Z5858,Z1848,Z1848⟩,⟨(R u121 Z2953 121),(R (R (R Z7080 u16 16) u80 80) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4256 u26 26) u90 90)⟩,⟨⟨(R Z1072 u87 87),(R (R (R Z5389 u26 26) u90 90) u107 107),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2175,(R (R Z6324 u16 16) u80 80),Z2175,Z2175⟩,⟨Z3211,Z7311,Z3211,Z3211⟩,Z4568⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4883 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1495,Z5524,Z1495,Z1495⟩,⟨Z2404,Z6757,Z2404,Z2404⟩,⟨Z3645,(R (R Z7650 u28 28) u116 116),Z3645,Z3645⟩⟩,⟨⟨Z440,(R Z5167 u84 84),Z440,Z440⟩,⟨(R u102 Z1744 102),Z5704,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u119 Z2652 119),(R Z6869 u104 104),(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3873⟩,⟨⟨(R u65 Z845 65),(R (R Z5322 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1914,Z6016,Z1914,Z1914⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7167,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4292 u26 26) u90 90)⟩,⟨⟨(R u88 Z1113 88),(R (R Z5408 u26 26) u90 90),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2212,Z6416,Z2212,Z2212⟩,⟨Z3339,(R (R (R Z7401 u16 16) u28 28) u80 80),Z3339,Z3339⟩,Z4628⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z5081 u26 26) u84 84) u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1568,Z5583,Z1568,Z1568⟩,⟨(R Z2450 u107 107),(R (R Z6779 u16 16) u80 80),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3713,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5195 u26 26) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1787,Z5782,Z1787,Z1787⟩,⟨(R Z2741 u55 55),(R (R Z6932 u16 16) u80 80),(R Z2741 u55 55),(R Z2741 u55 55)⟩,(R Z4002 u76 76)⟩,⟨⟨(R Z915 u90 90),(R (R Z5342 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1992 7),(R Z6152 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3055 121),(R (R (R Z7200 u16 16) u80 80) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4340⟩,⟨⟨(R u121 Z1276 121),Z5431,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2257,(R (R Z6552 u28 28) u104 104),Z2257,Z2257⟩,⟨Z3434,(R (R (R Z7450 u16 16) u28 28) u80 80),Z3434,Z3434⟩,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4803 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1384,Z5471,Z1384,Z1384⟩,⟨Z2318,Z6713,Z2318,Z2318⟩,⟨Z3524,(R Z7491 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z319 71),(R Z5111 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5652,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6811,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3778,(R Z7843 u104 104),Z3778,Z3778⟩⟩,⟨⟨(R Z650 u78 78),Z5231,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1828,Z5830,Z1828,Z1828⟩,⟨(R u57 Z2935 57),(R Z7063 u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4184 u84 84)⟩,⟨⟨Z1023,(R (R Z5375 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z6272,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7288 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4464⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4861 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1447,Z5502,Z1447,Z1447⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6741,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3610,(R Z7562 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5148 u84 84) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1698 65),Z5682,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,Z6850,Z2596,Z2596⟩,Z3837⟩,⟨⟨(R u71 Z746 71),Z5298,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5871,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2957 121),(R Z7130 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4264 u26 26) u90 90)⟩,⟨⟨Z1076,(R (R Z5393 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2186,(R (R Z6336 u16 16) u80 80),Z2186,Z2186⟩,⟨(R (R Z3235 u55 55) u64 64),(R Z7355 u28 28),(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4893 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1499,Z5550,Z1499,Z1499⟩,⟨Z2412,Z6761,Z2412,Z2412⟩,⟨Z3663,(R Z7738 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z5173 u84 84),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u102 Z1751 102),(R Z5756 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2668,(R Z6875 u104 104),Z2668,Z2668⟩,Z3877⟩,⟨⟨(R u65 Z853 65),(R (R Z5327 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1959 102),(R (R Z6044 u16 16) u80 80),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u57 Z3020 57),(R Z7178 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4298 u26 26) u90 90)⟩,⟨⟨(R Z1127 u118 118),(R (R Z5414 u26 26) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2245,Z6440,Z2245,Z2245⟩,⟨Z3357,(R (R (R Z7409 u16 16) u80 80) u116 116),Z3357,Z3357⟩,Z4652⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1580,Z5592,Z1580,Z1580⟩,⟨Z2454,(R (R Z6784 u16 16) u80 80),Z2454,Z2454⟩,⟨Z3722,(R Z7798 u104 104),Z3722,Z3722⟩⟩,⟨⟨Z555,(R (R Z5200 u26 26) u90 90),Z555,Z555⟩,⟨Z1794,(R Z5794 u107 107),Z1794,Z1794⟩,⟨(R u119 Z2761 119),(R (R Z6937 u16 16) u80 80),(R u119 Z2761 119),(R u119 Z2761 119)⟩,(R Z4030 u76 76)⟩,⟨⟨Z926,(R (R Z5346 u26 26) u90 90),Z926,Z926⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6184,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z3071,Z7218,Z3071,Z3071⟩,Z4352⟩,⟨⟨(R Z1282 u90 90),Z5436,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2261,Z6580,Z2261,Z2261⟩,⟨Z3446,(R (R Z7461 u16 16) u80 80),Z3446,Z3446⟩,(R (R Z4767 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1365 u28 28),Z5444,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2285,Z6632,Z2285,Z2285⟩,⟨Z3500,(R (R (R Z7469 u16 16) u80 80) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5092 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1589,Z5615,Z1589,Z1589⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z6790 u16 16) u80 80),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3739,(R Z7808 u104 104),Z3739,Z3739⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5206 u26 26) u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1817 u107 107),(R Z5800 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 (R u119 Z2852 119) 120),(R (R Z6942 u16 16) u80 80),(R u120 (R u119 Z2852 119) 120),(R u120 (R u119 Z2852 119) 120)⟩,(R Z4130 u84 84)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5353 u26 26) u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6216 u104 104),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3107,(R Z7228 u28 28),Z3107,Z3107⟩,Z4384⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4829 u76 76) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1390,(R Z5479 u107 107),Z1390,Z1390⟩,⟨Z2332,Z6725,Z2332,Z2332⟩,⟨Z3574,(R Z7524 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z327 71),(R Z5122 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u88 Z1634 88),Z5667,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2556,Z6823,Z2556,Z2556⟩,Z3786⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z5242,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1833,Z5839,Z1833,Z1833⟩,⟨(R u57 Z2946 57),(R (R Z7073 u16 16) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4200⟩,⟨⟨Z1046,(R (R Z5381 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2157,(R (R Z6298 u16 16) u80 80),Z2157,Z2157⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7299 u16 16) u80 80),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4869 u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1476,(R Z5512 u107 107),Z1476,Z1476⟩,⟨(R u126 Z2380 126),Z6748,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3616,Z7608,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z421 65),(R Z5156 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1712,Z5692,Z1712,Z1712⟩,⟨Z2613,Z6859,Z2613,Z2613⟩,Z3860⟩,⟨⟨Z811,(R (R Z5314 u26 26) u90 90),Z811,Z811⟩,⟨Z1888,Z5976,Z1888,Z1888⟩,⟨(R u121 Z2962 121),(R Z7150 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4278 u26 26) u90 90) u107 107)⟩,⟨⟨(R (R Z1102 u24 24) u30 30),(R (R Z5399 u26 26) u90 90),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2194,Z6356,Z2194,Z2194⟩,⟨Z3317,(R Z7372 u104 104),Z3317,Z3317⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5073 u26 26) u84 84) u90 90),Z161,Z161⟩,⟨Z1553,Z5565,Z1553,Z1553⟩,⟨Z2430,(R Z6769 u28 28),Z2430,Z2430⟩,⟨Z3689,(R Z7748 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z503,(R Z5182 u84 84),Z503,Z503⟩,⟨(R u102 Z1756 102),Z5766,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2676,Z6885,Z2676,Z2676⟩,Z3882⟩,⟨⟨Z877,(R (R Z5333 u26 26) u90 90),Z877,Z877⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z6112 u16 16) u80 80),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z3031 57),(R (R (R Z7192 u16 16) u28 28) u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4310 u26 26) u90 90)⟩,⟨⟨(R u120 (R u88 Z1223 88) 120),Z5423,(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2250,Z6472,Z2250,Z2250⟩,⟨Z3386,(R (R (R Z7421 u16 16) u80 80) u116 116),Z3386,Z3386⟩,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1374,Z5448,Z1374,Z1374⟩,⟨(R (R Z2292 u76 76) u107 107),Z6664,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3509,(R (R Z7476 u16 16) u80 80),Z3509,Z3509⟩⟩,⟨⟨(R Z270 u38 38),(R Z5098 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1598,(R Z5624 u107 107),Z1598,Z1598⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6797,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3758,(R Z7815 u116 116),Z3758,Z3758⟩⟩,⟨⟨Z637,(R Z5213 u107 107),Z637,Z637⟩,⟨Z1821,(R Z5809 u107 107),Z1821,Z1821⟩,⟨(R u120 (R u119 Z2857 119) 120),Z7037,(R u120 (R u119 Z2857 119) 120),(R u120 (R u119 Z2857 119) 120)⟩,(R Z4150 u84 84)⟩,⟨⟨Z973,(R (R Z5357 u26 26) u90 90),Z973,Z973⟩,⟨(R u57 Z2089 57),Z6240,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7262,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,Z4400⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4841 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1427,Z5488,Z1427,Z1427⟩,⟨Z2344,(R (R Z6733 u16 16) u80 80),Z2344,Z2344⟩,⟨Z3589,Z7540,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5129 u84 84) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1659,(R Z5673 u107 107),Z1659,Z1659⟩,⟨Z2576,(R Z6840 u28 28),Z2576,Z2576⟩,Z3803⟩,⟨⟨(R u7 Z719 7),Z5253,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1837,Z5852,Z1837,Z1837⟩,⟨(R u121 Z2950 121),(R (R (R Z7077 u16 16) u80 80) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4232⟩,⟨⟨Z1058,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1058,Z1058⟩,⟨Z2164,(R (R (R Z6312 u16 16) u28 28) u80 80),Z2164,Z2164⟩,⟨(R u126 Z3206 126),(R (R Z7303 u16 16) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4875 u76 76) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1484,Z5516,Z1484,Z1484⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6754 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3632,Z7627,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5160 u84 84) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1740,Z5697,Z1740,Z1740⟩,⟨Z2637,Z6865,Z2637,Z2637⟩,Z3864⟩,⟨⟨(R u1 Z827 1),(R (R Z5319 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1902 102),Z6004,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7158 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4286 u26 26) u90 90)⟩,⟨⟨Z1107,(R (R Z5404 u26 26) u90 90),Z1107,Z1107⟩,⟨Z2207,(R Z6396 u116 116),Z2207,Z2207⟩,⟨Z3328,(R Z7386 u116 116),Z3328,Z3328⟩,(R Z4616 u107 107)⟩⟩,⟨⟨⟨Z180,(R (R (R Z5078 u26 26) u84 84) u90 90),Z180,Z180⟩,⟨Z1564,Z5576,Z1564,Z1564⟩,⟨Z2443,(R Z6774 u104 104),Z2443,Z2443⟩,⟨Z3708,(R (R Z7752 u28 28) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z531,(R Z5189 u84 84),Z531,Z531⟩,⟨Z1765,Z5772,Z1765,Z1765⟩,⟨Z2686,(R Z6922 u28 28),Z2686,Z2686⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5338 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R Z6132 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3045 121),(R (R (R Z7197 u16 16) u80 80) u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4324⟩,⟨⟨Z1235,Z5427,Z1235,Z1235⟩,⟨Z2254,(R Z6536 u28 28),Z2254,Z2254⟩,⟨Z3425,(R (R (R Z7447 u16 16) u28 28) u80 80),Z3425,Z3425⟩,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1378,Z5453,Z1378,Z1378⟩,⟨Z2304,(R Z6695 u116 116),Z2304,Z2304⟩,⟨Z3519,(R (R (R Z7484 u16 16) u80 80) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R Z294 u78 78),(R Z5105 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1604 u87 87),Z5642,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u57 Z2518 57),Z6806,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3763,(R Z7828 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R Z646 u78 78),Z5217,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1825,Z5819,Z1825,Z1825⟩,⟨(R u119 Z2865 119),Z7059,(R u119 Z2865 119),(R u119 Z2865 119)⟩,(R Z4172 u84 84)⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R (R Z5362 u26 26) u90 90),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u121 Z2115 121),(R Z6256 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7278 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4420⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4847 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5495,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2348,(R Z6738 u28 28),Z2348,Z2348⟩,⟨Z3596,(R Z7555 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z5133 u84 84),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u65 Z1692 65),(R Z5678 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2584,(R Z6844 u28 28),Z2584,Z2584⟩,Z3830⟩,⟨⟨(R u7 Z725 7),Z5273,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1859,Z5859,Z1859,Z1859⟩,⟨(R u121 Z2954 121),(R Z7093 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4258 u26 26) u90 90)⟩,⟨⟨(R Z1073 u87 87),(R (R Z5390 u26 26) u90 90),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2177,(R (R Z6328 u16 16) u80 80),Z2177,Z2177⟩,⟨(R (R Z3232 u55 55) u64 64),Z7314,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩,Z4570⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4885 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1496,Z5526,Z1496,Z1496⟩,⟨Z2406,Z6758,Z2406,Z2406⟩,⟨Z3647,(R Z7671 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u14 Z453 14),(R Z5170 u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1746,Z5707,Z1746,Z1746⟩,⟨(R u119 Z2657 119),Z6871,(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3874⟩,⟨⟨(R u65 Z847 65),(R (R Z5323 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1923,Z6020,Z1923,Z1923⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7168 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4294 u26 26) u90 90)⟩,⟨⟨(R u88 Z1114 88),(R (R Z5410 u26 26) u90 90),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2242,Z6424,Z2242,Z2242⟩,⟨Z3341,(R (R Z7405 u16 16) u80 80),Z3341,Z3341⟩,Z4636⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z5082 u26 26) u84 84) u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1574,Z5586,Z1574,Z1574⟩,⟨Z2451,(R (R Z6780 u16 16) u80 80),Z2451,Z2451⟩,⟨Z3715,(R Z7763 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5196 u26 26) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1788,Z5785,Z1788,Z1788⟩,⟨(R Z2743 u55 55),(R (R Z6933 u16 16) u80 80),(R Z2743 u55 55),(R Z2743 u55 55)⟩,(R Z4010 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5343 u26 26) u90 90) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z6155,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3057 121),Z7203,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4344⟩,⟨⟨(R u121 Z1277 121),Z5433,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2258,(R Z6560 u28 28),Z2258,Z2258⟩,⟨Z3437,(R (R (R (R Z7451 u16 16) u28 28) u80 80) u116 116),Z3437,Z3437⟩,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4804 u76 76) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1385,Z5472,Z1385,Z1385⟩,⟨Z2319,Z6714,Z2319,Z2319⟩,⟨Z3527,Z7497,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z320 71),(R Z5114 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5663 u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6812,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3780,(R (R Z7844 u104 104) u116 116),Z3780,Z3780⟩⟩,⟨⟨Z651,Z5234,Z651,Z651⟩,⟨Z1829,Z5831,Z1829,Z1829⟩,⟨(R u57 Z2938 57),(R (R Z7068 u16 16) u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4186 u84 84)⟩,⟨⟨Z1032,(R (R Z5376 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u121 Z2128 121),(R Z6276 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7293 u16 16) u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4476⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4862 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1461,Z5505,Z1461,Z1461⟩,⟨(R u62 Z2360 62),Z6742,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3611,(R Z7588 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z392 1),(R Z5150 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1700 65),Z5686,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6853,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3839⟩,⟨⟨(R u71 Z748 71),Z5301,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5960,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2958 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4266 u26 26) u90 90)⟩,⟨⟨Z1082,(R (R Z5395 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2187,(R (R Z6338 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u119 Z3254 119),(R Z7356 u28 28),(R u119 Z3254 119),(R u119 Z3254 119)⟩,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4897 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u126 Z1530 126),(R Z5551 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2413,(R Z6762 u116 116),Z2413,Z2413⟩,⟨Z3665,(R (R Z7739 u28 28) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5176 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1752,(R Z5757 u107 107),Z1752,Z1752⟩,⟨Z2669,(R (R Z6876 u104 104) u116 116),Z2669,Z2669⟩,Z3878⟩,⟨⟨(R u65 Z854 65),(R (R Z5328 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1968 102),Z6076,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z3021 57),Z7179,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4299 u26 26) u90 90)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5417 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2246,(R Z6444 u116 116),Z2246,Z2246⟩,⟨Z3372,(R (R (R Z7413 u16 16) u28 28) u80 80),Z3372,Z3372⟩,Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1582,Z5593,Z1582,Z1582⟩,⟨Z2459,(R (R Z6786 u16 16) u80 80),Z2459,Z2459⟩,⟨Z3724,Z7799,Z3724,Z3724⟩⟩,⟨⟨Z561,(R (R Z5201 u26 26) u90 90),Z561,Z561⟩,⟨(R Z1813 u107 107),(R Z5795 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2770 u118 118),(R (R Z6938 u16 16) u80 80),(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R Z4032 u76 76)⟩,⟨⟨Z938,(R (R Z5347 u26 26) u90 90),Z938,Z938⟩,⟨(R u71 Z2021 71),Z6188,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3092 u64 64),Z7220,(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4356⟩,⟨⟨Z1341,Z5437,Z1341,Z1341⟩,⟨Z2262,(R Z6584 u104 104),Z2262,Z2262⟩,⟨Z3452,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3452,Z3452⟩,(R (R (R Z4768 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1369,(R Z5445 u107 107),Z1369,Z1369⟩,⟨(R Z2289 u107 107),(R Z6636 u104 104),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3501,(R (R Z7470 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5094 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1591,Z5616,Z1591,Z1591⟩,⟨Z2481,(R (R (R Z6791 u16 16) u80 80) u116 116),Z2481,Z2481⟩,⟨Z3752,(R Z7809 u104 104),Z3752,Z3752⟩⟩,⟨⟨Z599,(R (R Z5207 u26 26) u90 90),Z599,Z599⟩,⟨Z1818,(R Z5802 u107 107),Z1818,Z1818⟩,⟨(R u120 (R u119 Z2853 119) 120),(R Z6972 u28 28),(R u120 (R u119 Z2853 119) 120),(R u120 (R u119 Z2853 119) 120)⟩,(R Z4132 u84 84)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5354 u26 26) u90 90) u107 107),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z2055 u56 56),Z6224,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7253 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4836 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1391,(R Z5480 u107 107),Z1391,Z1391⟩,⟨Z2334,Z6728,Z2334,Z2334⟩,⟨Z3575,(R Z7525 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z329 71),(R Z5125 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u88 Z1637 88),Z5668,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2560,Z6826,Z2560,Z2560⟩,Z3787⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z5248,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1834,Z5842,Z1834,Z1834⟩,⟨(R u57 Z2947 57),(R (R Z7074 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4205⟩,⟨⟨Z1049,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1049,Z1049⟩,⟨Z2159,(R (R Z6300 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u126 Z3198 126),(R (R Z7300 u16 16) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4498⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4870 u76 76) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1478,Z5513,Z1478,Z1478⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z6749 u16 16) u80 80),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3618,Z7614,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5157 u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1726,Z5693,Z1726,Z1726⟩,⟨Z2623,Z6860,Z2623,Z2623⟩,Z3861⟩,⟨⟨(R u1 Z817 1),(R (R Z5315 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1893 u38 38),(R Z5992 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2963 121),(R Z7153 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4280 u26 26) u90 90) u107 107)⟩,⟨⟨(R u88 Z1103 88),(R (R Z5401 u26 26) u90 90),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2198,Z6368,Z2198,Z2198⟩,⟨Z3318,(R Z7375 u116 116),Z3318,Z3318⟩,(R Z4604 u107 107)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5074 u26 26) u84 84) u90 90),Z162,Z162⟩,⟨Z1554,Z5566,Z1554,Z1554⟩,⟨Z2431,Z6770,Z2431,Z2431⟩,⟨Z3691,(R (R Z7749 u28 28) u104 104),Z3691,Z3691⟩⟩,⟨⟨Z514,(R Z5185 u84 84),Z514,Z514⟩,⟨(R u102 Z1757 102),Z5767,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2680,Z6901,Z2680,Z2680⟩,Z3883⟩,⟨⟨Z897,(R (R Z5334 u26 26) u90 90),Z897,Z897⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6114,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u57 Z3032 57),(R (R Z7193 u16 16) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4312 u26 26) u90 90)⟩,⟨⟨(R u120 (R u88 Z1224 88) 120),Z5424,(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2251,(R Z6476 u104 104),Z2251,Z2251⟩,⟨Z3388,(R (R Z7428 u16 16) u80 80),Z3388,Z3388⟩,Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1375,Z5449,Z1375,Z1375⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6668 u116 116),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3512,(R (R (R Z7477 u16 16) u80 80) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u102 Z286 102),(R Z5100 u84 84),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1600 u87 87),Z5631,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2507,Z6799,Z2507,Z2507⟩,⟨Z3759,(R Z7823 u104 104),Z3759,Z3759⟩⟩,⟨⟨Z638,Z5214,Z638,Z638⟩,⟨Z1822,(R Z5810 u107 107),Z1822,Z1822⟩,⟨(R u120 (R u119 Z2859 119) 120),(R (R Z7038 u16 16) u80 80),(R u120 (R u119 Z2859 119) 120),(R u120 (R u119 Z2859 119) 120)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z974,(R (R Z5358 u26 26) u90 90),Z974,Z974⟩,⟨(R u57 Z2095 57),Z6244,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3124,(R Z7263 u116 116),Z3124,Z3124⟩,Z4404⟩⟩,⟨⟨⟨Z35,(R Z4842 u76 76),Z35,Z35⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5492,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2345,Z6734,Z2345,Z2345⟩,⟨Z3591,(R Z7544 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z338 7),(R Z5130 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1663 1),(R Z5674 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2579,(R Z6841 u28 28),Z2579,Z2579⟩,Z3805⟩,⟨⟨(R u7 Z720 7),Z5254,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1838,Z5855,Z1838,Z1838⟩,⟨(R u121 Z2951 121),(R (R Z7078 u16 16) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4248⟩,⟨⟨Z1067,(R (R (R Z5386 u26 26) u90 90) u107 107),Z1067,Z1067⟩,⟨Z2171,(R (R Z6314 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u126 Z3209 126),(R (R (R Z7305 u16 16) u80 80) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4560⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4876 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1487,Z5519,Z1487,Z1487⟩,⟨Z2401,Z6755,Z2401,Z2401⟩,⟨Z3642,(R Z7628 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5163 u84 84) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1741,Z5700,Z1741,Z1741⟩,⟨(R Z2638 u55 55),Z6866,(R Z2638 u55 55),(R Z2638 u55 55)⟩,Z3866⟩,⟨⟨(R u65 Z840 65),(R (R Z5320 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1903 102),Z6008,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7160,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4288 u26 26) u90 90)⟩,⟨⟨Z1108,(R (R Z5406 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2209,Z6404,Z2209,Z2209⟩,⟨Z3333,(R (R Z7390 u104 104) u116 116),Z3333,Z3333⟩,(R Z4620 u107 107)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1565,Z5580,Z1565,Z1565⟩,⟨(R Z2448 u107 107),Z6776,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3710,(R (R Z7754 u28 28) u104 104),Z3710,Z3710⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5193 u26 26) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1771,Z5775,Z1771,Z1771⟩,⟨Z2719,Z6923,Z2719,Z2719⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z913 u84 84),(R (R Z5339 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1986 7),Z6144,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),(R (R Z7198 u16 16) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4332⟩,⟨⟨(R u57 Z1248 57),Z5429,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2255,(R Z6544 u28 28),Z2255,Z2255⟩,⟨Z3427,(R (R (R (R Z7448 u16 16) u28 28) u80 80) u104 104),Z3427,Z3427⟩,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1379,(R Z5464 u107 107),Z1379,Z1379⟩,⟨Z2310,(R Z6696 u116 116),Z2310,Z2310⟩,⟨Z3521,(R (R (R Z7486 u16 16) u80 80) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5106 u84 84) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1605 u87 87),Z5646,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u121 Z2535 121),(R Z6808 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3775,(R Z7830 u116 116),Z3775,Z3775⟩⟩,⟨⟨(R Z647 u78 78),(R Z5226 u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1826,Z5821,Z1826,Z1826⟩,⟨(R u119 Z2868 119),Z7061,(R u119 Z2868 119),(R u119 Z2868 119)⟩,(R Z4176 u84 84)⟩,⟨⟨(R Z994 u28 28),(R (R (R Z5373 u26 26) u90 90) u107 107),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u121 Z2117 121),Z6260,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7280,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4448⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4848 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5498,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2351 62),Z6739,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3608,(R (R Z7559 u104 104) u116 116),Z3608,Z3608⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z5136 u84 84),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u65 Z1694 65),(R Z5679 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R Z6845 u28 28),Z2585,Z2585⟩,Z3833⟩,⟨⟨(R u71 Z742 71),(R Z5279 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5862,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2955 121),Z7104,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4260 u26 26) u90 90)⟩,⟨⟨Z1074,(R (R Z5391 u26 26) u90 90),Z1074,Z1074⟩,⟨Z2183,(R (R (R Z6330 u16 16) u80 80) u104 104),Z2183,Z2183⟩,⟨(R (R Z3233 u55 55) u64 64),(R Z7322 u28 28),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩,Z4576⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4887 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1497,Z5527,Z1497,Z1497⟩,⟨Z2407,(R Z6759 u104 104),Z2407,Z2407⟩,⟨Z3649,(R Z7734 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z5171 u84 84),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u102 Z1749 102),(R Z5754 u107 107),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u119 Z2658 119),(R Z6872 u116 116),(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3875⟩,⟨⟨(R u65 Z849 65),(R (R Z5325 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1955 102),(R Z6024 u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3018,Z7174,Z3018,Z3018⟩,(R (R Z4296 u26 26) u90 90)⟩,⟨⟨(R u88 Z1116 88),(R (R Z5411 u26 26) u90 90),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z2243,Z6428,Z2243,Z2243⟩,⟨Z3351,(R (R Z7407 u16 16) u80 80),Z3351,Z3351⟩,Z4644⟩⟩,⟨⟨⟨Z194,(R (R (R Z5083 u26 26) u84 84) u90 90),Z194,Z194⟩,⟨Z1577,Z5588,Z1577,Z1577⟩,⟨(R Z2452 u107 107),(R (R Z6781 u16 16) u80 80),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3716,(R (R Z7764 u28 28) u116 116),Z3716,Z3716⟩⟩,⟨⟨Z548,(R (R Z5198 u26 26) u90 90),Z548,Z548⟩,⟨Z1790,(R Z5790 u107 107),Z1790,Z1790⟩,⟨Z2744,(R (R Z6934 u16 16) u80 80),Z2744,Z2744⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z917,(R (R Z5344 u26 26) u90 90),Z917,Z917⟩,⟨(R u71 Z2016 71),(R (R Z6174 u16 16) u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),(R Z7205 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4348⟩,⟨⟨(R u121 Z1279 121),(R Z5434 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,(R (R Z6562 u28 28) u116 116),Z2259,Z2259⟩,⟨Z3439,(R (R Z7455 u16 16) u80 80),Z3439,Z3439⟩,(R (R Z4756 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4811 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1386,(R Z5474 u107 107),Z1386,Z1386⟩,⟨Z2320,Z6715,Z2320,Z2320⟩,⟨Z3528,(R Z7499 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z322 71),(R Z5115 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z5664,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6814,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3782,(R (R Z7846 u104 104) u116 116),Z3782,Z3782⟩⟩,⟨⟨(R u14 Z657 14),Z5235,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1830,Z5834,Z1830,Z1830⟩,⟨(R u57 Z2939 57),(R (R Z7069 u16 16) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4188 u84 84)⟩,⟨⟨Z1038,(R (R Z5377 u26 26) u90 90),Z1038,Z1038⟩,⟨(R Z2131 u107 107),Z6284,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7294 u16 16) u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4864 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1469 u30 30),Z5508,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6743 u104 104),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3613,(R Z7593 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z398 1),(R Z5151 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1701 65),Z5687,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6856,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3854⟩,⟨⟨(R u71 Z749 71),Z5302,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5964,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2959 121),(R Z7133 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4268 u26 26) u90 90)⟩,⟨⟨Z1086,(R (R Z5396 u26 26) u90 90),Z1086,Z1086⟩,⟨Z2188,(R (R Z6340 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u119 Z3255 119),(R (R Z7357 u28 28) u104 104),(R u119 Z3255 119),(R u119 Z3255 119)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u126 Z1535 126),(R Z5553 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2415,(R (R Z6764 u16 16) u80 80),Z2415,Z2415⟩,⟨Z3666,(R Z7741 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5177 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1753,(R Z5759 u107 107),Z1753,Z1753⟩,⟨Z2670,Z6878,Z2670,Z2670⟩,Z3879⟩,⟨⟨(R u65 Z856 65),(R (R Z5330 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6084 u104 104),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u57 Z3022 57),Z7185,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4300 u26 26) u90 90)⟩,⟨⟨(R u7 Z1143 7),Z5419,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2247,(R Z6456 u28 28),Z2247,Z2247⟩,⟨Z3382,(R (R Z7417 u16 16) u80 80),Z3382,Z3382⟩,Z4660⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5088 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1583,Z5596,Z1583,Z1583⟩,⟨(R Z2475 u64 64),(R (R Z6787 u16 16) u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3733,(R Z7801 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5202 u26 26) u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1814,(R Z5796 u107 107),Z1814,Z1814⟩,⟨(R u62 Z2777 62),(R (R Z6939 u16 16) u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4042 u76 76)⟩,⟨⟨Z940,(R (R Z5348 u26 26) u90 90),Z940,Z940⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6200,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7223,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4364⟩,⟨⟨Z1358,Z5438,Z1358,Z1358⟩,⟨Z2279,Z6592,Z2279,Z2279⟩,⟨Z3455,(R (R Z7464 u16 16) u80 80),Z3455,Z3455⟩,(R Z4772 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28407 ok28407)
