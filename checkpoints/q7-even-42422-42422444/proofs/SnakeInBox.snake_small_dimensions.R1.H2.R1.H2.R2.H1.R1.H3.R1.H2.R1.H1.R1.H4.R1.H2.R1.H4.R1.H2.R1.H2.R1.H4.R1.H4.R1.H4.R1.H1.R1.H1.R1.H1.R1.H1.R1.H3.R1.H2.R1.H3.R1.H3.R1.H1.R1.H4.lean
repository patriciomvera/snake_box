import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s24641 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7379562406379015110684) (lf 90117) (lf 90117)) (node (lf 1333088032240467976) (lf 8486511190180933402696) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1728707) (lf 6051207673089068548108) (lf 1728707) (lf 1728707)) (node (lf 3244315) (lf 999917870841004080) (lf 3244315) (lf 3244315))) (node (node (lf 352267) (lf 125351037157416) (lf 352267) (lf 352267)) (node (lf 34638307581975) (lf 134699570036748) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810589) (lf 747678904554356756) (lf 1810589) (lf 1810589)) (lf 3490125)) (node (node (lf 14295474325) (lf 116560715481146) (lf 14295474325) (lf 14295474325)) (node (lf 106115691405495) (lf 134703328641092) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876169) (lf 7969876227838769135638) (lf 1876169) (lf 1876169)) (lf 3506559)) (node (node (lf 6375596059) (lf 954863182332723254) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 7305649318299359805448) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781943) (lf 765702103988781092) (lf 16577781943) (lf 16577781943)) (lf 1026922978950807610))) (node (node (node (lf 1204359) (lf 8486529180390187106332) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 9150611997831264501844) (lf 26941055131685) (lf 26941055131685)) (node (lf 9002984002601856041108) (lf 765688905285763084) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3457321) (lf 7969903271426765963326) (lf 3457321) (lf 3457321))) (node (node (lf 253969) (lf 11543429164) (lf 253969) (lf 253969)) (node (lf 100617327796375) (lf 765696606900404250) (lf 100617327796375) (lf 100617327796375)) (node (lf 1144037465621381278) (lf 855785094202769428) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3408225)) (node (node (lf 14563860617) (lf 123158724870216) (lf 14563860617) (lf 14563860617)) (node (lf 9371810785588751548574) (lf 630578717843881992) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 61030076833839) (lf 828753601236353050) (lf 61030076833839) (lf 61030076833839)) (lf 94567060045864)) (node (node (lf 10625756967207516225552) (lf 864793388808405050) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1477229061188648968) (lf 7453250292487068925960) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2007229) (lf 7969876235535350530084) (lf 2007229) (lf 2007229)) (lf 1026937272333533268))) (node (node (node (lf 2483134469) (lf 13422362664) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 139646433312854) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769431) (lf 828755799320117260) (lf 66526963769431) (lf 66526963769431)) (lf 3473719)) (node (node (lf 1695879) (lf 8412670155297269645356) (lf 1695879) (lf 1695879)) (node (lf 34638576050203) (lf 1103489671851704356) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 738672804677025814) (lf 15369789635) (lf 15369789635)) (lf 3391851)) (node (node (lf 12550643867) (lf 868438) (lf 12550643867) (lf 12550643867)) (node (lf 4765294659) (lf 7969660047360073564168) (lf 4765294659) (lf 4765294659)) (node (lf 2007267) (lf 101166210138144) (lf 2007267) (lf 2007267)) (lf 94567060389932)) (node (node (lf 88255274378863047984037892) (lf 9150620990736868098106) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328513094792527882) (lf 7305766411889671651336) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3195139) (lf 909828290939273254) (lf 3195139) (lf 3195139)) (lf 1144050653854679160))) (node (node (node (lf 188423) (lf 1116994970222805032) (lf 188423) (lf 188423)) (node (lf 91880723694654925561987088) (lf 1103464381204840456) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1117015867454554312) (lf 882782500161093644) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211591)) (node (node (lf 1543675923) (lf 1116987273641803820) (lf 1543675923) (lf 1543675923)) (node (lf 12953559227) (lf 134704670638128) (lf 12953559227) (lf 12953559227)) (node (lf 1892455) (lf 7231871356900223533078) (lf 1892455) (lf 1892455)) (lf 3506553)) (node (node (lf 121506572230797) (lf 17046683754) (lf 121506572230797) (lf 121506572230797)) (node (lf 6778691653) (lf 738665108095631368) (lf 6778691653) (lf 6778691653)) (node (lf 2023543) (lf 107759522054176) (lf 2023543) (lf 2023543)) (lf 15435874311)) (node (node (lf 88858040197222780681601030) (lf 8486529200181396406336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198023) (lf 5534689831825006821388) (lf 13893198023) (lf 13893198023)) (node (lf 3293453) (lf 909828291207708714) (lf 3293453) (lf 3293453)) (lf 109961632350236)))) (node (node (node (node (lf 155659) (lf 8486367050803601473564) (lf 155659) (lf 155659)) (node (lf 90067113590792198824411146) (lf 9150620998433449492552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12544308436063486623812) (lf 7969669056758351577100) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3522845) (lf 972881985465417790) (lf 3522845) (lf 3522845))) (node (node (lf 1400971) (lf 1035951066443415592) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503480342) (lf 1103500665357533196) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1826911) (lf 882786895388737556) (lf 1826911) (lf 1826911)) (lf 3473749)) (node (node (lf 47832446984211) (lf 136351925076026) (lf 47832446984211) (lf 47832446984211)) (node (lf 140200686117047) (lf 1103503968053215306) (lf 140200686117047) (lf 140200686117047)) (node (lf 61030076801099) (lf 8191327228716233981974) (lf 61030076801099) (lf 61030076801099)) (lf 102263909990407)) (node (node (lf 10671579287) (lf 9371900852629469298742) (lf 10671579287) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 6272640657369000624136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 206716307161204) (lf 909817289648767012) (lf 206716307161204) (lf 206716307161204)) (lf 1116998269764829248))) (node (node (node (lf 1335435) (lf 1116978477548781596) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 1117009263874359380) (lf 59926672416805) (lf 59926672416805)) (node (lf 52232775720983) (lf 891789696731185164) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260715) (lf 972885279034245188) (lf 3260715) (lf 3260715))) (node (node (lf 647199) (lf 11543593004) (lf 647199) (lf 647199)) (node (lf 7010591510958326464662) (lf 16442064928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457315872) (lf 101165002768404) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539297)) (node (node (lf 14564139157) (lf 136352864600136) (lf 14564139157) (lf 14564139157)) (node (lf 1581121) (lf 7453115184498247565320) (lf 1581121) (lf 1581121)) (node (lf 13503584176538181550126) (lf 972862187813339162) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 100059182333963)) (node (node (lf 11208532131) (lf 9371810782835944980538) (lf 11208532131) (lf 11208532131)) (node (lf 1646791) (lf 891787497708060680) (lf 1646791) (lf 1646791)) (node (lf 69826438225983) (lf 828755801064947750) (lf 69826438225983) (lf 69826438225983)) (lf 123154362794070))) (node (node (node (lf 10000343173) (lf 15301640232) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 9150612004428334268512) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865737) (lf 882782497342357516) (lf 66526426865737) (lf 66526426865737)) (lf 3473723)) (node (node (lf 7600842271574581133446) (lf 1008900880974135340) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11585104749883086422042) (lf 134702523793446) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1035953273856082082) (lf 882787994900365334) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3285391)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 6051207670890045292552) (lf 14161584323) (lf 14161584323)) (node (lf 2023635) (lf 972868784883023904) (lf 2023635) (lf 2023635)) (lf 12483354682)) (node (node (lf 94569074278532) (lf 9372062984415078187066) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495254454881517580) (lf 7305793433487435923464) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 3449251) (lf 7231979452087373643814) (lf 3449251) (lf 3449251)) (lf 85767678656540))) (node (node (node (lf 1237127) (lf 954873077803057192) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 134702523547656) (lf 1466419) (lf 1466419)) (node (lf 14832787611) (lf 909804097925365772) (lf 14832787611) (lf 14832787611)) (lf 3342663)) (node (node (lf 10403094675) (lf 105565330604086) (lf 10403094675) (lf 10403094675)) (node (lf 12953559197) (lf 134703329247300) (lf 12953559197) (lf 12953559197)) (node (lf 13208400242012121219110) (lf 765694403246637078) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375485)) (node (node (lf 990878240020267148) (lf 837769592020877366) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276696404162) (lf 101164196823048) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8121147447) (lf 118754638495776) (lf 8121147447) (lf 8121147447)) (lf 1138794)) (node (node (lf 127005338427555) (lf 9371981922920320254016) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695945) (lf 6124985642184786214924) (lf 1695945) (lf 1695945)) (node (lf 3260687) (lf 107764488110128) (lf 3260687) (lf 3260687)) (lf 126454307012636)))) (node (node (node (node (lf 548883) (lf 9150485866255372320796) (lf 548883) (lf 548883)) (node (lf 102816082665643) (lf 1026937269984608340) (lf 102816082665643) (lf 102816082665643)) (node (lf 119311307530437) (lf 693631311650439180) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277089) (lf 107764488454212) (lf 3277089) (lf 3277089))) (node (node (lf 3020136461) (lf 1144040757645852712) (lf 3020136461) (lf 3020136461)) (node (lf 105015777091751) (lf 1103486372243030036) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913288357932668928030) (lf 738671705970737172) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3490135)) (node (node (lf 84023517546408279781031942) (lf 12885606464) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911309471) (lf 134705073471582) (lf 105015911309471) (lf 105015911309471)) (node (lf 109412288167125515646877738) (lf 101165404782618) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 10470121500)) (node (node (lf 14966579351) (lf 1144014369366655030) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 7231871349203642138632) (lf 1646665) (lf 1646665)) (node (lf 16711884985) (lf 882806693040783396) (lf 16711884985) (lf 16711884985)) (lf 109960223178824))) (node (node (node (lf 1597603) (lf 94563771711528) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 123152416637014) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 828752500785184780) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522861) (lf 909835983762571334) (lf 3522861) (lf 3522861))) (node (node (lf 1302673) (lf 837764095804915756) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651826838) (lf 108859503460384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321433) (lf 8191237155624174780436) (lf 15101321433) (lf 15101321433)) (lf 3457381)) (node (node (lf 118759605059732) (lf 125358553464916) (lf 118759605059732) (lf 118759605059732)) (node (lf 175926222913568) (lf 5682263782215928414216) (lf 175926222913568) (lf 175926222913568)) (node (lf 974899) (lf 7969876230037792391194) (lf 974899) (lf 974899)) (lf 123154362794024)) (node (node (lf 11476983971) (lf 9371900854828492554298) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 855785093397463048) (lf 14564270277) (lf 14564270277)) (node (lf 14093884496544365527102) (lf 882796790993518630) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 136348502523990))) (node (node (node (lf 11074117765) (lf 17046683688) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 1117018059967381604) (lf 7449468967) (lf 7449468967)) (node (lf 123709622493385) (lf 882806691430170636) (lf 123709622493385) (lf 123709622493385)) (lf 3350935)) (node (node (lf 3288473613) (lf 8412724198492798189612) (lf 3288473613) (lf 3288473613)) (node (lf 103916399583387) (lf 1103503965637296166) (lf 103916399583387) (lf 103916399583387)) (node (lf 13134604253569890156580) (lf 6125057705276382412822) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359091)) (node (node (lf 18143888187405) (lf 126459138850916) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 7231799291609604079624) (lf 15235342531) (lf 15235342531)) (node (lf 1728691) (lf 108856349163552) (lf 1728691) (lf 1728691)) (lf 13422911560)) (node (node (lf 1026915284114751620) (lf 9371846814931498893376) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 882780301137838088) (lf 6375989323) (lf 6375989323)) (node (lf 3211529) (lf 8191237165519779430438) (lf 3211529) (lf 3211529)) (lf 85769020833820))) (node (node (node (lf 9740061023700435124228) (lf 1117002666804314152) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550856883) (lf 1103492968507588616) (lf 12550856883) (lf 12550856883)) (node (lf 14161633435) (lf 6125012668180596998164) (lf 14161633435) (lf 14161633435)) (lf 3490121)) (node (node (lf 12013723795) (lf 123157516910646) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244535) (lf 108864000188486) (lf 35738356244535) (lf 35738356244535)) (node (lf 16577781959) (lf 972859988790083606) (lf 16577781959) (lf 16577781959)) (lf 3473789)) (node (node (lf 990895282651824268) (lf 7379562420672666271798) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1026937276495052932) (lf 909801896485847048) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798679) (lf 7231871364596804927524) (lf 7986798679) (lf 7986798679)) (lf 17046757502)) (node (node (lf 1035927981061849222) (lf 8265096218100487585864) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646737) (lf 7010429357724455305228) (lf 1646737) (lf 1646737)) (node (lf 3227925) (lf 12348932144) (lf 3227925) (lf 3227925)) (lf 6863008536317934354460)))) (node (node (node (node (lf 1138821) (lf 9150539909450900865052) (lf 1138821) (lf 1138821)) (node (lf 837765199746654346) (lf 1008922871877861460) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119311307415701) (lf 7305604284502109274124) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260711) (lf 7305793463174249873470) (lf 3260711) (lf 3260711))) (node (node (lf 702640716170477700) (lf 102266124582956) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135802102669479) (lf 1103472078725873686) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202833862863) (lf 7231871355800711905300) (lf 140202833862863) (lf 140202833862863)) (lf 3162463)) (node (node (lf 10134659209) (lf 136352327729216) (lf 10134659209) (lf 10134659209)) (node (lf 140200551833775) (lf 630578716770140168) (lf 140200551833775) (lf 140200551833775)) (node (lf 893029) (lf 972862187813208090) (lf 893029) (lf 893029)) (lf 85771235967004)) (node (node (lf 53328528777233) (lf 9371981917422762115126) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933166948361) (lf 8191102041038283653128) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007675) (lf 999900283352629284) (lf 1007675) (lf 1007675)) (lf 1117002668079775816))) (node (node (node (lf 1409359877) (lf 94565113888808) (lf 1409359877) (lf 1409359877)) (node (lf 103365704237196) (lf 1144039658134208598) (lf 103365704237196) (lf 103365704237196)) (node (lf 53332287348821) (lf 7010510422517748121612) (lf 53332287348821) (lf 53332287348821)) (lf 3309873)) (node (node (lf 1433739) (lf 864785693569187884) (lf 1433739) (lf 1433739)) (node (lf 16711622839) (lf 1103475378200330276) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 693636808134836246) (lf 6913040483) (lf 6913040483)) (lf 3408231)) (node (node (lf 85231410240267290920763402) (lf 139652204838996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953567420) (lf 666607514862911496) (lf 12953567420) (lf 12953567420)) (node (lf 811059) (lf 90163174998048) (lf 811059) (lf 811059)) (lf 136348770959400)) (node (node (lf 15235113123) (lf 1008908578226700346) (lf 15235113123) (lf 15235113123)) (node (lf 1777865) (lf 972878683709308936) (lf 1777865) (lf 1777865)) (node (lf 140204243140798) (lf 91266847473702) (lf 140204243140798) (lf 140204243140798)) (lf 1117015861950873696))) (node (node (node (lf 13221798021) (lf 1144014369366392872) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 9372063008604333998182) (lf 12819226791) (lf 12819226791)) (node (lf 16711885013) (lf 7231979437793722482700) (lf 16711885013) (lf 16711885013)) (lf 3506497)) (node (node (lf 9731940489) (lf 9150611975841031946284) (lf 9731940489) (lf 9731940489)) (node (lf 855787295844221082) (lf 134701583810602) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15369789605) (lf 7231862349700968775702) (lf 15369789605) (lf 15369789605)) (lf 3408249)) (node (node (lf 1279039888305586188) (lf 15435907174) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1613893) (lf 693629111553441800) (lf 1613893) (lf 1613893)) (node (lf 958549) (lf 108863999754272) (lf 958549) (lf 958549)) (lf 15033491552)) (node (node (lf 56627600613411) (lf 1008911876090413120) (lf 56627600613411) (lf 56627600613411)) (node (lf 7449862223) (lf 7969903241739952013320) (lf 7449862223) (lf 7449862223)) (node (lf 3326217) (lf 101166478655530) (lf 3326217) (lf 3326217)) (lf 774704904928591900))) (node (node (node (lf 900799099506311300) (lf 116555346772008) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550824083) (lf 1103463281961631756) (lf 12550824083) (lf 12550824083)) (node (lf 120960373571738) (lf 7231817312605183361044) (lf 120960373571738) (lf 120960373571738)) (lf 3293515)) (node (node (lf 1220629) (lf 136351656640566) (lf 1220629) (lf 1220629)) (node (lf 34638576148527) (lf 1103490773510832196) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892581) (lf 891813891356016662) (lf 1892581) (lf 1892581)) (lf 3383707)) (node (node (lf 4228128799) (lf 8486367065097252634678) (lf 4228128799) (lf 4228128799)) (node (lf 47834058006599) (lf 6272631650169745866760) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712130791) (lf 828755800930730020) (lf 16712130791) (lf 16712130791)) (lf 100064618528822)) (node (node (lf 22542605918217) (lf 1008916274136924232) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839167571) (lf 7969660049559096819724) (lf 5839167571) (lf 5839167571)) (node (lf 3277079) (lf 972885277557686320) (lf 3277079) (lf 3277079)) (lf 8412535038512355262492))))) (node (node (node (node (node (lf 155653) (lf 7822284264148849655836) (lf 155653) (lf 155653)) (node (lf 1333091880732491784) (lf 9150593976835685220424) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1728659) (lf 6272568601973985820684) (lf 1728659) (lf 1728659)) (node (lf 3277083) (lf 118754638495792) (lf 3277083) (lf 3277083))) (node (node (lf 614411) (lf 126450683002920) (lf 614411) (lf 614411)) (node (lf 11437260579116744491030) (lf 101164465954828) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101305045) (lf 765693303332274196) (lf 15101305045) (lf 15101305045)) (lf 3375445)) (node (node (lf 14295408773) (lf 125356808634426) (lf 14295408773) (lf 14295408773)) (node (lf 106115691405487) (lf 1103500669249847366) (lf 106115691405487) (lf 106115691405487)) (node (lf 2040009) (lf 8191237156723686408214) (lf 2040009) (lf 2040009)) (lf 3539327)) (node (node (lf 4228112407) (lf 8412670160794827784246) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 7453223270889304653832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144050661371723958) (lf 101166076002340) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 1035930178205564986))) (node (node (node (lf 1335431) (lf 1026906484061798428) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 9371972926716181774420) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002017000365523092) (lf 101164465258508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3522857) (lf 7969885260326791331908) (lf 3522857) (lf 3522857))) (node (node (lf 647185) (lf 123156845821996) (lf 647185) (lf 647185)) (node (lf 105015642742935) (lf 1103486372645683226) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 882806691967041556) (lf 1843297) (lf 1843297)) (lf 3440993)) (node (node (lf 14564139159) (lf 125357748158536) (lf 14564139159) (lf 14564139159)) (node (lf 9371810785588751483038) (lf 828739306377019400) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69826438291503) (lf 7969741122048971030554) (lf 69826438291503) (lf 69826438291503)) (lf 94567328481320)) (node (node (lf 2617548835) (lf 8412580091001303466042) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 101164196954120) (lf 13490512069) (lf 13490512069)) (node (lf 1810621) (lf 7969885242734605287460) (lf 1810621) (lf 1810621)) (lf 116557561544788))) (node (node (node (lf 4630618117) (lf 14227767336) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 1144050653250650198) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882121) (lf 7305676342096147333132) (lf 66526426882121) (lf 66526426882121)) (lf 3522871)) (node (node (lf 1433759) (lf 8486457131592242069548) (lf 1433759) (lf 1433759)) (node (lf 11585104751532957909034) (lf 1103490771363348516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15369789603) (lf 747680004065984534) (lf 15369789603) (lf 15369789603)) (lf 3441003)) (node (node (lf 12550660251) (lf 16643981398) (lf 12550660251) (lf 12550660251)) (node (lf 5033746499) (lf 8191020976244990836744) (lf 5033746499) (lf 5033746499)) (node (lf 2007251) (lf 855775192826560544) (lf 2007251) (lf 2007251)) (lf 94567328989228)) (node (node (lf 10773348921001831055364) (lf 9371981919621785370682) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 113263322349706) (lf 7453340364479616499720) (lf 113263322349706) (lf 113263322349706)) (node (lf 3227907) (lf 972878685722574886) (lf 3227907) (lf 3227907)) (lf 10469310492))) (node (node (node (lf 319495) (lf 1144016568389681192) (lf 319495) (lf 319495)) (node (lf 11215841098488869093392) (lf 134699301470216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967087315) (lf 7453376395475658784780) (lf 14967087315) (lf 14967087315)) (lf 3227975)) (node (node (lf 1812111379) (lf 1144008871808679980) (lf 1812111379) (lf 1812111379)) (node (lf 12685107373) (lf 134705073340464) (lf 12685107373) (lf 12685107373)) (node (lf 61029808365639) (lf 7305658333195195957270) (lf 61029808365639) (lf 61029808365639)) (lf 3539321)) (node (node (lf 103914386137229) (lf 139654620758136) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377182403) (lf 747672307484590088) (lf 125908377182403) (lf 125908377182403)) (node (lf 8523817079) (lf 972886377069330464) (lf 8523817079) (lf 8523817079)) (lf 15436144742)) (node (node (lf 88859811084653856798556166) (lf 1026926275271098432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972619) (lf 5682263784414951669772) (lf 14966972619) (lf 14966972619)) (node (lf 3162383) (lf 855777395071238186) (lf 3162383) (lf 3162383)) (lf 116558702215196)))) (node (node (node (node (lf 286731) (lf 9150449837458353291292) (lf 286731) (lf 286731)) (node (lf 90068884478223274941366282) (lf 1117002666804592712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308436063486623764) (lf 6051225687487578062860) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178785) (lf 891820490707484740) (lf 3178785) (lf 3178785))) (node (node (lf 1663115) (lf 1117015860944044072) (lf 1663115) (lf 1663115)) (node (lf 105015777091763) (lf 972854493581082636) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825498701911) (lf 891794094777696276) (lf 69825498701911) (lf 69825498701911)) (lf 3490133)) (node (node (lf 10256632915856606773254) (lf 139650460008506) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200686117039) (lf 134703731294282) (lf 140200686117039) (lf 140200686117039)) (node (lf 61030076604459) (lf 738675003700281370) (lf 61030076604459) (lf 61030076604459)) (lf 116557292929035)) (node (node (lf 12819095707) (lf 1008906378532274230) (lf 12819095707) (lf 12819095707)) (node (lf 1035937878814244998) (lf 747672308155727880) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1693419988264583256) (lf 972867685371478052) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1144019867529101376))) (node (node (node (lf 1597579) (lf 9372062967922403770396) (lf 1597579) (lf 1597579)) (node (lf 11068532859376786292772) (lf 1144030862041235540) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48934106488855) (lf 972854491231813644) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309867) (lf 999906876798517316) (lf 3309867) (lf 3309867))) (node (node (lf 81605370723245044590002182) (lf 136350985551916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651925158) (lf 16443179040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556818464) (lf 7305766418486741418004) (lf 193520556818464) (lf 193520556818464)) (lf 3375461)) (node (node (lf 14564139145) (lf 139651399532616) (lf 14564139145) (lf 14564139145)) (node (lf 35738356162593) (lf 7969624018563054534664) (lf 35738356162593) (lf 35738356162593)) (node (lf 1007735) (lf 855785094605422618) (lf 1007735) (lf 1007735)) (lf 102263909990440)) (node (node (lf 11476967587) (lf 9150485882748046737466) (lf 11476967587) (lf 11476967587)) (node (lf 13490512009) (lf 909801896485978120) (lf 13490512009) (lf 13490512009)) (node (lf 14093884496544902529118) (lf 7231889380094826070054) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 125353386082390))) (node (node (node (lf 11074084997) (lf 15435874344) (lf 11074084997) (lf 11074084997)) (node (lf 4228243499) (lf 9150621011627589025888) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769417) (lf 891789696731316236) (lf 66526963769417) (lf 66526963769417)) (lf 3162431)) (node (node (lf 1187857) (lf 1026915279752052780) (lf 1187857) (lf 1187857)) (node (lf 105016045559979) (lf 1103489671985922086) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876069) (lf 891795194289324054) (lf 1876069) (lf 1876069)) (lf 3309935)) (node (node (lf 18143888236565) (lf 15033253984) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 6124994647185017716744) (lf 15235326147) (lf 15235326147)) (node (lf 2023603) (lf 101166478606368) (lf 2023603) (lf 2023603)) (lf 12483387450)) (node (node (lf 125355869642914) (lf 900825484362317888) (lf 125355869642914) (lf 125355869642914)) (node (lf 182526178525196) (lf 7453367386077380771848) (lf 182526178525196) (lf 182526178525196)) (node (lf 3547567) (lf 7969849215037097885734) (lf 3547567) (lf 3547567)) (lf 1008892084880736284))) (node (node (node (lf 1368199) (lf 1026930672914726952) (lf 1368199) (lf 1368199)) (node (lf 3959873587) (lf 1103486371437723656) (lf 3959873587) (lf 3959873587)) (node (lf 14832722075) (lf 7231799298206673846292) (lf 14832722075) (lf 14832722075)) (lf 3408201)) (node (node (lf 12013707411) (lf 109963377180726) (lf 12013707411) (lf 12013707411)) (node (lf 12684992669) (lf 107764488560708) (lf 12684992669) (lf 12684992669)) (node (lf 13208400238163494748198) (lf 828755799991205910) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391869)) (node (node (lf 990895282651873428) (lf 8412553067204515938358) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 954873085387358340) (lf 855758700152094728) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8523800679) (lf 6272640672762163413028) (lf 8523800679) (lf 8523800679)) (lf 16644104312)) (node (node (lf 127005875298467) (lf 1144019866924957760) (lf 127005875298467) (lf 127005875298467)) (node (lf 1843407) (lf 6272559594774731063308) (lf 1843407) (lf 1843407)) (node (lf 3293455) (lf 108863999754288) (lf 3293455) (lf 3293455)) (lf 10469851164)))) (node (node (node (node (lf 548899) (lf 954848888681562140) (lf 548899) (lf 548899)) (node (lf 102815948431523) (lf 116555346788436) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510330785989) (lf 828747003226963980) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195173) (lf 972886383511928902) (lf 3195173) (lf 3195173))) (node (node (lf 80999653353768227677749252) (lf 136347495776296) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091735) (lf 1103489670777962516) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913288357382309134366) (lf 828752501322055700) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3178841)) (node (node (lf 12282224791) (lf 125357211287616) (lf 12282224791) (lf 12282224791)) (node (lf 140200551866551) (lf 5460866824533992112136) (lf 140200551866551) (lf 140200551866551)) (node (lf 7315742821) (lf 855768595756744730) (lf 7315742821) (lf 7315742821)) (lf 954848891969896476)) (node (node (lf 14966841503) (lf 9150593966940080570422) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 7305658325498614562824) (lf 48933166964805) (lf 48933166964805)) (node (lf 1121531563521802424) (lf 891813892295540772) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1026930675263766600))) (node (node (node (lf 7158066364012550996100) (lf 1008900880973791272) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 1117015860944044118) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038939215151174) (lf 7305649320498383061004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178801) (lf 8191327255104513048646) (lf 3178801) (lf 3178801))) (node (node (lf 1433745) (lf 9371783753541599313964) (lf 1433745) (lf 1433745)) (node (lf 9076653868811560468630) (lf 134703462531104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305049) (lf 7969885233938512265236) (lf 15101305049) (lf 15101305049)) (lf 3506533)) (node (node (lf 118759605059720) (lf 126458065109076) (lf 118759605059720) (lf 118759605059720)) (node (lf 106115691421881) (lf 666607513789169672) (lf 106115691421881) (lf 106115691421881)) (node (lf 1007715) (lf 7453376403172240179226) (lf 1007715) (lf 1007715)) (lf 126452897726504)) (node (node (lf 12013854883) (lf 1116994970223034426) (lf 12013854883) (lf 12013854883)) (node (lf 1646789) (lf 882806691161735176) (lf 1646789) (lf 1646789)) (node (lf 140204310257855) (lf 891803990382477350) (lf 140204310257855) (lf 140204310257855)) (lf 136348770959446))) (node (node (node (lf 13221601413) (lf 837769590141796392) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 1144039658134257764) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930389) (lf 891813890684928012) (lf 136904298930389) (lf 136904298930389)) (lf 3375425)) (node (node (lf 2214731785) (lf 9150593961442522431532) (lf 2214731785) (lf 2214731785)) (node (lf 105015911276715) (lf 134701315375142) (lf 105015911276715) (lf 105015911276715)) (node (lf 107598678076771388835266596) (lf 6272631657866327261206) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391859)) (node (node (lf 1279039888305635348) (lf 15301689444) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161633475) (lf 7305586267904576503816) (lf 14161633475) (lf 14161633475)) (node (lf 1108019663920054450) (lf 118753161773088) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 14228185172)) (node (node (lf 125355869642884) (lf 954868681233039424) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 7453376393276635529224) (lf 7449731147) (lf 7449731147)) (node (lf 3227913) (lf 7969885243834116915238) (lf 3227913) (lf 3227913)) (lf 1116978477548240924))) (node (node (node (lf 9740205138888510980100) (lf 116554004594728) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388643) (lf 1103500665089097736) (lf 12282388643) (lf 12282388643)) (node (lf 122060556353738) (lf 6272586620770541846548) (lf 122060556353738) (lf 122060556353738)) (lf 3162443)) (node (node (lf 14161207443) (lf 125356540198966) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956091) (lf 134704671424600) (lf 69823350956091) (lf 69823350956091)) (node (lf 16577781927) (lf 999881586956959766) (lf 16577781927) (lf 16577781927)) (lf 3506557)) (node (node (lf 1302559) (lf 7822284278442500816950) (lf 1302559) (lf 1302559)) (node (lf 1026937276696404100) (lf 972852292208558088) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7986798647) (lf 7305658340891777351716) (lf 7986798647) (lf 7986798647)) (lf 837769595577647158)) (node (node (lf 1035927981531652230) (lf 8412670170690432434248) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1843345) (lf 7231790286609372577804) (lf 1843345) (lf 1843345)) (node (lf 3162391) (lf 882809985133166640) (lf 3162391) (lf 3162391)) (lf 7084369465202851627036)))) (node (node (node (node (lf 1204357) (lf 1116978477548617756) (lf 1204357) (lf 1204357)) (node (lf 837764100167843978) (lf 9150593983432754987092) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510330671253) (lf 7969687071156861091852) (lf 121510330671253) (lf 121510330671253)) (node (lf 3309863) (lf 7969876249829001691198) (lf 3309863) (lf 3309863))) (node (node (lf 774698310208405636) (lf 105564659515436) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135802102669463) (lf 1103489670912180246) (lf 135802102669463) (lf 135802102669463)) (node (lf 140202833862815) (lf 7305658332095684329492) (lf 140202833862815) (lf 140202833862815)) (lf 3277151)) (node (node (lf 12416376981) (lf 139650862661696) (lf 12416376981) (lf 12416376981)) (node (lf 140200551833759) (lf 6051162634893771505672) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315693613) (lf 6272631660065350516762) (lf 7315693613) (lf 7315693613)) (lf 1116978478555529244)) (node (node (lf 53330676293661) (lf 9372062982216054931510) (lf 53330676293661) (lf 53330676293661)) (node (lf 1477229061188665412) (lf 747672312316477448) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1007725) (lf 101166076510244) (lf 1007725) (lf 1007725)) (lf 1144024265575612488))) (node (node (node (lf 2483101701) (lf 1116987273641295912) (lf 2483101701) (lf 2483101701)) (node (lf 846771849111306380) (lf 1117019159478976598) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48934106603593) (lf 7231871351402665394188) (lf 48934106603593) (lf 48934106603593)) (lf 3359031)) (node (node (lf 1695883) (lf 900814490588217388) (lf 1695883) (lf 1695883)) (node (lf 16711688377) (lf 134701180649508) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 7010456384819777716246) (lf 7181475939) (lf 7181475939)) (lf 3424615)) (node (node (lf 10404098780955983101962) (lf 15033172054) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953567416) (lf 828743704423596040) (lf 12953567416) (lf 12953567416)) (node (lf 679987) (lf 101166075904032) (lf 679987) (lf 679987)) (lf 11543863340)) (node (node (lf 1351717) (lf 9371954898024021098554) (lf 1351717) (lf 1351717)) (node (lf 14564270217) (lf 999900281473581064) (lf 14564270217) (lf 14564270217)) (node (lf 17114579134) (lf 855785095410728998) (lf 17114579134) (lf 17114579134)) (lf 1117018061242564708))) (node (node (node (lf 7231862348606289805445) (lf 864793387331960872) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 104465350082726) (lf 1144050653250650218) (lf 104465350082726) (lf 104465350082726)) (node (lf 15101272265) (lf 7305766414088694906892) (lf 15101272265) (lf 15101272265)) (lf 3522881)) (node (node (lf 1187981) (lf 9371972904725949218860) (lf 1187981) (lf 1187981)) (node (lf 855787295844155546) (lf 16443179056) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 125909316706469) (lf 7969732112650693017622) (lf 125909316706469) (lf 125909316706469)) (lf 3424633)) (node (node (lf 86322065875085) (lf 136354877866086) (lf 86322065875085) (lf 86322065875085)) (node (lf 5704851525) (lf 828747002958528520) (lf 5704851525) (lf 5704851525)) (node (lf 2040053) (lf 891817184522125344) (lf 2040053) (lf 2040053)) (lf 15301927012)) (node (node (lf 30239724216359) (lf 1116998268757917760) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695947) (lf 909801898902110216) (lf 1695947) (lf 1695947)) (node (lf 3178765) (lf 972870983906361386) (lf 3178765) (lf 3178765)) (lf 9371720694350722990108))) (node (node (node (lf 1138699) (lf 1117009263874179112) (lf 1138699) (lf 1138699)) (node (lf 837769598262853778) (lf 76973665943564) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122059885199514) (lf 7305604288900155785236) (lf 122059885199514) (lf 122059885199514)) (lf 3342667)) (node (node (lf 1243008891726479364) (lf 139650191573046) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 34638576148511) (lf 1103492972534120516) (lf 34638576148511) (lf 34638576148511)) (node (lf 2040039) (lf 972878684648833046) (lf 2040039) (lf 2040039)) (lf 3408255)) (node (node (lf 6375612447) (lf 9150449851752004452406) (lf 6375612447) (lf 6375612447)) (node (lf 56630151028807) (lf 738665108900970504) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712130743) (lf 7305676355290286866468) (lf 16712130743) (lf 16712130743)) (lf 100064886964278)) (node (node (lf 26940786663433) (lf 1035937872303800392) (lf 26940786663433) (lf 26940786663433)) (node (lf 1745107) (lf 8191020978444014092300) (lf 1745107) (lf 1745107)) (node (lf 3293463) (lf 999906875724562480) (lf 3293463) (lf 3293463)) (lf 9371765730346996776988))))) (node (node (node (node (node (lf 286725) (lf 864776896133988380) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 1026930673317609544) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 675616913140924428) (lf 1744981) (lf 1744981)) (node (lf 3391773) (lf 882809992917844030) (lf 3391773) (lf 3391773))) (node (node (lf 1155211) (lf 136347495612456) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578662) (lf 134702523580428) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101304989) (lf 101165002129428) (lf 15101304989) (lf 15101304989)) (lf 3391829)) (node (node (lf 954848892909928580) (lf 126456320278586) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691405471) (lf 1103503967784779846) (lf 106115691405471) (lf 106115691405471)) (node (lf 136354878750920) (lf 7969885235038023893014) (lf 136354878750920) (lf 136354878750920)) (lf 9060024331)) (node (node (lf 6375596055) (lf 8486457137089800208438) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 7969732104954111623176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2039929) (lf 882795691481890852) (lf 2039929) (lf 2039929)) (lf 1035933476472012864))) (node (node (node (lf 1597575) (lf 9150611967044938924060) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 9150621005030519259220) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834291348) (lf 855760899175350284) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162411) (lf 8191246189211708604484) (lf 3162411) (lf 3162411))) (node (node (lf 253963) (lf 125355869110316) (lf 253963) (lf 253963)) (node (lf 135802505322647) (lf 134701180551200) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690018337) (lf 891813891221798932) (lf 53332690018337) (lf 53332690018337)) (lf 3490145)) (node (node (lf 12416360585) (lf 126457259802696) (lf 12416360585) (lf 12416360585)) (node (lf 9371810785588483047582) (lf 7231754255613330292744) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 13503516619794991923246) (lf 765696602269892634) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1105960)) (node (node (lf 2885984291) (lf 8486367067296275890234) (lf 2885984291) (lf 2885984291)) (node (lf 110514274869385) (lf 855758700152225800) (lf 110514274869385) (lf 110514274869385)) (node (lf 16376365244) (lf 972867686848200740) (lf 16376365244) (lf 16376365244)) (lf 1117009264881107028))) (node (node (node (lf 4630683653) (lf 704552) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 8486529217773582450784) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332425) (lf 7969759128750899150860) (lf 53332287332425) (lf 53332287332425)) (lf 3359035)) (node (node (lf 1695903) (lf 954857686116761644) (lf 1695903) (lf 1695903)) (node (lf 11585104751532957909018) (lf 1103500666968145956) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504007363) (lf 82466593570838) (lf 15504007363) (lf 15504007363)) (lf 3457387)) (node (node (lf 12550627475) (lf 17046683734) (lf 12550627475) (lf 12550627475)) (node (lf 13356277955) (lf 666607519023661064) (lf 13356277955) (lf 13356277955)) (node (lf 2007219) (lf 882796790993436704) (lf 2007219) (lf 2007219)) (lf 1116987274916986924)) (node (node (lf 125905692565667) (lf 1116994970223198266) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033730061) (lf 7969849198544423469064) (lf 5033730061) (lf 5033730061)) (node (lf 3285391) (lf 999900283486847014) (lf 3285391) (lf 3285391)) (lf 864776894657396764))) (node (node (node (lf 581639) (lf 1116998268757737512) (lf 581639) (lf 581639)) (node (lf 11215908654132681342992) (lf 747672313188892680) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967087307) (lf 7969885229540465754124) (lf 14967087307) (lf 14967087307)) (lf 3260743)) (node (node (lf 1812127763) (lf 9372062976718496792620) (lf 1812127763) (lf 1812127763)) (node (lf 12685107357) (lf 16442572848) (lf 12685107357) (lf 12685107357)) (node (lf 61029808136231) (lf 7969741119849947774998) (lf 61029808136231) (lf 61029808136231)) (lf 3187075)) (node (node (lf 121506572181645) (lf 7379535399074901999670) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377215173) (lf 765686706262507528) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121147495) (lf 999907975236206624) (lf 8121147495) (lf 8121147495)) (lf 15435874315)) (node (node (lf 88859811120685952419553286) (lf 9371972915721065496640) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966972615) (lf 666609712812425228) (lf 14966972615) (lf 14966972615)) (node (lf 3211535) (lf 7969876238833885413418) (lf 3211535) (lf 3211535)) (lf 10469687324)))) (node (node (node (node (lf 548875) (lf 9371810766343270563868) (lf 548875) (lf 548875)) (node (lf 90068884532267569981440010) (lf 9372062992111659581512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308434414017740820) (lf 6125012663782550487052) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211553) (lf 972885284000301124) (lf 3211553) (lf 3211553))) (node (node (lf 1155085) (lf 1035953265466703912) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 1103472078591655956) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701855) (lf 972858889278324756) (lf 69825498701855) (lf 69825498701855)) (lf 3539285)) (node (node (lf 10256777031044682629126) (lf 109964048269376) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140200686117023) (lf 1103503968992739416) (lf 140200686117023) (lf 140200686117023)) (node (lf 109412288176133265261609034) (lf 747682203089240090) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 85771235426332)) (node (node (lf 14966579355) (lf 1026920777310191670) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177416278150) (lf 828753600028393480) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 206716307144792) (lf 90167335845924) (lf 206716307144792) (lf 206716307144792)) (lf 954873077803057159))) (node (node (node (lf 1335443) (lf 900814488306286632) (lf 1335443) (lf 1335443)) (node (lf 11068532857727317475340) (lf 9372062998708729348180) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232641470535) (lf 6125057699778824273932) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326251) (lf 7969903275824812474438) (lf 3326251) (lf 3326251))) (node (node (lf 1187979) (lf 139649520484396) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925142) (lf 134702925594656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556769312) (lf 7305793440084505690132) (lf 193520556769312) (lf 193520556769312)) (lf 3391845)) (node (node (lf 101165137297544) (lf 14227783764) (lf 101165137297544) (lf 101165137297544)) (node (lf 175926223028272) (lf 630578722004631560) (lf 175926223028272) (lf 175926223028272)) (node (lf 974947) (lf 882806692369694746) (lf 974947) (lf 974947)) (lf 109960223064104)) (node (node (lf 12013838499) (lf 9371846811632964010042) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 972852292208689160) (lf 14564270279) (lf 14564270279)) (node (lf 14093884496544902529086) (lf 7969759143044550311974) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 126452897726550))) (node (node (node (lf 13221568645) (lf 868392) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 9150621013826612281444) (lf 7449468971) (lf 7449468971)) (node (lf 12691792317210438565960) (lf 972854491231944716) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3244351)) (node (node (lf 1140957193) (lf 94565114232876) (lf 1140957193) (lf 1140957193)) (node (lf 105016045559963) (lf 1103490771497566246) (lf 105016045559963) (lf 105016045559963)) (node (lf 13134604257418382426180) (lf 972859988789952534) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342703)) (node (node (lf 18143888236557) (lf 136354475212896) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 675614714117668872) (lf 13624729795) (lf 13624729795)) (node (lf 1859795) (lf 891806189405683744) (lf 1859795) (lf 1859795)) (lf 12886007872)) (node (node (lf 1026915284114751620) (lf 8265042170506912530496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 7969876220142187741192) (lf 1695823) (lf 1695823)) (node (lf 3383707) (lf 7305793449980110340134) (lf 3383707) (lf 3383707)) (lf 1026906483658653724))) (node (node (node (lf 1630343) (lf 1035937872303685672) (lf 1630343) (lf 1630343)) (node (lf 3691405347) (lf 1103489669972656136) (lf 3691405347) (lf 3691405347)) (node (lf 14967005339) (lf 7305586274501646270484) (lf 14967005339) (lf 14967005339)) (lf 3424585)) (node (node (lf 14161191059) (lf 116560447045686) (lf 14161191059) (lf 14161191059)) (node (lf 864795044787617948) (lf 108864000139334) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15504007367) (lf 882787994900496406) (lf 15504007367) (lf 15504007367)) (lf 3416479)) (node (node (lf 990895282651873420) (lf 8486340043499488362550) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026930679425286276) (lf 882780298318970888) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8523800663) (lf 747687701318516772) (lf 8523800663) (lf 8523800663)) (lf 16643981323)) (node (node (lf 819750800901554310) (lf 9372062987713613070400) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1843401) (lf 666609713886167052) (lf 1843401) (lf 1843401)) (node (lf 3326223) (lf 111063023042608) (lf 3326223) (lf 3326223)) (lf 136349911810076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486457122796149047324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 1117009263874195540) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 117112149942421) (lf 7010456379322219577356) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162407) (lf 999907981276201030) (lf 3162407) (lf 3162407))) (node (node (lf 95118293082253) (lf 1144050653250650152) (lf 95118293082253) (lf 95118293082253)) (node (lf 135802505339063) (lf 1103490770289606676) (lf 135802505339063) (lf 135802505339063)) (node (lf 17114603743) (lf 747678905225494548) (lf 17114603743) (lf 17114603743)) (lf 3227993)) (node (node (lf 100615985488019) (lf 126456722931776) (lf 100615985488019) (lf 100615985488019)) (node (lf 140200551866543) (lf 5534653800828964536328) (lf 140200551866543) (lf 140200551866543)) (node (lf 893035) (lf 882790193923620890) (lf 893035) (lf 893035)) (lf 1008892087766876188)) (node (node (lf 35736342749213) (lf 8486529194683838267446) (lf 35736342749213) (lf 35736342749213)) (node (lf 40136939708425) (lf 7453232278088559411208) (lf 40136939708425) (lf 40136939708425)) (node (lf 1040507) (lf 909828290805055524) (lf 1040507) (lf 1040507)) (lf 1035937874518523976))) (node (node (node (lf 1089541) (lf 1026915279751708712) (lf 1089541) (lf 1089541)) (node (lf 103365704237220) (lf 1035953265466703958) (lf 103365704237220) (lf 103365704237220)) (node (lf 103367511432038939215151126) (lf 7969732107153134878732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211569) (lf 999907976310145094) (lf 3211569) (lf 3211569))) (node (node (lf 1695889) (lf 8412580083304722071596) (lf 1695889) (lf 1695889)) (node (lf 12953526455) (lf 134704670638112) (lf 12953526455) (lf 12953526455)) (node (lf 123709958095064) (lf 8191246162823429537812) (lf 123709958095064) (lf 123709958095064)) (lf 3539301)) (node (node (lf 118759605043336) (lf 14227947604) (lf 118759605043336) (lf 118759605043336)) (node (lf 106115624304824) (lf 6051198663690790535176) (lf 106115624304824) (lf 106115624304824)) (node (lf 1007699) (lf 747687700647411744) (lf 1007699) (lf 1007699)) (lf 9329000488)) (node (node (lf 15235080355) (lf 1144016568389910586) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 891813890416492552) (lf 13490495625) (lf 13490495625)) (node (lf 17114775774) (lf 909818389160394790) (lf 17114775774) (lf 17114775774)) (lf 139647037456470))) (node (node (node (lf 11074183301) (lf 864791188308672552) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 9372063007504822370404) (lf 11745452199) (lf 11745452199)) (node (lf 15101272277) (lf 999900281742016524) (lf 15101272277) (lf 15101272277)) (lf 3408193)) (node (node (lf 3288473609) (lf 8486529189186280128556) (lf 3288473609) (lf 3288473609)) (node (lf 105015911211163) (lf 134701583302698) (lf 105015911211163) (lf 105015911211163)) (node (lf 13134604257418382180388) (lf 738672805482364950) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3252619)) (node (node (lf 1279039888305635340) (lf 136354743648356) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235375299) (lf 8191029983444245594120) (lf 15235375299) (lf 15235375299)) (node (lf 991349) (lf 104465953177632) (lf 991349) (lf 991349)) (lf 1106006)) (node (node (lf 1368103) (lf 9150539929242110165056) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 7969885227341442498568) (lf 6375989319) (lf 6375989319)) (node (lf 3260681) (lf 8191246172719034187814) (lf 3260681) (lf 3260681)) (lf 94568469331996))) (node (node (node (lf 79791760605864921497911300) (lf 1026937269984591912) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282388627) (lf 1103503963624030216) (lf 12282388627) (lf 12282388627)) (node (lf 122060556353690) (lf 828747003763834900) (lf 122060556353690) (lf 122060556353690)) (lf 3195211)) (node (node (lf 12013756563) (lf 126456051843126) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956087) (lf 134705074077790) (lf 69823350956087) (lf 69823350956087)) (node (lf 15503777959) (lf 855785094336987158) (lf 15503777959) (lf 15503777959)) (lf 3539325)) (node (node (lf 2214846491) (lf 864791189785149494) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 74774172925960) (lf 1630279) (lf 1630279)) (node (lf 7986667575) (lf 7969741127546529169444) (lf 7986667575) (lf 7986667575)) (lf 900819990092513334)) (node (node (lf 8486322024707295297670) (lf 8486457146985404858440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123159128375440) (lf 7305577262904345001996) (lf 123159128375440) (lf 123159128375440)) (node (lf 3211543) (lf 891817184522125360) (lf 3211543) (lf 3211543)) (lf 7822239228152575868956)))) (node (node (node (node (lf 1335429) (lf 8486511165991677591580) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 8486529211176512684116) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9003002018649834406084) (lf 738667307118886924) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326247) (lf 882809987951788094) (lf 3326247) (lf 3326247))) (node (node (lf 774704907479523466) (lf 109962706092076) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 105015642841255) (lf 1103500666028621846) (lf 105015642841255) (lf 105015642841255)) (node (lf 17114587343) (lf 882786895388868628) (lf 17114587343) (lf 17114587343)) (lf 3318163)) (node (node (lf 14563860629) (lf 116561655005256) (lf 14563860629) (lf 14563860629)) (node (lf 7084410014100092207262) (lf 6124949611188743929864) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 892973) (lf 738675004505620506) (lf 892973) (lf 892973)) (lf 1116978478823964700)) (node (node (lf 10625612834976808796176) (lf 7379562422871689527354) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12101460469257547055112) (lf 765686706665242632) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 208915397509228) (lf 7231979450987862016036) (lf 208915397509228) (lf 208915397509228)) (lf 116557292945492))) (node (node (node (lf 4630585349) (lf 12214255656) (lf 4630585349) (lf 4630585349)) (node (lf 103365704188044) (lf 1144040757645852758) (lf 103365704188044) (lf 103365704188044)) (node (lf 66526426882133) (lf 7305658327697637818380) (lf 66526426882133) (lf 66526426882133)) (lf 3408183)) (node (node (lf 1302663) (lf 9150485875051465343020) (lf 1302663) (lf 1302663)) (node (lf 136352328261814) (lf 134702523777060) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181492323) (lf 7969687076654419230742) (lf 7181492323) (lf 7181492323)) (lf 3457383)) (node (node (lf 10404224882845061103626) (lf 15301640278) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953551032) (lf 7231790284410349322248) (lf 12953551032) (lf 12953551032)) (node (lf 111830139851395718072385586) (lf 882795691481792544) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 819749699509993516)) (node (node (lf 55528357437477) (lf 1026922976736215098) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646729) (lf 101164197462024) (lf 1646729) (lf 1646729)) (node (lf 3162371) (lf 882806693175001126) (lf 3162371) (lf 3162371)) (lf 136348770959466))) (node (node (node (lf 1105927) (lf 954865381221548072) (lf 1105927) (lf 1105927)) (node (lf 35737416605737) (lf 1103458883646619656) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950553) (lf 7305793435686459179020) (lf 16711950553) (lf 16711950553)) (lf 3547567)) (node (node (lf 1187977) (lf 9150620983040286703660) (lf 1187977) (lf 1187977)) (node (lf 846779546229620890) (lf 134703328297008) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15369543845) (lf 8191093041535610290198) (lf 15369543845) (lf 15369543845)) (lf 3449251)) (node (node (lf 103914386186389) (lf 139653412798566) (lf 103914386186389) (lf 103914386186389)) (node (lf 6778593349) (lf 7305604282303086018568) (lf 6778593349) (lf 6778593349)) (node (lf 2007269) (lf 891820483057057824) (lf 2007269) (lf 2007269)) (lf 15301640203)) (node (node (lf 56628540153895) (lf 1144019866924793920) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695943) (lf 8191327221019652587528) (lf 1695943) (lf 1695943)) (node (lf 3195149) (lf 882806693443436586) (lf 3195149) (lf 3195149)) (lf 100066027552796))) (node (node (node (lf 106507) (lf 1144030862041055272) (lf 106507) (lf 106507)) (node (lf 1499191) (lf 1103472078054785036) (lf 1499191) (lf 1499191)) (node (lf 1843421) (lf 7969687075554907602964) (lf 1843421) (lf 1843421)) (lf 3440973)) (node (node (lf 10182981046450943836164) (lf 105565599039546) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823216705591) (lf 1103500669115629636) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892553) (lf 8191210135125922136086) (lf 1892553) (lf 1892553)) (lf 3441023)) (node (node (lf 2080595991) (lf 9150485880549023481910) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 828752500516749320) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114783975) (lf 7453250307880231714852) (lf 17114783975) (lf 17114783975)) (lf 100064887128118)) (node (node (lf 26940786647049) (lf 109958277021768) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916739) (lf 666609718046916620) (lf 14295916739) (lf 14295916739)) (node (lf 3326231) (lf 972886377069330480) (lf 3326231) (lf 3326231)) (lf 7084387479601361141788))))) (node (node (node (node (node (lf 548869) (lf 8412580074508629049372) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 9150611991234194735176) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972254741) (lf 7231799293808627335180) (lf 48933972254741) (lf 48933972254741)) (node (lf 3490077) (lf 891817192172601406) (lf 3490077) (lf 3490077))) (node (node (lf 1269899) (lf 139646433148968) (lf 1269899) (lf 1269899)) (node (lf 11437512780695877238806) (lf 1103490769752735756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832803997) (lf 855765297221861396) (lf 14832803997) (lf 14832803997)) (lf 3424597)) (node (node (lf 1237015) (lf 12483117114) (lf 1237015) (lf 1237015)) (node (lf 140200686117051) (lf 134703462858822) (lf 140200686117051) (lf 140200686117051)) (node (lf 61030211084363) (lf 8191246163922941165590) (lf 61030211084363) (lf 61030211084363)) (lf 1105931)) (node (node (lf 6375858207) (lf 9150539923744552026166) (lf 6375858207) (lf 6375858207)) (node (lf 927851487757353094) (lf 738665113061720072) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1693419988264583256) (lf 891802890870849572) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 105562176831552))) (node (node (node (lf 1204363) (lf 1035913683316555804) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 9371981933915436531796) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775721031) (lf 882782497342226444) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195179) (lf 8191327254005001420868) (lf 3195179) (lf 3195179))) (node (node (lf 385055) (lf 126455380754476) (lf 385055) (lf 385055)) (node (lf 135801968320663) (lf 134701314785312) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556818520) (lf 999900282278887444) (lf 193520556818520) (lf 193520556818520)) (lf 3514795)) (node (node (lf 14563844233) (lf 13422641224) (lf 14563844233) (lf 14563844233)) (node (lf 9371806279240076607646) (lf 7305541231908302716936) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 13503584176538449985582) (lf 828755800259641370) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 1138728)) (node (node (lf 2886000675) (lf 9150449853951027707962) (lf 2886000675) (lf 2886000675)) (node (lf 14564270279) (lf 882780298319101960) (lf 14564270279) (lf 14564270279)) (node (lf 2089087) (lf 765703199339659302) (lf 2089087) (lf 2089087)) (lf 1117009265149542484))) (node (node (node (lf 9463472261) (lf 15033172008) (lf 9463472261) (lf 9463472261)) (node (lf 7449485359) (lf 1026943867457142880) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769429) (lf 101164465389580) (lf 66526963769429) (lf 66526963769429)) (lf 3391803)) (node (node (lf 1695919) (lf 9150539918246993887276) (lf 1695919) (lf 1695919)) (node (lf 11585104751532957843482) (lf 134701314867238) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15504007331) (lf 855766396733489174) (lf 15504007331) (lf 15504007331)) (lf 3162479)) (node (node (lf 6862900449933387776138) (lf 125359358771296) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624713411) (lf 675614713043927048) (lf 13624713411) (lf 13624713411)) (node (lf 2023651) (lf 891803990382395424) (lf 2023651) (lf 2023651)) (lf 12214919222)) (node (node (lf 125905692565637) (lf 1144016568390074426) (lf 125905692565637) (lf 125905692565637)) (node (lf 182526178574404) (lf 8191210127429340741640) (lf 182526178574404) (lf 182526178574404)) (node (lf 3318163) (lf 101166210727974) (lf 3318163) (lf 3318163)) (lf 954848888546983964))) (node (node (node (lf 1122439) (lf 1144019866924613672) (lf 1122439) (lf 1122439)) (node (lf 11215908654132681310224) (lf 134699301601288) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14967087259) (lf 8191246158425383026700) (lf 14967087259) (lf 14967087259)) (lf 3293511)) (node (node (lf 10134659219) (lf 102266795671606) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 134702926594110) (lf 12953559213) (lf 12953559213)) (node (lf 13208400242012121219142) (lf 8191102048734865047574) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3219847)) (node (node (lf 846763051944411276) (lf 7822257256844736544822) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125908377182341) (lf 74770012176392) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121147479) (lf 999917870841004064) (lf 8121147479) (lf 8121147479)) (lf 1106026)) (node (node (lf 88859811120685952352403462) (lf 9150620994035402981440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101190345) (lf 6051198665889813790732) (lf 15101190345) (lf 15101190345)) (node (lf 3244303) (lf 104465953177648) (lf 3244303) (lf 3244303)) (lf 125354795368476)))) (node (node (node (node (lf 286739) (lf 7822320292945868685340) (lf 286739) (lf 286739)) (node (lf 96218878664867) (lf 1008922871206690900) (lf 96218878664867) (lf 96218878664867)) (node (lf 12544308436063486509076) (lf 6272586616372495335436) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3244321) (lf 999906881764573252) (lf 3244321) (lf 3244321))) (node (node (lf 24740957921293) (lf 1117019159478976552) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107957911) (lf 134702523645972) (lf 101717107957911) (lf 101717107957911)) (node (lf 12913153249393488019486) (lf 6125057704176870785044) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3359063)) (node (node (lf 10256777044239291965446) (lf 116561118134336) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015911309487) (lf 134704670818392) (lf 105015911309487) (lf 105015911309487)) (node (lf 109412288176133265261609002) (lf 765696601867157530) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 10470088732)) (node (node (lf 12819095703) (lf 1116992771199778870) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 7010510420318724866056) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712130745) (lf 855785095276511268) (lf 16712130745) (lf 16712130745)) (lf 954873081225707592))) (node (node (node (lf 1597587) (lf 954857684640038952) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786243596) (lf 1026943867054456918) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 47834326425623) (lf 6272631652368769122316) (lf 47834326425623) (lf 47834326425623)) (node (lf 3457325) (lf 8191264204709729747014) (lf 3457325) (lf 3457325))) (node (node (lf 1187975) (lf 819749695953223724) (lf 1187975) (lf 1187975)) (node (lf 9076626847213796245654) (lf 134703328296992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321437) (lf 7969876226739257507860) (lf 15101321437) (lf 15101321437)) (lf 3424613)) (node (node (lf 118757323341960) (lf 123159530176596) (lf 118757323341960) (lf 118757323341960)) (node (lf 175926223028256) (lf 5534689829625983565832) (lf 175926223028256) (lf 175926223028256)) (node (lf 974931) (lf 891813891624452122) (lf 974931) (lf 974931)) (lf 9060401192)) (node (node (lf 15235063971) (lf 9150539925943575281722) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 74774173057032) (lf 13490512009) (lf 13490512009)) (node (lf 14093884496544902398014) (lf 101166210220070) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 9329000534))) (node (node (node (lf 10000375941) (lf 16643981352) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 9371981942711529554020) (lf 4228243495) (lf 4228243495)) (node (lf 12691900407449987498056) (lf 855785093665898508) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3309887)) (node (node (lf 2214731789) (lf 1116987273641639980) (lf 2214731789) (lf 2214731789)) (node (lf 103916399648923) (lf 1103500667102363686) (lf 103916399648923) (lf 103916399648923)) (node (lf 13134604257418382426148) (lf 999881586956828694) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3482023)) (node (node (lf 15944730714125) (lf 139653010145376) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 828744803935240200) (lf 14161600707) (lf 14161600707)) (node (lf 1859763) (lf 107756703318048) (lf 1859763) (lf 1859763)) (lf 13422878792)) (node (node (lf 125355399856260) (lf 9150485886046581620800) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 8191237149027105013768) (lf 5302214727) (lf 5302214727)) (node (lf 3178761) (lf 7969876236634862157862) (lf 3178761) (lf 3178761)) (lf 1035913683047612444))) (node (node (node (lf 1122313) (lf 109958276907048) (lf 1122313) (lf 1122313)) (node (lf 3691405331) (lf 1103490769484300296) (lf 3691405331) (lf 3691405331)) (node (lf 14966939803) (lf 6051225691885624573972) (lf 14966939803) (lf 14966939803)) (lf 3457353)) (node (node (lf 10403111059) (lf 12214517814) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 134703463465030) (lf 1564735) (lf 1564735)) (node (lf 15504007335) (lf 891795194289455126) (lf 15504007335) (lf 15504007335)) (lf 3441021)) (node (node (lf 8117414155484147122316) (lf 9150422830154240180278) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670170696942895236) (lf 891787497707929608) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523800631) (lf 828753601907441700) (lf 8523800631) (lf 8523800631)) (lf 16644137080)) (node (node (lf 1035923583015338118) (lf 954873077937373256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101141137) (lf 828743704692031500) (lf 15101141137) (lf 15101141137)) (node (lf 3195157) (lf 118759604551728) (lf 3195157) (lf 3195157)) (lf 139648446742556)))) (node (node (node (node (lf 1106053) (lf 954848890023739420) (lf 1106053) (lf 1106053)) (node (lf 783720904639398026) (lf 8412724220483030745172) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510599237829) (lf 7231817308207136849932) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227943) (lf 118759604731992) (lf 3227943) (lf 3227943))) (node (node (lf 6346382602072256233604) (lf 100067101294636) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101717107859607) (lf 1103500665894404116) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321375) (lf 828753600833699860) (lf 15101321375) (lf 15101321375)) (lf 3277145)) (node (node (lf 819742003734659206) (lf 12885770304) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551866527) (lf 5682227753418909384712) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315742765) (lf 891797393312579610) (lf 7315742765) (lf 7315742765)) (lf 1026906486276390940)) (node (node (lf 53328528793629) (lf 9371972910223507357750) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933166964745) (lf 7969741112153366380552) (lf 48933166964745) (lf 48933166964745)) (node (lf 1007723) (lf 972878685588357156) (lf 1007723) (lf 1007723)) (lf 109960223342664))) (node (node (node (lf 872488965) (lf 1035922479140667432) (lf 872488965) (lf 872488965)) (node (lf 95119165653132) (lf 1117018059967332438) (lf 95119165653132) (lf 95119165653132)) (node (lf 1777753) (lf 828753600296828940) (lf 1777753) (lf 1777753)) (node (lf 3244337) (lf 972888577569128522) (lf 3244337) (lf 3244337))) (node (node (lf 1302667) (lf 8486367059599694495788) (lf 1302667) (lf 1302667)) (node (lf 136902151184567) (lf 134705073340448) (lf 136902151184567) (lf 136902151184567)) (node (lf 1859683) (lf 8191327227616722354196) (lf 1859683) (lf 1859683)) (lf 3359079)) (node (node (lf 1269787) (lf 136353669906516) (lf 1269787) (lf 1269787)) (node (lf 106115624304824) (lf 6124985639985762959368) (lf 106115624304824) (lf 106115624304824)) (node (lf 811091) (lf 765702099425329184) (lf 811091) (lf 811091)) (lf 136348502523944)) (node (node (lf 12013887651) (lf 8486511182484352008250) (lf 12013887651) (lf 12013887651)) (node (lf 14564270277) (lf 909828288926007304) (lf 14564270277) (lf 14564270277)) (node (lf 17114775742) (lf 972868784883105830) (lf 17114775742) (lf 17114775742)) (lf 123154631311456))) (node (node (node (lf 13221666949) (lf 1035927976698888232) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 1117019159479009382) (lf 12819226795) (lf 12819226795)) (node (lf 14564368585) (lf 101164465897484) (lf 14564368585) (lf 14564368585)) (lf 3440961)) (node (node (lf 3288604689) (lf 1026915280154820652) (lf 3288604689) (lf 3288604689)) (node (lf 855787295844221098) (lf 1103489672254357546) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15369789637) (lf 828752501456273430) (lf 15369789637) (lf 15369789637)) (lf 3375481)) (node (node (lf 1279038238836817932) (lf 139653278580836) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8338874188302428700867) (lf 675614718278418440) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 958565) (lf 107764488110112) (lf 958565) (lf 958565)) (lf 1138774)) (node (node (lf 30239321546787) (lf 9371900858127027437632) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449731143) (lf 8191246156226359771144) (lf 7449731143) (lf 7449731143)) (node (lf 3293449) (lf 8191327237512327004198) (lf 3293449) (lf 3293449)) (lf 8412490002516081475612))) (node (node (node (lf 9740205152083120300038) (lf 1035944469373550632) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12550824099) (lf 134699302109192) (lf 12550824099) (lf 12550824099)) (node (lf 122060556288154) (lf 7010456383720266088468) (lf 122060556288154) (lf 122060556288154)) (lf 3260747)) (node (node (lf 14161240211) (lf 12214681654) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956063) (lf 1103500668712976446) (lf 69823350956063) (lf 69823350956063)) (node (lf 1108012517094375590) (lf 882806692101259286) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359103)) (node (node (lf 2214846487) (lf 8412580088802280210486) (lf 2214846487) (lf 2214846487)) (node (lf 47833655337027) (lf 6125057697579801018376) (lf 47833655337027) (lf 47833655337027)) (node (lf 17114800375) (lf 765702099828031524) (lf 17114800375) (lf 17114800375)) (lf 954863185889493046)) (node (node (lf 26940786663461) (lf 9150539933640156676168) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 7453151215494289850380) (lf 1728595) (lf 1728595)) (node (lf 3227927) (lf 891820483057057840) (lf 3227927) (lf 3227927)) (lf 8264961085922410414108)))) (node (node (node (node (lf 1597573) (lf 9150593952646429409308) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 1026937270387376212) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 747674506507845644) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3408169) (lf 7969885257028256448574) (lf 3408169) (lf 3408169))) (node (node (lf 774704907278172292) (lf 116559775957036) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015642841239) (lf 1103503964563554326) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114587295) (lf 891794094777827348) (lf 17114587295) (lf 17114587295)) (lf 3342687)) (node (node (lf 12416376969) (lf 13422477384) (lf 12416376969) (lf 12416376969)) (node (lf 9371810785588751548590) (lf 6272523563778688778248) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 69826438324327) (lf 828752501724708890) (lf 69826438324327) (lf 69826438324327)) (lf 1144000076588236828)) (node (node (lf 10625756950164884652048) (lf 7822284280641524072506) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1477229061188665352) (lf 828755799051681800) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 2007261) (lf 7305793448880598712356) (lf 2007261) (lf 2007261)) (lf 1008922873824018516))) (node (node (node (lf 1409392645) (lf 12885426216) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 136347495776342) (lf 1433647) (lf 1433647)) (node (lf 53332287348809) (lf 7969741114352389636108) (lf 53332287348809) (lf 53332287348809)) (lf 3424567)) (node (node (lf 1433735) (lf 954857684774584364) (lf 1433735) (lf 1433735)) (node (lf 1531963) (lf 101166076616740) (lf 1531963) (lf 1531963)) (node (lf 6913024035) (lf 8191048005539336503318) (lf 6913024035) (lf 6913024035)) (lf 3359083)) (node (node (lf 102814874558611) (lf 15435874390) (lf 102814874558611) (lf 102814874558611)) (node (lf 1597507) (lf 7305577260705321746440) (lf 1597507) (lf 1597507)) (node (lf 2023669) (lf 91262686642208) (lf 2023669) (lf 2023669)) (lf 837764098019508268)) (node (node (lf 10773096719422698307588) (lf 9371972912422530613306) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663051) (lf 7231979435594699227144) (lf 1663051) (lf 1663051)) (node (lf 3187075) (lf 891813892429758502) (lf 3187075) (lf 3187075)) (lf 139647305891946))) (node (node (node (lf 73735) (lf 102260353220648) (lf 73735) (lf 73735)) (node (lf 35737416572945) (lf 1103463281693196296) (lf 35737416572945) (lf 35737416572945)) (node (lf 16711885001) (lf 7969876222341210996748) (lf 16711885001) (lf 16711885001)) (lf 3162439)) (node (node (lf 1204243) (lf 9371981911925203976236) (lf 1204243) (lf 1204243)) (node (lf 855786745484361882) (lf 134703462531120) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1099004218327990436) (lf 828753600967917590) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3473785)) (node (node (lf 103914386186381) (lf 16643981418) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042054213) (lf 7453178234893030866952) (lf 55531042054213) (lf 55531042054213)) (node (lf 2007253) (lf 972885277557686304) (lf 2007253) (lf 2007253)) (lf 15301959780)) (node (node (lf 56628540137507) (lf 9150593972437638709312) (lf 56628540137507) (lf 56628540137507)) (node (lf 1827023) (lf 972852293685411848) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 891813892698193962) (lf 3244301) (lf 3244301)) (lf 105563585773596))) (node (node (node (lf 221195) (lf 123151745466408) (lf 221195) (lf 221195)) (node (lf 34638307680279) (lf 1103475376589717516) (lf 34638307680279) (lf 34638307680279)) (node (lf 1810645) (lf 738671705165398036) (lf 1810645) (lf 1810645)) (lf 3457357)) (node (node (lf 14295408787) (lf 109963645616186) (lf 14295408787) (lf 14295408787)) (node (lf 96111964126363120197550110) (lf 1103503967650562116) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2040037) (lf 7305793441184017317910) (lf 2040037) (lf 2040037)) (lf 3473791)) (node (node (lf 4228112411) (lf 9371846809433940754486) (lf 4228112411) (lf 4228112411)) (node (lf 56630687883331) (lf 7231862342004387381256) (lf 56630687883331) (lf 56630687883331)) (node (lf 17114783927) (lf 7969759141945038684196) (lf 17114783927) (lf 17114783927)) (lf 1144014370239397942)) (node (node (lf 1333091880732508196) (lf 1117002666804428872) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14295916691) (lf 675616912067182604) (lf 14295916691) (lf 14295916691)) (node (lf 3195163) (lf 108859033698352) (lf 3195163) (lf 3195163)) (lf 9371783744745506291740))))))
set_option maxRecDepth 524288 in
private def p24641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x170e377859c8a7b1b4429e40158b8600522e0c5c1002916f62de80149e1f034c02f8f0e9e830b040bf824b05fd3cfe12b830704393b4e07280611da53c061ee8f008b5f16542d74e8181123a02741c0891d05392e0368e4a813f021404f41ed80d607b21e1c08b078507d603581f483e301ac0f841ef80d607ba0f9c06b03e50876044821c842b022410a42178112085a10cc0890431086e044821a883f157c20f438980da0e2208bc069022d025e0428096813b021404e44df8aba137a212c55f084910862af8420883b157c20e44238abe108a03cc06700f1164e2ad8592828f021c0a3438b80da0e2a1c6c06d071939761a68e5c9dd3037477449d980d6276279ec4c106ad3c3e78780708c5f1b3c3174ee181aa3b820b4c2e70469059e0b485a302cd3cee12280d706560982785c17f00c60a04785438f80da0e3a327c69d0c9d3ade2d183348cf7194433d45e18486034475b82230bc13ce603e80d1044e01040494f3781c2042a79ac0e900653cce28182bc9e6300c41b845e98352073a055c5e901553cbe011801d075e01e23fec3df01911fc63f882f50ff93cb610f82629e570cac0ce4f2985021712793c65f0b9d3c060358f009d730d0c75c45c78b8e02aa792c6610ceb1b9c33a4ee381563b8c0864f2385023b1a790c4e50a5117ae05585eb0d3a1b2c29445e78156179c2e980748bdb17b40554f1f80be043278ec4f9039d3ae628583c08bc7178c05546d39d72078a30dc6ed0da614f22f0c0930bc2186a429c2f310a53c6e1a2841906d53c6602f81f9007601c231bc5d30c6d3c5e25183f49e2b034c0fd82431d8d3bae19582669d8f017c2fd869d0c36078400780051d8d17ee02f85d70bf63baa2e3c5c703c93b2e00a80ab1d961702315c69d0c553b360448ecc9e2706ac11c46698ca219a2788c051046206ac0e445e58bca02aa787cef303393b5e0d48ed69e1b017c066809300e6174c2ef4f0b81ca042a104c2c104113c2604082089df3155477c4f0784ba0cc2323c6ed0c8d3c1602f80d302ee067408585f70c1d0e1e03683dd068a0e1a781c62b0bc31a742f04f0189ea0ea41c64eff8db6195a77ec5891df7167436c86ed0dd5188636786209df3158c2c446db8dba1b6a77bc5eb01553bd615a83368d231a4435387008d0b1bb434245af8ada122c2d74ea183160c9a37bc6f90dee3a822f7c5ef0dce1742312c6e50c49185e36a86169de7183c2e9c6d50ba53b8603181fb1dc13bbe03080ab1dc60442322c6f90c89026e042809a9dc300e403845dd8dce1772759ceb304c517362e685ae8c4f15542e68ea08c2b1b9c31345c79dc2185a2dfc0631ddd001e30a861b0b7e171c2e78667000d3bc62f380aa800f001c03a46638daa198a777c1a703c53bb61a1843107093bae038800302153ba60258e5a9dcf022c1ed80c89dcb3b8c05545c58b8a02aa2fbc6d50bed3b8e2fb8ee18daa179a2e2c5c50bd13b7e05585eb04ca18e62e38638800f001c1c145f38dca17ca76ec4fd00f13b6e030803b01a63b660388eb181563ac42e74ed784b201ac14881ec8c071b243014ed5810a036c04d45f987460db22e2c5c50bf2042a04cc08501313b0e76186149da705f40854ed18dca1852767c2b5067917fe37385fe9d9b06ac10e465f8dca197a765c6e70bc93b26305819e8c3317e436486189d8f042c0388ec58be63b0e37285ce9d83183475fc6e70bdd074e04481d29d7b171c30d4ebb8df61b0637686c09d73186c05585c70bd5074e12b82188397072c00e81d29d6f069c0f04eb584c23ace05586331d631b942f14eaf80d609640d481ec9d5b01ac12c81a903dd390672085869d5701b41a2838a9d53007c01881c89ca301347284ea78ad6390e2d685cd8dee1734374c6e90b390c862b18e42863f0c84061831e8c87031419145cb8b96190a0dac1b3036a154a752c57708b2156c15d85929d4715942c34ea18ac63a3a2e4c5c90db6161a74fc6db0b92195c1964e9d8ae20df42194e9b8ab60ae42c942b78af6156c15b85929d33397c0194e97895215641fc86a30d0e102a74ac56f0b5d3a4e329863b8df218ea748c19b065d3a3e2ca85ae8d0f1b743434e8d8aee16da745c4330d061a3e37c868e9d130b6416d8277042d3a1e2a9802d005e1322742c2e90b493a0e12b82149d03095410b4e7f8b0e39f62538e7b8db61b743514e798ade0bd41424e778ab210ec1fc84089ceb006c017836a98bf317c1138df8835b06b40d582dc9ce70c1c16c4e7184c6185437286329cdf0b8c16e464b8dca192a736c2e70b4939ae03683869cd31994733c6c90bf113b61c484ed09e2154a732c0bb018200ca731c55709aa39862ce86af0dba1bba72fc1ad035e154a72ec06d07c20e1a34cc6e50d31396e03383bd00f139662ad85770b25393e0338e4e9caf12bc2d24e5587ba394e03683a3068a0e22728c06701ba393e1da80789c9b019c1ee83ab0711392e1ee83ab070d39262ce832d0dd61bb432a4e4785d61692722c5550b12133c36c86ad8dda1ab21f7c59d0c5e1b3c37843e787ce0fbc0644e438b1216b4720c6d71c7f1be437b4e398aaa112c2c6458b8aaa15a42c543ff87fa0ffc01949d9836209540fa49cd887e38e24e5c9cb0882110c4e649cb9396112c4ec4e3d93b6277c21f89ce9c7707740ff45878aaa161a71cc37d0735) (q (ReplayFast.packedGroup 6 0x143a816c77d05fa1efa812c0190052073a7d7cfaf0a1d407e39d85170ed1321e2cc901e984b02140438c15982a4094643814f1849305660a8d12a057009c00c8104a053145c3be47a38f46111c3db5027810a021c242816c9f833f042e14fd59faa102263bc5a30679305663b8151182940960a5814d17e130ae0a78c2aa04709540d881ee82173b14085486990ea0d7443450218a5a14dc2194ea78b2a145c28f8ea6a03f145c10386e90c8a0b0a0dbc1b70372154a80ec55303720b7280dc08104823bda80cc1a903dd405e76a82eb01313c961e78343070a3c941e0501581ca3b8a809c08307a2178a808c0d101ae2c62807c18b05aa051a806c56b0b591bde37b86d6a01712ec2695009a002032404382dca00f0d841ad879285133bec2c54283850614c414450058ca218b209cc17d01ca04e2801c6a50ddd3c7e0228f1e8a4f142c29350018112095c06445ef8732101c2f780729fff03840728be28bdf17bc07e4ee380c23b8a784c223034e3c227fec05909ba073a7fdc05900653fe60d282251e11131626285810aa5082e12081a50442082a7fbc0c7016a07bc00e80789feb062407781169fb30f847ec4ee582ee3b940874ff383160b5412b831c9d070b547414ff185de0cda7f7c1dd1b753fb625c84ce9fd70fe421c840a9fd31adc3554fe587f23f927f3c6a50e013f9621c85af08161a1c37e4fe3890616927f0c48308393f7e07481469fbb095c1924fdb87f610727ecc34d07110dce2ad8e4686d30da400f83729faf01641b94fd58d161bba7e9c47f07f6107a7d5c5131f553f4634286ad099a14dc2044fcf87f6108a7e6c2f3058d3f2e1b284249f931b4436285109f8f122423a4fc389023f0a7e2c68509161a842534fc3828211d27e0c68708153efe2b185869f7b1b642c34fbb898613040194fb987f611ca7dbc2e30b493bfe77f832e9f6b040420f4fb3887a161a7d8c43d1f513ebe36286d09f5b06ac10b4fab810602047cf4fa99df6161a7d3c5b305b13e960cd81549f470f7c7d0c3f301913e7e25d85109d43095c16a8ea08ccf018c33386631d7a3e76778800b03c53e6e04183d30bc53e6600d81c89f2f014c04c4f9580aa073a7c9c3831e4e01d27c8c06108621b9c73481108bb700fc03080cf1f1e1b542f985da9f1f054404942ff848a0cac17f4f8d8aba073a7c5c24506563bdc32782fe9f1300f41ca83831e4e01ca7c3cdf91bfa0e646fb4df9872a0e5c6fc4c6998d213946314f85831203bc0a34f6981263da40cf4e4f809a393a7c1c1830502042a1dbc4dd06da0dc41db847f083d3e060a380f708e53dfe1ef84a09efb13242a94f7b890e16927bcc57f0b690d461a8834f0aa506b60d681ce9d87068c78c8ec303c13b262f98ec881f703ec2fa4f77818e0fd27bac01701313dce0c9831c9ee3013c04c4f6f85d608ea182c30501913db61a083809ed7039c08b4f698bba18327b3c2a5053e154a7b2c3e507193d8e779819e9ec30d147afc3e51cd53a562e985f10bee3a540394eb981ae054401f8eb89ebb1b4433f83c89eb7037472d4eb984463ae278dc0571e353d661d48e6a9eaf0f747354f5587ba0fd27a9c1630b493d4611985a49e9f036c0b280989e9b19143744f4b868a0daa7a4c03106d93d1e2ad85a49e8b011c06c8e5a9e8710c40884f378bc63b2278fc40701f93c5601181c89e1b014404c40fb9d7e03ea781c3dd071d3bb602380989dd739842694edd86520af276dc05101b602622efc0930bbe174c0384eb981263c0c1054e9581fa10ec0864e3d8b3a272e32d832e8df30d2c1a485528deb01c47628ed28de7052404c42b18dde1a9425342a98552152c15845e180fa1782369c0630da5171e03185c68b9b16542e644ed80da13b2003c065000d1bc60bb8eda8413020410446ed848a3baa375c0831d711b9e1e88eec8c4f165431346e580fa3c32190c59506411b764e58e3c8dab05dc79b46cf80ce3b72366c1771e3d1b2e0bb8f148d9301540e446c78b2a3a5203ac05f00e901c602f807080e7017c039407780be01da288c5970a21143e2cb850e8a1b165c28644d18aae1342269c55709a504e603f813883c3018c0f0420b8102082a09dc07f027504f603f813c870701941c1409380fa024a1c0c06507010e16032838483cf018c0f341e380c6078a0f2c06303c904460308110821b0184086410f80c2043a085c0610215103e2ac840e881b1564206440b8ab2102a106c08104190f0604183c08b1315542c445ab8b2a16aa161c59905850b262cc82c8858f166416342c58b320b122c6c5550b1910262ac84088b5b16542d645b18b2a16c226ac55709a913362ab84cc899f155c26746bb8dba1aea336c6dd0cd918fe36e863e8d5f1b7435746a78dda1baa302c6ed0c09005636a80148d2b1b5434a45f18daa17c22f1c6e50bc516f637285bc8ce71b94363465d8dca19ca32dc65d0cb518c632e86308c47197431146098cba1822352c6a70d491a2e353868a8d031a9c34046718d4e19c2303c6a70c0d1b1636786c48d7b1b3c35e467f8d9e19fa337c6cf0cdd1ac636786b08a7b1be429e46bf8df21afa35bc6f90d6d194632886cc8d3f194434f469d8d3a1b2a34dc6c90d351a5e36486968c231b2430845c18dce1702309c6e70c25167637a859c8ddf1bcc2ce46eb8dd61672368c6f10b39) (ReplayFast.packedGroup 6 0x2d0c0948e0e9687009400b836a8e63019c0368b43196a01a465b87309963405c2d24731a0be2d0c033806d167e01ac64d8731193d2d0e1c88b431a4d1cc60fd873096870e445a18395072e32c40348067196f12c40974cb1996e32c4833c025002e419622a836a968b019c0358b3704a22d125a1c067168601a4831c12f0962413a830c6650cc6399c77880090219417e251904ea0bb12ec28984ce8f1319c4370471b8e36066c3c4505b86f6078a0e1c1a3048600ec06980710b9e174476886130386078c82cc4b90999415e1278f22a0ab13747ca505383f6362a828c025002e157c2ae836f1525413e1c88d269eeb058c04b4d3789ba34da68bc0af1ee9306660c8d17029e30a260cc15102963062826c55d0b49412e2b185aaa0930a041278ee4a08f10442305045818200941e15043820a04b281fc0bf017a40fa820c333057940fe199832496b32c645998b13029a2cc258cd03f1632053c5ac503f82a2052c58b503d84a22ef281dc013000a3e4a7d8c2e51f6140e6173833ca06f01a4033812ca06b0fe42044f8986823e22819c06d00d6019c5c98d739ae607f46d9475f818202bc3af4bdf83ee07e45d64bd580da019c5ef84e517a940c631b826296af01b4034806716a62d245ab8b4d205b1394815c1f70e6540a62bb85b4a04f01b4034806717ba2d542158bd68223079c30c8110978f01a40338b5505022f1a80fc65b0e053ec6240814102d537862d2848706d536e618382e10671360624085a49afb07ec0fc8d829aef01b40338bb503f2364a6a5c1fb1bd534de00b8023039d349e06080af07e9347e22184410e5a0fb439842ff82f20bfa68ec2430da5001e00381e29a37087410b827119d70b8c16c4c85890205c2641c34107260e0263ac25103c531ce27a9018988315fc2db4c2f848e03447784c2580c2061477b4c2186aa154a608c0f3022d303e06c80788c3b1874328852497133bfc2c64aa182ba3f7a3dfc3bf08ed1ef636886c50a190b1609b82c48f77009400b83ed06d91ede0348067025d1ebe03581ef005203223d3c6d90d5a13323c1c2e10b491e062be85b48ef714643bd477f86be1df625d84cc8ef70d7426647738a3a024439fc6d10cfe0f2a393c51b037a0974117471f85ea0cba38ec4551fa51c26029809e8d9f2e346de83951b7d14266d48dc10a16371a03dc74b00f5023e22c859280f71424047873f0ee62a8405c80ad010a006401481ed0e561c740ed81dd0f061b3c27c8781039a06f45be8c31019a335c0438d1f011636543848773017202dc03d82811b1e0c9c0be85a70e2e366a38ec73f010a02246d48c37044636ba388c50b1b7102ee3478434811f02ec04785090116021c388408f81761c9c04785090e8a1c74048871f040e1ef238fc0850112310205dcd2501750dc62be85b68177023c38f8509017614041b84777844e31021b8c7390f4e1d14015801900521eec1b881cd06c206f46c8475f8a060fd239dc3431d951c7e28180bb81761c6605683f48e2b400c254471188fa11e42a482f988ba164a047c5990aaa1cec04790291a4a1ddc3bd82c98ace3ec2047c73b011e142481887110e2a0be4103851704d6021404482c9188205346a542f9811e1edc39d87110116021c28e8c7308ee1efc81682f88e2b1c5413585550e32321c17e8c730e3d1c4639d808f206211f42848715012202140448c25188112ae3458408811f023c818871085f70d84204408f8ebe023c692877685f31224313408f9542142439d85690aaa1664045808500f60224043851d0dde1a9c35286d90b0e11043d7826b040e321c6938ceb1882378417d82f9011e053480a83d109551d7e39d84470aaa16643af90290efa1a9c36c85870ac214c42b18c870efe1e8e17785b68ebf15542cc858b0db2407c3534743990a31d40a68bee8e7b11f4639450985761dbc284875f0e961cf42b485990aaa3bf428a87428477021400c80890052073c11d445188a210723afc5090e7e1d2e1738085011208e2284c5090e951c9e17490268e2f0f4c2f5470d98fe05345f34509a062320c28487170e1a1d7c61047178052087c00c81c90e4e02e401481ed015a00640448d6b1aee07ec38b8b788e4f02e401481ed01121c9c3d18b8903fa369a3d1c08918211c9e0928c210e211c5e28080788a13320c60782bb0ede40c4014821f0032073428487270e2d142610f802900320734284870d0e4f1c9c0448087185e346a284c51b0112022c05c802903da02b400c81bd1afa35ac6c087a30a12133c35a8631045607ec72d8b789907303c15d876f184b081c3d1c5990aaa1df42b4847f08fa1e8c28e8fa8982307e40fb8b9c981f40c481980850112021c6418c25181e0214043822504423042612c3330e221d7c6128c2099070ccc388821f003200a40e48d1d185e1d7c612c2c118491d7e692902a8e4f1c9c0de875e98e7022c043849508ed30860448c73184205340a78c82984331cc042808917d6052c6104c2f810a0224617814d1a6d40ce04580870b4a150c23c503185d20214043848102d93496045808708fe40c2607cc0f044e349268ec0850112021c6058d1b04463472818c3fb08f13d3600c802903912a8605b8027022d0b262cc8089010e0b245508f4c8c931b143244d0f8da21ac42664c73810a02240438c0f1a1e0544639502f8d8a))) (q (ReplayFast.packedGroup 6 0x19c1198129167d08ce0df84b304651d061c887a0846707040df874100821cbc11985a48e83019c0948a5e846701a4033823302522cba119c43107aa05ec3a082330b461684033805d002e008c2c8812916262d140e4807d019e39b405582bd1cce09f40874233802e008c11981c88e8310c41ea817b015e005c80b874100ce04a459c474181ae090c3d680bd00ce00843a082eb05c62d440a38b13166201f480a47ad80ce41bc1728b51166a089c589472f838206fc0358067171a04a459b41c1837e01b403581c10e5e36fc0948c9a8e5f1eb401e81c1037e0104036904f094612cc5a0817b0e5e329457785a50f762d46010801708aa04123ddc0d3002e008c0a482eb0f7607246bb472f81a612cc251806d00d204a454a8c6d0b4a2d445a98c9f03f61eec0a4872e96a70ccc64f8b3d19551cbe03680af002e025c5fa806918da1cbc06982ed193e07ec3dd8f23029a32ac1668c7a96a301b40348c6d0e5e2a5406980bf017a39b41718c9f03f61b2c791827d063a32aa5a0c06d191604a46ac4b3d85021b2a3ddcf6300e11eb60e08721037e01b47058129195907061c88041037e1c841ca87ad025207023d6c06918d610c43d641c1872a1c84020806b00d233dc6de81c11bd11eb61ea806b00d201748288c6b1932349c0c284b3196232745f9807d04511cc6034806702f606145a3472f80d601b464d8243193d1c860df85bf8722419c82742cb85962ed41cc8e0a85970e5c1c98bb2837f06fc1c880250042005c827848509060dac2df810505951c161be8dd28c27159c2c345bf8042005c082806d00ce16fc59f8399195916fe1cb839316790b2e0368067168232cc1ca8cae845303540fd82430bc63b8c2e7800300e1070621881fb0e5d06fe8278041091212d2020c3910e62413c65b8041037e0e541cb81c120d612bc71341c1996e01040df8229072e0e5405f80bd00d601a40e08d5f1c1a34046e78df901a605dc36581fb04863c8c13e8e1b06660c7416682cb1c5234c46f283d709ca01fc1bdc1a70da507063988cb7008206fc1cb822900d601a401181c1199a33c4672905503f6090c66d837b1eea3024113872086f701a41cb806b19ca068c06980bd00ba0b8c5508cbd00fe05d478c85cf1da2416c2f141c18e6232dc02081bf072e417c1c8806b004a005c011837b1b6e354c82a80d302ee362c01d81f903463c642e785d10baa18943098611033e068419485bf043e0704265836c8b7f05240358db71eea0bb462682bf029a34a41688ddb04923fe21bdc731196e01040df839720be01ac01180d506f6352482a81771aea00ec0fe80710baa18440cf81a106520cac6e585bf05c60b347ba8d23029a30fa2dfc0bf017a01ac550831d1a4609f437a437b996e01040df81fb04860e5c1c88025002e0db427c84dd0e661c141bd84e51ad21bc46d2422987220e541cb85a517ba2bf20e1c2490b7d06fe0208cb700da1eec82787310f5a358c069806b1ba6417c0df8e23007a070c03881fb1f0d070e034806d1a0a358c0bb80d300d6374c05f80bd0baa18440d083291bfa1b2c195827d1c3e125419241bf996e01b43dd87310082358c069806b1ba6008c1ac90550736368c335803b03f2068c78c86ad0ba2184c6fe81c3045206fa3ddccb700d2019c3dd8132965b07e476147bb80820e648278731196e1eb42578023165a2d4482a87bb165613fc39b8d1f0e5d2d46257806d00d601a46ae8cff1b9a2be436582810b4a09f470c8495207d2cb6036806b00d2008c56f8f871b6633bc6a88dff0b4a41543dd80d302ee09446c384ff03f23b0c791827d208237d2595c1fb20651eb61c8806d1c660e648368e248d931bdc77c4041996e01a40338133209e1cc465b8bd720be2cac1c884af00da019c02086c920e632c4593839316491b26036806b00ce009400b802317ba0db46588b27163a415427c8b21165a40b458d404196560e44036806b00d2019c02e8025002e008c03e804117262d2c5b18393085605dc0678b9117162e6c1b69055048e0f5c27f8b771dca089c13e8edd1dbd0106595839100da019c012801700461b241b684cb0f5a2dbc067905517022ea40d1804103ee089c12181c104c6184c31a47ad8722005c012836d0046415427c8b5708561eb403e806700ba0dec2728b75175e2e1c0bb80cf048607dc1138eb28d9301b40338b510d922f242728bd08d9301b403383930d922ea25a8c06d00ce2d445d3839317512d46046807d00da01a4033805d048640443648bc916a22db45e8842b02ee0f5c771906100220e12364c067011a4044036806900460e4c0218b5316de05dc5ae8f69043e089c3648b8096bb01b40338021002e05240a6810516ba11b47f04b2b818212bc033802514e632c45958bd5179a0f0c1e28bd897ab019c1c8806b172e009400b802306da415427c8b85175a2f548154cb1815e005c6584f75815e005c7ba507380da019c5398a6f072629b268ec1f71a3941be05f80670046087c10a906f1636088458f50718cde0e82837c223044e2de25eec025002e157c2ae836e97af0e44036806717ba2f5c1c98bcf20db12d4835c025002e106c1b54cb7a09e1cc40338cb7096204a45dd506987222d0a3d0d00706ba1e8265bd04f0e6232dc1ca806d096241a265bd04f0e6212c465b50698252385265bc39108aa) (q (ReplayFast.packedGroup 6 0x159c2b68a588bbf00dc2ef47318346093c0f0472f81b23bb2389c1ab03991c2e1fd84748b7f158c2df46f3864e0c9417082dc8dab06c474045df819a177a2e0cd7303f61eb20e0c3231ef20c7209cc7c30faa06f43f340af890a391a053c519099902862b284b90f4e162204bc0970f3e11043ce4097888e10f43d4404189ca31d200acb33209e00543dd809700820e442e08395014204e40348bdd153502861ca84b1017e02f40358069015e029c05081c102ea05e40bd8d03197e33f46738d37059a0ccc18e8cf319ba09f40fd8ec2838302840538069017e02f40358cc91986333c69b8181030e33146608cb9198e07ec1668333063a09f476140af872a00e42588069072201ac02e80af1992330c66781c107aa2ffc662807d019a19ce0fd82431db117d62e78070815f0e541c885f5015e01a400b901720ce301a2fac0d30072128c034806b02a2067c7b4860f043e174c0388b2f0bea07ec0fe8cd08beb0e541c8806920ce33b22e0c06900ce00545308139168a2d3c58a806900ce005404b84b116aa1cc41ea8b47008200fc067815100ce01a40358b4b00ba2d3412185e50bba1b540498b49043e2cba2dfce410b5508c60d18d1c83bf3a7c2c64015966616fc00a41d7a00612b200ad045002904e625985a4802b025c59986730e160104070806b00ce017409c8231079e0d0c00a8b9116da2e9c5df824302ee035c794401581c201ac033805d008a00545b18b6716d6090c0c18f83050217142fa90110b821cbc0d18b651e222d8200ac04501c201ac033805d02ee00545d28b8b1f060a0412785f50b8a170439780cf03462e745908f1116f500560bb804501c20e4406080af00d6019c02e80d7002a2e3c19582450e6e3c5c0d0401581ae05dc07080c1017a01741218ef10b8a2d440eb801503be10c45e384b109420dc4399423180d6019c02e8b71172a2eac5e1817701ae090c14085c507ae2f6a09cc097166619cc385804101c202fc035806700ba008c3898b71172a2f2c5d581770682011406b82430de617fc2ee85c10e5e068c5d08b8304623a0c10a8b5f057e052c09c4231843e08c47c78b288e27025c5998673008202bc00b83cf1662405c38580e107220304057806b00ce0fd425884550e262e445d38bcf048610c45b68b5182ee035c77147138b4602f4010801700461d0438982cd08e6051c2a682eb1633072426f471381f2019c58c816706b61c4a598cb330ce60e4406080af07ea12cc22a85a500ce15743a08a6c962f157c2ad84608e172c5c1c880c1015e019c1fa845516621c2c1ad8a6c962f2d3c03f808300fa019c52e8b17165211ac2d24b4f80fe01f404080bf017a019c0108023168a2c5c58f82d1042a0bac0a34b45815e005c80b46f38bea1bcc2f24b2b84fa3fca39bc60f0c1617dc2f186f386f20432366ce69070919ce3668097072a2ccc1c8806b0ce61bcc6a24673966616fc33946f3818202bc0128017165519ce3668097072a010459987bb01c2353c2c88ee103f6090c2e785f30ce61cdc5668f830d9235841eb8f208d9b025c1ca804116660e4406080af00ba2d1436683f501a603840128017094612c422a86f306d605dc0708b4f0bee183c0cf815118911bce251817701a602bc00b81c10de62d3e5668dfa83832f740e04b4582ee034c04b839500822ccc070839100d6349c2588455168a2d3c5668ad1038237425a7c4a301a602bc00b86f38bee183c379819e968b2ccc25884a302ee0104070809700d641a461d8dd102a23b2456646cd82ee034c0708ee103f6090c2e785d30be63b44366837d06f23e725a1c75506fa1d8a5a0c1510296306a599c04101f21eda0e0c0c1015e005c1fa901703821692595d06507e92b360c2843102191b5611380928c4b0d7c21d8e22812f01b436a80971aa106fe05780170135025e020806d00d21b5466580e100d6351c0df80bd00423b8412185cf0c4a17cc7c18d5b159a052404b8c291832403c0a38d4d057e3c2204bc041037e1b540368acd029201ac6a38ee10bae18e412181fb01aa02bc00b8f2d012d2b360368069199603840358d471dc2174475f8039072203f42028b4306b635723ddc0410f4303e481b46d58daa05dc034806d02f6341c020806701f2418a36ac391018202bc3d083f483af17dc07086d503ae00523d6c1f91b0d1e860df80410f5a183c3dd87a10ba6034c01c806d00d601a45958ce3159a038474a8b311ba52cae069806701f201a478c8b2b025e2cc62598cb0965701b400b80231f1a2b0a3ddc1bf0082034c01c860f0ba601c430685dd00da1eec7c7821f165e2cac8198f191b0d2cbe00b8f148f7701b40358c3d1dc2312a3d6c4a3037e010406980bd00da00840cf81a1029205443d08c19028e1eb41668c5b0656312a3d6c0410f4211f40a8806d150e16923d0c1491a2d1cbe04081a70b811c867e9836a846717c430041c1804a005c241836a837f413c033806d14de010407c83910182009400b87b7096611541b58cb117922c9c1e183c517a501061c880c1015e0fd40e081bf008208cc0338129166508ce02081c100ce2da2020c72f03821c840df804100da019c0bd823314d22ed45d983d5068212cc3d087ad19622c8a3d6c06700ba01f4067903d0bd91e86033806d176a01a45a7843107aa19a41c284e5177908ce0e081bf00da) (ReplayFast.packedGroup 6 0x30224fec21113fa30fe6af83558062007c1aa450d897a147c2864c0986c22d7e25d85971a1d27f64fe82110a2a165c5af8559077e255445280910dde1a041e4835b0a06248a5afc51516a927f628a89fd16ab0d8425d85970ab2343a5a5c6af014d27f62ac8957127a10f45e941b996be06e2412c2e5028211d42a185a483730b940a0816c82df0efc108820516aa06e40b78c08896f146428e88d682df08445aa81b916be1b541028d37077e2d2c65b89fd0ab212dc41488e114b6294424082e5028205bc28e859506c211d407c86ef07ee332225bc51517aa30fc41284b7097a12040a08a4d09ee152423a4cb7842227f45aa81b9040a0efc65b4b4b96960f6c1e183530a060fd423e8f4705a211d265bc5591786349c5ab8bd509f6353a4fec21116aa06e410289fc96af15645ab49fd978615641df8d31115225844fe851d17a52d56016802f16a92d5e45489530a3a0d840488f5c83732d5c0dc803106ab0d541a38b1883730f0c73281b9035632720aac8a90a3a02440aa4c9d89be14041b54775802a1dd25b6c19b1c792ca625d881786c2029a38ac44907da247a2e4c43d127508461718211102e172232bc01f0131172611a8edb047111ae28f89148423081440b82e3077e1c542ae8cb704221e048148b6d1f6e11ac65f82ef0b922ca432b45c98b92257c2e48cbf05de356c4a587eb122e327447b45c9840a0efc2e442118e2a13fc108893509f213fc10283bf165331ac661893284231c5467f855d196e084c108881705c6257c4a587eb12c2111c2b18fb709f211ac4ac8d73122e333447b85011f7e213449383390db21b5c0ee835b05de1a1431d8b29050935ce4b08447033632bc7df4d61868e39941e14cff877e081438a855d0b9232de23e8fb68b9314542ac8cc309f2256c4a484470b911c56171871519fe2db61838cb70b7211ac2a58b6c99ff081417183bf178633fa6afc3db078533fe604855919fe0d8428c86ef0d020f24046823d0376398a67fc55912a6353c28a86ef0d0213f41e3835b19fd1c5610283bf0e2a40a43c08c091a4e15646a78c0712b20d846aec5190141356e1898d518afe16e26a7c95312a2330e28a8cc29463122c74b49fd946210f422483ed13f9332e28a8fa88e2b081440b82e3077e30246658f4708fa1c526a6c36120691c562ac8bc31a9a252c4a987eb122e25844a0819b0872122c28c87149a9b15645ea8913128e24f421c8d4c99970efc1028c091a4e15645e18d3112a6250466583f906c214647ea4d318ab214545ea8d310d4e24f429686d91f65131613884c49a9b14545ea87e7128e24f44ab819b1a93122c38a4d4792a6258428c8bd29a6f0d341f083c29a63145461f4a31888e10f45188bd5145d34a62cb85150d4d349e4aa8c0712bd272e4258851109a147c80648178902050440b470393961c0a691c55d1f6d347e15e812c9a3b165c25d8513099f398426747bd8b2e12ec28987bc9a33301c3ae4d178336359a682c55f1f6d17262aa8597187e170c29685c89a073f9c2534d018116107420f83471e6933fe4938c07124533f62aa855712a91e6e00a879a8f2f00543cb4cf78aaa1daa679c567175d33b60c5832299cf037403c4ce588822842671c5131f3d33762b782f50b59336e34586b298db31b437e4cd18b2a316a666c3011a35332e21e894082b3066c0ac4cc98d161032662c59116d1330e25e8c3e93df110422589ee996732cc2da4cc19fa21b6265fc5b90a9633aa65ec01f039d32de2dc8cb38a7e1692658c7ad026532be73d84ac8def1bdc2c34cad86fa139a655c567128932a61af8e76943302fc0194a13886e164a4e9c68b0dc23a8a40bc4750a863eda32bca19102e274c5148a131d22159c22085c90cad32760cd84471939329e4b085af1281327677f858a98eb328465485a9194d31b636d8ef898d715542ac893698b71a9c36c8ef8989301847724c3f8b2e3f22617c2b5055130ae00a874e9837122c4a04c0f802a1e3a604c931126a301e2ab8bd482a7066c0a94bff942210fc4f94bdd80f204b25edc1b104aa08725ecc0c3028d2f5e2bb85b8937703a408249b7936e147c4dd4bd58b2e144c25d8fc897a716542b18fa897a33bec2c64bcf92aa144c4af4bcd833605525e5c5990b2e241a5e4c4470872250a5e3c445088e24a25e1c5950b2e25825d7c4411f510ede02c83b69757033c7b44ba78322045a2f0c0630bc12e9603e8c2e9743034c0cf4b95830a3e425c8c2411d711e7e289879e9717060409e477f8a261dfa5bbc03f1f1d082612582088ddb035c37646eb879e1baa373c0650dcd1b9601b86e4864315541904451890611425a7c481169d2d1e23f8b4696eb144c8054b7185ea1b1a5b7c0db202d2db61708e7296d7011c6074b65809e3d3a5afcb4b16ae026a5aec3c307f60d1c2114b57803a007c5aac217018e0f0a5a9c4e5000d2d3e0a08476969b050423a855105b92d2e05980b5042e00c41e14b4987f6040421141558b3a18240aa4b4782821c2a5a2c1a903d92d0613882aa96670c24620461f837a146c7f64201837a146c1008fed0d5a187a598c02d0036073a597c1a903e12ca629d8408962b154415747bb9d8a01ca3d6cf6b0269027606d809c8f53088479d4007a076001a3d3c05502091e7e1b0900a8f3b2d046158d188e6f120c20f47338ae2)))) (q (q (ReplayFast.packedGroup 6 0x1a9c37d82e502820b6417785af146d06e60dc82fb8592154450d41b982820b9416e82d905de3c6446885570592296c17d85c30d0e12044b181b902d6122407c83610b9a14bc20648d18a36144c47042fb9e3224da164ccff05f6235c6808a1711a2291c28b85970aaa0b2451748d799fe0bec68089311e76235c2cb8555119612dc1644f3b99fe340417d8931088e0b940a0816f12a63c5e2aa85970a2e0a244794cff85f63404518cf1912a90bee17d892f118a155c4a5893b0b2e144c16448c59e32253217dcd01096e231451882e5028205bc2238cff11ee25042c583f905f533fe2cb82e5028205bc2ab82891e2e23ba518c8c51e32250c5e4895f07f233fa462cf19126e23145e38a30918b146c28988c49463155c518479f99b61e7a71dc6b50c4638ea794c4871e511b5613886d516813ca61fd8f289e6b19c43594f2d88723532381c7030b5d3ca60808459083d22de28f88b69d2f12ec2874c09a03a34120dcc481028206e423b4a1b890205041728fc308f2286c74b4a23944628442b68c089e4722b47f288a09e431b4425d902e89d307742744b5d88f204045ae4f198ab60b946c04b4b888a2d2a78bc36113dd12de28a84b69e2b0d441c74d1d8aae3472788c5970ab239843cf4f099daa05b277fc0c507e93afe2aa8bd28cc33afc3304efd888a3f1473b4eed891240a2772c60708153b8674b84789dbf0b747ee82d8946324d4476892d0b2e28c276ec0b50941296e2ca859714b534062408d009d870f8c1e14ec186b639da33fc5970d4d0f1e222835b08120f1c33f86889d77145428e88a89d730074018836a978f0c4c6204b558a5e11aa519c25d0659286e05b8b54941f15fc15e49ef87f211aa33ec67d178e27bc75c49f184f20b5a33ec9f10cfa28ca4f8ca0f1436110c4f84a33940610ec5194eb9942a10fc4fb4b198062007c2608b189d670f8c8144e9f8ace23ba74bc3e309412f462aa8bd09d2b0b6416d808904f309dc13c80329d130c1c19b40fd81fa3b040cf4e45868e0f0a471c5150a3a238a6a3c5150a3a2382680c2e520992ebe243810108ae10925aac0c303263a22518c569175d22d672f81c88c0f03e40b5416f84e20c4c16c4157887228c20aac565180d02860b7847f01420fec6808474814305bc23f80a102aa0b847a3415582de157c23f80a11f6e0fec8148475026e2d1c0ab8b55122e1fac4a589531786066c2ab8154814305bc23f855f0f0605bc23f83fb08ea04dc5a3815712be245c3f5894b116a254c28c86070f0225644fe80a10db20d64302842301f2054a303c9530a3215545e186ef1a8e181c21b8e4502a53a0628d8bd282af05bc0ab84ff0a0611645e64e7b85ea16ba739c581098e154a36ac6d505ad07ae2a6854903d535de682854b09ee35dc36a825905b5341616e82d904ae085a51ec5650ace28f20f5c1eb09ed301e2aa8fa882af05bc2af847f0f06055a5e6c47f07f610747e98b75868e1ef602b836c82af05bc23f87bd02ad2d567db8c3e916b39cc61f47bd9a0a30fa0abc16f168e39cc1fd847f08ea055c2cb8cfd179e22ac3f68919026e34044a6809117990f2628988b482af39cc0b78b471966055c3f3816f168e0efc1e487e90aaa165c2e186af097613f43bd87e08793165c2aa86e90d7e14345aa87ef1ab61f720abce7302de0fec23f8475057e32cc2aa81370b2e0efc68085c30dde1b6c35786070d020f240ab8fa502a639ec07c87bd180e107c2118b5d049a10dc1ac83cd1d462f4c5ba8529200a3fe20abc157113534061ed83c30062009400f84551a010f26451815781220f240ab835901f2108a73dc091114939ce0b78e6988fe3412732c457083d391607c8fd29c83066c38f4e2988fe0fec02c80550845389e17a8e489bff09747244dfb8a3e143475d900c9bf3156c138857b0aa537d673e8fbe9bcb09c416f4dcd8a361a9a5a5c35f16951dfe1af877f095712ac3594dcb822e04ca6bbc1ed09ed0bee36c868505f535ce28c836108d5353e222835f081134c628f856b0b55349e0de8e4499ff0d845a5cb4b0d121022666c5190d4d22d628b88b496af165c5ab4cc9891616aa65fc1dd06fa36ca659c5130a2e2292656c4bd0a3e32b24fcc6a513f1302624585cc93f3122c253467d887a11244fc446b8ab23f52108c46b123505be108816f187e19f46ad8781113e24d4498893311da145c2cb8b55205224da5aac5730aae3bf233ec16f0cfa15645aa87eb18121f9a5aac48105ca32ca33ec16f042219f25a5c6b10ef919f63c083bf16aa22a425b895312b20d8404884b907922d2c33e4b558f0232fc28a8b552052255265fc5150b2e156435386d916aa25444fec5650b1105be0b7893502de0efc4fe84f909fe24e42cb8515126631ac65f49fd82de27f2661c051013d27f61df89fd127224c449b85570f7a147c27d893298b7165c610c5551df92d3628a85970aaa316a4fec5550a2a165c49c893109761ef42e1851f0d5e24cc3bd84fd123905be0b78b4d042227f42ac83bf17861fbc3ea87eb0a2a308427c8cbf0fd130863f58bc3077e1f9c5abc3610a2a156437785c317aa1a0435783c9044a1e7a5a6c48105ca2d324fec21113fa2d5a1a9c35318412d5e2ac83bf178622a428e809116ae1bbc34083c906b614044934cbf8da21b142864cb7887a111c5174c098a26) (q (ReplayFast.packedGroup 6 0x552379c455096905562ae815513d61bcc471821118d91bce0aa89c70de52d1e2aa8b4711612d262aa88b9168f145466846f382aa25ec2ae89eb0de622ac635891912120bcc4ad8ea712bd27ae17282dc938f040438e49b786fa290a329c51d1bfd05560aa89630372238c5e882118b32165c4e3415589f208440aa8481169108460dc897b04222464329894c842305544bd89a916ba12240dc821093530f6c722465392120bcc5ea86531c7e16bc4a145ab8aaa0c8628e8cd082ab0c844b18c3f0642296c4bd8d4709f212040aa83f7126e11ac1ad892882ab055452d8d4718d61ba432286a70df606e45258479091204dc2d589eb181228ac7e64155837226a40aa47779bb21ddc6bc49a781162d1a46ec19305b1141e2838ddb189a08946c545078a0e08841138c448a0f30d41118d7e8643141c61f897b037213e424089a7136e122423b8461136e155446e8ced0b5233cc1908cd0934f25ec27c89a699db0c8c7bb8cec99e738dc2d48e2099cb0bc447d4ce386aa0f0a4d3c1b9134e1bce2aa86f2999702c477f420384ba080a65bc1ab043532ce0598f76994f00b47cc497b85d225ea5a3c34700651b2624486c890cf00740188c9c8de73aec5e9432781c20432182c867060a15742408782860b219c174855d1ef6219c1748305064e12140b281610de6014c1b58031168e22da379cb6b09be130c5a386f313cd2d1e11a83391633095c10e46f38672086c2a780db07ea031c06282b50de528ee51588aa864f0ba4826430590ce0ba42ae82dd10ce0ba42ae830502ca1692182c86705d22dac4e0809506723ddc81c82b5060a0c9a519cddd173e0e546ef48db977237bc0fd8dc28e671ccc46d49cb84b207ba433c96510ce27060288ed490cf219c58c855d09be15346af8481138211e2283cb47127224ac1ad8a3a86433be4371865b0dae38fc1908507115228cc4e5499b93920bc44cd4c6d97a2258a62fc2f3065d2f564558a33109d2c664b28867163125ee2ae8d8092df3b0c23c49658aba120472348dd9ad2380c195832090cf157446e82e51ef623742ae82e505ba06e4029836b1cea237404a855d05ca0b745b584dd0b4a0fd40b28161046a031c062896510ce1be46758edf054a04b2433c46110cd259601882bd04e2118468d86f9054a04ba433c271057a372a431c58104ea154a42cc96f12f52156179896490a7216443182f110cd16c62d8885310a926ce4d98b7d1afa35ba5aec3fb1495291e0798552864702cc0588322947724e44958e77128928ae484820712bd084651589b70421279e23081349383057c2d249a9919e122c469427584e609d246fc06b017e28ea46ec9a9116f014c76a48b3832204ca0aac155116622dc4db88e10a3e237245bc8b7117122ce2df85ab1a06234a0aac8b311ca237c471859902a926e60708f0493672f544d949a989ba26e213ac2750065216e1ef83f48b630bd417e885a8b5716ac2d8856b13820bcc4f3422980c608a24d3c9a9148e27b24bdc9a705fa25ea4dcc2eb046a014c175855d1372031c5ae821c93d708445158918935327b44d489eb0aaa166466549b79df216fc36486e105e61a9425389b693730254175855d05ba0fd2108c211122d26de4db89b89813271428f89c097ab07f40fb8b8c96bb00c46f04b478d161b844a78e39125529562a882aa92d30bcc17a8968936736bc6be8ba2933f09ec37c4973933e0bf44b9496f85ea0bcc4b749ab935e26ac21d89b28c7f18fc37e40eb81d603b42a94a4d90e221ec21d8884949712042394a4983ba39e2523c56513d128f644581dd149528ee03480bd06460aa20b6c09502d928de2c48ef9147928c647482fd11f928ae636904a9447025411c4305831e1184097430386060c1250dc4010785285e221894091b715ac51d48d79af2366c2858d94918b16542cb8a2a8d8b06e424282e50d8a15142d247bf970a07ec6ba46f798be3682348c48505ca1a42362c2e5037212140a086919a0a007478446078ada189c2d545ada03e16b217dc3150b6d0b7624285a4859306e42428495104906e60dc8d01128e34040dc8953059206e468082fb142e34040dc82dd05ca050424082d905de1a4428b88c111b6232c3038fe48d230b940a082d905de0b7450d83f7090234040dc82c90d2215542cb86ef14461a2c7724691996e339217dc271114a0bec49e45638aaa33ca17dc4411e2d0b765e382c90aaa165c0dc8d0111e632cc144844112790b266808a31037306e417d85510282286c7e1849d09022d720dcc1b9129606e445186910592158c16e88468593285c0dc82c9129d1a460dc88c48c4f1a4421a42dd8976144c69342778ac61bda0dcca17037102ee05d86d6837309dc2d381b905ca050424082d905de0b7444f86071e450b76172814105ba081416c82ef0902146c2d385950aae1a9c36886270df61b142448ca70f7e338a13bca1704ed1b56189857f0da906e60a088d70371285e0a088d785ca0b642af83fb168e286c2d98c0884ef0b244b081b9059224e422382e502820b7410284810aaa165c28985c317aa1a1c1df847907ee3b920dcc2c91e32340452d81b914aa23645108a510a2e156446b85510a9e09dc13886a70df62944172814109023f0c23c84891a62293469b8d7691af06e478c8d010592296c52a8a491442156452888d90a2e) (ReplayFast.packedGroup 6 0x333e2d1823881b3011c06c4c2f80ae1072609d03507f23a2a52aca55185e304a65dc22701a239c2606c487084529560a88c1293d305440a58c0c934b152452a497993d2269417e897896a70f5c5a94c278ae607746b4471fa03e1c7a60bcc17029e052c6134c17982e054468a4c7198e22fd2611cc2317d132367ab8c81803e01e263ecbf918fa05346464c7b98f205346444c719916053463d4c2398e205346404c139846052c6094c2f829e34425e9c1bd12a92e6e47981bd112d283e01d8a0e973300dc0494b8f81ca04325a1c1b704292cf6277855294cb05e465d4a0f83fa01c24cfc3a3070d20761a183cf07051fde01b80728f97064460847c1877e11ca3dbc01b0f6d136e0c6814683a3136c0e847b7805e0db23dac031005e267a3d5cdbf0502381a3d2c7f70f96077440e43e1836209540f6438f87c20d341c747918cce0e0c009c00d00261b4a3c5c3471d851e1e23e849508e91e1606a903100e9074602c81d08ee31af437f475f856a0cea3a7c2e706711d262ab8f208cf310f46918fbe8c5718ac33c45e780be179a391c089010a08dc391474789ea394a38dc03901c6052c069813b135601ca387c3d519051c2e06e806703261ff2383c08904aa0322335c3cf06860e02323c3a31ec117be0718175027516fe252817b174116f601c85ee8b1706147a1453d8776037429dc4b110b512fe23f870a88671a14335442f89023d1a060cdc30502382205dc759017637740608771086e184c2458e7c818302ec6ee80150f2203043da437f8a32301a060c4370aaa2f4c28c85010f5502ee3db877101f2030405e84a10eb201ac03480bb0eaa122c813875f0f72375c6848d6706fe2cf4700437f891609dc7f287a4858b01a4033813281771d6406080bd094201b4035806907f611fc23a82c50ebe1d542b6876b088238cc6eb8d09085e02ec3a384330e1e0dfc68b874c858b1d64245875480bb0174162843700d2019c2c7813280bb1d64162805d08821d5202ec2c500ba15243ac853b097e1c6a29dc05d058a10dc03480670266283c3d88759018202f403680690f821284667842b1ac912fe25f87b089c7407c62f44bf886e10cc3dc42c5858a3772254c54b0a9205047e182e51f4d0b1602e874d095212243ac8549097e1d1c2c586d90dc21b8c32386a50cb60b1417887491f861c3c0cd84ac858b138c7e184810e9211d413582c489c73a4438744bf8afe376c3aa44a98eb201742b080c1017a161c36b8e3f095216042bf84a1097e1e143c58d310f0d12fe2bf85610b0e1b843528b5d0a921dc4387827705e63f0c3a444a998561d642b085870dc21a9425f8b5d0eaa1b64342805d0a921c3c25482870ea512a62c284a8897f01743a644a980d2019c7f580f91a3d10d60a082e505b110ce2438fb486ff02f4034806700420ad41bf8301028e0404096437f80d601a46174287890e0404732405d8eaa1d6402e85bf1bba15842be87630afe1d1c2448d070882161c36b863b0b760bbc183874904ff09ac142405d8b7e37743ac875508821584036806b1baa01746e98c2b0c26115c36b87530d1e09b61fc843280bb1d646ee85bf1baa15fc3a3857d0ec61d5422085550ac201ac03385870dae18ec347826d086a01745328b990b662e6c5c784e304fe14f2136c53b085e0a1a02ec5611bba1d643aa84410b7e15f43b1857f0e8e2d0c3a785870dae1a3c1bf870700ba10d408484a90ea609b42cb8766895337742df857d0ec6115c680835906ca3572136c4410aaa1b6436b86e10d0a1a9481a84a9007a034c03985cf0b7a09b425f853c9bab15fc3a3857d0ec6341e0ee87248b7f37743ac87550882030405e84a10ee2122c2df806b00da37540348d0704ee385414082b50e8d16fe3ac87550ee2122c06080bd09423774220806b0b7e375c1dc8c2a8b7f15842df87630b021d1c05d83f9085e1d4c0348d0908ae30aa2dfc4e50b7d02ee13b82810176184a6eec75f0ed5376e24587709b9b115c6e14dcb890e3a123e0c7c109161ec26aecd5d0eb536562188dc49aff01ac034854f0a8e0aba6becb8d09ca2ed26bbcfe909d535a613582f10509349e28986ad0d823fb468281bb040a08d2691c6d90d0a40d23dcc0970f4a10e43dc4d058a263a5a3bec5130ef92dde0678b76842316541084d0188fe3f6a17cc57b05720be267fc06320911c5e04187168b8b01842e24cf382f23e2a676c06120c133460bb832698db155c6e64c45894e3f9c7474c3586fa384a1b5c05706d5302622a8736893312642da430d861a0c2c0644bd585c23a225aec19b09512d26043808b08f1036606c809a91ff0bcc47f4a19817228624d5c5ff0ba1266e0b38ff5025925ee1ed83f4860b266c4f6415582aa0bac2ae82dd060a0554175897b0902348c0aa497b847a07144bd48678986219a09fc033027e3a524bdc2390e6732cc10e46c987ba0e32190c48b0561055627c855d0902055421b8b5d06420b7461f86c886430c844b18c6b12f60c842ae8b5d13d6055421b848113561ccc25a84891a8e2464471c2f30b991b261fd8fd30b57057423c4321864215542ae8b5d13d6238c1088efb146d08ae103822a864315745ae89eb02aa12044bd83210b561b225a3c55519a11b2621b8b4705e61b2425a43218aaa0c845a44b5d96ba055421b81011fa52d7633e815589f2))) (q (q (ReplayFast.packedGroup 6 0x2fb2150c39107660ea45f98bf5007a1eec56641b197da06c45f08be501a606245f1807f03222fec05b8be903f602dc5f4824f00c605cc3768bfd1ca618ca0d8c0b717d206c40d9c1fb17d906c605b8be902e6415c06a8bec822b0e9c364410f81ae2f9205bc1b1016e2c4c17b81b2816f02dc0d88be501a6063c5f8810f018601c42eb8639022a07b41f081a917d62f9c3d48bec822b0bdc0d840b78362030c05e80b714f200ec01e8be717e606a40f781ed0b020a8408a8e8a85bf26fc5f841b185be39c40d842df97ca2f840978bfd16263d7416f803b18e62f9a16fc10f0de2034c0b982df00e2002408542df80be043c0b980d30de21bd476c8be304a6062c5f841b1836629e4098828d053206c41a88388836304c45fc8be1036609f45f28bf5085639942fe866903622fec1ea8526836306cc1468291021e030c0c682df0362346a16fc18d17c62fc416f8bea8367043c06181ed07c206cc30a8beb17ea396c5f08bef02562fe42158f43032606345f88be305bf0b7c160885e9e87043c1f080c303da06cc058801d0c2a2fd472d8be100f22fbc0958bf908562f945fd84a507da21fa72dcbeb031e06240c8812117e22f8c16f8bfb17f20b04213885e821f043c5f089a31e9d043e72d810f1e9d396e06181ed003a02c472d8f4e821f3d8c27a8bfd17ea0f5c13e8be5077a043c5f88f431ed3035c5f64f638162030c0f7801d1cb53d3e7a78be49ebb0f5c1e98bf517ee3c661d38e5c8de309f41f08beb049a020406181ed03522f9c00e81f30162396c58986f107ae3c627a7cb1318e63d265f381fd17d93d0e0b9825307ae31242188bfb031a2f8c7ff807f0b8931266768c49010200360068beb070a13848114c739626034c06181a918e640645fa84e117fa0f5c7c48ffd17e5283e5078be69e770f840408bea9e6309f40f646d38da617d62f180050be93c6627a8bf49c9b39c458946cd831e045a087c25901ba2f940bb8f191ca201e43858bf3003a2fec1a081ef08621384366810e83cf0eac6408e4c8223138412a8beb01022fb45fe8061047e406c2f1869d0c1614a406380c30b4e16a45fd84a109462f9419581a0801f060c030828102223bc47778617001e079a088c00900160442416c237044207f44164f2f8656178c3058ef70c9e09f414b82ff1e822f8415f8be30b8a067406f8efe854705dc0bc8be105462fc2131c2410442098a523c2a3022e03c45234f27886218b2791c17b17c93c8616a8bda875f07dc5f64389875e13d47fb83889e3300640568e5a9e2f0e5c2588bf89e0b0afc77fc149028d3b960bc82450bc53b7e040824b1de13a5e74b8ea782462fba74bca79134604d414d828f1d222fd41a88e9587523d5a748c3d717f9392e1a68e4a9d1f2fbc14b8be89d171be47fd4e8980d629e4507807117ce00d40d4803d00661be45f94c8397de0a5c5f04635848e2ff2316c11717c1185679780b5075e00c47354527990639445f942f7852e2fba132c50b0482020410582210c5a185432886350bca149c17b8264937f0a445f7437b81020dea2e3c05914f205cc0bd817902ee05d45fd8bf117c22f8c1ef84b100d2021c07784a11fea16cc236829f1cbe26fa0f2c1e50b8e3b4400085f49d0b07dc0fd8be71dd22c4a73ecbf91ce304ac5f74c0597c629560ba8be493cb2fbc08f812316260e5c5fc49c397ca05d47fa8be2937f1be401949a3823e2fba4ccc4e506820f5c1c2409585d602540b84997819225e61ef85b48e8729543a1497792f2270c178899892db265c4f282f1137d25ae4b5897705fa268a4b5c2f505e625aa42cc97905ea0bcc4b6430590b20c120cec0d303393006600822504423012600cc0104463352732c1770856043a729c3d90bc538e602781049bbf015c0824dd58aba157c00e8f3093bb377c2ad855f13ba10e4220893693bb156c4ee8dd49c6f156c15e8a689c6704a453449dd887a25324ebc55d0abe0da2293c24d0a4d26d67718ced002300441c049b181ea051a42ac2f510a926264c489b105e2275a4c8c9b513220bc44ee4e2187be332c2504d0b85720aa263ec04d00f11e763ce8c7c98ff02140448f6e8e3f1c7c5b84c6f85e6390a1e5c09107951c363868c6e983b3074685814f18fd1cee1e7873a98e3022404382711cdd307e0a78c1e983330646384b1f963e388458d822116413886111822516f5382617182389c07335c1408d6e98bf0bf42e64b9d829a067a16dc089010e0b8c16d4b1f963e2de41138b9c93e300c4017827a828b0b8c0a2821313e1051601981451d2916b617985ad18bd38061b0893680f70c1c184807a9bbf156c2af8ddf125918de06a807284cf18dc1334de18ab6157c33e4ddf979224ea451c847128e06f445147159bbe156c5e489430e2a24ea553c1fb154d377e2af892c9bbb054409c4ddb8aba012c0e781ab039616845b582389bab157c4974d699e4e19aa6b3c25104862b926aec24303c52d7e25c8d0e95af144c5af4a578ab62b5c5658afb15f22c0428584e514ad1ec604b87b09693167c2a18b4889d315cc2744d23812a08f268bc55f05d63dea68acfd11f790a762a984f7036a0a72688c01d1e910a7612c829d03d923760c688dc84ff077413f4d09806200a4011801d05ca27c2683c55f08fe1692313c3f90ada16bc24584390c4d03f6070817701f9) (ReplayFast.packedGroup 6 0x17c00680091de2198c0cc86e702220e120ccc247021e02dc589805f1f36173c27083ae82e72ff42858734827b06d40f7411199063c9a085c0dd03cd03de1238ef0816f2fb405b83bd01e7037464640b78c6a043c5fe83bd13462f845f280b717f60f640bb8bf51eb610c400e804d19da2fcc4cc834117d20e142708199189101065f6824b040a020415180d304fa01ac02f800d001201040fe8bef17ce3cbc0d483cd01e6044403980f717e601640854111879a01ac0068035007a2fcc085c9a70e8e2fdc1e78bf481e70cac2e780f30c960afc17f40f787220e542938bf517f613d47b240f3801a00242e785d50c9618447a0819d1dfe2f8a020c2a304fa2fb4087800d001226fc5f8832b01e601045f7829705320a345f08e890712042a079cbf117d6021c5f18de505821caa020c2a304fa043c00682bf04e20bfc326864f0ba617ec74482a717c1004e1eb8bf9048e043c1cb801317d602040208be91d0a2d4a020cbf9072e3b5c5978bf1052e2f8421581831369004e123810f0026408c7428be880270e5c5a98172801f05ec809400d84622fd40208be3001a0f541e782f717f500365fe8bed04622fd407b8be909ca00345fd800f022204f40798be105be3a141068012801f2ff4104804117c600345fd846f17ee04f407b8be904622fd40798be105be13940078f2517e2142c12b8bea827b08240798be1041a12440798be101ee2fa42768bef04fa13cc5f8823117ea10ac5fc806105be3bc42e9858b0bb22fb40fd813c8bb303dc5f4804117c603cc5f0806105be00b41bd8beb1d063fcc10f83291d6a2fb22c5c1dd06fa01dc72644f381e62f8407b8be9050213b60798be105be037c24885c481ef00345fd80f704aa2fac5fe808105be2fb408780f317c2018412c8bf1030617b433d804117c608c45fa846f0dd62fda07bc04117c603dc017801b0042009c0168a7903da07bc2778862892300345fd804117c6020c17bc46f17ed044601080270012032c3fe400d805a12445f4800d04b23cc42488be9001a09640798be1030a08c45fa843100822f8c16f80df02223bbc0408f2117d5044601682f709c207ba006cbf104622fd406f80f317c204442c585fd0cd217dc2488be9030a10c403082df04123bbc76f800c822312445f48bed021e09f40798be1030a00b40f8811103d912465f68bfd021e03cc5f0818504622fd421882df034f139474280138cce004c1c2404180822ff209ec12b16250106104823117ea0f5c09e8be901e62f840be807f00c20b7c77b8ebd17da3a140d380410bea2c4a17bc23117ea03cc5f080df0042009c00480cb01920f7c1ed8bfb172a2fda09ec02d027a09644df81ec827b08245f8813d04622fd45fe83d701e62f8403f817d01be0b7c2e2413d84622fd45fe83d701e62f840be807f00c20b7c06f827d17da043c1f085e517d617fc160813c84630f740178f58841b05dc5f2419984fa07c2079cbfd17da06645f4802d01e203cc53c8bef052e07c42798b3c83333a140cc41a7821e13941188ee917cd0666017819907ae08320ccc063021e12440cc80ef17c601fc07980f105be00bc77b86391d7a069c5f886ed17c9069e063825717d6069c02082f717e912460778c0485ef29e4276419981e603c40178a79033217645fe8491004e008400481990192032c17b8be901de2f8c16f84e507ae29544f287908bb32fd4276c3a909d9124617b842917d1066617b8be9033210a67428bec833308240cc8beb079a0bdc5f480ef17c60b7c1ee83df17ea2ff45fd84e503020dea104cf6917c906660cc8bf104122fbc14989c2841308241f1802d01420872104c0ef17c601fc16f83cd05ee2fa403180ab0c062ff4778866301be00b45fb821d057e2e2c5fd83e517ea13941a189e5070506660778be302fe0bbc07880df0042009c016800917fa082406580c907ba0f7c1ed8bf517f62fdc2d481990cee1bac2148bea83330f7c5fd80a30c061a6c09d849103322f92104cbfd05ee2fa4017820909ca083674a8bf4841303bc5f1817f05de0bdc5f480f105be00b42148beb034e0b042ec8209041a2fbc10f850b023e2fdc589861506f607e46538be68c2b00bc1e683c28bb3037c3148603027910a610e8ceb042d0bde17b802d03d90b7e214823f005a07b42148bfd04a60b7a214cbe904862fb20f5c27303d639ca1d7d019141d0e260bb80df00063ffc77f8f0e870f2fc40bc8be4854300f41a083d7072613841c186690bb218dc5f641b181a601ca0b9d02317d102de73e8bed1ca202dc5fa8bf306820e4c5f7863517ca035c08f8be102ee10ac7488ced070102de7af80dd190100265f280b717d22fb412180d7016e2fa41508bfb0a4e05cc03f800917c606240c58be117e20e1c14081b085430a840c88be0854306345f1819317e202dc5f482811e1606c630c8bf1016e2fa40d88b131dd22f9c1d7873082e706c458980b717d2018c0b980ab1cce268c5f082a117f6064c0c68bf11e162f8a150c1b116262f9405b8be9070e3ffc0c58bf1054233fa1c3c1b1162605cc08682a1885239f20d8c0b717d2018c0b981b117e2063c0c5819317ca2f845f18fff17f6034c03f82a107122fd4293838717da2fcc12181fb007a3b62293c3d917f90e260d88bf103162f8c03f819317f6063c5f080b717d205cc1ea84310452)) (q (ReplayFast.packedGroup 6 0x125c16182df115202740488a8b1a020d643b942df8abe3edc5e58bd08587157c75d8fb71a02341c7e983fb13522a8423c4289854e257c4a085670abe0b041f689eb17960a2424d815505850a262af89eb17960b0425884af07da0a9c4af85550ece1da47d182df1a2e3aec14488f705ef0c6462042df82aa341c7e983fb179a16aa161c37f12a50b061f68927054e285c4af42bf9d76301a153c503124e0a9c27f8952854f250427d895906fa12e42b8877b0d561adc275884d03ba0be447b42a385ce0cd2150c1f719750a6e289851b117108be04883ef045d0a662ab855913e50a5e263821c841308246008c02851f0ab41578259027907d612c81f4851b12e440b42818ab23f02133ce93050909962cc826b0c35098e6d983931b610956220861284970bcc2d7423182ee067a114c571204213aa106c147031a11ca104c08d1802334c1138ce883db0234111877683d30d4473541e7924607961b0891c83c721a40f1835b10d5078e1b088688153089c1118d6a8147113434986950cbe183c1c080a90146067a0e1c2f105fa27420dac3d1094a123a0d9c3990b7e3bcc0d841ab81c616f20d3c0830e75067602f86728333170c29984cc82e7143c32482c282230b9c683410f92d225d207bc57d0aee141205bc0b701ee2d9c0fc8d3e81ef07f40fb8b62816f34e45b081fb1a6902960c9837080ef144c3a44075875a13d47ec406d85c20cda020c5490aa20ab2009c2e905c2051a006c4991f41002e21e8d4c8013064c250400781ae03da002c18b02cd0006000863517d9000e15e8591025d0006000800317ee3a440b9400387a62ff2000c00900022fa400189bf016e2c4c7578f488007001c5f0820d001200045f48005000e2f8400980cb016e2c4c02f8ed9000600ec2e28be704fa0032002c08100fe2fac7908be2800310a400980cb17da002c19482670852004c06580b7162601c402080010009002e2148009000e2f84005820d00090106003820d17c100165f68429000e2f8400980cb016a02dc589805f0bc63bc476c82290b9e185c002807703c60e441be84e1071a2fd2005c00717c2004c06580b71626020403f80a517d62f8c5958ec680132fb400480b71626002c0fe81fb00da2f9c0d48be88017004c06580b71626001c5f08bf10306002c82b8be88017002405b8b13001600ec5f3800d8352004c05981ec8017001c5f08bf1030602dc589805f0026032c76c800917e2001c5f0801301660204000800b17d600345f381ab00da01042e78ed100ea2d145f4407585020782036c013016602dc58981fb03da2fa2020c013019602dc0388b12801b00240038be117e202dc58981fd001a2fa41408728801b3cec004cbf100822fa4004807f17c6020c5fb808117d629e48118bef09de160414684710aa5002613e800717c2060c00980cb016e2c4c02f85e31de2182c2fb800717c2060c00980cb016e2c4c02f800d00122f945f68ed3065633cc5f18f05033901060038be117e2060c00980cb016e2c4c0d99056800f003400481171d1e01045fa807517da090c05b8b1303f601045fa800d0012045c74b80130196279400340419d4e003400481171d2e09f400980cb016a02dc5898a7917ca04d45f6829705260a6c1478be917e23c540fd824302f213840f24013833201045fa81b5034e2fdc5fe804117ea0f74004806d021e0e1c8008beb0a16004c5f4811117da090c05b8b1303f618740e1410f834e2fdc041810f00822fd40cc81b589c21b22087c11117da004c5f48243016e2c4c0fd810f00be1b4a0ccc0410331069e0208172822301045fa8bfd07a634dc5fb4041801a002408880a900823a5c08b4111801a00240d3827d0c5a083408841a780262fa403a80b716262fb40fd82430222043c003839517e60e5c5fc8b2d17ce171c5f2411180262fa403a8bed048602dc58981fb021e00340048041022e09f40f2407589ca2ff2020cbfd0082138405b8b1317da004c5f48be1048607ec087800916a60f5c0d38397002a0dec2188bf917d62fec25883df094240041b8404197da004c5f48243016e2c4c0fd810f00be2ff427283d70eca1b4a009c11104aa2fac5fe8bed021e02dc5898041072201d45f38bef07520ee41d98bf517f22fcc150801283330ea45fa41739a6e2fd203ac03b03fa01d42eb863904c501060208f0117e90106020817313522fda0b9c11104aa2fac5fe804107ae09645f88bed021e02dc589805f02e609945f3417383523ff2020c0b716262fcc1ca8173022209545f58bed00822cbc4168be6808302dc589811104aa2fac12c8bf100822f920b9c11117fa0f5c12a8beb010209645f8823f17da043c05b8b1309c207a40cc8bf713522fcc01e8341072a05cc7c9419997fa2fac04080b71626142c1a1817310de0e545f98ffd17ce08dc110883882e713841eb810f016e2c4c02f81fd17ce2fbc7fe8bf3072a0a841c18bf90cc6048c778818317c104460358bed021e02dc589805f001229e47738bf7010605cc5fa8111079e0d0c0fe8be717de2ff480c8ed7168a0a5c1468299048e13842778bf117c2154c0c18ef10cc60e0c3738391072e0e545fd8bf917e63c5c2c8904682e701ac00483dd019200ac27a8f02822301ac004811117f60f7c38380c902e62faa088cbed17fa3c8c1238343079e020c08780b71626) (ReplayFast.packedGroup 6 0x1d3a0b5c47f1f9d059e0b58b6f02cd005612a873b002a184c15c876b0e821d6c615845708b61d642b2827f0ea5095639287550e8e1d640118017002a184c3a081cf057201ac033876b04aa1104371865b065a1d243df432d8e9a02ec02e87a306591d26035806703fa07dc5cb474787da30aa39dc73b0ec51d062808c2a8e7713f461546138c2630aa39acec5091d1cb6082812e84ff146413f46139e660052205c51916bd005600a8753185601a403380c188ae04ca00ac0150ed603043ac8c2b08b60b12060c75507f2111c30986d90d0a1e8420540bf818233ea00ac06b00d200541d78d7f1bf21cd446f40bd88be30aa00ac74d017e02f42818735064a1cec27d801505ea1e6a00ac01500d61e547f7872c8e77140c3ba45798af2164a39ace59086e140c034806709fe116409680f90e761cd4607473ba00e1d043c74735881e1a2435880150f2e1df43c947319b2635bc2728d9a8e5714545e8472983fa2e5a38fc5670ad21de238dcd830b22362a386c48708491bd637a870c8e1f142c6f6470783ce0d6c49846f5983a05440a58c0a8de702b403c41d18c620742378c2211861176e6aa8cf50bb6313a34dc04b0d3601e4059901903523c72376c2e305ad1a6e280869a8dcf03fc21046df8aa61b5e201840100650186030806519dd1b4e02581ce8d37012c2f440ed81da1e9a337c7a71bbe137a268c57b0572284c26884fb101113462bd82b9100a023c401859308be20042b8837d09fe1f14403869b073b0d7c25c86890d6219bc35e84d1073a07e4275408f857215ec047469b9006117c4008ca9100918ce02881ce830716542cc89c882ff16f44d5807082fb05fc0be81770306344a0bfc63302ea05fc663463394ca32e230cc6330c321ffa34acbd310c119ee42881bd115919e62da80dd077a216a33bc945087a24e2038c03901a601c2219c8d111b2145c528439b887639dc219839a8ce70c641b8466783d213da327c2eb0fd9099e133832e8c9b18ec613464b8aae2b5a324c855135916e62dc86a509122d7231bcd971bde07dc6e1463583f6078a314d023046d00be017801f02090966314860e8083010412c83ae8c6718643f846298bee123a30cc6190c522032316ce751bbd18a617e87f28c3b0bd417988e68c373394485461985e60bc43fd46179c7e4032147c54f051d18564d88e87028d180e2ac88428b5b066c2d645fd928e1f9c0cd89128bf7087411b45f992d625b22fac1371f8d03c607886cc8bdf083423c40ff81fe040c019449182ea12422f5c43b13f117660ba871a836700f40d9422b8ada33220e8c517045506be0d781d08b8f03343fb45c5884e1c3a2dec14b0bdd16ae23f8fb88b53036c7cb413f85ca04fa2c5c5191e211606173823c8a4f0e8c7aa44c780aa3a62248c0cf1739123e0be8b8e8853088c5cc43c7831640021d7c54916290dfe0c385a90bd50cd612c81f285ff12e421e82fe85130d142fc427f86c2111c68a42298512252c13f895f045225042208567195e161a114c3af045224d41e38953066a09fc4af836106fd0ebe1e3851912a508a61e38953066a09fc4af89410ace08a449385870db21ab42aa877b0a3214cc35342298452245c144894b03360ebc3f543c78512252c1148917085224d40cd87eb090e0404247892712820cd427c8959078e1b7c33783fb181a0d644e6448f88ae3f2a214c4290452245c144894b03361fac13f895f0aaa10142488489090220948268bcb05d63aec3534429866a1b641e384f912b10f1e13f8ea312bd0dfe660858c86f73cd44e6427f84fe10a2194c48b188909fe1bd89350ab60ca43f5848f04fe0dec49a83c706b60dfc235448f8902391c75d43298512252c13f8229122e066c25686a10d0a0ca21e3c35b0512252c11489170b3614d45e583c708120efc34286a1094e12b4244819b169e1faa1bdc229122e0a244a58f290fd6066c13f8503124e12b4354865b065e0bbc7468bc306f50e262458388854f15d41be84b903ba13aa13fc9410512252c21f842884ef15cc13f42298452258413b895309fe257c144894b0a02249c2258c1b1be908a613b89530512252c27c895909fe2ccc4af88f7109a15940ee85890dbe1b5c35e863b0d1e0a9c493844b091e16ec4a0848906fa08a2247c2ef060e09fc48342a7854e09de13b8335891e250213bc5570512252c19a895f1282131c4b0848b04ee3a0445444c792820cd44af85270a32131a293cdb917950cd627d89590a4e0aec2818bd5124e2f0c19a452789f625645e58503066a249a279c48b18bd09de13b84ed85de1d3a263c2890ac6252a13bc27712c1126615d903885ff0bfc81a4491926a25042b382891296111c73f448f8512252c220843f12be10a6281892687df12e43bd43af87f60a1a1d6c2e91de90e260cd871e870f30447b5841e87070ba419e42c1897213a2144c387086e0a24160878112b20fb4493845d08aa257c4a0893513a63b02160c3830582257a1c3c47d051212d21c1cbc307da0dec493437f87f225021bdc4ff09f6254c4ac83358aae12e428c8e610ef50ca6760894085ff336c26642df89061bca161c55f1fc50b06160893509060a2437942c185820d6c1b08927054f14044a94289851224d41f6892706b60a9c4af84950583258433c894085130b0425884af054e257c2aa82890fd6))))) (q (q (q (ReplayFast.packedGroup 6 0x21a61ae898290c70d741ad8a2090bf26244b982f305ea259a42cc3951ab1133e2ab84ce90ab3b8423a484d86be3812278c4f10a1120b626e850483f307e45ac430386062c62412cc1916b20e5460b8001104a053463c482599120e546454815966a07dc59b480186be3bf23f0ce9509ed1bd626184de83f31bd40fc83c885970b2c40047298e522f7c8298b848e5336dc3948d7486df015c1b74769911221dc3b4889086a31b241a88e948e1f0c2c26444f189e207ec3f044f19bb21c3c6f8424f9bd637a41ca8ba284930924128824f1bc50d46278835090272e0c5c3850b16f1203e01c803700011c466d387111b69068606981a0901b22141be888e90133d94814480190023832403c1bd012d201635b868284f711f413d4803840e231a400cbb9072a384a3ffc5590da21ac41af84cd0a6e11aa1cdc35b07351ff66628b728ff70d6c1be839a804b15fc01247f787f61f041a384788fe707f43ad45698ad208a233fcce31496152401245698ad214542aa867f0db23a7c2c445698ad208a20ccc5890db21b6c35681988fe32dac5c644e9897a147c27447eb98fe348c06444438fd61124221892c8fd7247c21e891c8fc32edc5de850b173d1f16409881506fa203a2facb5d0bea054a2e4c5c9125a110449745698a2a15a23e0c3fb12de12fa2b4c56918b51efe65981f2890f121c826478583f61e123ddc1fb1bcd10a641f81bd1135029e22380a6853f033421440f1853e03c2150c24305411ee62cb8fae8333155c0cc475b80be3b620d3c065034d067606a819c831f063c52340778b2e01da0dac17b03691d4e06b8ee485b7144c5a5414585b6051212ac54904a90ffe3a983c3018a3f7c3ad4315862e0c541ff45c9888e17223c2c2430f091ec617a883c8f5321644bb47a3893e16aa1e4cc2313d2307c686437f87b20dfa14dc29b0792278a269c53709a51e8622b8d008ed71dac11a479b8a8e00923cbc7531fa51e5629a84088acf16642cb88b08acb159c2b2893e855715fc15a82aa8f27159c496479180a201540b8478f94963e123c3c50d09121f023bec0b31f2d0cce19985a48ef3145411447758a3a22723b5cf0d04711da677e88828ecf0d6c28e846a8c4f3f9431380f9020e04b23b1c47d0b490736018801f03990b0e2cc82c28eb712fc1f187528eb304c409987558092339a3a9c3fb08fe1d462f780e908f11d360588edc86330c6c18c87408177157c05d4749825e0a4c09a4747803e0f0a3a0c3e907e2032214bc257052d0c4618c80c8861f0c3c18880c88e4b12840c684788ce70fcc0644633846a18cc11c4649985e107a24dc4b70d4d07a61ee81e887cf19cc1f3422f8a3a08ba1f3c45b09360f9a198c5951c850bc62ca859714a50b0e2cb89bc838714642ce4103801624aa006c00d12e200340e1899c801b1924178885512fd002e00587251d4a003205ec5571a1d00360058103058600343968923017a24843f0890d0aae01740cd859d0cb60cc4420825d11390036392800b08b2040c2bb84830ea20032161c7250016040c68b82e305860724491890d0aae01743f0892116da0bbc746410380161c94047800b0e4a15dc2af84591a023f4c3da810306d91cee2af8dca8e4b1c94494472d9a2e06e2006c49b00191c9639281c98a320722392c05d03ce247a006c2fb0019126e24d84b48e3f081c6824709875a107a357c3590e19199e13a82ae853327c40f442558a9a1544333400b801624720f3c567184101ae0de861f04ba38ea005c00b00d6248c14c805d0a32170c357868703ce13ec12a41e783ce416236fc3f91ae5005600a86de8daf005436b46e7802a1b9a263c015098d03fe00a80fe878f00541e3400d802a0032309c0151dcd14be00a8e8a899300544cb4145802a0512255c0151f750c3600a830c827f005409f4303802a0c0a13ac01504e909e600a82788847005480043ff802a4022064c01501910f9e00a83e68067005401943ad802a0ffa0e4c5151409002e0e4800a85ff1ae427442c58d821ae2005c92912460a6402e85190b861a1c005891e84ff12546ad427b892a1e1c50d8476839315dc012406b853201ac491867d06c2146402e85c308d61a1c2978c07039109565008f2d13f501ae4918519092a1e0403541d19f0211da0e4ca031e5a27fa053c36104fe14b429784ab014d06fe18483ac8183087412b85b6817b146c28988ba812f41740e886b480d724a448e892503ce248c17f891e80d3027c384804f0845019e4fb8361140d01762cb8228804b12542da4017902e336c6a64015802a005c15d80170c26017405e8592802f005c39240219c26370c2728e16802f30ac1f6802108fe025c00b8015056a1dac67b871f0b0e008e36c8d290451005e01082c508ae120400b402180d2019c03580c100d60fb4012802309fa1404264801500ba0ad42af802100461e0c13d80bb87f6154a00bc06900ce008400b9042812f1ee43d8406b80d60ee403480670042005c396406b8ed60fb405d81c90e82025c035812904aa005417481bf02e101ae00a82e900d616920e4c01700461cec0e4406b80d6019c00b80231f1a29cc56781f915891d0600a82e900d6019c00b80230b4a3e3455e8a6903f22b2239dc01505ce005c0118f8d0b491b8e64a8b3903f23242309c45d05890cb6057809a84ab005401181691e7e) (q (ReplayFast.packedGroup 6 0x11bc6e040958bae18e42e885dd0ba636bc1238b8d00be26cc6b78f39044e0f140a682611b8234840ca8ba508de0f646e240599b5e091c06e8b8d00be036c61b803700fa35040658ac9133e36fc1eb80591b860e5c0d885cf0ba2175c3a985e30bba18e46dd817b02ea05dc6e28d2119be02546b78f39044e06544d98260812b03bc06e80b1015a1eb407882a50a5e11b472f4059933e36fc1eb8daf048e03745c6805f01b630dc03e8d4101960ec404a85e50bba06bc02c84dd06da073410f8b77192e10644fd41af80fa2e3401b89b30eb502566a080db186e36bc06e80b3159205ec0bc817502ee37146dd8d2119be12c42378ff50e9a119c23682a51ece04741898f85012a2d0c0d781ed0a1226cc41c4a078aee40a47b985b6940b05e42f14a018b2a389a4ffc0d31e6d1dd63ba8efa93f713741b44973884e25ca4fcc57f0ad108ae2458d03045525ce1c985c50cca1a5c22746c78aae25ca31fcd9b1be2089c62b44e3909e2f4c45542858ade0a1431f86c68497138c125427f8a3e144c13f490d921a0a8a13bc2fd04ed05ce17e817293eb09c437649f38aae248a286c5150a1927be58d8b2103ee2c724f5c4ff0a02190c494490d8e9e0af247fc8ff121900ce0e381c5006527a67748e5109bd0a865048a0d0a3e282a121c06501060f3c77841e1834607dc150824303c1237e0d182a103ee3572214c42912251abe0808d17099612dc114859703321abc5e84219837208623c8c8df10811c4e4f48485196e0b9482687910e2527a60dc8cb693cb05046c085451cdd278e0fb8dea93a716a42614299853239aa4e8c4b909d50c7605980b10639272627f800a802317cc32f843107aa004456648539ba607dc6d145b18b62214a1a9c3531abd27166328da3044e37f24e1c3351d1926fe6298b23072a31424dacca516760e5465149af9eca16d24cec99d1b21259e6df83d51b89200e40c88bb1006259c621483b9076231a3b3ca4d0ecd269e76089da9077233c3b888bc8ecf21c443d888510760fe43b3422f84ba08ba3cec8b30f3a0e4c60c49a3a04607bc059876a85af408c4e582d680b7016c26f44c38986071426f477186b627ba287c48b0ccd0e3e7b2838f07160d3c23942c5858a143a380c4bd0f71199e2b68d310ee232b22f5c3fb0abe38a445a44ab8bd61c02025c04b0242199a02dc05b095521562a8885492e71564498494f8aae333246fc1bd113914de235853701791e7e245856d1fe217323bfc5951a91102e3cf840c87df155c205437b86ba0dec1f7453587f210ec3bf43218b2a0c82266c5350999185e1fc89728a6b14d430b86b2912725345e489368f270d844da472791be2962325c64b0451185e3458d4e8427084c6844605857a04d22fac49d0f0116264d78b028ac700c465e452b8a36224a13fcfed0c2e1aaa081c7790206190c13f893d128e01742b1427f8ad209fc3bc81e70a5509fe08186430b3209fc178452b8ef22d1c0818643004a28e213fc1030c8609fc481440d86c21032228c0910e4d040e08185190ad21e4c18982290b2e30841b8856482071e5c32189a70a322d1c3f7891b03320d641ae8103134614ac2c4847f07f634040b586d90dc2114421b80f90c0a1a942fa894e8f2708a45e587930a32192c5e88359137b10dc68047938a32192c61083610f25269e28c8b47134e0662296c4e10a0906662aa81990a5a14ac68749b78b32133a053c94f014e24e24dac35d13e9249e25c89268fef11fc3fb47c188fe1f02339c0870ce513ce2b684f286ff094c1bf42ab86120aaa194c56d065126be1ca8afc935b0c243a747978f2e2ccc2b446af886e1aba4d5ca7315c207f456249a786c224e23cbc7970c86255c28c8bc3134732ac61044a191ba12824d0cef90db21654636499d96fa0e546c9499993e20d4a045c087011611da2c3c2e91b011126224835b0b0d190e27c864284eb0d9c1b184110afe157413a84d70aa51e5e3bc8b4688ab11543cb499781fe05aa3bec5950b2e29022c3c5550efa1b642c3852b16a91df6342877c8c871de402e85651841031e063864292a717044a98b80851f153414747978f2e3f4c680834707fd26461748ece931303ac337497f9d721bd2180c301163125de180874e92eb365c5dc81fd1bdd25ce2448e9c90ab26c442a400d821e00341be87a892e3168c11e496d80ba2f424b5c18d01911e566c78dbb03ee379a3bec7950d4d08763be821c92d314040aa49618a3225824b3c091118d258628e88348e47021439485070e450c4618d831092bf3b6c66749598fa6024441d49538b822e4c0fb8ba89297397c7be49418d4e18f4613493589fa0fd2493c57303ba35dc30f491d836e030248bc30b06e1099e1358266920f02cc12b876a91ef07dc1424893837a133a17fc4bb1a4e0bfa205c3610815218604888ce901b1f4c449883b10c221c440682070122310a473c0c304290eb61d68c0891bf26dc50647878f0e34c246cc75107863b0c0628fdf08e923462b6856b146922ee50a8a2506fa27da033c86300cd22e62ab8eea9167305c63d800083eb07d42db48b18b32165c4e241d383a616da454c6b70dd1223e24485aa910734c428f8d270df521be2ab8b5e909b381c42687c490d722cc658485996d221646ab48039452200c4d743578a92151c1ab410f9322043c17e89691341) (ReplayFast.packedGroup 6 0x59e6e0802f192e2e3401c803707b6059c1fa839100e6173c32f89a91b8636f42e28d371b7d059e1ed8b8d1c8a370c0178c97007236f41cc80730b9e197c2e282311b7d03ee6b782271b5d03161fa848306d102561a387208127337c04a80930137337c017899f026236fc29e8d94812b00bc64b80e102a200fc07d8cd080e336fc1ed8037159202540388b8d077614f41fa8dc5018a30dc023809b015e1cba038c09507b600bc64b803701a601c42ea861102ce05240a88c3703031d1c04c416787b600dc0b383b907e9059e25184b1033e05ec6e2407181a600bc64b803900de01c403986cf068e11c41db89b2812b00bc64b8d2101c6052c0ba8059012a2e34069802f192e00e4690817502960f6c01b819f09460fd41c880730ba604ea04acd2107b600bc01b83bb0a7a0fd46e284b3012a30dc0238167013104ce0178c970296038c6e181331e3e2e340aec14f1b7904ee0178c9701c605d4300813a829f0d1c02683b50e4104ce0178c9701a616fc0d58dc51b7a191c6df83970bb104167258dbe81cf035c79540c58946350403e83d500ca00bc64b803702f6033c0a88f37033e08fc30786130bee062466f8431064d02560178c970946038c0c0814f1a82124402cc60d0bfe04ea027c5c50cc23c7a021c427086202546e1402f81ce36fc1ee81051cd6039c6df8059009e010c062834f1fc200ba082c3ed018903a601e81b081cf01646de8043006e3dc461b80f1006e010c7b88c3706ea013c6e180c5094603a466f842b01ce259c6a08105023311bc690410584b21242074c04f1b8601646de839302322e342e385cf0cbe17146e2846f0701039e021804f1b8601646de8393018a128c2158f6d0cca1a5c081844e80b3013c6e18043018a128c01b899f1b7e01942d48c3700fa01646e083cf01ce04cc5c685c7019a09842e785d5084e10ac3088dc519be0f7c0c88d4110d6124469080871fbe0324187823f140a36ea073c99f1b7e013c6e1839701c901664cf8dbf009e370c7288b8d072e013c7288b8d008616a461b899f1b7e015c6e185c70b9e17542f986110d2e0164202810501ce03a466f8d210856123a02cc04f1b860314251844d084e371423782a51a41013e02c804f02ba3c6c6de415d82ba30dc0788059009e39720aec03700863dc202cc04f008601646de84190c5901660628d41096237140938b8d01a636fc1ca803d00e601642e7404f88b60312021cac9018a010c61b8037009e0cb2072ce511719010e0728d2102ba35040d98b8d008636f40628485039a370c20c83b1032907360668149094600dc4cf8dbf072e171c2e885d50bba18440cf85bf02f237146dd83df078e36a414f8dae81cb35040d98b8d008636f402b80c50946124430785d30bee171c1c880e51b860e5c6df8e5509f20a22072c0c5083212c41b58dc5023a0d1466f8dbf01ca2b320d9c0431b7a04ce01b8127076a04640994195a09a0da20adcdc7048e36ba021c043019e3502021c0c502b6337c0218149094635040bb8bab032a36ba0adc1cd02b6337c0d985090703348406284a30732171c2ea8611054b12446a041b382b6337c0a48d41078a370408c8b8d036611bc6e2415b82b610ac6df80c5078a3704118c3ed1cb9056e118866502b636fc1e28d371b8108c60a480c5094618441188d4082b70d041c9838107ae371a062c15b029203141c882a5186e0ef45c68daf032a1b921b6c5c911250a96293815b86da056c0178d5e839b04746e1415b839a30dc1b6815b054a073461b852796ca2b247a942a581ce38e20e6c52701e236f20adcdc1018a0e4401b8cdf07720ea41de8dc31b7e2e34215815b039a0a920adc5271b7a00f40628391078a30dc0ad8d411a421cd40d8452787660312152cf71186d03162938037018a049c152836d005e047466f8f571b7e1b3c48f843110b63712293c5270bae058c0b28f468baf0a946de8c37006e0f146658cb30c263702293c0c506da1182062cdc306da19f42f18dc50b0a370c1528dbd006e3504252897309f636fc1c5838d0b26007c062857b00f232c2152c03700ae149c6df85d71b8618e46e28427054918e62eb836d1b8619f42f1ce591efe06443ac45d786da1184297c4ff06d105360a68504854b247c1cb82a48a4f0db402b8f4a826731f4099450982322e321b6c36d1b7a14246e0803702023dc41e28c368a1300dc1ed83f51b9a26f41b6c3b3006e149c6df84191b86106c02b8ac9199632cc42d86131b8a370421385a516de30dc13082a580f22e32130c397039b35a42e341af933e36fa0cac21f0446089c6d487131add053626e89b281df05447648cd0812b048466f4037806e371a049c3c51b790166008811d19bd00de06e8b8d01b630dc01b80cb00b2024c3678073012636fc1eb80951b8a36bc12380dd171a017c06d8c3700fa350406585cf01de178c0ba8d208127024c6e180591b7a036c61b83a7029902566a0817b01b630dc06e8b8d07b236bc0498dc300b236f402f8ba50ba60ee404a86cf029b3974078c3c51b8102562e38b8c812701646de8daf048e03745c6805f01b630dc01b807d1a82032c1cc81b10b9e024c6e283d902f6178a049c0cb01ba036c61b8d4100b236f45c68037073206c404a85d10bba36bc05980ef1a42053414f80931b52087c7d640ef80b236f406d8c37078a))) (q (ReplayFast.packedGroup 6 0x22e27c90230802357c20181a508fa1574258847701163edc5ec8178811711f427c83fb0962022c27f854d13d21004201864314b6256c28081a5013a05d464e805b00ae137a02dc05b06b222ac63589290ee6026a0bac4f90c8613fc6a383fb086e07542808a5b03762cbc756875f18d624a43b3883b0da21bbc310868b03fe09740ba41a5834a06ae27f8968834b259424a83eb0cfd067e505837d147d06661be894282c30fb4494407f80fe0f441ec8e3080ff38bc1e98e3480fb01f4041807f18c634cc76d89c102c23d420cac46b10050626494879d01350606114851f12c505e680c81ef13a608da0bac9a713a905ce25e8515058a139a0b6cb9f1bb207f46bc41678ad615c4521415d8982137a0adcdf11b3607f45de409b9032206c04d839a829f04ec0a582d111ce051a0a5c1f90232306209dc7d30136254a099c7bb176104664ad888506fa21c2082c76910d903ee5cd883c81e319ec4ab40e989c62af2073c545059e1692072c14109023edc254854512f210d40b6831481c712ac73d40cd83362e242c682ef0b721b82051c1dd001d026e40d837d10210256366813081272ef40fd8df080e735f45de402f897a147c0174071915232b202cc4fb1385013e42281bd1141010e1ac8198806f1214081402f8a2e081c135817280230b5458c400f9a82028c0bd804f1b8200bc64b800f1b7a01140ad8011006e0e441dd83a7171a36fc06980730ba6090a01bc05902b6013c6e0800f1b7a00bc64b8045014605ec1e28c37006e36fc04a82430cc6174c1ad80730cd6010c5c64037806e2b247ab801f1eaa02645b782dc80b3016406b8dae80b30164008807119be048400884b302b600bc64b800f1b7a01140278dc101460f440bd848901062e3402f8ef10ba601cc23986cf08023d5a038c0590946056c0178c97001e36f4022804f1b82028c1e8817b010600dc07080fd078a3b8c0a48c37086236fc32b8f5680b300440ad802f192e003c6de8045009e370405183d102f6020c0388093186e026c02c8b8d00be3bc42e980730d9e0f741c684fb08c1026e06987f08127003c6de804f01e101c6017816a80b300440278dc116d630dc09080928023013c6e08083001e36f405183d102f6056c6e180e9171a00bc64b8407094a026c34980590722004422640599b86026c349802f192e013c6e080a3001e36f40388d2101060f440bd815b01d22e3420384a5006e2b2406680e3089a0e4c6df83c500b1038e244804f1592109c7fa8dbf07ba3d5c1c6834f098a1e3a04dc04f1b82020c0078dbd01460f440bd815b01d22e3401b8ac90cbe1a642e281b51b7e0f1400880599eaa016461b407181c6052c78f82330b79010e02180a280230eac1dd8dbf084e370a007c00f1ca22e34069805f01ce013c6e080a307a205ec041899f1b7e00441be815b13fe3bdc245869d0a52371a008c15b009e37041a18e51171a034c02f80a307a205ec04182430bca17b433186750d3e0e141e084930a3e371a007c0e51b8603ec690808700220624038804f1b82028c1e8802f192e00dc02f803901a601cc2e7865f0cba003c11f80c907ba371c6df8343103a14841e04011814600bc64b8cdf01362e3401c80d300e6173c00881ae813703946e183b10136247a07dc0e51b86028c0178c9701c617642de8b8d0c0217dc0908cdf159a06ba072c0e7014605ec0178c97094a039401c81b11de62e82073c02f192e05240a885a9186d028e0278dc101460f4c6e340cd805e04c2051cdc7020a36ec0bc804f1b82020c0178c9704a6039c6de8119186e00fc06780a301ca017c09d40a381ce36f40518dc31b8a0e4407d8b8d072e033207dc119186e00bc64b80cf01ce36f40828dbb04a605e46e2804f1b82020c3238dbf00ca17942ee8ee901f62dda08cc0e71b7a371401b8ac902660e441ef88b7023216a2099c1051b76094c0bc804f1b82020c0178c9702662e3402f803901a604ee75881b08267039c6de8dc5006e2b241ef88b70b520ed408cc2eb1cae0fd2073c1051b76094c0bc80a31b86013c6e08083005e325c1ac840701d22e3407380651b7e0f1461b81190e5e1c341d5878c82330e445b540e7809e370404180a31b8604146dd817904a603a45c680e7019e3d1461b40e7809e3704041817904a603a45c68f9b0c160f1461b872f0292039c6d740e980be0e640698eb101d10416051802f026a371c6e28193006e0f7c211804f1b8236a4285802f192e00dc5648daf077a3ba46b781a5172230dc02c83f4819b3d846df40a39b8a0ee401b853a812b033c06987f1186d01c60908b8c80b31cbc05780d8809f35040278f1900e1013e0178059186e0464023804f014636f41d280948147033402c8c370232011c01b8098809f016461b8119008e00dc04c81051b8a370c6df8119005e325c0518d2101c60524027815c823304146e283bf171a059c0698d40820b041400f8ec2820b1e2c6de8059186e00dc04c80cd829235040178c971b86028c69080e31e3e17c409d40a380b230dc01b83db014605240c040a388de37141ed8dc31a820f0c252802f192e0cfc1a3834d1b7a36fc2038393084e028a02ccd41019a371408c8d41005e325c0a880e302ea04ec2f88059026503361df80cd005e325c6e180cf02f60544252819f029e183c6de86630b8a0412066cb8d019a) (q (ReplayFast.packedGroup 6 0x10c5d7414f8292040a0a1c4e511bd04d6789823c826308d410e823c820f21943e9819b111503be6f58e0706563562076c2130371025625c852a81172a3c2d2404d884a0134384406d82ee03ba027c04f127900be15d802f09fe01b449e8845056e23bc72c8945012a22840458228812b0b9c114851f05fd01b628184ff005e01b4420884903f20dec0a1406d80da165428184ff005e15e415b81f90286122c04a81cb026203b425c8135087e041c0ee88971736146c26741358a562272083cdd71aea3d94382879081db23cc49181dd06fa10fc6e98f651bad025624582e70452143c441892280db140c27f802f0af2396415b892b11f6255c1be81dd124e03b4456402f8af201b401789330b26152415b814e80db15e403684ff12a101b62bc806d056e23d472c895d0a32155c0a1879f09e60b84482406d8af224fa017c579127e00bc2bc8e59056e23d44ae81f902863f9417782fd00da2412017c02f0af2025449981070a0613fc49289510a6a08a2083c579005e24fa04ac0f9012900be07c8095020e079c2bc8e59056e00bc09a887c805f0cf40f38107056e15e4098800f03ba0b84173885d105e00bc43c413583ba003c098c3350675041e08381e71cb22514098814310a20fe428184ff1256255c15388051a9d04c608380f91cb2079c2bc82b707061fbc09a81311fea07a44284107820e07e663b816683d307740b38eb70e5e0cd41e44107820e140c27f891f127a0d7c49e85950a3221ba083c14308720fe407c80b90916181c083813083cf164c07c85610af20adc28184ff11de23d441e88eb11e60df404a88ed07f210ec1af839d0811025627f85930a92140c21087b7083e168c15b8095066d07362ab8848806f073401b81d5938e040a01bc1cd006e10f40f481d50a32079a0eac1cd006e10f40f481d5143e14540f3403783f207342b481ff045214543ab84431842159401b83e683ff08a45a6867683f30734019877c83d300cc46241d5800207362e481cd0202040a0e6c4371fa506d6371881503fa07ec64741b3a0e21a220d8c43f064106be75983c2834b150c12a419986b63bf20bcc54702f106561f180a0807f140c4e44039807200fa01dc03b0fe50626044872282f31504147417585d61faa0b9c51d0795059e22e82f9096a21ac1de8f5b0eb2006c5d3414f89060b7c3248f5b10d5052e51e899281db0a8c19a800e813708a407689210286253428a809b089224ba04dc0231292026c0a1894d0d5e040a0a1c02309f62522076c02309fa252205cc51f045101fe17789f48047008c0a180b911e208a425e80ed128e1dec35586b700fe211a076c4ff004502e601184ff045212f40118947017224bc40b86b30d1603b40a1c503124103b64978ca9127502e60478023929a155401189fc813713e44a3408b8c3e3fa4274407f854e24ea03ec591174501c631d86aa808b218440d403f807e0114592403388fa00ca02dc94f0db1015e3da87bc80a70f8475782348067125425a84950f020fb422e80258a0a00062ae876309fe000424a873d0f3600941f583f313d209ec2dd8ff5059a062c1868aa11a3d000627f864309f2256c280800100660664494403389fe13e4321895b02ce00cc2ae847d00a6015c7db8c6b02ce08a428a8a5b12c6060448c8c6f1211015e635816714b6351c114896300e2250a029c4ff09f2190c4ad855d08fa39b43c181670452060451d8172806713fc3218a5b09f2256c2808a0b13ee0a8425e85150ab222a4273400193d6190c27f84f912b6066423e81a50aba014c32184ff0002069428084f912b600cc23e838f013a2394048845509fe190c44a855d0ec60b844f6825d18950006114847d034a157400080539f6e1152000c4f90c8613fc4ad8167097a147c27386bd0dfe1ae4360847d0002351c3c3403382ce20a4408882b103632b435c86850d823b042868819077e223c333400189f2190c27f895b0a0206941fd800101362042000c05b09fe13e4321895b000214042a684df1ca200cc20083fb193a014c02b88671abe154423e855d0a9207a420181a50ec6052c23683eb029e01f47c08673059a096a03ec4f90c8613fc4ad85010aa211f42ae854903d2016c2a6840107f6000464e84df00a6394401987630806219c02b81a5029611b40a784b5086e351c1ac83f714b6050c0ca40338a9a10041fd8c9d09be014c02b88670aa211f4280855d0a9207a420184f909fe069432187631f6e193c0a58147018617ea000c3fb034a157423e80ed00023d4466140018c86069427f8501125213742008d5f0aa215742a481e907f6100c27c895b011602e4043846d00663ba404d8175000222ac0488c5d18c2139461d400182f201f403f81890002327c64d8b3f03f625620c4c8ab008a02446258c3d164e30a40bd819c82eb05d40bc8c671aca054465a417986b622ea0bacdd11c56139471240b988fa12c423b408b89ba154423e85010aba15240f483fb09f2190c27f895b034a12d42368ee91252209404d405b8aa211f4280855d0a9207a41fd84010806153427c864309fe256c0d283f307d6022c25a849708da1ebc05c8175013a016c26e866f0311016e2a684df08020fec64e805709f2069420183eb07e611f404584b5092e1ebc05c8175013a190c27f89e914b6256c280805a82eb00cc31485a909bd) (ReplayFast.packedGroup 6 0x24240c085ac8177084451b86d901431de435340158046137426c81c5038e140427c80010aba0b8c05d8c7104e2005405080df052a0514364835681bf000401182e3017609c463881c7038a028428086d71dd206ac27f8ccb01bd02860ca84a10141037e7bf8d0708f626ec4f340bb89fe008c097856909f2256c0e281ab05c6268c042c2bd02d2003a013c49f1aa1008e4b280850232310427f864312c6000427f864309f2256c01184ff0c86140405d8027125102ee32184ff1285009e27f84f90c86256c21f848b0332129c35086a30cda27341ac84c309be04ec2608026810b04bc27f86430a02000417780850176037c415881f103604c621f832881bf000409784ff0a02190c1778085026213e44ad80df0336008a098c9df13da1b7419489da81bf000409784ff0a02190c1778085017613e44ad832f0046250c32c86a5087e12b205dc9cf14062044506891f03361c0a042c4ff0c861404494814d02320c4c2bf80df014604c41ff84f909fe190c4ad864f12860df42d1814d0a02037c051838b023202ec0b180870109058e1b382750e1102160428c188177053426b81190afe037c13980ba826315748268131046a104c0db414d81be028c261802681bf140408c80010c8613fc27c80df0cfa118443389cb029a18b426b89e90e910536280816316d61ca208cc4ff020f04bc15e800109f214043df81891ca20624321850109fe13e40a6810705d6121c06f41078a02000432184ff09f206240a6812f020e3aac08c8d58831313e426181f109fe04bc15e8643001e256c0b4c84f03ba23e20b1c0010a02130c11b823d05c61cca04cc01d013204d20a5cb6b0b0104be28089650aba0b9c2d2816902960b9c2ae800119963dfc08884ff08c213e44b285a50e9e241c0b1897703fe0b542c1847b0a9a30444f482c5025d052e0a5818909fe24320c4c307061614042ae8e6d022225940b1816992be05a20b1cb191d9a25fa0afcd170025052e4d68028827728a46358d2881eb1b640f440d9857a0962014c4ff02760bdc000857f0026140433e84f90296057c0b1802902ba036480c8ea9055602d46af80f481b3052c00082f70026140433e84f902c60364014c0291e9a07bc0c441638a02058c00c86f282c7052c06e815c82bf153c4f485010afe000427c89af02be13740b188410aba1544009867d05ee04f446d828b1881058e2bf82cb051616da0afc14b0a9e057c06cc0d902b9057e009801900563d3464e415d85ee15fc264414b8636310209dc0010026140423040f5800214041fa80130a02000427f846109f2157405980d909b213747d68ee901ea04ec2db831d029636044588d470cfa11844d7874901f20b3c0b183f702ba388c63283c51c59057633e82811175052e00982c50e9104ee0098501000213fc23081b9058a16dc189860481eb004c280800109fe19f42ae85690aca03d41388d5b0626154c2368de481eb2f2c15f40d98166004c280800109fe19f423084f910ce190c0f782171a8e037c07a80d90a0e233c47088c7117a165c3b840f58cfa118439440df908221ec44281190735028e1b1815c8027140405185eb09f21b2461f8013059a1bd4013cd25132d004e27c86c909fe0d9c1b18643004e004c76a84f90d9220b432180011252256c455809b12860df421f89c4804f256c41680290112009c04280ad0f321ce43a287b304c2393c1be85c1163d004e20b904d0146157426b84110aa6106427f836306ce004c61f827504f20bb415e847902be27a44cd40a38afa004c28086c90afe15a42bb85490002351c61f847f08f216ac7fa84890b661efc15e895b0146003c0a580df02320df40ee897c81bf2bc45768cf90f560954158409f83fa37aa009c3fb05ba0b4426b836509f213fc41686431d561cec1b3809f06c600042ae847f0f821e0c07a8d5f13d23494599847f12b617bc2d587a3005a037c24e85b30026086c10980c90276032c406895b036a254c05b819f02a227bc4078197185a07f4388419792b6052c1248c6903b2065c0d340f586c61f0423f80bb12f203d4722820c85bb1cec168855d08361e0c1b1841b082a2362168c73b0aba11fc1fd816b0f061d441aa83fe859f015445a42cd87fa3cf2118c44504621ffa162c55d1311020604089fe8077020401d42b781020dfa0cec0810339001e0408006854f02043ad42a581023b2a151c0810bcd0a860408b50853f0204612428f810217b2055c08101550a260408ef084f734bc696839516b5098650c81ee84b3028c4ad42559326263c21f897c83cb0d740f2425388b200ba052c0a50f01090e42d902884671644007423186be14cc2cd84cc80fb01f45d64225846208941138ad484632ae41118aba83db1ddc0f682251b0508be2a687e0843b04d436940138afe15f40f88339005a004a109c20d005a07c410d825a8147263c051888483f3245c2fa80c8814f0f7c4b540918b2a08ba041c7ed012222aa040c2290102029c7d586c30db607a2040c083010207e436c86c104261d9411484bd0a2a1442109c4f90eb907fe23280a083f3029c0f4c0370b1905be0b784671ab5070e2ab81c283cf117401740a78eda13fc04180811a3208a2021c9a10086053c3f786af0086029c28d858506da3afa021c0430a3625b2021c09b029e11043f2809b0996112c005851b0b92)))) (q (q (ReplayFast.packedGroup 6 0x87c3c240d380ca0fb47bf8006810301940698d5f006213f404081f081a7034c03283ed000e0f7c2cf85430e49034e03283ed07e2001c1ef89350102034c29f85a103ea276400e8031035237546af823514da29c476a83c514b9034e2af806507da0fc400383df0a7e16842ad808101a6016c49a81f513b200740d482351daa051445540d3810202ae03283ed000e0f7c1c884890a8a16847bf84a10012063419c8091155a2a8c4ee85d915ee2a4409481068123156c048408180ca0fb41f880070a7e13f45a480ab0186064c2db8080815705747bf408180ca0fb400383df0b3e150c0f780311abe1c9203ac3a900cb001c2ad803f00ca02041cc80750c8e3c0409d8acb006e07ec427407580ea0206032803f0aba156c2af89d714da00dc431406580ca02045394065800e01d403280811ec22bf2040c00709622c5a032c0070ab6157c040806515c102062af855d0ab600fc431805b000e01d404083e50b3e150c72e84b10e4901d601f855d0abe0da405580070ab601962588460800f15742af806501d200fc003807506d202ae2c48399072e2be2040c55d0abe0da457e8f010c6a2b3a03ac3dd01d2167c2a18e6b069a11ca012cde11589001e074855d0abe0da40c480e9023601940038119004a00fc5548395156615742ad855f0a0a078c27a8aa6804b00fc1ca855d0ab6157c431802502f6034c1f984a300be01d4583824707b204a401d8081152a2b0c0a481511e1a2a1a03ac55d0ab600fc2af8863007a02ac1ec83d1161601d431a8ad2815705ec0ce80ab048e0904569812315b102ae0bd84a300be053c040402582f6034c251843700be156c56f8ae507b2049c0558611029a00940ef84e1056d049e5728d67049a2b1c56a812389ea408a08cc0e9162d001e2ad855f08c2001c08c83d11a6e2bea08ccaaf000e0fac580817b15ba03542ae8247007604645604007955e05ec56e805f15f20f5458080070bee048c54d843102520c9c549411b81d20624032811b153e049c0918b0c824f03a401f80650aba157c1cc816082372b8c2ae855b023607ec2828ad109ea058c582411b956e05dc5718b11048e035401f89d715fe00f41ca82a7160a0f4c72e8b0881d30ee41f689dd161a0ea458183d501d22bdc0c38ae1048a019406a839100be2c3c27e82b7032a139401e8acf0546408c09389aa81d30ea41f683910312019402f811b13ba2c345708b03161e0f6406a8247032e2a74218818501d23db20cbc59f0a860a4c7fa84748237046c0cac3b315f9062657a8aab03120fb41dc8af3094a026a0c4cadb00ca15742af803f06d22ba41ca8aef1e0218d4007417588761c520b1c55d0abe00fc1ca816186d22bfa032c59f0ab6157c0328a73023612d433e411b8ab6157c1f6836c80cb29d408d8a61030a01941c883a7076229bc536843107aa3db43328e67064e38cc52f406594c2156c2af846102c229bc218806482c3157c2ad855d06d229b4033803f086e0dd40f48789073d019653783d500ca299c2ae855b0abe0fb41b48a6314da05ec1a08a77000e198c2968384823729a453a859f0ab6157c091811b14e6298c25a8a5f094a1c544978427080e19f453783a314d905360bd81a0824f15742d081a9024d05161128a8114fa088453f413b94ce0e6456e41278c66072a08cc5631cd5041e2a285a10ab62b9c57a88dd012103a6334828e812b15742ad81cb01d102462b4830480ff049c5b5874280bb06f4048403f807e13ec492803f09fe08a402e8515020e147c04a856b13e613b4198405d8452017442086b900fe041c27488ea80bb00fc27f89230aae0174666407f820e15ac04a803f09fe248c4f984b9027608a428987b902320cc4102807e827702e4083411991fe0cc2083c1071255025601f84ff00ba248c42080951139041e4e4803e80b312e417e826b0ad6077413b82850c7a190413286bd085a13aa01fc929007e155402e877503d100fe01f8015124500fe49481e90db2132c2aa805d03921a9a005c92f00160e445ff8a11007e260c43a805b1442005c02c84fb143a26bc0ee837d016b08cc6e9400b80b62884281800a807f287c497805b144213ec15c8503002e26bc50e803f14220df45788bff0d8e145477682b080b7017402d80b5017715a400a8028816b07a436c80b50aaa041c05a8033002e046404d8447017504663cb8033002e24bc48780370199041e694882281771e5c04d87e7019a244a05ac569016a005405d40df85861a9a05ac1e90dc21a940198037016a0c6c6a88489094e026a05ac0bb05d608ec17b801701be05d405a84c880b7016c0f440df81760bac11d8bc705ee005c76682eb1446132205dc555006607a436c81b90052126c021c56700860b0a00bc5770afe15a406f80170176250c4aa82290a6a058206fc001002d02ee2bb89f9126d005e4fc80bb0aee24dc2bb89430afa256c06f801712a9037e28087fb1251005e25c8016817715dc1b640858aa226c44f8896e80971ddc0f686f1188d008e095804a802b13fc00a8023178e041a011c023006e08a45e5872a8047259400a8001025e13e427f8023010a15fc28089af1162256c04d87ed125208a448c894303360df421f85151562075a042c95b165e021200ac015000204bc27f81ab09f202ec4ad80df12c502ee2aa80ba81bf15ac04d87ed1232) (q (ReplayFast.packedGroup 6 0x7c4280801703a600cc0b482030cfa11846d64085857a026203dc05f042600dc67e851900f608440088123038a071c0e48599128101ee01b851900be084c25c89b7038d017e1b8805f09fa0c24183857d0f020f7c0a680bd0afa0dc402f830703a613ec27c82290422072c03d80a5122e13f4184878100661c2c09d80cb023602140a288d6819700fc23f846506d2019c2308161102502f602f84fb0021017e27c805f09f61e0401984fd10b6036c1b88077006e0f7c2be82291a3a06ec11b812917b6069202fc05f09f6075205bcd7b1866088c6c3408982be37da02fc4fd00be0dc43c08033011202ae659870a811313ec10881cb06e200fc2be8123136613bc27a80eb133a0d240c480f30259017e27d821109fa0dc415e812305220a4c14582f7039615f43c084e10066169c42d870b019602dc0448b7b1ada33546c6805f04a205dc38b81451b1102260e584fb09fa084415e827d06e20a4c148878105ee1c2c044803310b6036c1458313007e00dc0f4857d017a0d643db8d110156135410a80ff0d661d243388145086e105c20883a10bde05240918193036a09744dc8208817b00fc05e835d16fd02f601f80bd06ba336205ec03f0d960d746b84089807e0da40f58cd91b0a35c45bf86cb1a7901de73482e300ee08d403b805305de00440dd8229002a03342cb808905c62792044c03718d6162c044892e813305a400740778452165c03b803f002a00dc06684bb06ba02f2044c90f16da037a03bc4fd0426005467e803704ae02241028077062e1d0203bc2290a260604380405385c60492008c74f002202bc173874b07d60fcc3b58099060500460c6807719960b9c097874b0a0a00441b88b3303f20c1c07b85f500a6036c0a684f7052e08e2008c74f00ee04bc28282e700221dac42d8f5512f604d407e8300826b0f84750847b0a9210041174011822204bc03b806706d20b9c06d82390b0204d40088f95116605ba021c2e7025e010c0a5407784520fa41f8821d031a01da10ec2e70e960c3419c407785ce0fc43b5820509fa04bc01b80770302084a0d8c1b1007d054e04d801519fa08a42cb80370a261b4435884bb02a61dec01f41538452005467e80370a26345c2cb859d0c12115c7e98d0101f21fdc09b815302dd086e0e781c90332026c0e3856d0916238a0ebc0cd002a075a01bc03712a9063601b818c82d300dc0b44217806e1a5206cc03701b1020e01b8082808b00dc0224181806e0602109c03712b5084601b84e2841b00dc3934203806e28ea0ffc037117507d601b8e0080cf00dc03341ed806e22c20f5c03710c5060e01b818283d300dc21941df806e28aa0ecc03714b5075e01b8d4683ab00dc3b741cf806e250a0e4c0371231071e01b8908838b00dc47c41b7806e24da0d3c037130d068601b88c6833f00dc469419d806e28b20ccc03712c5065e01b880a832b00dc4674193806e22aa0b7c0370fd9048e01b884e820700dc43d40df806e2062066c037179d02ee171816f00e9028601b800106c22552011c69b0045016e138808a80872dac10e40378c8600dc0f486d900860bc42aa80a0806f00dc04d81d500b500de05d805b01be00dc2b487970086345c0668912804f0c4401380c8819b010c2bf80cd0fcd037e0918103094606e40f486d90086155425b80de824700a42b440438086040c07ac2eb0245010e26584b701ea010c2aa819304221a9a021c0f50066064c2658043129d064e3628102816b0e442bb837d087e26bc05a419189fe29120c7c43b007d025604a81ce831b05243278122831310541b74187996607ba0c2c8ad10a223ec48d806b12b905d61ad803e82e30d6c434416386ba00fa0b0cd9f072e36820afcd9f044e31720aec0ab0f7905460af8968800f001c4cc414f800e0d4202bc00700ad05360038298828b001c1a9413d800e04f209dc0070b0d04a6003891c824f001c4a54125800e1d8a091c0071b01046e0038332815f001c0574119800e131a083c0070c2903f600381ea81e7001c0c740eb800e0a72074c0071685034e00380ea81a3001c3c140ab800e1be2053c0071cd902560038e5e8123001c2d2408b800e154a043c59507dd02061ae83ed007d01e61af803e80eb001c7db406586c2134c2064063837a080a01ec5570a32070c72480bd1cc6172c29c88f6804b194434e828f053e018c141400986d2078c6f94007800e0ef40328007024a00f401f8009086e3d6c08f8b6b006a01d455d8a7d004a2a645468aa501a2128c0ba815101f901d62d08065000e04945b5859f02e200f411e855d0ab6040c2714065807e0024003806515de0e4c7288ae880cb03cc0034009800e03741de8ee9000e167c2ae85a116d601e411e804900ea04ac0048ac51512019455a40758b4208f42cf855d157a022c5428aab00cb05c46ee4009800e04ac004403d9bb6001a004c125152d001e29f80090b6e151401e85a100120b6403283ed000e020429f8f7f03220ce41598091015629aa004c00700ca0fb45a483f107be00f42cf855d0a7e16842ad855f0a86064c00483190e1e108c02d84791abe00c415e8633012900f6003846f00ca00f4003818d0a7e0f7c1f883ed078e16dc7bf403d800e0634043806500ea020427e83910ab6157c1d983f1014e096c069805b05ee0c2c52b8e37057a00f404a8adb001e) (ReplayFast.packedGroup 6 0x5e1ad8dce801b001c27f8005001213ec728810b077a3ba47ad801d0016003401781f1002e00a4465803f1ca226340ee826304ba10a41ad8d70805315644ca88d5149e27842ca82f50ca5005e2518e51000a002427d810b077a3ba47ad801d001600bc0f8803f06be24fc7ad8049077a2dac728806f002e146482c86b50c46244403188ae802f01bc0ee800f040236c464c8c3b023e226c12f8ce100da3512006c02f1eb600740f883bd007e003400b893f1222009c2228a2f131601ac4644027942222fc0358980802f0ef401f883110e6220443f851b0461004e1af86f6801b3ba4085893f009e368c6d284e51ae9002e0f88b6b007e13fc03784370b22048422c845d0016003c006893f0e6207740fb8981131a0d7c6f4400d801e0034398837d13c5003627f8007001a26540c88a1d149e04c407182ef06762782006c00d1186289c4c2892f037a380c098400d99520d7c0d9400b83e200fc27f8007001e002c0068891111a21dc4008888801b00fc1be81e31c15002e49f883110e6220431f835f09ca382a004c21f000a13fc00384fb077a3d6c7748b6b0086007400c801b006a01244b8862900ea0dcc009804d1ca2042c006831f01ba002442d8ccb1966002a006c03f021e003442f86250bf100265b5800909462dac3ca811f096a136c0be8c15002e30e45d58d42802f02c40f28d9d03ee37ca004c1e3001238746ce8dc91c32050c62c40139eb6006c1de845d0b2211640858e51001e005c03f84db028e030c0094017863e00fc30c884d0161004e06e8ccb0017184c0e840058af613ec1de8f5b000a3ba45b5801d057225c411b86290b2601d40908b191a150016024804709fe072c2bd827d000e13ec1de810b05f20ae42c98437024205e400280c3047e01047bf805b002603c40058c7505520cec81184290096226417985da8017001c078812102f2010402d80c31efe00fc023801b03960bbc12b804b0016292c04d83bf002e04c4466401781e2005c46a850f1195005e289867b1bf6229a009c71b1b26324c66b8d3b1b320f5407084310541002e0a3807f0fb61fa409c87d904fe1f5a002c2b90af6164c09082f9008e006400e81cb03de342c15783af0e1609c4074804b000a07044c88c7710a9001602480470316001403f87d4800f017c003801709fe12da003c0130016001c01382e501c9002e00b8013007200a400b84ff006601ec047800a80f70264014801700f6023c44f407b811a01ec12e8807045102660148017011e210a03dc029002e017c03d808f1201017e00b8039002500a600b8013005200e6175842e8053005c281803f0066023427f807b01361114118855900be240c05288a512a216643748dff0d1e0bbc5eb86171279005e00b8007007200a40f481ed002e001c01c802900be084c04bc037097208442674039831a004a00bc01300661cb400b803900f5023604681c9002600cc00881b9037e001a046c01301ea140c27f801300be00cc01382f700f62ccc04c809d0852072c10c829b12263fb435586b50d7e18c447e889b0452081c38f80971af208b4148808d0152202427280b6813b3104013409980be245203dc2c90025009e00980330372001a009c09d015600fc03d80070132009c02f80330426141415e8013002e0bec0f980d9135e118433e8c34813b02b4055803f013a01ec02f803309fe270c04d88f312a2077405a893c815b02ac01f835d0c9502ae03d80270132017c280850303d2072c109803704220af425c8abf099d0276052809d007e140c09140a5824613fc424409d8066026c04e837b1089027602f884a813301ec6dc800680f7009c620831300f62ccc176809080f7009c014807b0a06021611480a5006d01ee2d1802700520bdc2bf805f006600fc03d81cb0a0a164436a81d3188216d44bc8463013a04f404280ad01560262042c03307e901ee02f8027005215fc74d850480ef0da401f82b9001e09ec0398859049e26d40fd817e804f017c013854b0afe15dc00380770426004437689d90109009e2db8027000e25e403d831705f6032403a82e3002a017c06d85b51c1208f423182d30ac6049a058c7f90f9a0774410403980ee16da013c01500be08a42cb8027042600dc289850500721e840fa886e80730d6443740278a0600cc4bc8719004e036c01380b10a0602ec114808f002a0da415c805f135e00fc17b827d01ba093c4df80bd1abe030480c8ecd16621e9c0078a3309e2051c4da874300721782060c9bf049e08dc4ce8bdb03c2003a05ec0310ac6030411b40a79ab216446b140278afe25e417b8026814b084468e407b802a0b8c11d400780f6140c03d8e8d00f6001c0178033063a090a003c0a700f613fc0e5805f1386164474680cb0aee001c01f80a5006603ac079831d18ee0e0c04e8679017a041c23c40bd93660fdc05e40f38066090c03d40eb88b201ea065c0331995001e2bb8007035d02f6025882f107220cc16d8834814f029c281807a814f00cc052807b048632cc06d8ccf014e281a052c07b0aee074c060820f0932281a04cc9b3009620c4419883706f620d203dc05f006601ec28087bf013201ec00a8501007e004c00b81d300be084c01980a506b605a41018dab09ba35aa052c0170426040c0d381dd135e07fc230867d1ba5026602f821300f6005400981bb10ce))) (q (q (ReplayFast.packedGroup 6 0x4241800d02ce13fc3db84531fa60fec3de8b750696004c00083fb0b1e021c0454033805e244472088ee802f24b400b8033009a00bc497890f071223b2026c007127100ce0198939002e23b4017890f125a01342ab8843002224cc0358059113e014c480404d809a000200bc02f000224b448780170c06001c27f887d10ea0be4281892f0082066c3bf851310f1005e000801705f224ba00bc02f000224b40068041121e066c2bd82b9000e13fc27d859300ba2d74354865b1e0e0cbc177805f04e22d04156902302421bb400b864b1181017e017890f1272092c480405d800e122c49c405b808609b2022c1150089006e00d801f028e0e2c4598c19007e2d62022cd931b2200fc5be40398ad615b449f402f8002140c00084ff0002016c01c836903ce026c15d8007005e24b449c848b1c42383a017c00109f6001c02d803906d2079c04d802f086e0174022403b8ada00ea02ec00105762bac01784370a3214da02dc03903ca1c1a026c4ff1261011649e895112ae234401dc48b00c500e61298000805b07cc0f880c3005a045a01bc03700722f040248e1e8073011c01f8bc4806f386c5df804b1c31009e2978000802f2da4000803f0072029a004c0090001004627d8000801b140c000400b89fe000600b80110392009c00080070332003401b800b08fe0fec03481d7039e026c03781b0806f1404013400d801a009e066801700160fec0138287004e0fb402d80370aae16542ce86090016009c01d816f0136020c0ac80f908ae3f4a00ac519002900ee00881c880532ee4706803f1c25009e01b816301390046008800b02220212008c4f9002100560b1886e802711fc2f740118022001c00a80010016004c2808029011a332c7bf8fdf097d004e003800b002a000410980270a0200ec051838b1fa6048c009812b056a1efc4a98043039d004e005816b06b211fc1fd80690426388402280831506314c10680650025011670a8c550086011201dc00b002a13740b5401580160444003821303d207640058111012d004e0cf848b0329002e00381990b2a002c63581d70dde06dc34581cf01363cb41fc80370a0202a2005c229036e001c000807b0016019c0e783f9081600da005c0070392002c00a8099000e004a00ac09b18d6075c0b7819b0149002e0db81c9002a31ac00381d7033201740e382f300c2001c0058199000200ec244804c80bb001c005819300c2000401b809902de1b44317805e802b072400380150132004e0c18c6b03ae071c0cc801305e6064c6ff8122802b31ac0eb801700ba026c003819902de064c2ca86a70336005202ec0a1002e31ac0d080df015a24bc0818007033a000401b8c6b00b902b60eb8007033a1654353865503363c1c0814071a0b201c4524405d8342243c02e80de801b140400640ab9c0a00fc703409d8c9600da046c47f01a101fe3de841c80c7010c609403b8016064c0cc81d700c2170c34386d10d621ba43228001007600dc0318485013a071c11481df16ae0b1c1df808c809b075c0c985cd0a6201fc114403b800200dc02681c900ce084401d404d809a0bcc04e81c6815306dc0eb867d011102960cc809b039e0db43bf409981320276242801705ca050404e855108ea11e4761801f1e1102760a086908133005c0dc408d826e11da033c3ed00cd02260ba846a80cf022404681e70002004401b82110326146c03384d50d661a040b9816e811b12141748090811303e438e408788fe039c23c407f806e12ec2898cfd1172321c10b407b80160842037c16f0106066c53d406d808208aa032c51d0332020c2ca873e80c7000401b8017010601840eb83ed02c61cfa030c59500660662026c017009a064c0b780070002066401b8595038618c402fc45102450136026859500b7001c0cc404d802e064c0b7809b0336075c35380158caa005201fc395007d012e1cb803e80930e6401f4047872600fa021c37d007d010621f803e807714640324039874e053a01ac4d1032d00a627f8150804f001c0d5401981aa00ea00bc0070017002c009c199038e004c67e80370b2a075c11484bb0da21ac400b80af08aa205c0db4017802633f40cc85950022075c35386fb03920bcc04d85af039d004e0058001002631ac0eb80110435004e00080110136071c0cc81c902a205bc0cd8012802b3c1c09140138496073a006c00702a9002e0088015006e08a467e85130b2e1b4435881c905c604940a98b29036d00267288005001213ec08583bd1eb63ba400e8019003e002c00683fb0dcd00367288005001213ec08583bd1dd23d6c00e800b005e07c401a8b6b007e13fc0068017004e004c31b811f00521c6c0308d531bfa36dc6268cf1034603ec067837906ee076c0bb8109054900a60178029114e097437b835f13c100a6487825d1185004e01f84ff0876004c4874027805e0df401388530876243c12e889e804f0df465f8b9b1b0d005e01f801706fa009c21d882f03c60222013c1e31c45005e446883710ee0d7c21d86f6801b13ec006884b09fe210c4408007010e221a006c4ff000a002427d8e5102160ef47748f5b003a002c017800d121e009c009c8c3143a06f412e87931b09003600384ff000a002427d8e5102160ef47748f5b003a002c01781f116d600fc0068017007207740148013114d00e60b88b9b1b41) (ReplayFast.packedGroup 6 0xa32002c3f9031e0222000c00d001e11fc0058007000200141fd841d1c422dd42d54005801e3f4a000c00f00160184007847f0016271c00080750022002400b80310056007c1fe83ad1fc20d640ae8269096e010400987e9000a02643f380710fb900060038009001a014c23f800109463f4c7108091097e332c550400180ca004400680970d92026c03d800100360062000c07b090612d421287370f963944000401b802e0ecc005805680331d5401b4003802202e44a880b91096006428c85570ade02e42ca801b05ea1d843748a010b9a38f471f863b048e035c1ec817b0512009400785f70a4a000c68e81f71cf20a0c137810c803702e404640198172004447a400396e239ec025809a8003000c000401781460002007c081000100260528001800e00840268011001600840378053004e00840378001022a003c0298045002e0064004874d00b2078c7078de91c220f640bd80bc80130084037800907e9006600b802100de000402981e31765005e0078001004201bc02280171366408c08a801900120fd406d874d046e2eec07888a30916013a004c02100de000408a800f00a610dc1ed8027008a00244d9815b204605b400b8019176a2edc03e850b0dd618ac1054019807e027a00bcbb303fa37a2004c02100de00040078053004e01141ef83cd022a078c42881051766383c6f48e0b1c22148c00c8043091a21fa000c0010011003e005801b001200842b180a1204a008c03780531fae0e2c007811d00b2007400b80b0803b0084004806f0142007404a401b804201bc00484cb0052006c00ec5e9134a00bc0e5807505c611a40d6401b8042014c26585630052154400480a1204a008c037838b001e04740e581bb003a014400d807505c60b5c7d884690e8601dc68e88268037014401084cb0012158c0509025004601bc0298fd70716003c08e8113037600b400b801b1a3a1f440398826805b0074010806f030d00a600484cb0ac600840509025004601bc0298fd7071602540288029001e04740898017003600d4016802f814e00bc1fa402d81de012403c87c4805302841388126802f01440e582eb1909003e00480210ac602848128023166204b400481790142046403683ae801300840378011001200840168121009a014c005800f0076120405a81cb1365003e007800900423fd408e8121000e3ec404b80b7176234ac650817f1aa9003e00388510012008402680530242005c04d884500ce189a004c011004201bc004800f00fe001c0058033039a21442ca80470072258402a802903c61a9c6c886fb114603ec0568e7b108900a6003872d012e02dc364802880ab002c03580208073002c0a4821f1a2e02d41b481e3176604b40b28038808f003c00580f5039500e62ef8c50806701fc007800900161efc019856300164094003807f1966332c1c5808f008e03b409f8055025900ce03f80090f7e26ca007c02100a6002c03f80110126003c02e805f000e018c0108437013601a401c80a900f2103c341868d1c7e1a3c32d805b00661f9202dc021086e39ec245805b011902a63f38087071224f2034c95d128a255c0ee857300863fac40289d080bf01a404d88ef0fba020c0cd800702ae23ea02ec017000e214404d884500ce3f92007c093002201fc010843701f202a4007803b002e20f402f809b108a022c1c4805c80bf1f243d287cf0f9a15d4021807900be304a01dc00f004210dc00380ab00d223cc03c88f5013623bc01d88fa8157077449f809b12ba02341c487e8815307cc0f880b3003a2f72049c06f004101fe0268020805302ac5d84021801a008403f80110d92002c00483eb07e600a406284b480ff12bc05d4047801e04cc03980ae8053011c0144073801e024c03984e51a95008600480210152002c008807f0a921b240238027199634443db847f0c923dfc6b084728043004400680090d9200a403f80a1018202a43df8cb3004e332c010847f070e023c05f88568183236c59789748097122423e84b4809338146f4832b1aad011e0238bb50092382a023c04700962eca032c0650c36021204cc013013102f61238018800b040400987c280030014000407780ee000203ec07d000100be01780c68177059c0004003805e000a05bc02f0b6102d61b98000806b00bc01a40b1805e17f2057c02f0f5102b601784288153396400040a7805e0c8a052c2b90001028e2c78000814315ec000409d805e243a04cc02f0fbd025e017831e811f00bc192408d805e2452045c02f107d021e0178912810b00bc48d4083805e23a2040c591000101fe2c9800080f7114c000406f88be0002036c0010352015459782610af6034a035c05306d1005e00b87c680d3005c3fa4067805e1ec441f4065805e18745184063802e1f8a030c47f07f601fc7e9405f89160176003885080b3000421b8591014e1ff401f8d5680a71164000404d88ba0002009c001005e004c00384ff123625144ab804d0136066c047847f09f6214447d818512ba15d40ee80751216186c133404d8002001c27f8957090613ec28c808100830004017800712ba13fc4ab891b05f223ec428818520b201d4355864d1215004e000800d0b2a004400984ff008224fc00a893c8083000427f809b0082122c2ca822900da129c28f86a1129e2542009c00108a6004c1fd8fe08027)) (q (ReplayFast.packedGroup 2 0x21140c786de8007003400080030016001c49889570b2a24f43bc8004800700040038003001a24e403c864a8007002400084cb0006003c2ca800d0022004c17a8cdd0ade1bf435d82c1126601e401e401391ea165400a400f800e0214005800f00220232007c001010e022c04e80b90012020c16086b90d5a) (ReplayFast.packedGroup 0 0x2001c005800d0006210c42488510b2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24641 : (runProg 6 (evenMask 217) (s24641,get4 s24641 0) p24641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24641 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4979,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5688,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6903,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3445,(R Z7727 u88 88),Z3445,Z3445⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5159 u84 84) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1358,(R Z6058 u88 88),Z1358,Z1358⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7069 u80 80),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3677⟩,⟨⟨(R u76 Z479 76),(R (R Z5330 u26 26) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1580,(R Z6626 u119 119),Z1580,Z1580⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7268,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3885⟩,⟨⟨(R u7 Z720 7),(R Z5464 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,Z6799,Z1787,Z1787⟩,⟨(R u121 Z3059 121),(R Z7511 u119 119),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4400⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5042,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,Z5777,Z1077,Z1077⟩,⟨Z2186,(R Z6934 u80 80),Z2186,Z2186⟩,⟨Z3512,Z7783,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1381,Z6245,Z1381,Z1381⟩,⟨(R Z2452 u107 107),(R Z7128 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3759⟩,⟨⟨(R u76 Z581 76),(R (R Z5356 u26 26) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1602,(R Z6720 u88 88),Z1602,Z1602⟩,⟨Z2838,(R Z7322 u28 28),Z2838,Z2838⟩,(R Z4122 u84 84)⟩,⟨⟨(R Z783 u12 12),(R Z5512 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6823,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u126 Z3206 126),Z7542,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4566⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R (R Z5813 u107 107) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2248,(R Z6972 u28 28),Z2248,Z2248⟩,Z3577⟩,⟨⟨(R u71 Z329 71),Z5271,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1461,Z6370,Z1461,Z1461⟩,⟨(R u121 Z2541 121),(R Z7188 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3803⟩,⟨⟨(R u109 Z635 109),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u1 Z1663 1),Z6744,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2951 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4218 u107 107)⟩,⟨⟨Z887,Z5579,Z887,Z887⟩,⟨(R Z1897 u45 45),Z6849,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3319,(R Z7591 u28 28),Z3319,Z3319⟩,Z4730⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5113 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1203,Z5962,Z1203,Z1203⟩,⟨(R Z2289 u107 107),(R Z7015 u119 119),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3644⟩,⟨⟨(R u1 Z389 1),(R Z5308 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1530 126),(R Z6518 u88 88),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2613,Z7219,Z2613,Z2613⟩,Z3863⟩,⟨⟨Z687,(R (R (R Z5414 u26 26) u90 90) u117 117),Z687,Z687⟩,⟨(R u38 Z1729 38),(R Z6779 u80 80),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z3018,(R (R Z7467 u80 80) u119 119),Z3018,Z3018⟩,(R (R Z4293 u26 26) u90 90)⟩,⟨⟨Z938,Z5638,Z938,Z938⟩,⟨(R u71 Z2016 71),Z6884,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3378,(R Z7646 u28 28),Z3378,Z3378⟩,(R (R Z4940 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4986,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1044,Z5700,Z1044,Z1044⟩,⟨(R Z2157 u46 46),Z6913,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3458,(R Z7737 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5173 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1366 u28 28),Z6086,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2401,(R Z7074 u80 80),Z2401,Z2401⟩,Z3712⟩,⟨⟨Z509,(R (R Z5338 u26 26) u90 90),Z509,Z509⟩,⟨Z1586,Z6662,Z1586,Z1586⟩,⟨Z2731,Z7287,Z2731,Z2731⟩,Z3918⟩,⟨⟨(R u71 Z742 71),Z5472,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1814,Z6806,Z1814,Z1814⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7516 u88 88),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5052 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1089,(R Z5784 u117 117),Z1089,Z1089⟩,⟨Z2196,(R Z6939 u80 80),Z2196,Z2196⟩,⟨Z3522,(R Z7814 u119 119),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1388,(R (R Z6306 u80 80) u88 88),Z1388,Z1388⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7136 u28 28) u119 119),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3764⟩,⟨⟨(R u76 Z588 76),(R (R Z5361 u26 26) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1606,Z6725,Z1606,Z1606⟩,⟨(R Z2850 u56 56),(R Z7349 u88 88),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4131 u84 84)⟩,⟨⟨(R u65 Z840 65),Z5520,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z6832 u88 88),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z3231,(R Z7568 u28 28),Z3231,Z3231⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),Z5841,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2256,(R Z6984 u88 88),Z2256,Z2256⟩,Z3594⟩,⟨⟨(R u71 Z333 71),(R Z5278 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1472 u30 30),(R Z6410 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2556 u117 117),(R Z7194 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3823⟩,⟨⟨Z652,(R (R Z5398 u26 26) u90 90),Z652,Z652⟩,⟨(R u65 Z1694 65),Z6750,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2956 121),(R Z7419 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4258 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5586,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R u38 Z1949 38) u46 46),Z6856,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨Z3333,Z7597,Z3333,Z3333⟩,(R (R Z4912 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5128 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1235,(R Z5990 u28 28),Z1235,Z1235⟩,⟨(R u109 Z2328 109),(R Z7026 u119 119),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3651⟩,⟨⟨(R u65 Z418 65),(R (R Z5314 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1542 126),(R Z6538 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2635 u52 52),(R Z7227 u88 88),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3873⟩,⟨⟨(R Z700 u80 80),(R Z5422 u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1759 u102 102),(R (R Z6783 u28 28) u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z3022 57),(R (R Z7485 u80 80) u119 119),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨Z956,Z5646,Z956,Z956⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6888,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3386,(R (R Z7689 u28 28) u88 88),Z3386,Z3386⟩,(R (R Z4947 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5000,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1051,(R Z5755 u107 107),Z1051,Z1051⟩,⟨Z2164,(R Z6921 u88 88),Z2164,Z2164⟩,⟨Z3472,(R (R Z7747 u28 28) u119 119),Z3472,Z3472⟩⟩,⟨⟨(R u38 Z267 38),(R Z5186 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1372,Z6134,Z1372,Z1372⟩,⟨(R Z2425 u45 45),(R Z7084 u88 88),(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3722⟩,⟨⟨Z519,(R (R (R Z5343 u26 26) u90 90) u107 107),Z519,Z519⟩,⟨Z1591,(R Z6706 u119 119),Z1591,Z1591⟩,⟨Z2744,(R (R Z7297 u28 28) u80 80),Z2744,Z2744⟩,(R (R Z4060 u26 26) u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z5480 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,Z6810,Z1818,Z1818⟩,⟨(R u116 Z3117 116),(R Z7523 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5064 u84 84) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R (R Z5798 u107 107) u117 117),Z1108,Z1108⟩,⟨Z2207,(R Z6949 u28 28),Z2207,Z2207⟩,⟨Z3534,(R Z7822 u119 119),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z320 71),(R Z5231 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1392,(R Z6321 u80 80),Z1392,Z1392⟩,⟨(R u104 Z2485 104),Z7149,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3780⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5376 u26 26) u90 90),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6732,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2941 57),Z7373,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5550,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1855 104),(R Z6839 u28 28),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z3235 u64 64),(R Z7580 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),(R Z5858 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2279,(R Z6993 u28 28),Z2279,Z2279⟩,Z3613⟩,⟨⟨(R u7 Z337 7),Z5292,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1481,Z6438,Z1481,Z1481⟩,⟨(R Z2584 u52 52),Z7202,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3833⟩,⟨⟨Z663,(R (R Z5403 u26 26) u90 90),Z663,Z663⟩,⟨(R u65 Z1701 65),Z6756,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2963 121),(R (R Z7437 u80 80) u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4268 u26 26) u90 90)⟩,⟨⟨(R Z915 u90 90),Z5597,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1992 7),(R Z6862 u119 119),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3352,Z7609,Z3352,Z3352⟩,(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5136 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u121 Z1274 121),Z6006,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u109 Z2339 109),Z7055,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3658⟩,⟨⟨(R u65 Z427 65),(R (R Z5320 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1554,(R Z6543 u28 28),Z1554,Z1554⟩,⟨(R u116 Z2647 116),(R Z7244 u88 88),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3877⟩,⟨⟨(R Z704 u80 80),Z5431,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1763 u102 102),(R Z6787 u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z3032 57),Z7493,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4310 u26 26) u90 90)⟩,⟨⟨(R Z967 u84 84),Z5665,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6892,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3415,(R (R (R Z7696 u28 28) u88 88) u119 119),Z3415,Z3415⟩,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5019,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1073 u117 117),(R Z5770 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2177,Z6925,Z2177,Z2177⟩,⟨Z3503,Z7769,Z3503,Z3503⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z5194 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1376,Z6178,Z1376,Z1376⟩,⟨Z2435,Z7099,Z2435,Z2435⟩,Z3750⟩,⟨⟨(R u76 Z574 76),(R (R Z5350 u26 26) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1597,(R Z6716 u80 80),Z1597,Z1597⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z7303 u80 80),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,(R Z4108 u117 117)⟩,⟨⟨Z773,Z5502,Z773,Z773⟩,⟨Z1833,Z6815,Z1833,Z1833⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7528 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4508⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5069 u84 84) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5806 u107 107),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2243,Z6962,Z2243,Z2243⟩,Z3550⟩,⟨⟨(R u71 Z325 71),(R Z5243 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u76 Z1430 76),Z6354,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2509 57),(R Z7173 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3786⟩,⟨⟨Z620,(R (R Z5381 u26 26) u90 90),Z620,Z620⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z6737 u88 88),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u57 Z2946 57),(R (R Z7400 u80 80) u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5568 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u104 Z1861 104) 116),(R Z6844 u28 28),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7587 u88 88) u119 119),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,Z4666⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5101 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),Z5868,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2284 76),Z7001,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3618⟩,⟨⟨(R u71 Z361 71),Z5301,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1496 u125 125),(R Z6490 u119 119),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u116 Z2590 116),Z7207,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3859⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5408 u26 26) u90 90) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1712,(R Z6764 u80 80),Z1712,Z1712⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7446 u28 28) u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4286 u26 26) u90 90)⟩,⟨⟨Z921,(R Z5618 u107 107),Z921,Z921⟩,⟨(R u7 Z1997 7),Z6870,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3359,(R (R Z7633 u28 28) u88 88),Z3359,Z3359⟩,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5153 u84 84) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 Z1280 121),Z6030,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7060,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3668⟩,⟨⟨Z440,(R (R Z5325 u26 26) u90 90),Z440,Z440⟩,⟨Z1564,Z6602,Z1564,Z1564⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7250 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3881⟩,⟨⟨(R u7 Z713 7),Z5438,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1770,Z6794,Z1770,Z1770⟩,⟨(R u121 Z3046 121),(R Z7502 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4334 u107 107)⟩,⟨⟨Z973,(R Z5673 u107 107),Z973,Z973⟩,⟨(R u57 Z2086 57),Z6897,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3427,(R Z7708 u88 88),Z3427,Z3427⟩,Z4960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4981,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5691,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6905,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3446,(R (R Z7729 u88 88) u119 119),Z3446,Z3446⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5160 u84 84) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1362 u28 28),(R Z6061 u28 28),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2386 126),(R Z7070 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3707⟩,⟨⟨(R u76 Z481 76),(R (R Z5334 u26 26) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1581,Z6638,Z1581,Z1581⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7269,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3886⟩,⟨⟨(R u7 Z722 7),Z5467,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,Z6800,Z1788,Z1788⟩,⟨(R Z3069 u107 107),(R (R Z7512 u28 28) u88 88),(R Z3069 u107 107),(R Z3069 u107 107)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5043 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,Z5778,Z1079,Z1079⟩,⟨Z2187,(R (R Z6936 u28 28) u80 80),Z2187,Z2187⟩,⟨Z3515,Z7799,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5201 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1384,Z6258,Z1384,Z1384⟩,⟨Z2454,(R Z7129 u28 28),Z2454,Z2454⟩,Z3760⟩,⟨⟨(R u76 Z582 76),(R (R Z5357 u26 26) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1603,(R Z6721 u28 28),Z1603,Z1603⟩,⟨Z2843,Z7328,Z2843,Z2843⟩,(R Z4124 u84 84)⟩,⟨⟨(R u1 Z814 1),Z5515,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1845 104),(R (R Z6829 u28 28) u88 88),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 Z3209 126),Z7548,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R Z5816 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2250,Z6975,Z2250,Z2250⟩,Z3579⟩,⟨⟨(R u71 Z330 71),Z5272,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1469 u30 30),Z6374,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2542 121),(R Z7189 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3805⟩,⟨⟨(R u109 Z641 109),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1672 1),Z6745,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2952 121),(R Z7414 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z888 u26 26),Z5580,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6850,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3321,(R Z7593 u28 28),Z3321,Z3321⟩,(R (R (R Z4905 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5114 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u56 56),(R Z5970 u80 80),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u109 Z2322 109),Z7016,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3645⟩,⟨⟨(R u1 Z392 1),(R Z5309 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1535 126),(R Z6522 u88 88),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2625,Z7220,Z2625,Z2625⟩,Z3864⟩,⟨⟨Z695,(R (R Z5417 u26 26) u90 90),Z695,Z695⟩,⟨Z1746,(R Z6780 u80 80),Z1746,Z1746⟩,⟨(R u57 Z3019 57),(R Z7470 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4294 u26 26) u90 90)⟩,⟨⟨Z940,(R Z5639 u117 117),Z940,Z940⟩,⟨(R u71 Z2018 71),Z6885,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3382,(R Z7659 u119 119),Z3382,Z3382⟩,(R (R Z4942 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4989,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1046,(R Z5703 u117 117),Z1046,Z1046⟩,⟨(R Z2159 u46 46),Z6918,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3469,(R Z7741 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5176 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1368,Z6087,Z1368,Z1368⟩,⟨Z2407,(R Z7075 u80 80),Z2407,Z2407⟩,Z3713⟩,⟨⟨(R Z514 u12 12),(R (R Z5339 u26 26) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1588,(R Z6670 u119 119),Z1588,Z1588⟩,⟨Z2735,(R Z7293 u80 80),Z2735,Z2735⟩,Z3935⟩,⟨⟨(R u71 Z745 71),(R Z5474 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1815 u107 107),(R Z6807 u88 88),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7518 u88 88),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5056,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1098 u30 30),(R Z5785 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2198,(R Z6942 u80 80),Z2198,Z2198⟩,⟨Z3524,(R Z7816 u119 119),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5206 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1389,(R (R Z6310 u28 28) u80 80),Z1389,Z1389⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z7138,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3775⟩,⟨⟨(R u76 Z592 76),(R (R Z5362 u26 26) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1614,Z6727,Z1614,Z1614⟩,⟨(R u57 Z2938 57),(R Z7353 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4136 u84 84)⟩,⟨⟨(R u65 Z843 65),Z5530,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1851 104),(R Z6833 u88 88),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z3232 u64 64),Z7570,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),Z5845,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2259,(R Z6985 u88 88),Z2259,Z2259⟩,Z3606⟩,⟨⟨Z334,(R Z5279 u107 107),Z334,Z334⟩,⟨Z1475,Z6418,Z1475,Z1475⟩,⟨Z2560,(R Z7195 u80 80),Z2560,Z2560⟩,Z3824⟩,⟨⟨Z653,(R (R (R Z5399 u26 26) u90 90) u117 117),Z653,Z653⟩,⟨(R u65 Z1695 65),Z6751,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2957 121),(R (R Z7424 u28 28) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4260 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5589 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z6857,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨Z3339,Z7601,Z3339,Z3339⟩,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5132 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1248 57),Z5994,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u109 Z2330 109),Z7045,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3653⟩,⟨⟨(R u65 Z421 65),(R (R Z5315 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1546 126),(R Z6539 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2637 u52 52),(R Z7228 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3874⟩,⟨⟨(R Z701 u80 80),Z5425,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1760 u102 102),(R Z6784 u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z3029 57),Z7489,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4306 u26 26) u90 90)⟩,⟨⟨Z958,(R Z5649 u117 117),Z958,Z958⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6889,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3388,(R (R Z7690 u28 28) u88 88),Z3388,Z3388⟩,(R (R (R Z4948 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5012 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1054,(R (R Z5757 u107 107) u117 117),Z1054,Z1054⟩,⟨Z2167,(R Z6922 u28 28),Z2167,Z2167⟩,⟨Z3489,(R Z7750 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z268,(R (R Z5188 u84 84) u117 117),Z268,Z268⟩,⟨Z1373,Z6138,Z1373,Z1373⟩,⟨(R Z2427 u45 45),(R Z7085 u28 28),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3725⟩,⟨⟨(R u76 Z525 76),(R (R Z5346 u26 26) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1592,Z6713,Z1592,Z1592⟩,⟨(R u62 Z2777 62),(R Z7298 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4082⟩,⟨⟨(R u71 Z751 71),Z5492,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,Z6811,Z1820,Z1820⟩,⟨(R Z3120 u128 128),(R Z7524 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5066 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1119,(R Z5800 u107 107),Z1119,Z1119⟩,⟨Z2210,Z6952,Z2210,Z2210⟩,⟨Z3545,Z7827,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z321 71),Z5234,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1393,(R Z6322 u80 80),Z1393,Z1393⟩,⟨(R u104 Z2491 104),Z7154,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3782⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5377 u26 26) u90 90),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1633,(R Z6733 u80 80),Z1633,Z1633⟩,⟨(R u57 Z2942 57),Z7377,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5557 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z6840 u28 28),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z3256,(R Z7581 u88 88),Z3256,Z3256⟩,(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5088 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R Z5859 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2280,(R Z6994 u28 28),Z2280,Z2280⟩,Z3614⟩,⟨⟨(R u7 Z339 7),Z5296,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1484,(R Z6446 u119 119),Z1484,Z1484⟩,⟨Z2585,Z7203,Z2585,Z2585⟩,Z3835⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5404 u26 26) u90 90) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z6757,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7440 u80 80) u88 88),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4274 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5613 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z6863,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3353,Z7614,Z3353,Z3353⟩,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5148 u84 84) u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1276 121),Z6014,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7056,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3661⟩,⟨⟨(R u65 Z428 65),(R (R Z5321 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1557,(R Z6554 u28 28),Z1557,Z1557⟩,⟨(R u116 Z2648 116),(R Z7245 u88 88),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3878⟩,⟨⟨Z705,Z5433,Z705,Z705⟩,⟨(R Z1764 u102 102),(R Z6789 u80 80),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z3033 57),Z7494,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4316⟩,⟨⟨(R Z968 u84 84),Z5666,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6893,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3422,(R Z7697 u88 88),Z3422,Z3422⟩,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5027 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u117 117),Z5772,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2180,Z6928,Z2180,Z2180⟩,⟨Z3505,Z7772,Z3505,Z3505⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z5195 u26 26) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1377,Z6202,Z1377,Z1377⟩,⟨Z2437,Z7100,Z2437,Z2437⟩,Z3754⟩,⟨⟨(R u76 Z575 76),(R (R Z5351 u26 26) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1598,Z6717,Z1598,Z1598⟩,⟨(R u62 Z2790 62),Z7308,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4114⟩,⟨⟨Z774,Z5508,Z774,Z774⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z6817 u119 119),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u62 Z3181 62),(R (R Z7530 u28 28) u119 119),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4510⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5071 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1127 u118 118),(R Z5809 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2244,Z6963,Z2244,Z2244⟩,Z3572⟩,⟨⟨(R u71 Z326 71),(R Z5254 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u76 Z1439 76),(R Z6358 u88 88),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2512 57),Z7179,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3787⟩,⟨⟨(R Z621 u45 45),(R (R (R Z5383 u26 26) u90 90) u107 107),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z6738 u28 28),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u57 Z2947 57),(R (R Z7401 u28 28) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4192 u26 26) u90 90)⟩,⟨⟨Z864,Z5571,Z864,Z864⟩,⟨(R u104 Z1862 104),(R Z6845 u28 28),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z7588 u28 28),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,Z4688⟩⟩,⟨⟨⟨Z87,(R Z5102 u84 84),Z87,Z87⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z5871 u117 117),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u76 Z2286 76),Z7002,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3619⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5302,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1497 u125 125),(R (R Z6494 u28 28) u88 88),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2596,Z7211,Z2596,Z2596⟩,Z3860⟩,⟨⟨Z683,(R (R Z5410 u26 26) u90 90),Z683,Z683⟩,⟨(R u38 Z1723 38),(R Z6769 u28 28),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7454 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4290 u26 26) u90 90)⟩,⟨⟨Z922,(R Z5623 u107 107),Z922,Z922⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6873 u119 119),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3372,(R Z7639 u88 88),Z3372,Z3372⟩,Z4936⟩⟩,⟨⟨⟨Z194,(R Z5155 u84 84),Z194,Z194⟩,⟨(R Z1282 u90 90),(R Z6041 u80 80),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7061,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3670⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5326 u26 26) u90 90),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1565,Z6606,Z1565,Z1565⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7253 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3882⟩,⟨⟨(R u7 Z714 7),Z5441,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1771,(R Z6795 u88 88),Z1771,Z1771⟩,⟨(R u121 Z3048 121),Z7505,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4336 u107 107)⟩,⟨⟨Z976,(R Z5675 u107 107),Z976,Z976⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6898,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3428,(R Z7709 u88 88),Z3428,Z3428⟩,Z4965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4982 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R Z5694 u117 117),Z1023,Z1023⟩,⟨Z2136,(R Z6906 u88 88),Z2136,Z2136⟩,⟨Z3452,(R Z7733 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5163 u84 84) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1363 u28 28),(R Z6062 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2390 126),(R (R Z7072 u28 28) u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3708⟩,⟨⟨(R Z491 u90 90),(R (R Z5335 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1582,Z6642,Z1582,Z1582⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7274,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u7 Z723 7),Z5468,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,Z6802,Z1791,Z1791⟩,⟨Z3071,(R Z7514 u88 88),Z3071,Z3071⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5045,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,Z5781,Z1082,Z1082⟩,⟨Z2188,(R Z6937 u80 80),Z2188,Z2188⟩,⟨Z3517,Z7800,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z5202 u26 26) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1386,(R Z6294 u80 80),Z1386,Z1386⟩,⟨Z2461,(R Z7130 u28 28),Z2461,Z2461⟩,Z3762⟩,⟨⟨(R u76 Z586 76),(R (R Z5358 u26 26) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1604,Z6723,Z1604,Z1604⟩,⟨(R Z2848 u56 56),(R Z7332 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨(R u1 Z817 1),Z5516,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1848,(R Z6830 u88 88),Z1848,Z1848⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7563 u119 119),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,Z4582⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),Z5838,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2253,Z6978,Z2253,Z2253⟩,Z3589⟩,⟨⟨(R u71 Z331 71),(R Z5273 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1470 u30 30),Z6386,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2547 121),(R (R Z7191 u80 80) u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3806⟩,⟨⟨(R u109 Z644 109),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1689 65),(R Z6747 u119 119),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2953 121),(R Z7415 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4248⟩,⟨⟨Z897,(R Z5582 u117 117),Z897,Z897⟩,⟨(R u38 Z1931 38),Z6852,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3324,(R Z7594 u28 28),Z3324,Z3324⟩,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5125 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1206 u56 56),Z5979,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u109 Z2323 109),Z7018,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3647⟩,⟨⟨(R u1 Z398 1),Z5312,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1536 126),(R (R Z6530 u88 88) u119 119),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2632,Z7223,Z2632,Z2632⟩,Z3866⟩,⟨⟨Z696,Z5419,Z696,Z696⟩,⟨Z1752,(R Z6781 u80 80),Z1752,Z1752⟩,⟨(R u57 Z3020 57),(R Z7471 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z942,Z5642,Z942,Z942⟩,⟨(R u71 Z2021 71),(R Z6886 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3384,Z7663,Z3384,Z3384⟩,(R (R (R Z4943 u26 26) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4990,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1049,Z5707,Z1049,Z1049⟩,⟨(R Z2161 u46 46),Z6919,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3470,(R Z7744 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z247,(R Z5178 u84 84),Z247,Z247⟩,⟨Z1369,Z6114,Z1369,Z1369⟩,⟨Z2411,(R Z7078 u80 80),Z2411,Z2411⟩,Z3715⟩,⟨⟨(R Z515 u12 12),(R (R Z5340 u26 26) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1589,Z6690,Z1589,Z1589⟩,⟨Z2740,(R Z7294 u80 80),Z2740,Z2740⟩,(R Z4052 u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z5475 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1816 u107 107),(R Z6808 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7521 u88 88) u119 119),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,Z4473⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5061 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1101 u30 30),Z5788,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2200,Z6946,Z2200,Z2200⟩,⟨Z3525,Z7819,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5207 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1390,(R Z6314 u80 80),Z1390,Z1390⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7145,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3776⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z5373 u26 26) u90 90) u107 107),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6730 u119 119),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2939 57),(R Z7354 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4142 u84 84)⟩,⟨⟨(R u65 Z845 65),Z5531,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1852 116),(R Z6835 u88 88),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z3233 u64 64),Z7574,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),Z5855,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2264 u12 12),(R Z6988 u88 88),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3609⟩,⟨⟨(R u7 Z335 7),(R (R Z5281 u107 107) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1476,Z6422,Z1476,Z1476⟩,⟨(R Z2581 u52 52),(R Z7198 u80 80),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3825⟩,⟨⟨Z654,(R (R Z5401 u26 26) u90 90),Z654,Z654⟩,⟨(R u65 Z1698 65),(R Z6753 u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2961 121),(R Z7427 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨(R Z913 u84 84),Z5591,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,Z6859,Z1977,Z1977⟩,⟨Z3341,Z7605,Z3341,Z3341⟩,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5133 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1250 57),Z5998,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u109 Z2334 109),Z7046,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3654⟩,⟨⟨(R u65 Z422 65),(R (R Z5317 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1547 u90 90),(R Z6541 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u116 Z2642 116),(R Z7240 u88 88),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3875⟩,⟨⟨(R Z702 u80 80),Z5426,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1761 u102 102),(R Z6785 u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z3030 57),(R Z7490 u88 88),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4307 u26 26) u90 90)⟩,⟨⟨(R Z964 u84 84),Z5652,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6890 u88 88),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3390,(R (R Z7691 u28 28) u88 88),Z3390,Z3390⟩,(R (R Z4950 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5016,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1070,(R Z5759 u107 107),Z1070,Z1070⟩,⟨Z2171,Z6923,Z2171,Z2171⟩,⟨Z3498,(R Z7751 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z287,(R Z5192 u84 84),Z287,Z287⟩,⟨Z1374,Z6142,Z1374,Z1374⟩,⟨(R u109 Z2430 109),(R Z7096 u88 88),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3727⟩,⟨⟨Z531,(R (R Z5347 u26 26) u90 90),Z531,Z531⟩,⟨Z1594,Z6714,Z1594,Z1594⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7299 u80 80),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z4096⟩,⟨⟨Z761,Z5494,Z761,Z761⟩,⟨Z1822,Z6812,Z1822,Z1822⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7525 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4494⟩⟩,⟨⟨⟨Z35,(R Z5067 u84 84),Z35,Z35⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5802 u107 107),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2212,Z6955,Z2212,Z2212⟩,⟨Z3546,(R Z7831 u119 119),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z322 71),Z5241,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u76 Z1426 76),(R Z6334 u80 80),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7155,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3783⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z5378 u26 26) u90 90) u117 117),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6734,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u57 Z2943 57),(R Z7398 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z5558 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1857 104),(R Z6841 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z7582 u88 88),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,(R Z4618 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5089 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),Z5862,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2281 76),(R Z6998 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3615⟩,⟨⟨(R u7 Z340 7),Z5298,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1487,(R Z6450 u88 88),Z1487,Z1487⟩,⟨(R Z2586 u52 52),(R Z7204 u88 88),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3854⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5406 u26 26) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z6761,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7444 u28 28) u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4278 u26 26) u90 90) u107 107)⟩,⟨⟨Z917,Z5615,Z917,Z917⟩,⟨(R u7 Z1995 7),Z6865,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3355,Z7615,Z3355,Z3355⟩,(R (R Z4921 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,(R Z5151 u84 84),Z164,Z164⟩,⟨(R u121 Z1277 121),Z6018,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7058 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3663⟩,⟨⟨(R u65 Z430 65),(R (R Z5322 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1560,(R Z6558 u28 28),Z1560,Z1560⟩,⟨(R u116 Z2649 116),(R Z7248 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3879⟩,⟨⟨(R u7 Z707 7),(R Z5434 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,(R (R Z6792 u80 80) u119 119),Z1765,Z1765⟩,⟨(R u57 Z3034 57),Z7497,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4322⟩,⟨⟨Z969,Z5667,Z969,Z969⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6894,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3424,(R Z7698 u88 88),Z3424,Z3424⟩,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5037,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1075 u117 117),Z5774,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2183,(R Z6932 u80 80),Z2183,Z2183⟩,⟨Z3506,(R Z7775 u119 119),Z3506,Z3506⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z5196 u26 26) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1378,Z6218,Z1378,Z1378⟩,⟨(R u109 Z2441 109),(R Z7120 u88 88),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3756⟩,⟨⟨(R u76 Z576 76),(R (R Z5353 u26 26) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1600,Z6718,Z1600,Z1600⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7309 u88 88),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z4116⟩,⟨⟨(R Z779 u12 12),Z5509,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1842 u52 52),(R Z6818 u88 88),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7531,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5810 u107 107),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2245,Z6964,Z2245,Z2245⟩,Z3574⟩,⟨⟨(R u71 Z327 71),Z5256,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6362 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2518 57),Z7184,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789⟩,⟨⟨(R Z625 u45 45),(R (R (R Z5384 u26 26) u90 90) u107 107),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6740,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u57 Z2948 57),(R Z7403 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4196⟩,⟨⟨Z877,(R Z5573 u117 117),Z877,Z877⟩,⟨(R u116 (R u104 Z1863 104) 116),(R (R Z6847 u28 28) u119 119),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z3317,(R Z7589 u28 28),Z3317,Z3317⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨Z88,(R Z5105 u84 84),Z88,Z88⟩,⟨Z1193,Z5954,Z1193,Z1193⟩,⟨(R u76 Z2287 76),Z7009,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3620⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5305,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1498 u125 125),(R Z6502 u88 88),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u116 Z2602 116),Z7212,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3861⟩,⟨⟨Z684,(R (R Z5411 u26 26) u90 90),Z684,Z684⟩,⟨(R u38 Z1724 38),Z6772,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7461 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨Z926,(R Z5624 u107 107),Z926,Z926⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6878,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3373,(R Z7644 u28 28),Z3373,Z3373⟩,(R (R Z4937 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5156 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1341,Z6046,Z1341,Z1341⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7064,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3674⟩,⟨⟨(R Z462 u12 12),(R (R Z5327 u26 26) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1566,Z6614,Z1566,Z1566⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7262,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3883⟩,⟨⟨(R u7 Z716 7),Z5452,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,(R Z6796 u28 28),Z1773,Z1773⟩,⟨(R u121 Z3055 121),Z7506,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4356 u117 117)⟩,⟨⟨Z982,(R (R Z5676 u107 107) u117 117),Z982,Z982⟩,⟨(R u121 Z2117 121),(R Z6900 u119 119),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3430,(R Z7714 u88 88),Z3430,Z3430⟩,Z4966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4985,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,Z5696,Z1032,Z1032⟩,⟨Z2151,Z6909,Z2151,Z2151⟩,⟨Z3456,(R Z7734 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5164 u84 84) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1365 u28 28),Z6074,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2393 126),(R Z7073 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3710⟩,⟨⟨Z493,(R (R (R Z5336 u26 26) u90 90) u117 117),Z493,Z493⟩,⟨Z1583,(R Z6650 u119 119),Z1583,Z1583⟩,⟨Z2722,Z7275,Z2722,Z2722⟩,(R (R Z3911 u26 26) u90 90)⟩,⟨⟨(R u7 Z725 7),Z5471,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1813 u107 107),(R Z6805 u119 119),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7515 u88 88),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4454 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5047 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,Z5782,Z1088,Z1088⟩,⟨Z2194,(R Z6938 u80 80),Z2194,Z2194⟩,⟨Z3519,Z7812,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5203 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1387,(R Z6298 u80 80),Z1387,Z1387⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7134 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3763⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1605,Z6724,Z1605,Z1605⟩,⟨(R Z2849 u56 56),(R Z7333 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨(R u1 Z823 1),Z5519,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1849 104),(R Z6831 u88 88),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z3211,(R Z7567 u88 88),Z3211,Z3211⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),(R Z5839 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2254,(R (R Z6982 u28 28) u88 88),Z2254,Z2254⟩,Z3591⟩,⟨⟨(R u71 Z332 71),Z5275,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1471 u30 30),(R Z6406 u88 88),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2548 121),(R Z7193 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3818⟩,⟨⟨Z646,(R (R Z5397 u26 26) u90 90),Z646,Z646⟩,⟨(R u65 Z1692 65),(R Z6749 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2955 121),(R Z7416 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4254 u26 26) u90 90)⟩,⟨⟨Z909,(R Z5583 u117 117),Z909,Z909⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),Z6853,(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨Z3326,(R (R Z7596 u28 28) u119 119),Z3326,Z3326⟩,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5126 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1207 u56 56),(R Z5986 u88 88),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u109 Z2325 109),Z7019,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3649⟩,⟨⟨(R u65 Z415 65),(R (R Z5313 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1541 126),(R Z6534 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2634 u52 52),Z7224,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3868⟩,⟨⟨(R Z699 u80 80),Z5421,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1758,(R (R Z6782 u80 80) u88 88),Z1758,Z1758⟩,⟨(R u57 Z3021 57),(R Z7483 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4298 u26 26) u90 90) u117 117)⟩,⟨⟨Z943,Z5645,Z943,Z943⟩,⟨(R u104 Z2061 104),Z6887,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3385,(R (R Z7688 u28 28) u88 88),Z3385,Z3385⟩,(R (R Z4946 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4992,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1050,(R Z5754 u107 107),Z1050,Z1050⟩,⟨(R Z2162 u46 46),Z6920,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3471,(R Z7745 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z261,(R Z5185 u84 84),Z261,Z261⟩,⟨Z1370,(R Z6130 u28 28),Z1370,Z1370⟩,⟨(R Z2423 u45 45),Z7082,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3716⟩,⟨⟨(R Z518 u12 12),(R (R Z5342 u26 26) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1590,(R Z6698 u119 119),Z1590,Z1590⟩,⟨Z2741,(R Z7295 u80 80),Z2741,Z2741⟩,(R (R Z4058 u26 26) u90 90)⟩,⟨⟨(R u71 Z748 71),(R Z5479 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1817 u107 107),Z6809,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 Z3106 116),(R Z7522 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5063 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1102 u30 30),(R Z5796 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2204,Z6947,Z2204,Z2204⟩,⟨Z3531,Z7820,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z319 71),(R Z5213 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1391,(R Z6318 u80 80),Z1391,Z1391⟩,⟨(R u104 Z2482 104),Z7148,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3778⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5375 u26 26) u90 90),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6731,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2940 57),(R Z7355 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u65 Z847 65),Z5549,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1854 116),(R (R Z6838 u88 88) u119 119),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z3234 u64 64),(R (R Z7578 u28 28) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R Z4608 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),Z5856,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2267 u12 12),(R Z6992 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3611⟩,⟨⟨(R u7 Z336 7),(R Z5283 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1479,Z6434,Z1479,Z1479⟩,⟨(R Z2582 u52 52),(R Z7199 u80 80),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3830⟩,⟨⟨Z657,(R (R Z5402 u26 26) u90 90),Z657,Z657⟩,⟨(R u65 Z1700 65),(R Z6754 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2962 121),(R (R Z7436 u80 80) u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4266 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5596,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6860,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3351,Z7608,Z3351,Z3351⟩,(R Z4916 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5134 u84 84) u117 117),Z141,Z141⟩,⟨(R u57 Z1251 57),Z6002,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u109 Z2336 109),Z7054,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3656⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R Z6542 u28 28),Z1553,Z1553⟩,⟨(R u116 Z2643 116),(R Z7241 u88 88),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3876⟩,⟨⟨Z703,Z5429,Z703,Z703⟩,⟨Z1762,(R Z6786 u80 80),Z1762,Z1762⟩,⟨(R u57 Z3031 57),(R Z7491 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4308 u26 26) u90 90)⟩,⟨⟨(R Z966 u84 84),(R Z5663 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2074 104),(R Z6891 u28 28),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3413,(R (R Z7693 u28 28) u88 88),Z3413,Z3413⟩,(R (R Z4951 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5017 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1072 u117 117),Z5768,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2173,Z6924,Z2173,Z2173⟩,⟨Z3501,(R (R Z7765 u28 28) u119 119),Z3501,Z3501⟩⟩,⟨⟨Z294,(R (R Z5193 u26 26) u90 90),Z294,Z294⟩,⟨Z1375,Z6154,Z1375,Z1375⟩,⟨(R u109 Z2431 109),(R Z7097 u28 28),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3729⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5348 u26 26) u90 90) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1595,Z6715,Z1595,Z1595⟩,⟨(R u62 Z2781 62),(R Z7300 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4100⟩,⟨⟨Z762,Z5498,Z762,Z762⟩,⟨Z1827,Z6814,Z1827,Z1827⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7527 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5068 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5805 u107 107),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2242,(R Z6961 u28 28),Z2242,Z2242⟩,⟨Z3547,(R Z7839 u119 119),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z324 71),Z5242,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1427,(R Z6338 u80 80),Z1427,Z1427⟩,⟨Z2507,Z7167,Z2507,Z2507⟩,Z3784⟩,⟨⟨Z599,(R (R Z5380 u26 26) u90 90),Z599,Z599⟩,⟨(R (R Z1655 u80 80) u128 128),Z6735,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z2945 57),(R Z7399 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u65 Z854 65),Z5567,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1858 116),(R Z6842 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z7584 u88 88),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,(R Z4660 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5097 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),(R Z5864 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2283 76),(R (R Z7000 u28 28) u119 119),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3616⟩,⟨⟨(R u7 Z342 7),(R Z5299 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1495 u125 125),Z6462,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u116 Z2589 116),(R Z7205 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3858⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5407 u26 26) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1706,(R Z6763 u119 119),Z1706,Z1706⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7445 u28 28) u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4280 u26 26) u90 90) u107 107)⟩,⟨⟨Z919,Z5616,Z919,Z919⟩,⟨(R u7 Z1996 7),Z6866,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3357,Z7627,Z3357,Z3357⟩,Z4931⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5152 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u121 Z1279 121),(R Z6026 u119 119),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7059,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3666⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1563,Z6586,Z1563,Z1563⟩,⟨(R Z2665 u119 119),(R Z7249 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3880⟩,⟨⟨(R u7 Z710 7),Z5437,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1767,Z6793,Z1767,Z1767⟩,⟨(R u121 Z3045 121),(R Z7501 u88 88),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4332⟩,⟨⟨Z971,Z5670,Z971,Z971⟩,⟨Z2083,Z6895,Z2083,Z2083⟩,⟨Z3425,(R Z7705 u88 88),Z3425,Z3425⟩,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5040,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R Z5775 u117 117),Z1076,Z1076⟩,⟨Z2185,(R Z6933 u80 80),Z2185,Z2185⟩,⟨Z3509,Z7778,Z3509,Z3509⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z5198 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1379,Z6222,Z1379,Z1379⟩,⟨(R u109 Z2443 109),(R Z7121 u88 88),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3757⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1601,Z6719,Z1601,Z1601⟩,⟨Z2836,(R Z7310 u28 28),Z2836,Z2836⟩,Z4120⟩,⟨⟨(R Z780 u12 12),Z5511,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z6819 u28 28),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u126 Z3205 126),Z7539,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4562⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,(R (R Z5812 u107 107) u117 117),Z1129,Z1129⟩,⟨Z2247,Z6967,Z2247,Z2247⟩,Z3575⟩,⟨⟨(R u71 Z328 71),(R Z5268 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1447,(R Z6363 u28 28),Z1447,Z1447⟩,⟨(R u57 Z2522 57),Z7185,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3801⟩,⟨⟨Z631,(R (R (R Z5385 u26 26) u90 90) u107 107),Z631,Z631⟩,⟨Z1659,Z6741,Z1659,Z1659⟩,⟨(R u121 Z2949 121),(R (R Z7412 u80 80) u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4200⟩,⟨⟨(R Z885 u26 26),Z5576,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1871,Z6848,Z1871,Z1871⟩,⟨Z3318,(R Z7590 u28 28),Z3318,Z3318⟩,(R Z4720 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5106 u84 84) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1199,Z5958,Z1199,Z1199⟩,⟨(R u76 Z2288 76),Z7012,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3642⟩,⟨⟨Z387,Z5306,Z387,Z387⟩,⟨(R Z1499 u125 125),(R Z6506 u88 88),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2611 u118 118),(R Z7217 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3862⟩,⟨⟨Z686,(R (R (R Z5413 u26 26) u90 90) u117 117),Z686,Z686⟩,⟨Z1726,Z6773,Z1726,Z1726⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7464 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4292 u26 26) u90 90)⟩,⟨⟨Z932,Z5636,Z932,Z932⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6880 u119 119),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3375,(R Z7645 u28 28),Z3375,Z3375⟩,(R (R Z4939 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5158 u84 84) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1353,Z6054,Z1353,Z1353⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7068 u80 80),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3675⟩,⟨⟨(R u76 Z470 76),(R (R Z5328 u26 26) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1574,Z6618,Z1574,Z1574⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7265,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3884⟩,⟨⟨(R u7 Z719 7),Z5453,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1779,Z6798,Z1779,Z1779⟩,⟨(R u121 Z3057 121),Z7508,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4368⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5678 u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2119 121),(R Z6902 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3443,(R (R Z7717 u88 88) u119 119),Z3443,Z3443⟩,Z4978⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24641 ok24641)
