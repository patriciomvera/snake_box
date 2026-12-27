import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s26666 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14228062292) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 1035953266137808996) (lf 1351717) (lf 1351717)) (lf 99739700883462732043010058) (lf 8523800663)) (node (node (lf 900799099506311300) (lf 819749698234925100) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129205167022243) (lf 8191020978444014092300) (lf 129205167022243) (lf 129205167022243)) (lf 1728595) (lf 3244331)) (node (node (lf 9731940489) (lf 981884780365217846) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 792718203792261146) (lf 1482805) (lf 1482805)) (lf 1827025) (lf 1106046)) (node (node (lf 120409073885339) (lf 954873080621727816) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 108864403341382) (lf 14161600707) (lf 14161600707)) (lf 1925227) (lf 9329164408))) (node (node (node (lf 1335429) (lf 15301804132) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 5534689829625983565832) (lf 99517413499013) (lf 99517413499013)) (lf 8634058123378647646346) (lf 3252619)) (node (node (lf 95117487743109) (lf 1053936878858616876) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 101164465848332) (lf 97318390292621) (lf 97318390292621)) (lf 5906276372) (lf 3342667)) (node (node (lf 10134659219) (lf 954863185017077814) (lf 10134659219) (lf 10134659219)) (node (lf 64874877337622) (lf 828753601907441700) (lf 64874877337622) (lf 64874877337622)) (lf 15772475619) (lf 98960341893131)) (node (node (lf 88521223397525) (lf 1035937873914544200) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369674957) (lf 118759604682840) (lf 15369674957) (lf 15369674957)) (lf 62129856929895) (lf 11543756844))) (node (node (node (lf 2483101701) (lf 7822239228152575868956) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 828753600028393480) (lf 15503646887) (lf 15503646887)) (lf 5302214727) (lf 3244303)) (node (node (lf 385035) (lf 7822320306140008218676) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 7969714097152671875092) (lf 11879702695) (lf 11879702695)) (lf 66526426882133) (lf 3228009)) (node (node (lf 99516339626131) (lf 100064014762038) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416630964) (lf 936849888703545382) (lf 12416630964) (lf 12416630964)) (lf 61029942616103) (lf 100063074762763)) (node (node (lf 10805829787) (lf 116555749441620) (lf 10805829787) (lf 10805829787)) (node (lf 127007083520195) (lf 130854635290728) (lf 127007083520195) (lf 127007083520195)) (lf 1076488969238724782) (lf 125356540198966))) (node (node (node (lf 188423) (lf 8486529180390187106332) (lf 188423) (lf 188423)) (node (lf 101166882275464) (lf 8191327221019652587528) (lf 101166882275464) (lf 101166882275464)) (lf 8781650092566125297862) (lf 3244315)) (node (node (lf 1695879) (lf 981883682330198068) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 104465953898518) (lf 11879686289) (lf 11879686289)) (lf 122060489244874) (lf 13422878792)) (node (node (lf 84023517546408279781031942) (lf 116555749425216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911309471) (lf 1071961176328224810) (lf 105015911309471) (lf 105015911309471)) (lf 1071983720075411622) (lf 126450683002891)) (node (node (lf 1297071879269629968) (lf 125352782102614) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 48933703852041) (lf 811059) (lf 116561655005256)))) (node (node (node (node (lf 548869) (lf 15704342614) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 1053967665184194660) (lf 11611185315) (lf 11611185315)) (lf 113813212455107) (lf 16577781943)) (node (node (lf 614411) (lf 8043681230626878980140) (lf 614411) (lf 614411)) (node (lf 8633913990596238000266) (lf 6272586616372495335436) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 5839151123) (lf 3309873)) (node (node (lf 10805715081) (lf 7527172402059630149686) (lf 10805715081) (lf 10805715081)) (node (lf 101716973740197) (lf 972862188887408666) (lf 101716973740197) (lf 101716973740197)) (lf 14564335777) (lf 1035913685531148316)) (node (node (lf 120409073868947) (lf 109958679674952) (lf 120409073868947) (lf 120409073868947)) (node (lf 13758963907) (lf 122058542874718) (lf 13758963907) (lf 13758963907)) (lf 60480320978986) (lf 10469687324))) (node (node (node (lf 1335431) (lf 15704457322) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 7453151213295266594824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5167988748) (lf 3178761)) (node (node (lf 95118293049477) (lf 6863008549512073887796) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 7969885229540465754124) (lf 792728653582860428) (lf 792728653582860428)) (lf 118761551708308) (lf 3260753)) (node (node (lf 10403111059) (lf 100064014549046) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 104464611344420) (lf 105015642841255) (lf 105015642841255)) (lf 15772442787) (lf 1026919677798285323)) (node (node (lf 720662262378037388) (lf 109959216758856) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026937276964864194) (lf 936857586895552582) (lf 1026937276964864194) (lf 1026937276964864194)) (lf 69826572574767) (lf 12080300084))) (node (node (node (lf 9463472261) (lf 837755300114546716) (lf 9463472261) (lf 9463472261)) (node (lf 12416508069) (lf 972878683709308936) (lf 12416508069) (lf 12416508069)) (lf 7449731143) (lf 3178773)) (node (node (lf 647215) (lf 900818889976905780) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 972881983049498644) (lf 12819226795) (lf 12819226795)) (lf 1549304248486510664) (lf 3285391)) (node (node (lf 117108525670533) (lf 102262635151418) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959832602) (lf 1071957877524906022) (lf 3959832602) (lf 3959832602)) (lf 61029808136231) (lf 102262098051079)) (node (node (lf 10671579287) (lf 1026937270790029396) (lf 10671579287) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 936857581124190278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129856913489) (lf 116560715481146))) (node (node (node (lf 1237127) (lf 1035913683719208988) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 5682263784414951669772) (lf 58827831877675) (lf 58827831877675)) (lf 101553901283135817486237712) (lf 3211553)) (node (node (lf 7600842271574581133446) (lf 1026919679543509044) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 7969885235038023893014) (lf 3959857203) (lf 3959857203)) (lf 999919527894007962) (lf 14228217940)) (node (node (lf 100066162565254) (lf 119854284357696) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015844126878) (lf 104465954111536) (lf 105015844126878) (lf 105015844126878)) (lf 66527500755045) (lf 9329164374)) (node (node (lf 1335331) (lf 128650914381910) (lf 1335331) (lf 1335331)) (lf 14027399367) (lf 2023635) (lf 126457259802696)))) (node (node (node (node (lf 548875) (lf 125358956118106) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 1053968764695822438) (lf 125905692565667) (lf 125905692565667)) (lf 129206375243971) (lf 8121139288)) (node (node (lf 1663115) (lf 900814491930394668) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 6272613637970259607564) (lf 26941055131661) (lf 26941055131661)) (lf 14698569923) (lf 3211591)) (node (node (lf 14027071633) (lf 900819989085880374) (lf 14027071633) (lf 14027071633)) (node (lf 101167217918116) (lf 972881983854805024) (lf 101167217918116) (lf 101167217918116)) (lf 1859683) (lf 819749693805658123)) (node (node (lf 8043618171440365453450) (lf 8486529204579442917448) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369609411) (lf 972886383511928902) (lf 15369609411) (lf 15369609411)) (lf 131407411765419) (lf 10469900316))) (node (node (node (lf 1597579) (lf 6715389547731715719196) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 666607518621007880) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 13758980237) (lf 3293449)) (node (node (lf 6346382602072256233604) (lf 819754095744565300) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 675621314945531924) (lf 1433647) (lf 1433647)) (lf 52232641470535) (lf 3227993)) (node (node (lf 14161240211) (lf 8486529194683838267446) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 891802893152731172) (lf 135802505322647) (lf 135802505322647)) (lf 6980149346) (lf 1053941278180196404)) (node (node (lf 87971467526284) (lf 8486529206778466173004) (lf 87971467526284) (lf 87971467526284)) (node (lf 1026937276964814980) (lf 972888582937837642) (lf 1026937276964814980) (lf 1026937276964814980)) (lf 110621361578709332567834670) (lf 12080513076))) (node (node (node (lf 10000375941) (lf 900805694897848348) (lf 10000375941) (lf 10000375941)) (node (lf 12416508041) (lf 104462732296200) (lf 12416508041) (lf 12416508041)) (lf 14966989007) (lf 3162391)) (node (node (lf 1302673) (lf 8412670159695316156468) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 8191246162823429537812) (lf 16040583343) (lf 16040583343)) (lf 52232909840411) (lf 3187075)) (node (node (lf 954848892909928580) (lf 1026922977675739194) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911276715) (lf 7969885243834116915238) (lf 105015911276715) (lf 105015911276715)) (lf 131407143526567) (lf 102263037575179)) (node (node (lf 14966579351) (lf 1035944470581657684) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 999907975907491910) (lf 1646665) (lf 1646665)) (lf 62129789796432) (lf 12483231802))) (node (node (node (lf 1188959098322862084) (lf 7822230229749414133804) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884532267569981440010) (lf 6272559594774731063308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 114912858317001) (lf 3195173)) (node (node (lf 3288473613) (lf 98964100481076) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 972859989864153110) (lf 12550840499) (lf 12550840499)) (lf 12913288357382577569822) (lf 15301927012)) (node (node (lf 85231410240267290920763402) (lf 126451354222656) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 532512) (lf 972881984928546864) (lf 532512) (lf 532512)) (lf 66527500755017) (lf 125352782102539)) (node (node (lf 11208532131) (lf 8456699990) (lf 11208532131) (lf 11208532131)) (lf 119310502125705) (lf 1728691) (lf 13422805064)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630764634) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 128650914431082) (lf 15369347237) (lf 15369347237)) (lf 129207314768067) (lf 8523792478)) (node (node (lf 81000833945388945089052676) (lf 8486529189186280128556) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26391299309580) (lf 828753600296828940) (lf 26391299309580) (lf 26391299309580)) (lf 48933972369429) (lf 3342663)) (node (node (lf 1543675923) (lf 954863182332723254) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 8191246169420499304480) (lf 1499191) (lf 1499191)) (lf 7181492323) (lf 94565516541963)) (node (node (lf 18143888236557) (lf 1026930674659786824) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758963845) (lf 972888582535184458) (lf 13758963845) (lf 13758963845)) (lf 130857655943338) (lf 11543429164))) (node (node (node (lf 7158066364012550996100) (lf 810733702350274588) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 7674521149379438624776) (lf 12282290339) (lf 12282290339)) (lf 5436465227) (lf 3244301)) (node (node (lf 253969) (lf 900818886352961588) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 7969687075554907602964) (lf 3154468903) (lf 3154468903)) (lf 65426780905495) (lf 3211615)) (node (node (lf 46732801187861) (lf 1035927977907241014) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 8781442903887011250214) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15369789605) (lf 98964502642699)) (node (node (lf 6375612447) (lf 1035940072535146572) (lf 6375612447) (lf 6375612447)) (node (lf 98530627489893313900199942) (lf 114361960824912) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407411994831) (lf 109963377180726))) (node (node (node (lf 1220741) (lf 1026906483659030556) (lf 1220741) (lf 1220741)) (node (lf 12416589961) (lf 891787499989942280) (lf 12416589961) (lf 12416589961)) (lf 16040714443) (lf 3293463)) (node (node (lf 1433739) (lf 98963563397172) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 999880488116797460) (lf 62126769446957) (lf 62126769446957)) (lf 122610245066955) (lf 11543863340)) (node (node (lf 954862087519248516) (lf 102263038017594) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 104466155454634) (lf 972878685991010346) (lf 104466155454634) (lf 104466155454634)) (lf 131407143297191) (lf 109960491827272)) (node (node (lf 35736342749213) (lf 116556689244244) (lf 35736342749213) (lf 35736342749213)) (node (lf 57730333745223) (lf 999917871512141912) (lf 57730333745223) (lf 57730333745223)) (lf 974947) (lf 15301640256))) (node (node (node (lf 1188989885118226438) (lf 7822239236948668891180) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 129205167038635) (lf 7305577262904345001996) (lf 129205167038635) (lf 129205167038635)) (lf 114912724066449) (lf 3309863)) (node (node (lf 5435957257) (lf 8412553067204515938358) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 855771900465643546) (lf 12282388643) (lf 12282388643)) (lf 122610177917086) (lf 1138800)) (node (node (lf 102815008792731) (lf 8456699968) (lf 102815008792731) (lf 102815008792731)) (node (lf 1663171) (lf 891809490222497840) (lf 1663171) (lf 1663171)) (lf 66528037642313) (lf 128652189499498)) (node (node (lf 11476983971) (lf 1035947769116541018) (lf 11476983971) (lf 11476983971)) (lf 119311039013001) (lf 8121147495) (lf 125358553464916))))) (node (node (node (node (node (lf 90117) (lf 14228111444) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 1035953266674679908) (lf 55528894341157) (lf 55528894341157)) (lf 99740291179273090748661770) (lf 8523800631)) (node (node (lf 106507) (lf 94565516705836) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 666609717644263436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 5839167571) (lf 3309867)) (node (node (lf 10805715085) (lf 1026920777310011446) (lf 10805715085) (lf 10805715085)) (node (lf 3557179428) (lf 104465953931290) (lf 3557179428) (lf 3557179428)) (lf 14966988961) (lf 810733704162213916)) (node (node (lf 102815008776339) (lf 1026930672914841672) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235342531) (lf 111063426596938) (lf 15235342531) (lf 15235342531)) (lf 61030076604459) (lf 94568469331996))) (node (node (node (lf 1597573) (lf 15301853284) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 5903624711100845686792) (lf 125906229502117) (lf 125906229502117)) (lf 8634058124478159274122) (lf 3260675)) (node (node (lf 95118293082253) (lf 94566053969964) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 972881982512627724) (lf 95119232770189) (lf 95119232770189)) (lf 14564368595) (lf 3178833)) (node (node (lf 10403094675) (lf 1026920777310191670) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 104465954013220) (lf 105015777091751) (lf 105015777091751)) (lf 15504007363) (lf 900818890849321012)) (node (node (lf 88521223397517) (lf 1053952271484534856) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295867525) (lf 1071975470918910040) (lf 14295867525) (lf 14295867525)) (lf 69826572574827) (lf 100067638165556))) (node (node (node (lf 1409392645) (lf 8412535038512355262492) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298467) (lf 104465953783816) (lf 127005875298467) (lf 127005875298467)) (lf 6375989323) (lf 3260687)) (node (node (lf 647179) (lf 900818887292551220) (lf 647179) (lf 647179)) (node (lf 12819243183) (lf 828753600833699860) (lf 12819243183) (lf 12819243183)) (lf 66526426882121) (lf 3342697)) (node (node (lf 117108525670547) (lf 100064014827574) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 972878685722574886) (lf 1531963) (lf 1531963)) (lf 57731273252903) (lf 100064014286859)) (node (node (lf 10805829783) (lf 116556286312532) (lf 10805829783) (lf 10805829783)) (node (lf 127007486189767) (lf 909835983359918150) (lf 127007486189767) (lf 127007486189767)) (lf 131407344681134) (lf 12214730806))) (node (node (node (lf 319495) (lf 1026906484464451612) (lf 319495) (lf 319495)) (node (lf 101166882259080) (lf 972852293282758664) (lf 101166882259080) (lf 101166882259080)) (lf 1712209) (lf 3277083)) (node (node (lf 1433759) (lf 981883682867068980) (lf 1433759) (lf 1433759)) (node (lf 97318457409680) (lf 972881983183716374) (lf 97318457409680) (lf 97318457409680)) (lf 122060489244826) (lf 13422911560)) (node (node (lf 819742003734659206) (lf 116556286296128) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 860289795624386718) (lf 7453376411968333201450) (lf 860289795624386718) (lf 860289795624386718)) (lf 1108012517094375590) (lf 9060614230)) (node (node (lf 10805829789) (lf 126451354222678) (lf 10805829789) (lf 10805829789)) (lf 57729796874249) (lf 679987) (lf 13422477384)))) (node (node (node (node (lf 548871) (lf 917590) (lf 548871) (lf 548871)) (node (lf 12148056227) (lf 125352379547748) (lf 12148056227) (lf 12148056227)) (lf 120410416455883) (lf 16577773750)) (node (node (lf 1155211) (lf 8633977040986658373676) (lf 1155211) (lf 1155211)) (node (lf 8633913991695749628042) (lf 855768600991186956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14698586323) (lf 3326257)) (node (node (lf 11879456905) (lf 7822320307239519846454) (lf 11879456905) (lf 11879456905)) (node (lf 101716973740181) (lf 828753601639006240) (lf 101716973740181) (lf 101716973740181)) (lf 1777825) (lf 85771236016156)) (node (node (lf 6862900449933387776138) (lf 109959216545864) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14295834819) (lf 12752191592) (lf 14295834819) (lf 14295834819)) (lf 58830449360938) (lf 119857237147676))) (node (node (node (lf 1597575) (lf 983152) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 7674512142180183867400) (lf 1368103) (lf 1368103)) (lf 5369339916) (lf 3211529)) (node (node (lf 112710479093893) (lf 819754092523339828) (lf 112710479093893) (lf 112710479093893)) (node (lf 96768634470540) (lf 8191246158425383026700) (lf 96768634470540) (lf 96768634470540)) (lf 52232775721031) (lf 3293521)) (node (node (lf 12013723795) (lf 8412697182392592056374) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 7674737337554715590692) (lf 105015642841239) (lf 105015642841239)) (lf 8634112179769926238370) (lf 1026919680415924276)) (node (node (lf 87971467575444) (lf 109959619412040) (lf 87971467575444) (lf 87971467575444)) (node (lf 954875284611940484) (lf 972886383914582086) (lf 954875284611940484) (lf 954875284611940484)) (lf 69826438324327) (lf 125356405981236))) (node (node (node (lf 10000343173) (lf 837755300651417628) (lf 10000343173) (lf 10000343173)) (node (lf 11208532105) (lf 101164197412872) (lf 11208532105) (lf 11208532105)) (lf 7449862223) (lf 3195157)) (node (node (lf 81605370723245044590002182) (lf 7822338320538517733428) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 104463537602580) (lf 16040452267) (lf 16040452267)) (lf 14564368585) (lf 3309935)) (node (node (lf 117110136348821) (lf 981886981401952314) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959767066) (lf 972881984257458214) (lf 3959767066) (lf 3959767066)) (lf 65427854647335) (lf 102262098051083)) (node (node (lf 12819095707) (lf 1026937271326900308) (lf 12819095707) (lf 12819095707)) (node (lf 1035937878814244998) (lf 8191327255104513048646) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 62129856913457) (lf 12482953274))) (node (node (node (lf 1368199) (lf 85769960947740) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 5903624713299868942348) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 12396716465226540220432) (lf 3244321)) (node (node (lf 1187857) (lf 1035926877858742324) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 8191246163922941165590) (lf 3557187603) (lf 3557187603)) (lf 1826911) (lf 1106006)) (node (node (lf 819742003734659206) (lf 119854821228608) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015575691422) (lf 936849889374634032) (lf 105015575691422) (lf 105015575691422)) (lf 57731273498697) (lf 1035947767908483083)) (node (node (lf 2617548835) (lf 128651317035094) (lf 2617548835) (lf 2617548835)) (lf 14564270279) (lf 2023603) (lf 128656283091016)))) (node (node (node (node (lf 286739) (lf 126458467762266) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 126451891175526) (lf 125906229436579) (lf 125906229436579)) (lf 129207314784459) (lf 8121024600)) (node (node (lf 1155085) (lf 94566053756972) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 855771899526119436) (lf 24741897609229) (lf 24741897609229)) (lf 14698569875) (lf 3227975)) (node (node (lf 14027202705) (lf 900819989488533558) (lf 14027202705) (lf 14027202705)) (node (lf 101167217918100) (lf 104464342908960) (lf 101167217918100) (lf 101167217918100)) (lf 6913040483) (lf 1026915279751708683)) (node (node (lf 8043618172539877081226) (lf 8634103157169387765832) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15369674947) (lf 999907981276201030) (lf 15369674947) (lf 15369674947)) (lf 129207851638955) (lf 10469965852))) (node (node (node (lf 1335443) (lf 774704905331245084) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 8781316786604770230280) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 14027432077) (lf 3326217)) (node (node (lf 7526974222789667537028) (lf 819754096281436212) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 6272586620770541846548) (lf 3288719403) (lf 3288719403)) (lf 52232641470487) (lf 3277145)) (node (node (lf 7748434236364146507923) (lf 1026920778115612726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 972867686445547556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 57181383442468) (lf 98963563118599)) (node (node (lf 1302559) (lf 1026932872743518284) (lf 1302559) (lf 1302559)) (node (lf 1026937276964864132) (lf 111063425941578) (lf 1026937276964864132) (lf 1026937276964864132)) (lf 110620845065368920025317422) (lf 12080578612))) (node (node (node (lf 11074117765) (lf 900805695434719260) (lf 11074117765) (lf 11074117765)) (node (lf 12416589989) (lf 7674737322161552801800) (lf 12416589989) (lf 12416589989)) (lf 16040730831) (lf 3211543)) (node (node (lf 1433745) (lf 954862084565925940) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 891794097059708948) (lf 1450033) (lf 1450033)) (lf 51683154083914) (lf 3219847)) (node (node (lf 954862087519248530) (lf 1035930176393625658) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015911276699) (lf 891803992664358950) (lf 105015911276699) (lf 105015911276699)) (lf 127008828350631) (lf 5771886603)) (node (node (lf 14966841503) (lf 1053958869091172436) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 972891875701358672) (lf 48933703852103) (lf 48933703852103)) (lf 62129789796400) (lf 12483280954))) (node (node (node (lf 9740205138888510980100) (lf 8043591158634331406380) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 6493920523659648335884) (lf 129204361732267) (lf 129204361732267)) (lf 14027448525) (lf 3162407)) (node (node (lf 5435957261) (lf 98964503134260) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 8781623039076013375510) (lf 12148170915) (lf 12148170915)) (lf 12913288357382309134366) (lf 15301959780)) (node (node (lf 85232590831888008332066826) (lf 126451891093568) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362469408) (lf 104465416650800) (lf 4362469408) (lf 4362469408)) (lf 66528037642341) (lf 1053968765970890854)) (node (node (lf 11476967587) (lf 1026940569324912730) (lf 11476967587) (lf 11476967587)) (lf 14564335817) (lf 135255098540210) (lf 13691191372)))) (node (node (node (node (lf 1106053) (lf 126459138850916) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 128651317149802) (lf 12148056197) (lf 12148056197)) (lf 8043708269824413548682) (lf 3162371)) (node (node (lf 81000834017446539126980612) (lf 1026915281094344748) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741830492172) (lf 792710507210866700) (lf 24741830492172) (lf 24741830492172)) (lf 5906276434) (lf 3162443)) (node (node (lf 1812111379) (lf 8412670160794827784246) (lf 1812111379) (lf 1812111379)) (node (lf 30239925518358) (lf 891800694129475616) (lf 30239925518358) (lf 30239925518358)) (lf 15504023779) (lf 94567329038380)) (node (node (lf 15944730714125) (lf 8634112164368642523208) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369674953) (lf 114361558171728) (lf 15369674953) (lf 15369674953)) (lf 129207784521898) (lf 125355869110316))) (node (node (node (lf 1089541) (lf 6863008536317934354460) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 7969669054559328321544) (lf 15503515811) (lf 15503515811)) (lf 5436465223) (lf 3326221)) (node (node (lf 385041) (lf 954862082686713908) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 6272613642368306118676) (lf 7449468971) (lf 7449468971)) (lf 4353854988144777773078) (lf 3244383)) (node (node (lf 10182836931262867980292) (lf 1035927978309894198) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651826838) (lf 104465954029606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15369781412) (lf 837769590141796363)) (node (node (lf 2080595991) (lf 112158240014412) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 118760007336024) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407411994799) (lf 116560447045686))) (node (node (node (lf 1351813) (lf 85769423863836) (lf 1351813) (lf 1351813)) (node (lf 101166882275492) (lf 7969930263337716285448) (lf 101166882275492) (lf 101166882275492)) (lf 14966972615) (lf 3326231)) (node (node (lf 1695883) (lf 98964100268084) (lf 1695883) (lf 1695883)) (node (lf 62126769446929) (lf 6125012669280108625942) (lf 62126769446929) (lf 62126769446929)) (lf 122610245066907) (lf 12080734260)) (node (node (lf 10256632915856606773254) (lf 102263038083130) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466155454618) (lf 101166479114282) (lf 104466155454618) (lf 104466155454618)) (lf 135805189808295) (lf 109960223457352)) (node (node (lf 35736342732817) (lf 119854821228630) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933166964745) (lf 8781650096957661364312) (lf 48933166964745) (lf 48933166964745)) (lf 974931) (lf 917568))) (node (node (node (lf 9731907717) (lf 8043600165833586163756) (lf 9731907717) (lf 9731907717)) (node (lf 102816082649251) (lf 7453151215494289850380) (lf 102816082649251) (lf 102816082649251)) (lf 14027432081) (lf 3326247)) (node (node (lf 3288604689) (lf 837769593765707830) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 7453205266386399789082) (lf 12282388627) (lf 12282388627)) (lf 14967054545) (lf 1106040)) (node (node (lf 120407194837147) (lf 918844283200045128) (lf 120407194837147) (lf 120407194837147)) (node (lf 1728707) (lf 7969930285327948841008) (lf 1728707) (lf 1728707)) (lf 13282160193960349040712) (lf 128652189565034)) (node (node (lf 12013887651) (lf 1053962167626055770) (lf 12013887651) (lf 12013887651)) (lf 972891882211819656) (lf 8121147479) (lf 126458065109076))))) (node (node (node (node (node (lf 155653) (lf 15301640278) (lf 155653) (lf 155653)) (node (lf 10773132750418740527108) (lf 1035953267077333092) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 99740291233317385855918090) (lf 7986798679)) (node (node (lf 221195) (lf 7527172396562072010796) (lf 221195) (lf 221195)) (node (lf 8633859947400709554314) (lf 8781316788803793485836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 6107603027) (lf 3178801)) (node (node (lf 11879456909) (lf 100063074844726) (lf 11879456909) (lf 11879456909)) (node (lf 3557179412) (lf 7674737332057157451802) (lf 3557179412) (lf 3557179412)) (lf 1826977) (lf 900805696709787676)) (node (node (lf 120407194820755) (lf 1035937872303800392) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161633475) (lf 114361961480272) (lf 14161633475) (lf 14161633475)) (lf 58830516477995) (lf 109961632350236))) (node (node (node (lf 1138823) (lf 15435956326) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 6124985639985762959368) (lf 125905692565637) (lf 125905692565637)) (lf 1679437) (lf 3318163)) (node (node (lf 112710479126669) (lf 94566456623148) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 104463000731660) (lf 97318390243469) (lf 97318390243469)) (lf 14295916693) (lf 3211601)) (node (node (lf 12013707411) (lf 100063075024950) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 972878685588357156) (lf 105015777091735) (lf 105015777091735)) (lf 15504007331) (lf 918833289358835764)) (node (node (lf 86322065875085) (lf 1053952272021405768) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369609349) (lf 130854232637544) (lf 15369609349) (lf 15369609349)) (lf 69826572574823) (lf 109963242962996))) (node (node (node (lf 2483134469) (lf 819740901605031964) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 891813890416492552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7449731147) (lf 3293455)) (node (node (lf 385055) (lf 900818889037381684) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 104465953882132) (lf 16040468655) (lf 16040468655)) (lf 66526426865737) (lf 3162479)) (node (node (lf 117110136283283) (lf 102262098100282) (lf 117110136283283) (lf 117110136283283)) (node (lf 32439015923739) (lf 999900283486847014) (lf 32439015923739) (lf 32439015923739)) (lf 56631493189671) (lf 1035930175722176523)) (node (node (lf 12819112095) (lf 981901275053113428) (lf 12819112095) (lf 12819112095)) (node (lf 127007486173379) (lf 7969930297422576746566) (lf 127007486173379) (lf 127007486173379)) (lf 131407076245678) (lf 12214796342))) (node (node (node (lf 581639) (lf 1026906485001322524) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 999873891047030792) (lf 1400875) (lf 1400875)) (lf 62127843418185) (lf 3326235)) (node (node (lf 1695903) (lf 8486529193584326639668) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 104463671820310) (lf 1466419) (lf 1466419)) (lf 122060489179290) (lf 13691347020)) (node (node (lf 86871553228934) (lf 8053768256) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015844192430) (lf 7674737340853250474026) (lf 105015844192430) (lf 105015844192430)) (lf 1108016365720617126) (lf 9060679766)) (node (node (lf 10805813393) (lf 126451891093590) (lf 10805813393) (lf 10805813393)) (lf 57730333745161) (lf 64877763379250) (lf 119860189937736)))) (node (node (node (node (lf 155659) (lf 983126) (lf 155659) (lf 155659)) (node (lf 15369281699) (lf 125352782200932) (lf 15369281699) (lf 15369281699)) (lf 129206509478091) (lf 66528373178456)) (node (node (lf 1269899) (lf 900814490990870572) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 7453178237092054122508) (lf 1417261) (lf 1417261)) (lf 14295916739) (lf 3350935)) (node (node (lf 14026940553) (lf 900819986804178998) (lf 14026940553) (lf 14026940553)) (node (lf 99517816152213) (lf 792721502327144480) (lf 99517816152213) (lf 99517816152213)) (lf 1712289) (lf 810742494416699403)) (node (node (lf 8043492070650799079562) (lf 109959619199048) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15369576643) (lf 130854635896942) (lf 15369576643) (lf 15369576643)) (lf 131407411962059) (lf 125354795368476))) (node (node (node (lf 1204363) (lf 1032304) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 7969660047360073564168) (lf 56628540203047) (lf 56628540203047)) (lf 14027432139) (lf 3227913)) (node (node (lf 112711552835717) (lf 8043600170231632674868) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119165653132) (lf 891789699013197836) (lf 95119165653132) (lf 95119165653132)) (lf 52232775720983) (lf 3342673)) (node (node (lf 14161207443) (lf 981884781841825846) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 7969885242734605287460) (lf 105015642742935) (lf 105015642742935)) (lf 1876069) (lf 1035926877187244043)) (node (node (lf 87971467575436) (lf 109959619477576) (lf 87971467575436) (lf 87971467575436)) (node (lf 1026932878649868420) (lf 999907981678854214) (lf 1026932878649868420) (lf 1026932878649868420)) (lf 69826438291535) (lf 126455917625396))) (node (node (node (lf 11074084997) (lf 981870486714056732) (lf 11074084997) (lf 11074084997)) (node (lf 12416589991) (lf 972881982244192264) (lf 12416589991) (lf 12416589991)) (lf 14027448523) (lf 3227925)) (node (node (lf 1187979) (lf 918833288083767348) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 7674737328758622568468) (lf 12819226791) (lf 12819226791)) (lf 14564360392) (lf 3342703)) (node (node (lf 117110136283269) (lf 8486529196882861523002) (lf 117110136283269) (lf 117110136283269)) (node (lf 32438948806682) (lf 104464745562150) (lf 32438948806682) (lf 32438948806682)) (lf 4353927054535982596134) (lf 102263910432826)) (node (node (lf 14966579355) (lf 1026937271729553492) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177416278150) (lf 972886378143219782) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 62129856716849) (lf 125356808634426))) (node (node (node (lf 1630343) (lf 85770363600924) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 6051198665889813790732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 12396716465226540187664) (lf 3277089)) (node (node (lf 1140957193) (lf 1035926878395613236) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 891795196571336726) (lf 3959873587) (lf 3959873587)) (lf 69825364451415) (lf 1138774)) (node (node (lf 1269787) (lf 1035953265466703936) (lf 1269787) (lf 1269787)) (node (lf 860289795624386718) (lf 1071957878195994672) (lf 860289795624386718) (lf 860289795624386718)) (lf 66528037642343) (lf 1035947770391609434)) (node (node (lf 2885984291) (lf 8053981270) (lf 2885984291) (lf 2885984291)) (lf 13490512009) (lf 1859795) (lf 13422690376)))) (node (node (node (node (lf 548883) (lf 14630649946) (lf 548883) (lf 548883)) (node (lf 12148121765) (lf 126452293828710) (lf 12148121765) (lf 12148121765)) (lf 129206509461699) (lf 69826908110942)) (node (node (lf 42334217805837) (lf 94566456410156) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 7453205258689818394636) (lf 26941055082509) (lf 26941055082509)) (lf 981901281160872082) (lf 3260743)) (node (node (lf 7674638256168252833928) (lf 7822338321638029361206) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 99517749035156) (lf 7674737335355692335136) (lf 99517749035156) (lf 99517749035156)) (lf 7181475939) (lf 1035922481624170540)) (node (node (lf 1286173) (lf 1026930673720262728) (lf 1286173) (lf 1286173)) (node (lf 14295867593) (lf 108864000032838) (lf 14295867593) (lf 14295867593)) (lf 130857656139978) (lf 10470015004))) (node (node (node (lf 1597587) (lf 7822230220953321111580) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 828744803935240200) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 114362968260748) (lf 3178765)) (node (node (lf 7527046280383705464964) (lf 819754096684089396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 855768601528057876) (lf 3288719399) (lf 3288719399)) (lf 65427317907527) (lf 3342681)) (node (node (lf 1220629) (lf 1026920778652483638) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 828755801064947750) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6778798116) (lf 98963563118603)) (node (node (lf 2214846491) (lf 1026932873280389196) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 972891881472720976) (lf 1630279) (lf 1630279)) (lf 110621361578709332567638062) (lf 12080627764))) (node (node (node (lf 1155205) (lf 954848890426392604) (lf 1155205) (lf 1155205)) (node (lf 11879620745) (lf 7969885227341442498568) (lf 11879620745) (lf 11879620745)) (lf 13893198023) (lf 3227927)) (node (node (lf 1695889) (lf 954862085505450036) (lf 1695889) (lf 1695889)) (node (lf 35737416622125) (lf 936830093333495828) (lf 35737416622125) (lf 35737416622125)) (lf 51683154083866) (lf 9060401163)) (node (node (lf 954862087049461892) (lf 1035930176930496570) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911211163) (lf 972868785957175334) (lf 105015911211163) (lf 105015911211163)) (lf 135805726941383) (lf 125351036977163)) (node (node (lf 8191210140627843104918) (lf 116556286525524) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874311) (lf 8781623070961850581072) (lf 57729796874311) (lf 57729796874311)) (lf 62129789599792) (lf 14227767360))) (node (node (node (lf 9740205138888510980100) (lf 810742498980167724) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102815948431523) (lf 828743704692031500) (lf 102815948431523) (lf 102815948431523)) (lf 14027448521) (lf 3211559)) (node (node (lf 2214731785) (lf 98964503199796) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 6125039693076896153626) (lf 12148170899) (lf 12148170899)) (lf 14967070927) (lf 15436144742)) (node (node (lf 85232590957989897410068490) (lf 128650914381888) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 7674737344151785357360) (lf 5033746499) (lf 5033746499)) (lf 62129454227529) (lf 126451891093515)) (node (node (lf 12013838499) (lf 1026940569861783642) (lf 12013838499) (lf 12013838499)) (lf 14027399305) (lf 2023543) (lf 14227783764)))) (node (node (node (node (lf 1138821) (lf 128658162139236) (lf 1138821) (lf 1138821)) (node (lf 15369412773) (lf 8456700016) (lf 15369412773) (lf 15369412773)) (lf 8634004080183119200394) (lf 3187075)) (node (node (lf 81000834017453136398098442) (lf 1026915281496997932) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26391299260428) (lf 104465953816588) (lf 26391299260428) (lf 26391299260428)) (lf 48384216547348) (lf 3195211)) (node (node (lf 5570207763) (lf 8486457137089800208438) (lf 5570207763) (lf 5570207763)) (node (lf 64874877435942) (lf 8191291205416773091360) (lf 64874877435942) (lf 64874877435942)) (lf 15772459235) (lf 94567329103916)) (node (node (lf 18143888187405) (lf 1035937872975020104) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295834757) (lf 1071971072872398928) (lf 14295834757) (lf 14295834757)) (lf 1071985919098699946) (lf 11543642156))) (node (node (node (lf 872488965) (lf 819740898383806492) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 675614717875765256) (lf 12282355879) (lf 12282355879)) (lf 6376005711) (lf 3162383)) (node (node (lf 647185) (lf 981883680853590068) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 855771900062990356) (lf 7449468967) (lf 7449468967)) (lf 1777753) (lf 3318163)) (node (node (lf 10182981046450943836164) (lf 1053942376416755766) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 891813892429758502) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892455) (lf 100059853537291)) (node (node (lf 6375596059) (lf 112158642733132) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768226848774) (lf 1071975471321563224) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131407344877774) (lf 12214517814))) (node (node (node (lf 1105927) (lf 8412697168098940895260) (lf 1105927) (lf 1105927)) (node (lf 96768164659336) (lf 8191291192222633558024) (lf 96768164659336) (lf 96768164659336)) (lf 16040714439) (lf 3162395)) (node (node (lf 1302663) (lf 98964502921268) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795126800) (lf 6125039690877872898070) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 122610245001371) (lf 12483387450)) (node (node (lf 10256777031044682629126) (lf 109959216431168) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104466155389082) (lf 972881984525893674) (lf 104466155389082) (lf 104466155389082)) (lf 1108016365720846534) (lf 1035944469373550603)) (node (node (lf 1297054836638056464) (lf 125351842578518) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 57729259986953) (lf 1071975465952804952) (lf 57729259986953) (lf 57729259986953)) (lf 974899) (lf 983104))) (node (node (node (lf 13490004101) (lf 8412535047308448284716) (lf 13490004101) (lf 13490004101)) (node (lf 129204361715875) (lf 7674512144379207122956) (lf 129204361715875) (lf 129204361715875)) (lf 14027399313) (lf 3162411)) (node (node (lf 5436088337) (lf 900819985864589366) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 7969714100451206758426) (lf 12550824099) (lf 12550824099)) (lf 1827033) (lf 983051)) (node (node (lf 102814874558611) (lf 8634031099575349706824) (lf 102814874558611) (lf 102814874558611)) (node (lf 1859779) (lf 972874283515314224) (lf 1859779) (lf 1859779)) (lf 13282196226605860044872) (lf 9329115248)) (node (node (lf 15235113123) (lf 119854821408858) (lf 15235113123) (lf 15235113123)) (lf 1663051) (lf 8121147447) (lf 128657088397396))))) (node (node (node (node (node (lf 286725) (lf 15435874390) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 1053967664647323748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 99740291233317385788735498) (lf 7986667575)) (node (node (lf 352267) (lf 900814489246040108) (lf 352267) (lf 352267)) (node (lf 8633913991695816810634) (lf 7305586270103599759372) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 6107619411) (lf 3211569)) (node (node (lf 14026940557) (lf 100063611715638) (lf 14026940557) (lf 14026940557)) (node (lf 3557064724) (lf 891797395594592282) (lf 3557064724) (lf 3557064724)) (lf 1777873) (lf 1035913683047514123)) (node (node (lf 120409073901723) (lf 1053952271081717832) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235375299) (lf 118760007991384) (lf 15235375299) (lf 15235375299)) (lf 60480320979018) (lf 116558702215196))) (node (node (node (lf 1204359) (lf 15436021862) (lf 1204359) (lf 1204359)) (node (lf 125906229436549) (lf 7305577260705321746440) (lf 125906229436549) (lf 125906229436549)) (lf 44535388921869) (lf 3350935)) (node (node (lf 112711552868493) (lf 94566456688684) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768634470564) (lf 7674737324360576057356) (lf 96768634470564) (lf 96768634470564)) (lf 14564368533) (lf 3244369)) (node (node (lf 14161191059) (lf 100063611895862) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 972881984123240484) (lf 101717107859607) (lf 101717107859607)) (lf 15772442819) (lf 981883684142137396)) (node (node (lf 88521223348365) (lf 1053952272424058952) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369674885) (lf 909835989131280454) (lf 15369674885) (lf 15369674885)) (lf 62129856897071) (lf 116560312827956))) (node (node (node (lf 2483200005) (lf 819740902141902876) (lf 2483200005) (lf 2483200005)) (node (lf 11879637157) (lf 936849886690279432) (lf 11879637157) (lf 11879637157)) (lf 6375989319) (lf 3326223)) (node (node (lf 647199) (lf 900818889574252596) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 972878684514615316) (lf 11745452199) (lf 11745452199)) (lf 1549287205854937160) (lf 3244399)) (node (node (lf 99516339626117) (lf 900822188109135930) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959832618) (lf 101166210678822) (lf 3959832618) (lf 3959832618)) (lf 65428391780423) (lf 1035930178205564986)) (node (node (lf 14966595743) (lf 8486529211176512684116) (lf 14966595743) (lf 14966595743)) (node (lf 927851487757353094) (lf 8191291226307494019142) (lf 927851487757353094) (lf 927851487757353094)) (lf 1076488969238724782) (lf 12214845494))) (node (node (node (lf 1122439) (lf 1026906485403975708) (lf 1122439) (lf 1122439)) (node (lf 58826892337187) (lf 5534689831825006821388) (lf 58826892337187) (lf 58826892337187)) (lf 12396576851988690042896) (lf 3178785)) (node (node (lf 1695919) (lf 1026919678603984948) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 7674737329858134196246) (lf 3691421747) (lf 3691421747)) (lf 120410617757850) (lf 14228185172)) (node (node (lf 100065692762246) (lf 1026940568519524416) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015844192414) (lf 891806191687614506) (lf 105015844192414) (lf 105015844192414)) (lf 62129454243941) (lf 8456421387)) (node (node (lf 88521290514576) (lf 126452293746774) (lf 88521290514576) (lf 88521290514576)) (lf 396360752573235208) (lf 2023651) (lf 125357748158536)))) (node (node (node (node (lf 286731) (lf 1032278) (lf 286731) (lf 286731)) (node (lf 99517413499043) (lf 125352782266468) (lf 99517413499043) (lf 99517413499043)) (lf 120410282221763) (lf 8121139304)) (node (node (lf 1400971) (lf 900814491527741484) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 7969687071156861091852) (lf 26941055131685) (lf 26941055131685)) (lf 14295916691) (lf 3162439)) (node (node (lf 11879587985) (lf 900819988549009462) (lf 11879587985) (lf 11879587985)) (node (lf 101716973625493) (lf 104465953980448) (lf 101716973625493) (lf 101716973625493)) (lf 122060287901856) (lf 810742500255236140)) (node (node (lf 8043618172539944263818) (lf 981894677983346760) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14295867587) (lf 936857586492899398) (lf 14295867587) (lf 14295867587)) (lf 131407411962027) (lf 126454307012636))) (node (node (node (lf 1335435) (lf 1032312) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 8191020976244990836744) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 114912724082829) (lf 3260681)) (node (node (lf 112711552966797) (lf 8412535051706494795828) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768634421388) (lf 972854492306014220) (lf 96768634421388) (lf 96768634421388)) (lf 48934106488855) (lf 3178841)) (node (node (lf 12013756563) (lf 981884782378696758) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 8191246171619522560036) (lf 135802505322663) (lf 135802505322663)) (lf 57731139264549) (lf 1035926879670681652)) (node (node (lf 86321998758028) (lf 112158239801420) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026937276696379524) (lf 108864402686022) (lf 1026937276696379524) (lf 1026937276696379524)) (lf 69826438291503) (lf 128654940913716))) (node (node (node (lf 1122437) (lf 8043681221830785957916) (lf 1122437) (lf 1122437)) (node (lf 11879637129) (lf 999903580008464392) (lf 11879637129) (lf 11879637129)) (lf 14027448519) (lf 3326229)) (node (node (lf 1187975) (lf 954862082821095476) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 7969885233938512265236) (lf 16040452263) (lf 16040452263)) (lf 1794139) (lf 3252619)) (node (node (lf 810733704834072708) (lf 1026922977138868282) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 32438948806682) (lf 7674737338654227218470) (lf 32438948806682) (lf 32438948806682)) (lf 131407143526599) (lf 102263910498362)) (node (node (lf 12819095703) (lf 1035944470044786772) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 8781623065464292442182) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129454063665) (lf 12483166266))) (node (node (node (lf 1122313) (lf 7379508371979579588652) (lf 1122313) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 6124985642184786214924) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 12396716465226405969936) (lf 3326241)) (node (node (lf 2214731789) (lf 1053941276905127988) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 936831192845123606) (lf 12282405043) (lf 12282405043)) (lf 12913148743045081579550) (lf 14630871130)) (node (node (lf 50031738724379) (lf 125352379449408) (lf 50031738724379) (lf 50031738724379)) (node (lf 532528) (lf 891817191635730480) (lf 532528) (lf 532528)) (lf 62129454243913) (lf 119856096477274)) (node (node (lf 2886000675) (lf 8456634454) (lf 2886000675) (lf 2886000675)) (lf 114912455614601) (lf 1859763) (lf 13422755912)))) (node (node (node (node (lf 548899) (lf 14630715482) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 126452293894246) (lf 11611185285) (lf 11611185285)) (lf 129207314800843) (lf 8523792494)) (node (node (lf 80999653353768227677749252) (lf 981879284820557868) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26391299309604) (lf 7969714092754625363980) (lf 26391299309604) (lf 26391299309604)) (lf 1744981) (lf 3293511)) (node (node (lf 1204243) (lf 8412634131997808754742) (lf 1204243) (lf 1204243)) (node (lf 101167217803412) (lf 7969885240535582031904) (lf 101167217803412) (lf 101167217803412)) (lf 6778806339) (lf 94565516541959)) (node (node (lf 18143888236565) (lf 1026930674257133640) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369609417) (lf 1071965575314260038) (lf 15369609417) (lf 15369609417)) (lf 130857656139946) (lf 116559775957036))) (node (node (node (lf 1597603) (lf 8412526031313100505116) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 7305586267904576503816) (lf 11745419427) (lf 11745419427)) (lf 1695823) (lf 3195149)) (node (node (lf 7527046286980775231620) (lf 837768494254080052) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 7453178241490100633620) (lf 7449485359) (lf 7449485359)) (lf 52232641372183) (lf 3162463)) (node (node (lf 29139004465171) (lf 1035927977370370102) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 828759099599880230) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6980149284) (lf 98965375549492)) (node (node (lf 2214846487) (lf 1035940071998275660) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 999913479236993104) (lf 56630687899719) (lf 56630687899719)) (lf 110621361574202983892762670) (lf 102266795671606))) (node (node (node (lf 11074183301) (lf 954848890963263516) (lf 11074183301) (lf 11074183301)) (node (lf 12416491657) (lf 8191246156226359771144) (lf 12416491657) (lf 12416491657)) (lf 14966972619) (lf 3277079)) (node (node (lf 1302667) (lf 1026919677798563892) (lf 1302667) (lf 1302667)) (node (lf 62126769446959) (lf 972858890352525332) (lf 62126769446959) (lf 62126769446959)) (lf 50033282596890) (lf 10470121500)) (node (node (lf 7822230220957683957892) (lf 102262635364410) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 102816351084699) (lf 7305703380186586021930) (lf 102816351084699) (lf 102816351084699)) (lf 135805726941351) (lf 7516717067)) (node (node (lf 1318945) (lf 116556689178708) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 999913473465630800) (lf 44535120453641) (lf 44535120453641)) (lf 62129386946608) (lf 704576))) (node (node (node (lf 1188989884648439812) (lf 7379517379178834346028) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 129204227498147) (lf 855765302456254476) (lf 129204227498147) (lf 129204227498147)) (lf 14027432137) (lf 3227943)) (node (node (lf 3288473609) (lf 7822257256844736544822) (lf 3288473609) (lf 3288473609)) (node (lf 12550856883) (lf 6272613645666841002010) (lf 12550856883) (lf 12550856883)) (lf 14967070879) (lf 1106032)) (node (node (lf 87421711769747) (lf 8053981248) (lf 87421711769747) (lf 87421711769747)) (node (lf 1630403) (lf 7969885249331675054128) (lf 1630403) (lf 1630403)) (lf 66527500738633) (lf 126452293746699)) (node (node (lf 15235063971) (lf 1035947768579670106) (lf 15235063971) (lf 15235063971)) (lf 14564270217) (lf 8523817079) (lf 119860995244116)))) (node (node (node (node (lf 1204357) (lf 15301738596) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 5460866824533992112136) (lf 15369281669) (lf 15369281669)) (lf 8634058124478226456714) (lf 3195139)) (node (node (lf 81000834017453136196747268) (lf 1035922480349102124) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390292645) (lf 936849886958714892) (lf 97318390292645) (lf 97318390292645)) (lf 5704925204) (lf 3244363)) (node (node (lf 1812127763) (lf 954863184077553718) (lf 1812127763) (lf 1812127763)) (node (lf 64874877435926) (lf 972865487422292000) (lf 64874877435926) (lf 64874877435926)) (lf 15369789603) (lf 94566456066059)) (node (node (lf 15944663597068) (lf 1035937873511891016) (lf 15944663597068) (lf 15944663597068)) (node (lf 15369576581) (lf 999917876880851032) (lf 15369576581) (lf 15369576581)) (lf 1957999) (lf 11543707692))) (node (node (node (lf 1409359877) (lf 7379517370382741323804) (lf 1409359877) (lf 1409359877)) (node (lf 15503581351) (lf 7674566185375712411656) (lf 15503581351) (lf 15503581351)) (lf 7449747535) (lf 3211535)) (node (node (lf 253963) (lf 98963563216948) (lf 253963) (lf 253963)) (node (lf 11879702699) (lf 7453205263087864905748) (lf 11879702699) (lf 11879702699)) (lf 48934106603593) (lf 3342687)) (node (node (lf 10182981059645553156100) (lf 100063612108854) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12416639157) (lf 909828290939273254) (lf 12416639157) (lf 12416639157)) (lf 61029942616135) (lf 1026920777309929483)) (node (node (lf 6375596055) (lf 1053958868151484500) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 122058542219358) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407344877742) (lf 119858981978166))) (node (node (node (lf 73735) (lf 981870488190664732) (lf 73735) (lf 73735)) (node (lf 101166211170440) (lf 936823496263729160) (lf 101166211170440) (lf 101166211170440)) (lf 16040845519) (lf 3195163)) (node (node (lf 1433735) (lf 8412697181293080428596) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 828753600967917590) (lf 11879702701) (lf 11879702701)) (lf 120410684874907) (lf 1138752)) (node (node (lf 10256777044238822162438) (lf 1026937269984591936) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 102816283967642) (lf 104465013997610) (lf 102816283967642) (lf 102816283967642)) (lf 1108016365720846502) (lf 116555749425163)) (node (node (lf 10625612834976808796176) (lf 125352379449430) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 57730333810761) (lf 811091) (lf 1032256))) (node (node (node (lf 13490069641) (lf 819749697698054188) (lf 13490069641) (lf 13490069641)) (node (lf 129205167055019) (lf 7969660049559096819724) (lf 129205167055019) (lf 129205167055019)) (lf 941365585509941392) (lf 3195179)) (node (node (lf 5436219409) (lf 954863182198341686) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 828753601236353050) (lf 12550824083) (lf 12550824083)) (lf 14967054497) (lf 1138808)) (node (node (lf 120407060603027) (lf 954873079682203720) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 8781623053369664536624) (lf 13624729795) (lf 13624729795)) (lf 13282196226605860028488) (lf 8456634379)) (node (node (lf 8338730055520019054755) (lf 119855224127578) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 58829979623499) (lf 8523800679) (lf 14227996756))))))
set_option maxRecDepth 524288 in
private def p26666 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xef603283bc8467018c119423580c608d20b0c06102c10576030815c82bf01840af415b80c2056a200c0890801101604484048133020c04c409d81060272138c08704e1101e044840684df021c13746c18d9e1b02358c6cf0d611936367864c8d8b1b4464e461b8da2186a361c6d10d891a6e368869a8d1b1a3436646bf8d1a1b0a35ec68d0d7d1ad634686b48d5b1a3435646b38d7a1b2a338c6c90d6519b6364866c8c3f1b4c30f46238da619c200cc6230031187e30f80188c37186c00c4c4980c6312262ec11f00c23172640c1c51901308e0478c22984b023c6124bf580da2fd220dc091083502de04580b6816b022c05a4bef80d62fba20ec091083910860488420848b01ac122428b811e0a2a141c08f05050a160478284850f023c1434bf3811e2fca144c08f05110f2603683c882d701a40b5408180ce0202059c08b016502c604580b082cb01a40b24bed811a2fb20c6c08d0319062e046818a832302340c843cb80da0f2a1e6c06d0799303e1bf8c0e980b013c6024be180d62f8266ec2d11909336e293803898ef04840b3c06902cd2afe07b8c7682d301a40b4416380d2070c0b14a95952a06640cb8a7a952b2a540cd8abe99b301a40e181688c5b18b4367866b03b90f3e03683ce8d431a34350465d8da2197266bc08301e20a54022809699ab00d41d84cd3811a07346624cd1824600e2667c1c301d1333601b83b097f3013c5fc4ccb89de190e30086168463018c11840cb8c86032a4d8c427136133260898cc7889e03a2269c48709a533160898cc388a203a2660c5cd08d132fe3478628997b197c3484ca386ea328a349c6930195312615c8c489977044c31e4cb98d221a76369869c8c7b023c15f80e8883f024420f407580be032c31e86d10c5201d40038c4a98cf032c633815c996f0cb41b644238122108a65ac06b058203a2659c45f09f132c601e809a8d0331ec3404caf81ee110464f4cab8872017c1ba8caa995b017c655c3d7077532a607b84470a86327a323c6470195329e065863d0da218a403a4ca580be0572651c583080d328663d86a6993f0f74310c05f0c41327631e80ca896312c42f24c4b989608c2635c05f18d5326e07a807980be01e2635c04100e1315e07a82b50cf3017c63586bd0cf208bc009800718ad31ae02f86310cb231aa349c69304691a0e35e86829933048464a4c97858a170a64ac06903a2059234cc68d0d3118fe31f80ca97ff032c2368bff0c79192e01f805f01ea065c039864b0275324e02f80ed012e01cc648cc7b0c7109ae043826a991f1ab4346863a98e3022c08282a518e1189631286ac8c8b19140654c8d85d20c12645c1cb06d9322617683488c97192c369862a990f0ba41a44c419882225a642c45301d1320e03481cf064a058a640c10903cd31fe17483028cfb1b4433e46778d9e19da63ec66b18f71b3c3164c7780c631da343c0610196319c0b0467f8cfe1a1c16e4c798096306263bc03f00e118de3698636988f311c16e4c7180a602c2632c08700c607bc638826d0cea3186369867e8d27319433b467380c631c2313c049009606ba312c0cb0c4e191a30ec6730cf2187431286290d2e3182320c64101951886065863d0c82187431086290d263186630807498eb1b3c3494c73839e01a4192816898e307bc1184c6f86ea12dc1df4c6d81d200b40b24c6b80e200140ad46878da61a1a634c091089a03a2631cc6301951956367865498cf1954632c6cf0c81318e321865702b51a26312868898c300241dd46518da2194262fc061008203d4622c0710196311431446638d92198a629cc530ce531760dd815a98b71b44339465f8da6197a347c6d10d1d063e046818e98b3032c31e861d0cce077262bc15b00e231563288c538da218a2628c6d30c9530360488c0c989f189433c4c4d8a2a161a625c679019618943224193811a064a624c1ef045d064e0948192988f032c3428c458da218f2621c5f70c2d31062768892987f17fc30b4c3d811a064a61dc45b09f130e6261889486cf17dc307436586ce038c1b24c378af2183261ac5f70c3130ce169836e98630bbc1894c2f83ee00e2616c6030c3130ae098812f0be530a61ad835d05fa0a12295c033006a14aa613c0a503ca06b2612c2c90505308e16382849843180c18e4bfb8906126a4ddc01f006a0eaa4dcc35b06be023c0f982c9050926de1bf8bfa9367024422a837f084526c64d889b30ace15cc4dc49b3937615a44db49b1936a26cc2b689b094b7308452d83d514a9308660d8a5f07b2294a60fc2dd183b19cc368868498370f7c1e98a58878f01b41e34c1980ce04240404c1780120014000843b07a612bc1dc815d182b1a5432bc6c90cad304e17883109823036c070803883ef07d40fb85f2981f01b422a83c6981b115c2114c0b8212070c0f34c0988be03a224ac1270929301e21c846a980b042403383f701011ade36886b6980704840a84c01821e0b8a5ffc6d10d452ff616285c497f7024422a841a97ef02441bc8bf697f3019c08683f501012fde216844d08352fd622783ef078d084e11382130071134e1ff84d297e707e41414bf187fe135a5f7c55917c111d623a847d01d12fb6098818c97d717f43084be9891a123c01c4be78c222f962ee83028baf0b642eb4be385da0d1a5f0c1f9058e09125efc2d9052d) (q (ReplayFast.packedGroup 6 0x389e59a8b3f0b062d22111c08b011e088c1564e25842a0aa2711c215062d35466a880729c43024404584349c3f11942e84e1d812202342724e1b8ae6183a70bc091011e346c0458031003a385a70cc21d0a75385e21a8477075d38562b98e138bfa183a708c2e70609383e045808d035d3836359864485272a941498b28957714542994a9184d22a260478a89152206640cd8aba95232a24045808f14e2065c5484af98122023457c4e0b8dae1b6c09c86e89c0f04d4182458b8a2a09a41ff858a9ae3022c04681ac9607080463f4af98916139a57bc08b011e0ab2559c16f16052a26045808f011a2a2457b819d15652af62208d70952708541564a8b9516381c55e819b15252a2e5458af89c1300f40398c910d992ad6242849c95172ad40ce8a8a9c0f065c0cc8a76952f066c54b4e0580aa02d2701c5ab187d3806134834683fb07ec0fe85f29bff021c1598644997311041ba83bf1972101a6fec44506ea15241df4dfb823e319a6fcc105054202d26fbc1cb06aa062a6fac10f1be707140744df1821e071c0744def857e0a7c6f6c1f3050537ae02680809bd315dc2b9899c9bcf15b42b88569132937962b985369bc7145429a4de185b20dba6efc5ff0c31359e6b383b89bbb04440818a7c864310ec1eb8d6707790c6e18d85dd064119fe2c1867e9bb700f421380989bb313442004dd780ae05526eac5590489374e0dd811f02e1374665084689b9f339c31c4dcd811e0b240744dcb8232047c5344c6780c2319a6e4c68104d5371e0f7826a9b8b016c01c4dc38a4618242f94dc181aa034c2e14dbf856607b4147826c9b7b112429f83ba9b770724094816a9b1b11546c64db986aa3092215c095085536de08280b496c309a42d18b609b6b02bc0d84bfd88be2ff26d9c5130a6536be10a831082b3048c0c5415382b2007c0a947758b46185a26bc4d70ee93686164836a9b2b13d420e4d8d86fe0f222f0c0af055d0ece2f0853487530ea401183b29aff041c05a475d80aa10c4383c3790755135e26b87070eba368425e8d9509511dde24584a88e0f1ddc2fb87070c211dae178835e8ec3020c0438d8c8e8b0b9c18f472d8bda14ec02d837b07551c1e260876089af1d143b58135010a02240418d7f09ae067c3ae85e30e5a1c1a3a2cdaf026a1d126d8c27906bd1d163bb80850106067c3838da90e8a060461a84eb09c536be09a848109161d743b08dad898212726d5c51d0b2936a604280870695369e20984e09b4b06042714da38a3e00e26d0cd9f0eed365604280890902122c6ca4d9f8bee18426cec2c906d1366e10a83148e5b052c3964d998bb214c2396c3050e59365e24584e09b2b135c3b54d938bf618426c8c1e503c603a26c7c14b0629363616c82989b1713043084d89843a0c426c3c2790b2d361628e853a869b0ba41a64d8383e60a126c0c5150b1535fe24284d699170b241aa8c8a9afb018c34b8c75189e190400782309af7022c08180e89af30ddc1f583c69aef01540594d7586f2108a6b9c6370d2135c61ba83dd1adf359c1dd44db8382079426d4d6d838e04446614d6b80c212dc6328c1502c135a629085949acf32fc0394d65809202ca6b1c1c90252062a26dc4db17d9358606a80d31a0614842e14d5f8b9214fc2d94d25812e34940ee4d5d825e0bc40c54d5b8316063c09884e08cff0a3c0f6867e99b714a466d4d598a7a33c26abc035024a049c1e78d558a9e15542f94d538a7a0f321c1c383070217ca6a8cc530461353e22783c89a9b10cc0594d4b83d631ac629822e9a930bbc1884d47887a1b126a2c2c305c5350e02a80b09a830c640b44d3f9922026269ec19903b934ee16282e284e30ae40f7808700c609c2667c069199d34e607181e69a6f0aec3204d35887e1b12699c36906d60bdc1af4d318586074c6624d2f83a63022696c15102b204941884d2b8b8a170c694c5210b3533760e7806919b9349e29e83c89a4b18dc3344d2399be0eba690c231002e0eea68fc45f1a05347615a85410b9616ca604c2d11811346e28e859a9a3301e465084669a2f0ddc68ac45b078d344e2278d0a9a23113c1e3401982ba195c00c4d0f89ce13e2686c2e9068d342e1bb83c69a1300dc1d64c1f856a15042e58c1f0461341e25b81609a0b0504105803884e31914627868304e1340e16885c49a03074c6574271845e09c418c8cea99ff073c0b44cfd8a7a0f3a67dc34302e133e60fb822899ef314c6244cf598f601ca679c45d079932c607b83e1196133c61bb83ce99df0b44676c45d01d119fe159867f04d933ae1a1836299d331ec03c4ce798f601c2672c107086602d2671c377075d3386316807099bf0df41bd85f2999306f43624cb18b9a10fc2344caf85a20daa656c2e7060532a60908164994b121424d433b87a20f32199c3330bd60cea625c06318951a4e0318692994702246574c9d856a32a230ec0650c39317e0db8c5e992710f42364c6f8112328a632c44318dd192e08d864a98af020c6494c1b80da3322369c1b719491b460db8c568d9f10ec65646cd810632c2365c2b918c91b261f08c1a80e3017c038407780be01da039c05f00e505c60428170845f018c117409b8106026a04fc083013d09b6043826c82e702140b94175810a05d21ddc0650775025e04180968807022420143b980ca0ee21dfc065077d) (ReplayFast.packedGroup 6 0x3ec6334a3384d61a0c6ff4a2d8632322a515c19d032e2a3a514c1bf144f12dc0ae43e7885a2fdc070c7770755006e1f380e1003528960df815a94430b641b940e180da142c2868a2e80370f9c036801b163601b41f283e3162e141c58a401b94420f9c1f1801b01c203d401f8a2500da01a45764a21803628841f380e100d201b4573805d836e03d401f8ce0803728841f380e101ea0374067806d00d6009c00d8195033a065c02e8b4f154e2c14058818b051a0d0c5138c7105422cac5b28c6b03d60ae46e44a27804e03740c5834300da01ac5a78b7514562afc3148ba90cfa37dc6e38b6480bb0f9c036806907c62bb41f383e300da01ac5a980e1032a0f9c1f18a29033a01b455683e701c2033c00d80b30162017463882a107c601b45198431145a2cc45b38089144d28ce21c8431145b01b45e1405d804e03740c583e300da28ac5198a2d00ba10e45e14a33819e006c518c431016528b6043808916c60d545d34a2b80da009c15a82b916de37dc5ab405d836e03d401f805d188928a60cb806d160d289e15c8c5e944b06dc6704a23836e03d46704a21944206dc034806d037214045754a2187ce038407a803f1442339c3354a2187ce03d40ee80e114420674034806d150e1404555850714ca2aa2510c195019e006c6a643e787ce1baa36ac19d01de02621f3c06700da0f9c52986d50d92295236ac4bd0df617ec61b86f687cf1b5425e846307cd1b56033806d00d228dc52a84ad0a02295a316c2950135038636a862d07a201a4015801b144e03841d584a714420f7455884b70dd5288603383d10056006c1d584a71cf6141c51540e18daa0f4456c862d144e1b545578a2101c20f742838ad481c306fc212844701c2037c035806700ba28ac5128a2d146210b421985090a8628a450f8a2318ca0dd4077869118ea1a743208403057a16042e18a329443019c0348a2107ba2ac2557ca2700ce0f5c1ea8a308c4b18942354a2d8106022450f84311451289e0368067145a2abc5668acf144d2abe36a83d115b129662d28c3e945b141c36a47638cb61af427946d580d21d8c52c83dd07b62bc43168a2d0ec629641ee83db155e1b545be4aaf80d62d5252cc76300da01ac52c8b5107ca2d4a52cc76300da01a452c8ae907ca2bb252cca2d0ec601b452c8b7707ca2de252cc2b50ec603dc31681bf0cf20c6452c8a65895a1baa52cc06d1756037c06e836a8dab111c02e81bf096e1b543b2c0f7056a1b146338629000a01c23b1c06d00ce1d943b18a548ecb18b458c806d00d2019c3b24a3587ba0f6c56b4a2d80da01a40338a2d1d0a291451a8e8d149128b6516862d07a2038406f80cf08fe094c171850d084a0a3452c876307ba0f6c2198b1f1666299455747638c5a01a40338b191476298c25b8762963301a403383d91d1a28f252cc0cf07a2038423f806d00d2019c58c8a550ecb28dc52c84ad0ec71d8c2bc876496331094036843316320f945968b1714ca2aa258cc06d16362cc45568a6581ea01046358c91013528b60368067145a1b2458c8a6514a52c661ec83db14bd28b658c8a2d14c92c66036806714b6298a569c1ef189529861ed8a2d87ba0f5c5e9462d8c5a29845164673857219ca530c06d14c229942808bcb07ca2f42532c06d145d29861eb83dd07b62f642808bd2945b18b40368067145a296c52c806d00ce296c531806d00ce296c1e98a5e945b18b4280806d00ce298452b83d914c918b6283862d00ce28b456984fd14c92b6625384cc95a7019c1ea84fd14b928b6316806d00ce13f452b462d945a13f4036862d0a16141c569462d80da01a4013801b01ea2b645c98aeb094e06dc0aa8151061e06543168b2e95b30f5c1ee850717ad18b63168c6a95a72c741eb8b1895a317741824a2f945e0f841f18bcc945f2f141f28bc8945b01b40338a2d144e28bc5668acf87c62b4a517ca2d00ce01b45138ad115a60f9427d8ace945b28b41eb83dd07b62b5c56a84fb15b128b60338a2f00ce01a45108e8d1d1628b2746c4af0dd53a2e27d8e7b14553a2634a8c750cae1904006815c8acb146c29d45618aca179c2b04af5836e2bd2742c06d1d0a0f94743c3db17293a165c883dd17413a0e2fb86149d03104c2ca4e7f83d639a273ec375080137ee0dd8dfa9cf701b40338a3107aa289a6b7c017000e35ba73cc06d00d2019c51e83d5146d39de21283b09ae735cc04c4e7587ae0f54532422d98d618a411686c49ce717fc2d286149ce306040d546f58dea1b841db86ea9cdf01b40358e6d8a36158a735c62f0d2a0f5c1dc800900e539a615a8c4a8c3b18741184e678bda17c40ff4e6583920592731c1eb1cc30af41184e5f88ce33d667a86a69cbb012408080809cb711741e44e598a42167272bc5b90a42157265bc2cd196d395606a80d30b8d394e2188e5186f2106a727c11b033605ca726c4d102e9392e03081bf0c8939261c385f29c8f033c066837900b200e2722c059075a0ec425383fa9c1b38342d94e43835a06c40918c3c98db01a46364e418ae60d9a71fc5150a6138f62ed849c9c7714cc2ec860e9c7307146e64e378bee183271ac5df0a691c1e29d805b0e0d38ce28e82730b2d38c620684349c5f0bd40a283149c5b168428c85869c5702bc155439f871a0e7c01c4cd5803e3352714c055016d34a6048808f1a51))) (q (q (ReplayFast.packedGroup 6 0x18046c08ef11389120e4f889d90906229c24e81351bc60804101831511e936060c0835b06be09941648bfb09ee360457e4f2d81aa13e25fdcee303023adc613802901d2102c27a8afc890f2fec4ed4485890a121a23dc47b08e603a277fc14b1dfd3cae2f6848d1d912a9e2918aa69e5312a424680de9e27168c7894f2784060eca06fc20b04360cfc06f4f258416086c01c4f238c12090429183c10ac53c864a088a59d2a229278fc36b1e3b0b4416685609e33060478c4f1b91ea3a544a14f1993720cfc6094f1797d6364c4914f15991e119a789c5731e213b0676088ee8bb317642994f119576174c14785889e1f086c18a4a33856628ca786c5731d4938fe2ba8e3e9dab00cc76a4f0b8c023bc62768ef0815702ac0d84f098b4616226c0c3fd1b013c1e2ba8ea48b1314542c4447985c60972238c47108f133b60368cec9e0b080c1814f0387060f3a77ec02100663bf2780c1ab035a01440aa4eff867e0c4a76bc1a50629037e1788ee300723b5c06f836b162d3bf60aa8eea9df73bac77cc055035d3bde2d18d5e9b430d7c6d0835a9deb168416c85d29de70afc1ac4ef18b461852777c45708393bb60f98ece9dd706ac0d78103016917462d185d09dd3008401b83aa9dcf18442ed849a923b17f42fc891c940f0b9c2fe831c8dc3035c503401b80361b8276fced306b13b5e76f8ed69dcb023406b80d906d63b6a771c08d005e3ada49dc5f70bfa17e449d4ee18ac6157411f85c29dbf037c1424edd838a06aa76dc35b06ba023c7694ed9811a023c1ae4ed79da600e476ac17d1d6d3b4e17e82ff00713b4650c82d911413b3e15f82849d9b15e43094ecb8c12090428d855e8a330ffc28c4bd7826a2f5a764c5630abe30a622e83c6940f038c0e98c2886e70b641b945d585b217524d1c465085510861bc84209327268c2b985791325268e503857713453b1e1018de49d8b17ec3074ec380a202c2760ce9512793afe1278560925f24bc74a88969d7b182429285f29d770dac6144eb980a204140584eb786be0d6c16482849d6b17e42fd89e69d6717bc1ac4eb18eee0de402c83ac8a3f147c106853a95a32b443084eaf9c222fac09a84bd09513ab61b58358890f121c4e14eab890a120c4ed4ea98d661a5a1d9c3b306053a9e14283589d4b080c55d4ea38bd617bc2ae4ea1896e2a021b0c3611b990dce1b98ea10539368e29d83a51b453a860ce83069d3f3a4c6564e9d840214ea745c6091d153a6e0eb83729d330b2c1ac40b780a602da74bc59f1abd3a561018cac9c930e147244e938402159228cc5190b56161a14dc095053510a604a84289d23014c0594e8f85ce39ea746c2d3054d3a2e12085629d0b04e42f14e7b84020c0a73cc4930312138a2f1c5e3093d370e17b8dc29cd70dfc22a841c9ccb0d7c1ac81cb03193986261860c9cbf182c2f94e4d83ce143a6ffc57906cd37de3008df589da18626f4c0d501ca079a6f3c0e506d537562d18dc989da3a0a668c09109520de46684dc78aea14da6d6c08104c11d6e00d875a9adf072c1b44d6b806630f223cc47901d135960eb83709abf180c30b4d57848215826a6c179035934962bc860e9a0b15b43074987898213144c34ce78ada0d9a670c4c1098a262265bc1c902520632649c4590b85324628985670a61320e2d185ab133928be2768c2c8d9328bc3644c238906308a637c02901be0a2a632c5a31d05266e4cd89a298af13046c94c23827236b2604c1391c212fce2ef849a97b307040744bd784020c1a5e8c139060d2f3610c853a97970ccc3054bc9974e15825e2c1f9058e0a2a5e1c12302ad2ea617082ae8bc7178c1824ba78596170a45acbeb11692e4e07c8e5e96f303bc6924b7784363412557c0f9155d28ee2b48a3a96eb03e47354b6f81ea0772279c43d09e50c8607c832096cf06fc6b54b658892357a5b1c45d1aad2ac60458ab08c5b01143164b57837a39325aac5691bd12d4e1618df496a303f46494b4f888231ba599c06518c92cc601e8c56965f073452946d580861b52596c1c302c92cae0e78cb6963b04a47324b1b8ace36ca58cc2cf1ba91b3607686cc962f0bc41ac4b15858e2fca583c3790839107e20f841d006e0e146d28288960b152430e4afd83021392578c18115df138c2f8835e869b0214043834c95db117c16580e895d7116c6bc4ae9826a0c1a573c18115552b662b9861295ab35bc1194acf8bde158a54bc0f70c3928ae178835a8c3b35bc30e47878f0e1e1426287928ddb28ac54b8afc8dd31bfc37484c10dd92b3630285fb0c02285a530c113021e143a52fc4ed09a515be2ba856f0af2280a4d0c99b134216844d3499b8b4a168c4cd4a5b8fde15b43f44a2f945e296a364ca2f14be1b245314a2f94c228ba55fc5670aea15cc4cf4991932e379c4c84ab180ce04046044aaf87c211b2556c1011ac92aae24584e2955307340ac4aa78a4a00e2547c35f06d92a1e0fc8c2294cb04a46414a558a4e10442ca45bf83e209122dec5bd01ce16fa51ec279054d28ee2fc860e94730b9c2f244b98a92398200dc069003612e451c8a3b07b60f745784a3b80d2019c51d83d9147928e6283806900ce12e452a8e791471295600d84b900d20f5c1ee8aee8deb068c05944b980360f44036806b0dd61bd425b84b90ac2167c30a870094a713740c64a37836e) (ReplayFast.packedGroup 6 0xe9c4784c0d838230f25fdc1b1035a048c6eb4bf180b205525cfc1c5035126be01c817d1db5089e11389ae964b06c40d6814116492e66134829696b30a3c1b74b25811a00e2577cd6b050527ae04889ea95d3074c1ad479982fe1e62566c2bf058a165a4f8c1f3051127be178831293d70de401c49e5823205724edc58304d90e161c2841a912718646168892919b03447964745959a23320bbc1770356070c09946038c061d124e9c4b71bf5270e249817f1b0226fe27084e3083a05fc608417b82f6138a4d7c213125e26ba4dec60911ea17ca4d7c1410625264e01f8072930f0ddc4974981867225f609685f292eb0f541f18a44927b050401c492f85e60bd401c48f1872623c2493c93b0c2123d617c88f49217015467248f585f600e23b2c0630ec923c60a58e2f062a0bcc01c48ef82960c5a1b0c3610fb9236e5f48039028612a2464c0af0869224e2ff8938911b049409385f290eb17dc77847fd85f60cd23f5c51d17991f5e6c880e90146390a3ccc49309c51d6e30783671d69135628e82790b2e13540c08aef06ba0b440e98d3289ab135413c80af04320ab226ac279090714742cd8597083f116472843618faa13043eb402b8532107c1ca802b06c2264c1b3887486c320a4015c299097a00ac20f839506c21ff424184d50fd61e643ad888c8f33130c3cc475b910e375444444d589aa1d6c1b385770fd91d6e4f784c3135513567868f1309a9120e17b8efe883f0a6425e802b06c21d6c20f84828eb70a643fe875b1101202622d83fa8ffb0a6401584bd06c21b844ed88a71bee224a20fc7fd098220221b0c2f70302107c613835f1d6e0d6c239802906c11d6e3ad84c1101e3c4c405475b90063c4c3ff46e1905637843ee441f83020d7c75b86e104f62fea06fc0df086910266fb89e481bf35d42048c0c80570a64015841f072a037c3f585f70eb6183a3f5cc391121037e14c84bd0056107c06f87ea90eb269c26189ea8fd70e543f544d59192130c46e441f8056107c3d08e410f39107e20f802b10ea0a6220fc02b053212f44788477083e135446d88e3898a1fd246dc7e309ab130426184d48fd71fac40488db0aee3a943d448db921a3a5446147eb89861fb43f58f0d0f4922063cb84c10f3121d644088751382385448c4881898220244058f0d0f5121d62fd8e1b0ffd107e4c3897d098626fa015c29900562e6420f88a711463bdc440441f9732236c1ca887511de3a5449f841f1221236e25e88db127a143448548db9732145446d892f13a60b9c4a18df7124d236e46d88e31bee23d249ec1810dc2270c6d046e18dc2078c287402b853200ac49e84be921706040d68501085e2bf225fc4bf100113564bf890b1dee2602242c48509a912fe3f784bf101924f614c84bd08ee23c6178893d0a1e25d46d0818109f2039c22b88f11dae10d249ec2f103c6225c6d083150302068c47880e71aea10d2478c36b1b062c5a477c9ad114e3c1c50e42998532184c14c88eb8ae627a2463c5f70bfa2502450c5690ae623aa3adc5770ae62232269c18109cd0a663ad82f705322284463848305321d6c17b88a1118e27c447884d2918f122c0c08eb7006e3652450c9f1118e228479388ee918f0a641ca87ef105620bc20f879e912f078c0d08da08eb70a644f888c70eb62e6444b85f105ca24f42548e0709a5225e14c89f1118e1d6c5cc8ec109a624bc44b89af06822c944dc8179137a13e4073845f08ae360c5ac49bd8a1e2ba40d881071c0926be0f18505068236845cf816d034212a424089bd17e213b44d7475b8eb63b041a08ca512ea13e4073836b170d3aee2e68624994b2e643ad8ec113b63aec2878477194a21d2760c18115ce25d46d04ebb8eb63aec5cc475b872a0e8c1c7875b1dca3b4a75dc1e31b4206044ed880d10563c2c41749bd93fe2fc44de48cd8bfe2792269c8db11c623d427688db11c6134c4664d9595ce36066ca84e6994b1e7c78282e71286249c785893e9747034c068836a91e3225c6f148c7853213f45738483053227c426588750766225e1018893112e37dc453487591e221d4463841f11e92e6676088a096b30d045d18b9916b2160c4144ad986ee0f2a517c2611bd6096a2b5c56b142527c6178829902960c4c19f802a93b7276c4ff402b81be0bc40a58315137205e4285802b0362014c10580b501a60dac1428b1681bf0bc40a58315137205e41898ed51e5100ae178814b062a26e40bc83131daa3b8c4f8802b01bd27c61c78f248bb31764306429993e20a624fdcf25062127c656c89e98c2222ce2fb85fb13dd0a664598298927b0bdc2f881811b4a139c27b84f50a0a024420e81ad1d76008c06980b491670bdc17882e51166270c4e9851513d227ec49e8a2f1435274e49784850bca3bc478d88a693870bc417f85f1030236942828f00916723bc47888b31dee23d220fc5750b463c4214cc2991386107c243cca5090d107e0c0835f083e368478c81811dfa3ada4e2c8a712f2378450e441f81ca13dc20f8afc9387270c4ec89d31bee27124e9c9d313b206041af82650b12168c4ea497582f21b82241c9e9143637dc4fd4299890627a44ba8a1b1bee27ec76888a103023adc1af827b04ca2fec0f181ad01260a62241c48313e236044ed84850935276e4ed89fd0c021dd2778c6010c06249a4f8c9c313aa)) (q (ReplayFast.packedGroup 6 0x5a2393cdbb14d11c8e01285c90b9629f453982c318351c6e152890a8b7f16fc131471588760f4c236470f81da3822385c0f907c21c2667a846c8e0b323c234470398ce359c37cc01507711bce1af81cb06b11b96097818a8dc7043476b46df809e020236dc20d1b0909a652e83dd178d088e0a58e0e833f0904130415584aa0fea012c6ff0116023436f81550de63e4c01286db033e1c9c39b87311f4e15b40d4872f0e06146c5448bcd04d21c3a0cfc0250de61b7c37f819f1f4e1be43b7856d0aca1db20cfc6f304461b6c1a18f930dbe067c37f46db8e0a055436d40258dbe00b400e84cf004a1b8c6b8814e804b009437986ff0ed61d342b68e190e8d009626780250dca1b8e36f808b011a06a43798f9302aa1cac37146e58dbe00941a186f31f261bfc111819f8e3615b470c808b011a06a4384877315221c52012c1550dbe00940458031003a00bc0cf86e50e6e2c9438546e5833e1bcc0aa86df0dfe00940458031005a007401785790dca3e9237cc21d0de51b96372839b0e451b960a586f8833f04d4379802d003a06540b7814f02a2088c1d0819f0dca025436c471b811602340d4870b0e362a22392c33f18611c163b586dc8ddb022c0478a928dc71c9c38187250e620ffc37146e98dda2ae2371c0910116023454a86e315f6067454646e38122022c0468a95156d055636f86ff0dd21b8c180801d005a0554045808d0352382c56846f987361c12379c6ff0df215cc37946e98dd21b8e37f86f90af215cc379839b0dc51cae37f87370ae615e439583970e45359626584a88dbf359436f4fa795f200940458031005a00740178fa582a22c940aa4fa382de32227d0c33f05de362272cc091011e3962154c24d05513e7e6958598997b092c2b24acf8bd62b3a599c091011e166a3b5c08f011a1daa3bccb33197a2d5a38dc71b0ef209a43a64d4f9b1a353c21a4c6f855a0abc637863c9f3b00d42488f5989ce3d642704f9b85420b0c1af81cb01d13e667cb82751dbd3e5e01c81891db53e5628e803504f20bfc6c38d1b06be11640c4841a9f27023c0488d1a9f2309e451e82ad020a02ca175c215054d04de17581370609340e22c8d029f1f04246f548e58ad22092450c8a111ca15b4473415f8232057a119c1eb046501de03b8cbf997e3c6a7c6ccbf00ed3e161fd8f85086710cc6bb4f8b81e63c6c2138d729f13109c5c94f878fda15cc3f349cf8f66080c41049c9939215a44e74f85820e04041fd433d8c120cf277ec5210b2d3b1e5f1836f1d1b09947464ec185a63bf2684c3350672073c4c081649553139c55484e09673080c71d4afd80423422574c45f1d8128fe2098afc90c30734574485d8762132c1d6484d81ee2132427c2bb05720acc59c484d81f603fc51f478980be03dc15980ca8c9b0d7c18582ff02a9175e2b98860827f125c0ce8793033a04fc6fb8788827f067409f885d0f1104fe0ce804301de175c09f864d0cd607740dc8f848baf04d43bb884d033a010c07781d71f0a13ac0dc850f16f20774231866910be18dc2eb8ec70af2213a7c2cc35033a1e4a42ec4bd1b261e4a427c84f07362172426c19d026a1ddc4264dd5809237526bfc0531afd145e14a8017001219d431182070a2e14c27c1c123024e138a6a4c33f1a913e065c0854316753dfe52c882e9e9b150c7a64b0588922c127bec0ed00e52b06165828a957329fc55c819915813dee02080729ef30b442e14f77807a025a7bac11f02b93b1e6f28ec7008a025a7b9c88d029d3dc608f81729edf07f41414f6d88ae13747284d5b83960d546ad4f6b88ae39427b4c03d14453d9e25784c69ecb0fa46894f63807a01ca7b0c0d101ca11fa7afc4af0fc53d762268b069c7f20844158e3f10513d6e0c58f55803e3d527acc1cd03153d5e0e881689e87016c01c83931e853d5601a83ac9ea703f40ee4f5198e20a840ff4f4f88aa0dfc1e7457b8a82398c33d86bf0af53d366be83bb1e9700447a4c01718953d1e1e984669e8b0de47774ea99d5216ca2dbc44b0b6d333620984e68453016c66682289e87016c11445d98ae617627a0c14b18610e1e2f684e309ce0e1c7774f3f88ae106a79ec14b0eed3cee440879e8d7313bc0b9865f0d713ce612086090a42157a79bc2651a193cd620c84e09dfb145477e85329e67016c4f54f318982367a797c5490a822e5254bc2b5152d330607f8cc0994f017c6534ce5807e046c0cb80f502e633940394f2d837e12b44f24cc3821a019c0e98cc29e53023c16380e89e3711041ba83b89e330fa468b4f13823606d40b94f1183722dba786c129165d3c2e0dd815c9a0f06fc6834ba78b222e9a783c51d0b2d3c1607b80729e0303b455e44bb8a42361a244c119091212ea77fc59108390c76176831c9dfb16241008265054d2ac60e98ab08c5b03c43164e8982422cb2116c0630459318e0308c629acf01847444b7596ea0f5c32b86d3002a00146b34dfb810a37ea778c04d185d3b9602c89bb02a13b8e10c85649daf012c0404ed58a3e0e7a768c05907553b061628df09c33146c70c4e6f85f60be43048e6f073d3a9607180e50b85390e046809109cd38562f485eb0265381e28d8dd78c1209047644dd5820202d26cacc1903610cde2f785e7066d35ae11c81fe99cb197c31547458bee1d12652c5570be530e60e9836891e3) (ReplayFast.packedGroup 6 0x2a545334fc7983e29da7d7c65b0d320ef27c6c1d314ed382675b8a6a9bf712dc1de40dd94ee071406e8a6a9a3b2a4c50f46898da629ca06eca9303a62a0422581cb14d202140728a1f01ea03743444a9598ba29a2369c24d14e91a264e9868914f1037607280d101ba287c05d82bb056e29c453b8a731c72073c0e581d314d6299c6e58a81048e29b402080710c5219443698a29095a1a367818a788d1337ec2568f028afb01b401280e91b9a0ac416682c314e229bc539808703de1a2411880f71cd219ec2be868d07c6347453e8583152a29ea6a5c437089e29f41f180f908d933be29f83dd1f1a0ef2636c0f9194d0ca60fc8a7103e229b40178029065215641908e0914f10ca60fc8a7103e229b401b802f005231b453c84b7095e2a0453f8d2f065213fc27d811499871564636c45d079d317e0e7816a95ab0f742a18ad498770dbc0f04c1d821e333a557c24f198629ca549c25114e925f66028a7f009e2a0c084808117f20fb453e8c6d14f11a2601285430a8229e46778a848c63173407f82b1059a0b245378a71152629b43398c1d18750cb604381ef1cd10c86043855914f2019454180eb01aa034406980cd0642287c08681091f6229f45358a730876173c159828f1f5e311a190c55914f22a0c29e80eb01aa01041ee8073157a18a43188a7b0cfa0c843448a7305660a3c6df82dd0b02173c1bc8a7d085a1072190c11314fa0c8421d843f14f215645424321821e29ac0898a7d01d60344328868f008214f40438aaf14f20c84367801518be031415d8a77150a15442ab832d14ce12dc0ad8a8106323402196c32d02d604ac4be4c5f80be317c3628a67036a29a453b832d1b752abe0898a7d01aa010454183e31b7214f4314863318b61ab46a58a6f0ab22a1454185c9155e3c0e6bc8a7e9a9707b415c823098a7314c0394329822629f47e380eb0216287c0898a7d021e29ac6a58a6f01aa034c7e58a791f92091453b8329065e3c0a7e5c10f14d6042c50f81b7010e017c0898a7d01d60f5c5ba84b71ef62a0431486c5057629dc68f8a849f9300dc06a83ce9f8f10e421d8a7b1e9e29e26a5c0870572352c62f83191f8b10f421f8fc394ee2a046808a849f830acc1478ceb04d53efe25b8e0a9f7b1a3c60f8bef17c229e429e83bd1f770f745414bff887a2ffa544c47515123ee621f8a7c95130adc1e8847514fa17342368a890b653ede0e985911a1d3ed653a824914d93ece2c0828a951b2a345364fb180ce042c074446f817a031c21d8439087a10fc53c8a7b15022a140488f4f15d211bc5394cbb856a0ae45398cbb14e1371666f8dc4864f29d41938a669f5f06cc0db81b514ce29a47d6c12902c93eae1ea8a829f530eec7d2c54315051c9e0df81bd0e4e299a7aec1091bba287c66080411b713a860208abc9c1705ac5334e099a5e3a822d8c4470b622a026dcc0f900e531b6012810900ce31b41ba8a7b1c1236e422c8e0b0a8629bc16780e91d6f071453b4e0b82123304033843b077a12ac5408d2f14ed31b66368e09950a1a2c6b04c6d8212330421d8db907760ee42a184af095629bc5338a81059e070c22f8c6c9b7331d43538cc1087633d46b0ca731aa3096453a4cf581fe173c2364cc38d162a0a660c3d707a6287c6028a7e98770a3c16e4b4f864e29d234fc375169e1a7c63a8dbd07ba30965fc8a1e983f0c8c53a4ad3810e2b4a5e3ca71191629a2549cb2515252d9600b84b8964b03fc15e83d716092bee2168f5c95a334bc548c025150516c6220843b14f629f40488cc28afb02e42a086730cf61a342be85810b0629ec54889b28afb172c2a08025056a34742d8843f089629f454081d30afa07bc53882c91986287c56882350d7f0c641b5457d8b96150415a82310cf61afc61a857c95a3316c31480789573172c2a082b5156e021c042800f14e229a460f823106aa0b24146867b050e1a342c085b2956f0ad40318c4b0c8a311c0f481ef0d660a3453885b31b7230942c083511d6d2a460d980c714ca118c54a8ddd14d606d40dc8a90952b115403685cb0a820ad46e68a710ce619ec34685b30b0210b47354a93943e2a3612b8a7494cb031c53e868b14f22a345328a7695232a0426e8a68951b0dfc22a85cb136e108c212858108d23474544c6b30d55299653e868b14f20dfc0368541018e06cc01282b514ca29a40dd81bd14ce2a0426c8f4f02ca05a400f8319137a08d4290867b070e1ab42128cc094cb137454081bf14ce299453a476d8006003c6a8446f8a7a071c22d806d0ab229bc54182b5004a11bc6b680e914fa042450f83e3150e1db453d4a87811210e403a446f9506156453782b50a7a0b2c2dd8a71010e07bc3398c4b0cf61ab4237850314bb29f43b9c4390edf303c53d446f87a2140c53e85cf087211bc53d84251cd51db62a7855514ee071c168836b06d20bdc2f984d918751d36533832d02d51a2e29f83d50b9a03fc21d868b077631d43a6468b8b9a03fc1ea843b0d161d36353846c8d17005c00485cd056e03fc34582dd051a14fc1ea843b18f619dc0398231143e29bc1258a6d051e29c4543858116ca1b0c351846c8d170f542e680ff08761cc4345473794e60adc07f83d7160a29bc39b8747849229d239bca7307ae173421d80ff14da010438447318d5a11b2397c449150a3584697472b8366)))) (q (q (ReplayFast.packedGroup 6 0x29bc03180cb0cc6191c3508b2b150a190463a80d5022e007c0198a7b080e0a2c1a18b571502116c2288a7914fa15241ba8cab077632ee50f83d10101101e53d8a85086e021405d80630c8e1a843208c7b18ea191435985811b56101c2688a8108b6114453c8a7d0a920dd42d983bb08ca100a203c437006a007c203840506ea109453c83ad07a20fb45a7c079143d2cae21b81170066117422f845914f22a0453d84d116ae0dd4595469f804e00b406e80eb065203a42298a7c8c433d241df455b8a822a0a238c035004e00b406e8437087e112420e8a7d14f211c468842b9969e0ae22a9c449155e287c1eb8621076b14fc54142b9825a04ac0198245057229e4190c5530ab617ca15cc12d025600cc1228551150a14f40948a6901760ed415c8a93143e1a7c19081bd1502115c2288a7b14fa330c39b469f8892045c019832914fa11342288a7b15022a0c1ba84d107ba0eec34f869114e2197c34e8b571657101c1a18fb2864315445498a1f150a112429e808506410ae6096812b006609142a88a85004e00b406e80e90572287c557810d14f90ae6016802701ba03a4075812d025600cc1228551150a112429e812914d2021405d82b906433eec31042b9805a009c06e80e9037a06d45408a6b1bba37c439b40bb80660ac415c8b2b150a331c12280bb14ce04ac0968550817700b4158802701ba0c845958a8500660ae466382450b7203a45418cbb14f2031408b80bb197a382e514815d150212bc53f84ff09f61b4c08a4cbd849e043403f8a7314fa173c1ea87ec817700b4158802701ba0c845958a8500660ae466382450b7203a4541853d197629e406480bb006a007c32d86570d3218bc6ce83d5077637ec1de800906ea2a04257807314f613e453f8a1f09b213746668cbd10b9367653e810d143e0f7403c4cc79f8e0ae2661ca79048a091c29e8ebf14da287c7508a8299770ae46528b2b1509329601a8cc296572cac15c4c15804e00b40868cc686430ae41908a8516570adc34445c7950217065ab8a7a82c32cac0b0432185720ac408b80330642114c22e845f08b229f453c8a8114f6170412283191f56171c53384b71a0e2cae60a8f1a8b8f00cc15c82b10b822d3c12245c18642117453c845914f60dd422f8a8108a629f415c80c9022e00d400f8027005a14f454183d507761a4432f85c106863b4c5ab8551026229a22e0c3210a7a116453d845f1502117453c82b90562045c06e8a7706da2cac18c8b6714cd0c8615c82b1004e00b401980dd01d2171c1458a710b820c847da45c7805a0ac401382b9006a007c76985c70b8215462a88ca48b8f00d41a182b90562045c06e812d092604c4533842314d229ec2e3853d0ab229e43bc84f915010ae61588a6f057a2a1465d85c314de0ae45388a771b3a0d5465d82bd150a03747058a811d6f3edc24984f89c1729bc15c8a71057a2a142c88a7b0b0229dc6ce835514d20d0c15a8a7301ba00b41588cbb1f62287c0138b5314d6032408b803509a22d5c330866518f61a84203800906ea29e461483d11849367653780dd14ee0ae46ce8a70997729bc53b82b101ba0da415e8a8508b229ec22e8a7906ea117c5408027197629f415c8a7114ee032408b834306aa29a45ab866118ea3eac7d44cbb857a2a1406e8453197538260df81bd14ce29a40948dcb81ba05926b3c1b917fd352e2a082bd046219ec3568d4a805300cc06e8e0b0a7a00a411d8a6e805300a419481e9005e037415e8d67010e02245388a7b057e07cc22a8a6d1f62287c1188c5b0c5231aa6b3c2bd087e0ca40f48c4a805300bc01481bf036e2a045358a7708b62d4a6a9c43f0892111453e8a7914f6024460d4c858872119a3b7c97d14d611741f88d53056a03ec0f58231189e2bac540843d1c9602243b74c47858a3212612c0f500e5276e15d89da952b021c1478c46944f13ec53f44f39ace0ee206eca27143e03741e88a951c1229e21e6c3f1181d03766128a7d01ba10f47e440dd984a29f419480dd14de06cc7e88a77039e072c0e98a671b962a041e68a7f095a319c0ae82bd0cb61ad435e84c9188613ca1e6c3cd143e2a5453c83f11c13039406883c7004602021e6cfd11d6e29ac6128a7d06520f3406e8a6f036601d415a80791aa318bc3368c3a96eb1ab4233432981f203f419443cd8a7a2a5453c8b75143e0fb454a8a7901ca0f325bac53d152a29e407283cd16ea29fc7858a8296eb2a541f58a78952b2a545ba84b71f912dd66128a7d1d6e29ac07e843b01ba29bc03181b314ee072c53480851c122dd43208c751f560ef25bac0dd14de0ad45398c2514fa3adc535843b01fa2dd46a84e0981ba3e945374d519aa2287a612ca27184931561e68a78944f2a0c51380f51c11289e7818a7907ba29dc5138c5500f13c0e0728f031e173e3454083e500f218a43288a77039e072c5338a69095a372c7854fd387d2303a7e8c08514d2072c53b4fcf83fa0a2a7e6c5210b22157a7e5c42d08fd3f267c68a80952b299c0e78a768e8f03ec07b832994d625f450f40dd94ea094453b8a950ca21d1c0d981cf0396289c5338dcb14f203740ae8a8506522c62513c1b3039e072c0e98a671b96289c5404a958c523474541868901ca03dc03c83e507ba1a323a3c74714da1a245498a1f00820c6407b80710c52194453b81cf0396) (q (ReplayFast.packedGroup 6 0x29dc16684b10a7a01d453381bb010a044453c8061017610ec2a98647150a1a6454183d509b737ec6808a808963044403a869f065911c627f8a6a865b3854751855d0bda04ca088ca7700ea299c03084710e560cb453784b114d206ec05d8085151a1914359863f0cbe2a0c2ac8a85047e14f426d8319022e00d400f8027005a0374391836306863b4c190849302ea16cc0888581136613e42e34a8d8e560cb4537823f004e00b406e80eb065203a42278a7c896304bc0988320865b0cb450f872b0a7a136c18c807514ce00d45468a77017206fc0dd8a8114d2116c6458a710ce6316c31484b0951b136c53b80bb0e5614f4238854f063203741b5454f85860b245398a710e8e2b4a196ca7714ba0374395847100ea299c4be8a6b036e0cb460a8a7d065214f453a825904ae29cc5368a831cfe2ae40428a8514d215542a78c2a865b14f4161823f059229cc5378a710e8e0cb2238c47114ed29765498a6e88e311c450f8437006a009c01680dd14ba03a41688a8517ea3ee252ec07f021a2972238c471017a10dc01a84b088e3136c18c84711f8a29f2544c43d1f85204e6808a7688e300d421b83c708fa18a462d8437004e00b406e80e908e21cac29e802701ba19cc53b8dcd14e11cae01a872b079d1cc61aa8a708e5701d453380bb022e10dc22d8455089e2a0453d8a7d037e02241948c6700ea299c22d8a81006a12b41e583eb14fd136e03a8a670176045c01a84db086e116c22a844f150229ec53e81bf01120ca434384ad14fe1cac1f583ca8e57136c22d8a8100ea299c21b81bf089e29f419480bb08aa29ec04480610c8e1ab422e8a8501aa007c1e18081143e2a0c1f186598b9211b226dc035078e0f4426d86570c5e0fb450f865914de1cac539874700f11cae06e872b0582354c409465987da287c26d86570c5e196462783d101762a243988a73017a1caa398c3d101761cc40394a899e0a1cc6003822e89b70f4403a8a67006a037453b8a890172031c0db81bb14d629a44be812f0262287c26d8a6f079e1cc46aa8ddd05730ae454247318e5629cc05d8035079e14f46aa8235150a19ec2e6873089b70b3426d4a8980ea299c08b815a8e57151403a8a670176045c013802d01ba03a460d8fb101d6043c53e8a1f14d606dc0ad8c630cae000c317807307c62a0a26dc02d004e0374074807514ce00d40df81b703762a045358a6909b604bc3954a658da629ba409cca515091cae19083ce8223116c22a8a8109a229ea03ac11100ea1b3e54286a185a229da03ac11100ea16365398545858629da03ac11100ea11c65378345859a29da03ac747068a04a4534808508e22a042258075143e156c3a385448afb1d1c2a485459cfe2a32258c07907a20f1a238c471087e112453e8f1914f111c61a2847114ed01d61a2812914d2021405d811101ce00d406e807514f215246a0869280eb0f3c1e3853d07a201d2238c74715722a0a1a2c11101ce034c0948a690176009c01680b9018e06f40da8a8114d629dc697897d059a2a1450f8a6f064a29e47dd8b04864b037415cc57d1505044601a8027005a037415c8a6f064a03a40758345150a12c453d854514f211c45358111183a29cc2c683c707a22994541458d805a009c06e832501d211c45358ddd068a2a1460e8a730b9a10fc0758a77057229bc0948a69010a1a8455b44718a8a29e42588a7b068a2a14016802701ba0c9407480eb006a1a842c6843f1aa611c453e8a730b022a2468846a18a8a29e425886a114f516360948a69036a151453c84b114f61634350c53d1e9d163615c8a6f00c604a45348085017600b401380dd064a03a407586450d66032c331854514f212c453d8345150a29dc08b80350d260c641b6834302ea133c21185810b661c8c5414545868a2a14016802701ba0c9407480eb14ee0ae4537812914d202ec2a484490b1a29ac0da85448b1b03ac4be8ddd0a9733045828a1e8963152c53c8345150a11141fe802d004e037419280e901d629dc15c8a6f025229a409680bb022e00d41e7853d0962343c540454b868a2a1415c8a6f0a92152a1a2c3250b8a0374094812b025a29dc350834514f614f46aa854b14f10d162c68591068a17ca350c3250b85152e016802701ba0c9407480eb14ee0ae4537812914d202ec2208545036a29ac4be8ddd1982187450f4545810a1a4c18c8cfe8963018c04281bd0d26032c18c866306da101e1a18b56868b0cc45474325857229bc203832514e207bc21b812914d2021405d834514f2116c22e8a81150a06f42ad8c4a868b1a8453e82b914de101c1928a7103de10dc031812914d2021405d81170d9e2a1422f8459150229ec0de8fab01961904625866318ea15142a58b571e360d1425846cf83de10dc0948a690176007c25c85490cf62b4c34c81bd0d9e2a041ba845714f51a86203832514e210dc06a8a77057229bc0948a69017600b42278cdd08a229e45428a810a9206f45694407857204a409683290d3e29f4228844d09d229a41948a7d089a29ec2288a8109a2113c542856114de0ca453e844f14f21524409432594ee101c53a83250e55101e21b82b914de018c0948a69010a02ec00f80cb0c8a19043238663189e31d43508b2b150a101c22a844d14f229f42a48b650d9f10dc06a83bb0d9e32ea203c12914d2021405d84370572) (ReplayFast.packedGroup 6 0x56c5348075086e1124223844108762a145408a7b14fa137420d86a108f501d60ad8a6900ea299c05d8117004e00b406e82cd150208d42388175150a108c22f80e9065a29f46ee8cd314d628dc539432d88e20b34540832d046a0ed4537811114f201d453380bb0a9629ac0db84b08a97044453c83b514de3304016802702ea2a141668a8115d229cc4be8a1f1f4a2a5a0bac471059a2a04013815b14d2153c5398cd314fa044453c83b514de1524196823500ea299c05d8175036e29ac4be854a8a9f044453c83b514de15241668a8108e20cb411a807514ce02ec013802d02ea06dc535897d1ada287c5928a7c88e308d41da8a6f022229e423886a1150a152453b82c3059229cc53886310ce629f433d86991bfa2fdc53d44718d9e056c53482cd1502137453d84cf046a0ed4537811114f2152465c8a770b060b245384235859a2a040888a7900ea299c2578a7f0aa6044453c807514ce12bc53f82cd150211c41da8a6f046a0c6453b811114f23e941da8a6f02b629a405d8ad3191629c211ac11114f20ed453782350a9e2a142118fa501760ed43498a6e8a9f08d41da8a6f022229e405d85490d260b34540815b14d2009c01680dd011229ec22b84dd119a03a211ac2cd1502056c53480dd01ce08d40448a7b09ba13e211ac3b514de01d453380610176190433b8235150a0b2c6248a70846b044453c80bb0a9208d21dac345059a2a040ad8a69004e00b406e83b5150a117c0748a77119a06241b443b5876a153c50f811114f21b4c39b454f82222abc53c4471836e11c21dac2cd15020cb40888a7900ea299c013802d14fa35b453581b7076a12bc51343b5859a2a040ad8a6900ea299c05d811718ce022453d832f89ba2fda196c027005a0374075832901d2114453e42cd8a9e29bc16687470d110b360ad8a6914ee0b3418c8c8b14e2021c39742cd8a9e29bc53b82cd00ea299c0df811114f212dc0ad8a69026204bc05d81170066341c32d8699065a1a1c0438089002229c453d83bf06aa14f45e282450b260cbc2f9432d822229e434f8a85076a0cb22a7c54f14d616c4539811114f21de4542854900ea299c05d8a75102603d43954813837e12dc0ba454f8b6229cc0888a790ef22a142a4854501ba204c2a7832d06320d8c53b481382b629a40be85b114e6043c06e81e68ef316c453982c50ef2108e0ad8a69006a00cc043808914e2108c53d47798b6229cc162869f0e5f01d453381bf022229e425b80bb022e319a395c259143d18862c88ac08b8315240ba45b18e8e153e03a8a67037e044453c84b7017612c67d28174884711642c8828b0312108a0bacd7d1e960efa0adc11114f201d45338061017602140dd815b14de12c453985b10e8e14f40ba8a81096e111c32386990c4105d653b802d0962009c2d8815b00ea05b470a811114f205d4397856282eb29dc01684b114e6153c01380dd0e8e1704074807514ce06ec04280610176045c31f865f0e560c641b683430afa05d2395c08502b629bc03a8a67037612c453987470b6214f405d8692896312c4542807514ce06ec042811114f202ec08b8027005a0374162869f0b8203a40898a7d0876274c6318a810e470c6440945c189622a1403a8a67037602140888a7900c202ec21b845908be114c3238a7b150229f434c85c08b6312c4542807514ce06ec042811114f2018405d8a730e8e1cac32386990b62116422f845314f62a0453e85c186ea12dc7d583b88b6316c453b83190a9e05b401a801f004e00b406e872300ea299c06e816d09622a14539854f0b620c6453b8779150200b401380e90e8e06ec05d808500c21cac31f865f022e037472a836d0b220d0c2e04779805a009c0748035003e39541b68ed31d6e0d7a395c5b114ee0c642a784b1150a05b40888a79006a007c013802d01ba10dc22080e914f639542c8872386da3b4c54745b194e6153c0ad8a6f022229e403a8a67004e00b406e8a770e4610dc21d85b101d2377450f86d114d51c8e539874700ea299c0dd8085022229e405d81170d0e12dc2578a8109fa29fa2bec4cf1199153e36784b182b629bc03a8a670376044453c80bb0a921124258854f14ed154e19484fb14f912c60888a7902b629bc2a4807514ce045c013802d01ba12c42a980eb065203a453e8451089a29dc5408a7b19d61de22a9c11114f211240ad8a6f00ea299c0dd808500c202ec3228c4f0aa629cc2be84b9143e171e0038c448aa701d4533815b14de29d40888a79089206ec05d808500c21914627854904a6398c53644b1822229e4224815b14de152403a8a670376021405d83190d260cb60888a7900ea299c08b8027005a0374075832901d229f4228844d15022d9c53d415b822229e403a8a67022e009c016803301ba0cb40ad80eb06521d1c53e8a73058232d46238cc5048a11345428a81063229ec541853f16cd056e0b6832d096201d453381bb010a044453c80bb02b62a1453a82511506287c29f8c9e82b7021403a8a67037602ec030816d065a12c40658657022e00cc16782450632056a258c11114f201d4013802d0066037421b8449088e2a1454082cf048a03a417d813309262332196c16d00ea0444196855314fa05b453b82cd096201d453381bb022229e408b8027005a03742298a8301d2367408686290ca2382a2a9c24102da))) (q (q (ReplayFast.packedGroup 6 0x37740b5862918b601d453c8b25150a340418c836918921cc203ac01701aa033c066807500b60ddc01c81e91ab208c20b5c01702b6299c0db8a6b1bba06fc54080eb03f2287c03c8cc107c229e45758a7e82c300ec539815b14ce005c07580d503f2287c02f86c50c8231143b286290cee001c03c823107a20edc29e8c548223056c533801701d607e450f8087010a02fc5388a69145a19e201dca7702b6299c00b80eb03f2287c0878a6b036e19e418c803b010e02145e3403b82b6299c00b810f14d606dc0898a7d01d603540fc8a1f00be1b14314807900760f5c346406989fe2a0201dc3e100f1005e0348a79002e00ec22d8e09150100ee0348a7903f2287c00b815b14ce29dc08880dd037629a4046806d037e2a0469782b8802f05d4538808f022201a453c806d002e00ec53782b503f2287c3a3805f01ba0ddc0b08641011229ec22a80e905962a140b5853d0eda07be1e88c0e82d700ec537855b09ad05860348a7902d60f1c0b5816114fa04440348a79002e00ec537874708ba11545428a7b0b9a02241e5853d156e29da0bac11100d229e400b803b14de0ad40fc8a1f0e8e017c06e808715a6190429e837702d6363472d83c914f62a14073858304e229da0b5c1f9143e005c1e882cc82c305840348a7900da113c06e8a83004a1a840744161950a29dc0348a79089e04440fc8325143d0446088816114f904460888a8114ee01a453c806d087e10e45428a7b012234ba0b0c06914f2058454284451fa629ea0b0c111150229dc0348a7900da2b42088ca7700d229e403680dd087a112c2218a7d150a29ec1688c6880d301d406e8111018e0594034411183f2287c00b8747007629bc15a8fa5096a2a0a034c06914fa005c01d8a6f056a07e450f874714ce058429e816b150a2a0c25a8447022105ae0fc8a1f002e00ec5378a6700d229f415a8747160a11242e083db096e29fc27d8a8082c3005c01d8a6f056a07e450f874700be058454285490892135c2e38c4a82c3299c0348a7d002e00ec53781f9143e2a0c2a183dd09ae2a5c64e81119502140c05d4069802e00ec53782b503f2287c3a383d708763e9430e403b868a01ac06e803b14fa31a453d811100d229e2088c03b14fa01ac06e844f022101a601d8a7d00d603740348a8108a2044654880e880d300ec53e806b1506005c0fc8a1f01ba00940748453150a14fc15b8e09194500ee035801705a607e450f80dd150600941f180e900d211c453c868b150a07c422f8459048a2a0453d831908460c9c25b81611e36001434c8633007501a60fc8a1f1506005c3a3807501ba044453c855908b611545428a8114f6090411d816b00d20ed2088c53d086e07e450f83e3002e1a2c542845914f632ac63a86a719e901a60df8a66802f005c539403b87ae36e200bca8314ca005c01280dd0a82150c5428a7900530b14676401783f2287c014806900d601b4533817514de29e41ee803b14ee29d41298a6d03d6010403986290d1e316c00b8231150a032426d403b805207e450f806d14f20f740358a6f00d205d418c803b14da094c53a403b846601046294029879a2a1401280dd005229bc0f7854501d100a608883cd150a00940fc8a1f00ea037465a802914f209041238a6d057a05ac0ba4029886e0b04012807501ba306c1e28a7d065200ec608824300510ca60fc8a1f0582009406e8c1b14fa0f8c2e483290e1104460888a64857b07e450f83dd008210dc03a80dd157a01cc53d862908ae1a3c54083bd1bf60c9c7df4111879a2a1401281f9143e037415e81ef0c7a03a453881110ce6316c314833b14f2112425a433b867607e45a741ef857a00940fc8a1f01ba039c21b84b1096a29e460d845b08aa29f45408a7b0b920f8c5438d4b037a07bc5348a7714e20d546f781eb14d912d61ee861c896307e450f815b02e90f3601281f9143e037405e82c514fa03a4194843708ba116453c8a7b19561a5c6278abd008229b41238a6f03f2287c06e8ad50d7e29da11ac2b70c8107e66b081f917f229f20fcca5d00ea03740fc823484570ad421d83d50a8633d43538c750cee34820fcc2b50e8e2a0c4be8a6b036e07e453c843b07aa3d320fcc97d14d606dc541874703f229fc1f8877314ee29d455c8257150a1dbc53641f983f225f453581b7056a018c54185cf0e8e0f7c5ff8a8107da345a0fcc2b515060224061800f14f60dfc22a81f914fe0f7c67a86a70cee33f411841f981120f3453d41f1950a116453d845f15023eac1ba808900ca0ca421b822b03e207e45368a71056612c454a86450c82173c3418c751b7e0ee41dd8585096a1532258c4230e4d11c653985cf0e8e117422a8a8514f611c40f881f914da19fc538447188aa29ec22d8a8108ba2a143a38075048a108c68e83b587c60ed2211c1bf064d0ed604482b7086e329c01d837718210cb603a80dd095e1d3200bcc5b0d1e12e400b8dbc859b1d1c674423582ca299a0baca67004a1d1c539832914fa03740888c1b14f20f7407a8a6b0a062a0425b86eb08ea1f8a0adc0751b9504463a3858c817b044c62340bb943e02f406380c9017601ac5378a771a020c6433c40bb9522037405d82c5198902ee5398a7714d6287c05d8a6f0d42287c06e84fb08ea29fc68f855914f228d47af40bb8e461b4203ac0dd005a009c01a811114f2) (ReplayFast.packedGroup 6 0x30340d8493d8036051c49e4a7f806609d460647018e020c4a53ec3150e0317c425446fb98b618a478246f188760ee2375c0b503511b9e10a8d8e80371bec38086eb0982006c37886e68e03367c3804a7b843a361237bcb5917c502e605c80728de30e6c37886f70ae60d9c3804a798372077253bc4ff1ce129d65e784b715e529ce2f8849305020d7a1aec0591df10bde13c8db106ba17bc17b81d3195e361a538c48b17d929be2f983571edd29b62ca859b05963dba34fc2c90d3d160e5e08bb30b062d7a013c035004e1c945bb8d488d9b109c3664a6b8b92173c5bf4a5f978a0a9a443c9570aea251a442c08d17b11c0e4438a5f110913ce2b283ae89b30ddc1f680d5078d0046381801109e50e1626c8457070929a67d7815c86d3035c3b5836894cf2c3454d81991601299622483bc8d1717ec3454a5d8872109c2338c8f013528d61e08ea2945b17cc249c493092200e2513c43f0b9a11b250fc51d0e2a11ba4e9c17508b2361a4e1c4c3101526464c881b503762b724c8caf515b5261e29482770b2d005e0398675007e005a4c0c4c10ffd25f622c8efe92530624471c493026523560478aec91530214664404180822e4a435c4ad0ad50d4e0e583530dc920ee02783b090272e947978b468f5b237426088d48edf228c4538a59113d1db629384190b3907163dd87c509821ef2033c10900ce05b43b6876f038a0244067850509c617b42cb478997aa172c5bd4779942e28742b38a0e8ee70d947698da08d970a4436541c5838a139c2f6859d05a234ca3b7c0db082e13942738d2f0bda16723b6c10900ce023c196841709ca139c69785ed0b291d9601f80f500e10a7604382b30c81081614e82048e9b09e478347478be212342478f251b1d1cde2f585ef0abd1cc66a184348e5f09dc2948d6a8e5709dc0ff472788b2106a391c0350046055a38ac5bb1ad11c26454883b027223da37ac209042e00e2369c8650aea21aa368c8010f2604e43d946cf969a1b2c5af46bf97c209141678f068d43065c1b8469f8bd617c47e746978256317a0fec5ef0bd617c40fe8bc51582157a349c43f17251a36213870e832304bc0c8468b8bfa17dc494460790ea181c4a140ef836a03ba344c1b519c91a1e07e8714881f103c7ce4685810e1e2233fc0f700f11876019861c805714b4015467b888239f2196c067065919e60898d3a8ceb00f47be464588b22e9a31ec1971e2501ae0358f2888670fe4371431f83420c7a0c9c1c90325041e08384328c63019c77842fb85f6260230ec01f1385171e07b8abc8b8317dc75a44bf88ba12fa2dfc2f91d7916c66078d13086916ae58a82608b4316fc1304593820635da2c6c1030de9161602b8c2e81df03bc69e456f80b2053a2b5c1bb1ee9156e1488f768aa701541bc84310759153e2268fca8a9b072c6e6454b859616446c145498292050c553454599e20fea28bc45f0b85136e57d8d96896b0b3c13044b187520ebc02a8434853b0a7450985ab14310a762d185a51421081650b8a1d0b42286a031c1eb00c60a5402280830cea145c31b86230c3e335c09b8204812b025414e447188262aa4249805902a111be2cd85950596171222ec45d0986238a22ec7e109821f8a227c28103fd11160e5836a884704442f68ccc879b0ff46cb43cb85a2074c0d6845f06d2060427c43c9836e0772036c06d130d062e0c58191039a13821e2c0f3007a35cc655438387060f1a1dbc021006605421dac0d31a710d1601980371dd2368c1d7433d80b2348a19dc78f0ff604e43d6432d821238e2194c4431bb10c9e0d6805103550c9613c8f9509aa3992191c12303190c7e09181c103190b7602880b2859b124c2488212858324bc2f942b98b360ab422c8e5280d301a42b782b90aee15c450042b98ade0ae450542bd89ee05ea15cc52d0ade15aa144c03705060a241658a54856b09e41564271925e0c52121c10504c108d610a8d48846717cc19e812d02c908be31a86290d0a1b347be846505b908b618f84ad185907e62bb853683e305a470a417584f2166a0b5c38f007214a4140811082c305340adc05b00e90446209859a81bb0e3c01c40cf85a237ca064c0fb0469031e0e58b9e817703f46a3406993222d5455f89a8807716f42e284590b35005e53b8017022229ba00bca750076005c15a81f9143e01a453580c501d602ec5368d5118d502ee01d82b504a629ca034c03b002e043c5398a77056629c415b8a85056a29bc064815b14ce07e450f80bb14f2031c3148fbd065a12dc0348a7e818f005c0878a73017629e401d82b514de3d747da40bb807629dc1598a71056e2a1415a8a6f183e2fba01dc017019e00ec05d846f1bb902ee01d81f9018e005c08a80bb14f605847e98a788177056c53381f9088a110c05d40c7818e00ec00b80d301ba044c6a98a8914f9031e01d80c702b6299c00b80eb03f2287c18c8fc70cf229ba0b0c15b14ce005c0fc843b0892111c53e8ddd01772a1405d8a80807700ec5378a770223005c53a8323174501d61788314807707e450f80dd00ea29b40f5801701d6034c53b81610c52316c11783190cfa00ec5398fc114e208c40ad8a670222322c11681bb14d1058603a8a6d03f2287c020801701d601c203ac03b14e629dc0ad8a67002e034c0fc8a1f01ba04440b081bb037e06dc5348a8114d6)) (q (ReplayFast.packedGroup 6 0x21a42b4886292130b6404a48fd846624cc2b4893691e308cc47a48d98466247c2b9891a9183114c2e142219eca1582050c22101420aba272c3fb07820ec20c3c187118213942f888609183061c273489194be0972445c5691009176e30885db0936247243bc2f305ea0e7a437c2ff125120fe0a583130fd30e741c5892e8bcb1f8c10d820b0bc91f8e1888317028e24ba2f2c93d125e0c4a222c2f11826179422289b88bcb0bc46098d8306b115c602b803889030c0c29784810bc911762b8845d0fc512062408eae8ae315c42bc845d046624dc2fe86110986278a155c2ab054d1c0e46084c11185117622e897504663b8c489445d92ea117411989130fd21c0c10e88f08e0725d438188d88fd325d43f482331c32244a3f4c83f0e0725d422e823312260e84381897511161fa46f088c48e0721bc3818890907f25d4119845d12260e8443b890f11fa20fc48482d91d260252478c02511e1236611987b8911711744ba823312260e4c1d3851b11b23aba381c703111525d62bc89c3046615e447ac8c70c21236601285e916cd22e61c982f30ff1200e4ba8a4707ba2e3a3fdcb9107ba29223fbcb171372072c78f445d88ba08cc5e747f58aee15e450647ed960201d23f4c8b90af222fa3f1ca5b0fd91f8606a82e28f4322340a843398a3639b41bb8ec8846708cc19c839b0f4215e42b6823306720e4c70387e88f430ce4119839b0f420ce401282330726147c617839b13c626742618d9f14291e862b887ec8b83315c46c42338b8227a42b6833904661fec6c2821f0a3e14740128609048239b41bb88f5145a1fd44018df70fed08ce2e089e90ada1fec2bc833904661f822e0c9e90fc6170419c8d85043e080428f851d179a009430482411cda0ddc47a8dd7145a0e5c4db8d1b04ca312c6cf87a11bc21f7a625c88117be0d823f1c9e90fc617062e08d8b0ada201a3f1c3390fc608ce12080251cde08ca3f1c5790fc527a63ff89e90982202a624c49309c1311e2b28c458a3e087c01c42338a361824736855f078618247528f79046530be28d83a711d530ae012839e85573a441554aed87222bb2295c52b11191f9e3f38804983f1fec2608806982b0e2c46d4c0d9556115c56e4bff9eb62aaa56ec48b155123ae55789bc9023204456e47f9829a1fe2459c3771851204602c84a88b7f1e9c2b7c4c10f51152640784c110050e1e1c58038867315bc2b48573104a0e1c12086090ade15cc19c87b0870f15bc2b9880b0ade15cc2bb87ed0ade15cc2a48301032a182445985bf13020e1c40a8df5105916fe475856e8a9315bc2b9880b0ade15cc3c8856f0ae615dc3f68573004a364c4c085bf0a9220542cf8dc9105915261208609004a355c2af85ed0a920fac254456f8ade207a3fcc145007115be2b78c0c8fcf13043fc456f900a15bc2bc87e68adf15bc40888228ffb0904304833985de0cfc19ac335182a0ce22b7c60917fe1ff462b87f9070f132c1ca87770ade048c4468521070d1ff6120860905de0cfc19c87fd182b073c0b2812118612ffe5ff881f181b15b440d4bff903e2ffc2bc80250ff2208c3f388050b7e20466fb881097ff208c798880491c705fc47145bf891616fc1ce8395071600e44de85210c391ff612083330c120cd43fe80251e4623d40b2807d01c603440cf825f0dea0b8a5fac12302a11d1e1118746928f052c111894697df02bc0d64be9985a3224275816d1555251e3a384a88b4b244c4d689a91222251c5f182651abe167c2d285a3133e3bf44d249139f0e244a2e9c5a30ba5244e30783670bfa244a5ecc5b90b7603a25eac3a9075e0de421a4bcf8d1618423f1cc570fc528ae2dc8e5708aa35a2444cb1d145521be437888909163aba5e3caaf0951299e16c8a66978b0b7c17080e8974f2a1c2ce4b9f85662cd2540ca81035d2dee3bb84a9091e12341d68b7b00aa2a025bfc14b13dd2dee1ae83ac96ef3ac46cb4b67955e08ec7644b6584be096c0858080896b052c39242c5858a12d2539c1cb1db9006e00d8a7291ab006c46a488580362212516c01b1459124e00d84928b0b006c2c2474780361d1a37ac01b0de91dce00d87728a93006c2a4454d80361532138c01b04e10b3600d82cc868b006c1a24aa780362a9a160c01b05812d6600d8c6896af006c6e24b5580363cca05ec01b0179033e00d80ce81bb006c06e4b5380363e6a5a7c01b1f3126f600d89bc9657006c7cb4b2580363d0a586c01b1dbd2ba600d8ae8960b006c76a49af803626ba4f5c01b13d5089e00d822691b7006c46d492f803624ba478c01b11e111ee00d847a91eb006c47a47d780361f5a580c01b1e492bd600d8ed295e7006c76d4aed8036368a56ec01b19a10e7e00d839e95b7006c71c4ad5803637c2569c01b1b992b4600d8b52957f006c6bd4abd8036364255cc01b1a5d2ade00d8d308427006c10940e9803603a223ac01b08e900e600d8038955f006c5f4495d935225746f0888e9537364c4c44a97815e0ab22e9cec10ba52a566cc860e952709e4759817482d7006c1d1816a952317c42694a8f951e0d546664a8f882604442cc85211a3d2a366d38a3f0bda2a3253bcf3d029629da546c4130222356c2724a898036124c79a8038829f0bfc178814e950f006c66d49fb803627ea542cf571b762aaa541c01b15e2369413a84929503) (ReplayFast.packedGroup 6 0x1ee03d80bd041620743b5807b017a082c2658701042a0d94122808f0116033406c80250db20b8c12dcb5f16e60a44552424587161fe206fc52718b6397a05ec07b062202f437687e8817b0c4417985ef0bd601ec40e80cd01b2036c171826304b60fb41228d291dc101ee05e8c031cba2d9c068807b021a1b5c287885315ce1bbc1058215043a0ea416583af081e037a429c0bd16ce300c08686d70a1e03545d1807b01a2033445c820b043a2a7c557838f09520c3410a82010a1e25d41ac826510a61b745c548b9862e0c4460988b9125e0e3c4bacc6d09f11b5e36b84cc8ddf0bc44f78bf51b411b760fc8b968daf1b5c25383128daf02f46018ba3019a01ec49784a7062e0ddc1c9824b159e01a45c540bd817a27bc609821d191a02f44f781450ed6304c10582f10dae1fe41bb838f043a1b747b08c630a022dda215c79f0fe610ac3c946dd8d92150a36bc4cd017a129c4f740bd817a035c06681e706ca31cc7d3808d0dba1b5c55986ee817b25d405e8365190d323658b8b4e990f12fc5c34b8d840a2e324bac0bd099907e62bc8577103d02f64ba81f91c4636bc0a6806d042a22e417987f9071e0bd44f585ef0b4a02f4641c7c11c7d02f62d285950d92041c7b080bd055d25d60fc870103f205140a6897519060eb41bc837706fa2bf463683650b4a2f4c643859b0e2a0a0a643c7c10b15320e45c8d8897a701a45288baf07b62eea4bac38f12e907e625e84a7062e080410e85a503f22e5c5e941f983f23b3440f4ba59ec211fc0738283174931ce045808d15161b5a636ceb115b931ae3e0879f0fa238044144c5f85e224bc1448c5e98d32e2c5c083d51709315601a8c5498cf038c06882e298c706346d04abb95762c6c508458b9052205c3e888210fe6162c3cf449d9d56127262fc5ef188224ba502ca191576282a478c8f10ada15cc5024c5b97b2158262ac4191eb1224e449882e956b29ac55a4c5390ea1862627c793102e1f147d187d09897149c2cc8c110b893106208859a985f0fdc1304c1f80fe09822e8c5d110552ad64fc8ab513a1306e1418b8e981b20b46af87c2980737ac040804b062d267e48989a9133e29644d64951910e25425ffc86513ea25447d1893497e72f743644b1f963e0eba5eec4a71dc92d9e7c78b6692f7251c1d4488f81ce0a1c0ff48539226223c4bd829b10a527b64f68ba097a714dc4104ba99bda166a5abc60b16ad2e465c88a40972f20ac2ba8820961b310445349a1901a205c276882e933726844cd4a9f925e2c32165c3a9075e0de452a80350a4e166c165828302a227ba3e3cc6d194e03b454f47bf981e30a42ce454392261fba29fc53f0a82150c5cb453f967a14fc5a447bd8f7a1f1c27687be974f27ac2cd441597b208fc6b4841501d12e9623f845316b2036c5d34b9588fe3d8460d84530ac12e4659e83d716812e3e01d8596911331cc4444b7d85960a0a2ccc5970b3202445434b6798f20c5a5a9c0590f412d3e02c83ae965700dc1e34b1f86ee1b2258bc03500460542573cd2d062d0a7e14f8eec9343268457349ed9d0e292a4efc9ed0aea277c4fa84ed141d27b64f689fd09da2872401c803162d17462e8882e92eb25d44fd46e78dce2f745be85cd17a52c5e5258b9b07ae2e52586c7f906252b9e64189aa955701a45d2405786220c4c02b8c02934f2e5c5a4854317491f2e3e583168a632fcc298499b9336269a402c4c31009218e431816f13e52a0e2458a8306f2139a15fc5e1152e0afc7e7460d9c7a1832350cc870d423232539c2011c7526be22e8366919f26bc53980388e071c0c26284c3119d27064e084c312fd083e40e820f14f92a0e2458d8115551f4e1b387d294e705f4539877294ef27ac464452b8a560542375c1691b7631dc06881c30dd5298e70e8a82944f29dc573460781fe289a2adc5fb0c0d00be076855a804300bc0104a5f81fa298a41fc0fd14bd088e111883e8c3b00d430e469f86a21a7a34bc32b0d2d08b6300822c85730ae42cb422f81e608ba584c44919dd1ae60458b52878b06f435c4345884e0f12010c021068902ee0dc80ba82d72be40b54ad79db22caa535cc1f104d298e21d8f4694bf06e40ef4a5b9db22d3a3f1ced91619089e11387e28f97016469647c98f9213043e540a7814e2ea2524c6f31d590a2e157828b0559291e54b85e105170b7c1454a2d95ba107407281591819285655e81aa93d303945ff49e3871e17924e1c38907320b024cec20b04360c3c5e3436981b20da24c0c4bd095212fa19ec38f12e9056e1788d23067a056a4bac3a3125d0cd612083348c972c2456b8b1f0c96298a48ccd49028a2c023fec7fd0f8120761ce838b0ff22abc6b247c188ba1e26345860e8dcf29ac3c44275847609d226dc6e71c5e0bcc1ce838688bb08cc22e881d09b60e6c0e28ee71b26246226dc23309b615cc3e0881d92ea17f426d8573103a1dd4411497588ba25d44c085fd0736184474f85be930311741cd84db0ada307c5f5497588ba0e6c10e8beb0aca136c2b68c1e91e328342b48a14902b132c4a3480b98ae25d23edc2a51b6d136e11987c308ba23c426587db101620b41b88c2d09da075c275881509b6143a4bac9dd0ad2278a48dcfa310292396472881e8baf246c2b685d684eb09d40ff48f1923a23c2494c8c70c2224764c0880a9237))))) (q (q (q (ReplayFast.packedGroup 6 0x20a441585a3105d171e1c787f88b872e8c3bd847e8b5712a42f48f2a8b07160c12d4247848e015454045a1976a29341f18bba8b331dac3fc87ec8b1f0c8c6d04531959229345de8bb5007e1a4a291c18509c50a662948298861b2b3417142379a460c341d4403b8c8a00ec11b81fe8a2f1f0406c80db0e39121641486dd0ba1096e12d86ce888b14c442b43138aee221c2ba893f1f4627f2188c5210e2a2ea2186c3af0bce0a22162cbb7175a0f545df4299950e163c0478598844710847a289e9160d01ee70e849309c501ae11182f100f61dac2f2806b0455088e03582230b7a1f041b28b8c844701ec111831302960504188821b043a082c6d7836500d608ac2f28c11011e022c06680d701b2009459982e30bda390c27c83170b8508ae3058cde844701ec03585ef1666179401182c50532106417982f5151208741b2822b04460c344788826861b01ac2f78b3300f61794011821518be0c3410e8445036213fc28189b0888b1f6c05a8dd50b4108ae03d85ef1666179401182c50532085462f830d04561db45598def0b550b1603d88ef0bde2ccc16288770a2d0b1603d806b0bde2ccc2f2802305ea0bcc1628a89083213d423742c580f601ac47782c5062f23c42ed42c59342224a14cc30d042a091e17a8a8118be3bac05a80d1187908ae162806b80f608ac3b582f116fe17946d78d8900d61f04222823f048e15841e0824f897e0a64410424781ce3de474c406b80f608ac17889ef112e2dfc6c48c13043636bc3b585e50922093c18b8a5507520f042b08263047e092c123835b06b205b40bc81a508ea04541bc806b08c213ac219c48518a627fa18bc07b0456304c1788daf1b1227bc44b876b0bca093c10d820105da0e2418b83c104c50c5e63b831685db20ac4108dc70a85093e03d822b0ed6179417889ef1826086c6d7824f14aa0bb45368d6885db225c2b0824b18ee065413182ec849f08ac60982f11b12093a18bc35b062e05e403f8bd8862f0654176c35b034a0bb2131cba31e3e02d46a6424f8402167c621882d1bca208a115c07b045617940128365171508ae03d824f0626052c1b2822b078212fc2668b86845701ec18b87c1049e0c446d78313029608ac2918365170e0d8479d882b05b22da2115c24f1b5e0c4418b852306261f044f8836504c6092c219822a8b87096c5868bbe84c7098413186d68a47091c2b08dc11a750c5e03d824f0626052c18b83c10a2f12fc2668778862f148c03d824f062605046d783110436082c18b824b0ac216ec1418ba6862f148c03d824f06260504188821b041636bc3ff82611bde2e9a176ca43161e2b847b48a9c84c70dec2a8424f80f6093c2f28d2901b603643e085c30e9d093e1bb824f062e388c01182f50be201ec7518acf059e091c1318ea50a2e324c2708c3d0f2e0e247754263862e2b3c1258ea3059e008c01882f502ce0d9429e81950b72317c55e8a15036202d40688c3d083201745218ac517022da45c1803f0b8d01765288b1315ca0174565424f86ee38647518acf059e0bb403d87c111820bcc560859f061a008c1728263049e0bac380878084c7052c3e08dc10b3e04d41318d3b148e0ea427284bd11710bb6751859f061a01ec0a58d8505da1de43dec8f1068b1c0441742ed80f6052c18689e307ee17c4567807b02960c3475182cf006216e44f18365068a0fec1bc8475057a14046958265171226843de82ed170d0d16186826305ea2b3c03d8ea3059e00c42dc8abd02ce0d9429e819511ea0b8420a850709fa07541bc81a5068923d61b2819505c619e40828379068b23d45288bb3175e2ee41a28aa493c736142d284bf099a1f523ffcb15174d1f561b286dd17751c762e1871c8f2f01ec3e08e2305ea008c0188c3d1dd6278c25f8487890e20023c0ca1b12b6380445344918302124420c84e68efb149c2ca477b81ce379a2eac7ff0f2e17543ea42c58b8a300c162474f804a024404783650b061dea38ec08f06ca1dec38e874f0f022d843be4ab39baa3652523c215148d168606985a094db02441bf85e4893738d424d4289851231022e2c0d301aa17122c7c5bd150e163c06c8c4a93632ec45da8bbb13622a8a162c2c50b8a1f842d04a57975e32e45d947f58fea277a134c26907c639d452b45d993ae17644e64a4f8a6e282a4ecca5117720f5c5d749c9949e2eb41eb8bb692eb01a45e0468d95462ed45d8868d149923d654e8a4316462e045c180451e0122e6250870113b121d65058a0f14b2280a3e5c86912a627dc7d189368f3b27244ea43818a4e303c1c08a6c8f371f041028a171abe24e204ac59b16fa165203dc07b012a0bc460989ef1b5e080410d8bf506be09943cd882b0f3e2f7c3ee479b9826087410082f11b5e1e6c79d83611bc224723cdc79b11ea184c2ec840f10451e6e3ce85d90f35103e38085cb052d0bb65f187c8812b01ec04a82150f95025603d840f0402082c10e821b11721f44415879f0f8a1f744178793189e1bfc17682d910ea18642498c6b012a13ac6d387f2917322e4478c91d0fce39042a448b991ea176478b482790563dfc413422b96d22e2c59d8b8504562e02429cde110551de61b28b868e0321d430b46ef97762dc45a58bb504562eaa36cc8f10ef11b5e41487d110561e7c5b0882e881f01ec3e542cb84962b3a05ec57311c9) (q (ReplayFast.packedGroup 6 0x129c0368afd075a0ddc5f9833d02262e92036c38f0532353c18681130d9100c603580311cba095c128806d01ba05ac0d8831503ca17ac2f7808100463b220b5c04b029602046e08ce30ac1037672e80dd03620c5470781e303ca2f6439b40dd9cba012c371814b02820204266897b0042391c21a406d80d600c4128825704b2397403680dd00ea05ac0e58e2482d701ac018825904ae094403687c101ba0bb472e83150e6e3a946e08d5d03ce0d1a06ec06b0062096412b825100da1f041768e5d00960c2c04080d301aa2e8c6e082af0ac21f0429e80dd050e0e0c1e38c0f0bd200d47ac83130b0503761ac8b2b050901b672e82af00da01d418a85eb159e14841c08ec880db012c63c830b0dc6020406680d1174601b40ac8237094e129428788cd15ba3334758406d8a42160429e844f1b422fd419181230ff229c4267816b08321a4c25385610b3e01b44ae86dd0ab901b648986cf0dde15dc402403180d6062c06e82150062383c03a831506ca16942f885eb0bde0bcc17a81770f820afc1d481fd03f201b44f58ea31dc2114c22f844483f3008c05482a91d9105de06e8215031600c418a82f505e617ac03a85a51c1e28ac0bb83a916f6142c28384fd1af206c42c58269015207e454489de82ef17846da81e3178900c606e82150316052c0a38141169e0ea401b80310bc202bc53b82df0a1a06b4283847b097e05e43ea85a481bb062c0ca806b090a088c3a38947048e1f0412783650b4a150c1a4820b0436092418480dd1eaa21745aa8377096103764f88e0f01ba05dc0b488e3075e0b146598560875f355436b43499c5e059c28586dd00b9093e1238223090a10aa123c06b0316088c3a384851c1e093c123824906121a4c2b085bb0b722af40d885530621091e12785a50316088c4a384851c1e0c5471782e50bd60bcc28b82471df605b41d7806d151213ec2c581f9069225422c5c36513b10ebe2908e0f0046015476481b1047e2c5455e87bf1cad093e035818b0446251c25e8747090a383c1788a2700ea082c10d8249119e1a4c2b0838f0b7616e477d8abd02f206c413184f91afe093c48989ad131e37dc4c5424f8e3a0b12111c18b090a088c12783650a86169426684bf0b41088e1d484850316148411185430b160a2428b8f0f075d162e03a821b0f2d1216242806b0316052c0a3830b061e2d3c266837b19c60ea41118a55163e15442ce455d9056387c3f94543921614340d8451785ea0bcc2f78e0f012a104c12344a38a4208ec395424f8f82093a242cc830a850cf60898d451de60b8a13dc7ed1135088e489895c839707f418a418b83161d3c0e58463090a0bb20c5c06b0e9e072c176818b0446085413d8075062a17ac2f781fd067a2b3c12682ea867b0ddc764824d112109ee10a8e2f0616053425384a50d920ddc1d686ed154e1fe419085b11ea20972111c1cb03161d3c03582ed04f610ac1b2876d0446086c3ae8377181e35e442e80d50e61088e0c5806b0e9e072c176827b08561db425185171c5e0c5419e82231eb2162a215c06b05e201d43b6820b049210ac6bc87f48857039c3bd8ea684f701ac187830b029a051425384a50d920ddc13d8517154e1fe4190888f078d09ee1bb876b0b320c8455383c703fe09ec3f0825c85db26a44d689111dee26920e5c18b00d6072c08382ed042a34a415682af0a0e09cc13b824d022629f42e38b9485db072c0c5806b05da10ac2ae85f10a0e12a22aec1cb031601ac176842b0a0e16aa215c521061e0c2c0a68145094a1a4c38a85f285db072c0c5806b0ed60bb403a850713390bb60c582f10ed61d3c0e5846305da0d6414085c708550bb6035830f0ed62e8c2e18d450b8e08ec12e41cb8a42062c3a7806b039608540c88e2f06ca1694176876d062a128c27e85eb0ef215742b189d9139209344ef82eb0c8a3d620e5c74f12ba072c1b286d30bd61de43aec6dd13b11b4e0c5806b0e9e14844ae82ed0eda128c0e583650d26276418a821b049215842dd8ded0626315408883ac86271b4c1898bfe8aeb148458a85510b2d0bb618582ec839701ac0c582f10ed61d3c17680750eda086c129824909461a4c2b085b903960d6432284b189fa11166cb82c593b2277c16241cb97463c7c06780b103960d1e36e878085db129c25286930d910a4e11d844e83230bc43b58521042a28f46c3827905c21bcc5ec418b8e9e062c71f85428317323417683650e9e14840c883a9020e10b42cd82650526085418a850d0be20bd40c58a8b10962f8c42342938a420254188802083231484646806b0e9e150c17683650fee17ac1798309032234a4149806d172e2762149c02300aa12c415682af049a3f320c8c2e50a860d941d4809508261d740c88bff05261684415850b0aea2a2c222429397fe150c1b287870f3e0c4c14983470fa11fde6468d9b0a860bb429083a9051212c42668c0f0d911fd65e487f68fdb282c6f0896e85db323403a82010e9e0bb23cbc4cd163d1e063c9882b0fba299c3cf474f8d16244c0fc860e827f2b2c5898aa5033a04fc3ca45ab8e9e16aa3bcc37714560f1a3b6c4a90b5617c43a7c24906291c761628d9f0fea276238ac5570b3b1c5412e45578a4208ec58a855713d6167238ac6790ac11b3e5dd84c314ad1a4e6078d551ad1156e406855b0bb720bc4d086188ba3) (ReplayFast.packedGroup 6 0x1ac018807504ae086c44480410042139423e824901462f642cf8463016e08041e8830104ca143406f81831602337c2fa86110baa126c41040df8c961ba43c18795081e1e42051c0750ed614842b0855f07822c0470a81830b2e09fc23a404180d6148401880750492008402084bd01460fac053c5630bea167c05340a3808201ac018807504920084036c3eb0ac10106035852105e200c403a876b111209241298257004201b479d836108ee0fec1e083c3160201042af8d690b2e3854218827f030603a408a81d71442012a036c06b0a420bc401880750ed609241298257004211dc1fd83c1160201042af86e70bea184441540419aaa04c46d0835f01a21914398403180d60c3c1858031008234a40c884a306ca24f463b806d0a1613f406f824d055e069405181d50829037e018806b0616051c1878041094601b4694814109fa2a2428584bd004224f41e08c7703220d9429085610ac616ec2dc85f50fae07540d282af05a618441b7897912ca37dc4b5406d804200c40208d2900d60c2c18784a3127a0f0463b819106ca052c036807f04b2094462d82af0ac206940d3859f03aa14043de81e680db00c40208d2900d60c2c18784a3127a06440a5852106f6337c1bc85f50b361654132859f0b72154412e8bc5057a01b40e28be311e2252c4ad8df7129101b63088617105d0106010806d07ee0102053c6110395010602080310282051c0a5806b0616056c0f580210062056c11d80df047e01ac126806d097a01040a5814706160c3c3b580a70922225c131835b02da06940bc8475022a2f640748cdf06f211842fa84eb0c2210ca0adc06d097a010403580310296051c185813500420ec466f83eb0bea15842cf86111171029e3b5815b127901b6020803100d60c2c187802100da029c128814702960ec41f68379006e15842dd85b9050634aa053c141028e052c27280a703d70ec42ab8cde81bf0f0458c8e591279029e12e859d0cf2044c1e08e59014e24f2036c0410062051c0a5806b06160c3c010876b02b624f4248806d04a213945fb837b0aa21df2036c02100621dac035830f0616056c49e83c1028e01040a5806d07ea1672036c3c10a42158c2f485610b72139403f80df02f22184326835b065a143a020c031029601ac185830f0a4200846948477071224f411d81ff089e09f4251804105c6029c1fb847707da01b40f3c3650ddd010606880a5184e10d42098aee80630084035830f00620944020839504b22ab415783ed0ac2167c0e5802100d600c412883ed0ac2167c0c541cb8e0227120c5c68b0c2e183c4118573181905de1f6853d17562ed45518bbb164e2dc45a5843b010603cc01281eb1cd206cc62d40418062008403e8151008233520b5c2d9105501b679d836111e2214a020c02108ee01ac2908021006201f43d085e917ea33340a8802d0bea094412c807f06160fdc1f68c5b17ea01b41b280410ddd01b61ad88611902143a020c8f10bb500c6035830b061e14840108031008201b40a2814d071612941f485f30e2a34a425187f8814f148411d81ff04fa11e2036c04100422c5c02c816a808301ac185830f0a4200840208145029a0e2c1ca84a7094a39142f983211aaa17d412e8e5905a600e40ff827d130e0b8c53084eb06de18643ef404180620d94035830f0a42008458b805916a60ec40a88bf5084a11c4016812100da029c15c826504e601041f5850b09fa07540748bd9081a1182020c36507a20fec2aa8041038a2f8c3e4855a808329345da8b27177a10fc020406d806201ac58b8059076211c42908b530bea17a41db830b061e04d404a8575081a0974633830d09f201b4530403180d60c2c18780210ed601640ad8245162e00c40b5c4770761056e2908292806301640c881350a42008458b8b5317ea0ec42f485f5199a00c41fd806d897a1844250880080c71f9c2b9891c80972474415403180d60c2c187849506420974633858e804300c4031804b0042397403681b103ca1b7a036ce5d0dc6051c0a58bd48043012c03580310042267c707815b0416085410d830900da08ac467415b933e01a403a83150bde01b409f858b0a0e14346da897a80db0d940348ad913b22f4c485850903610086025806b00620c3c0a5814702822d3c01083a906fa104452a859b08de17145f0845304ba29dc69d404b8062012c031c7c1104d012e035803100d2012c0368e5d04b2095c128807506ca013c56c8081175e2ca45528b73169a17140f58063097225d2036c0310096267c034806d042a01d418a83650bde04fc4ec850717a504fe6c68cf30b2901b603580310096267c034806d04360c2456c816b020e056c1b2823717a6142409f415b80d60c2410580310ed6056c7aa8b5682b71dac239842d0a0e11bc4ce85e702b505ae56c899f0d9212f4493882680db267c034807506ca2b2c56c89d917a6041c2848aa5162606743c7879314761e32025c06b00620c3c185806d009602040668c8d094a38bc06eca871cbd01b6035830f006201b45f0899f191a016471784a715b21b2406e85c317a5037621682990b3501b6035830f00620974036808b1d720a8416f8b8f0a4e14a43fc8c8c80db01ac018830f04ba0c2c03682b50dda0ab42d28277191a016471785c70ff20a644f583770b2a11bc2298bf280db267c64680591c5e))) (q (q (ReplayFast.packedGroup 6 0x1f04102803b06ca16f402e804b0f3501763e088748097159c5e0403b806200843e082050076012c132805d14321624505405d8062008401d804b04ca1f04102805d14361624507405d8062008401d804b04ca1f04102805d14b21624508405d94123bdc49a404b842a0bc452482df054d00ee3e082050076011e5098c3f143900ee3e0803b0db2286c50b88a71dea25e201dc7c114b20252010c031004201ac023804b00ba028437682151c5e00ea02ec04b008e00c40108075042a1bb426d805c8077132c107830b029a2074543898704ee00ec2cd405d80ba01f436c8e13128101f603e8a3b129e24cc5f48863191101f64348953126e2fa4644816f13ed017649d805d1276339c03e8e4112623b1c4a6407d9c3625b203ac031127601f402e8075103e15a41b3407d806201d449d8d0480eb01f403a882480fb24ec02e40759c8201f2025c047006201d410a804b0146029c4ad89791d8e250a053ca5912ee24fc7638956814725cc49c8ec712a9012e018893b00ba00c449d804b11ca183a025cce700960d9a03ac047006201d4050c9c504f602542ff861714b2228c4bb893f12ae0c7437b85411b6501d6018893b00ea0172025c8e50ae6206a023c021008e2054025409592e6284c6f0889e8097012c0188826809700c449d805d009600c403ac367017a01d403e856d101501f644c8a011bc225b203ac79d14b2271a025c2f1042a09e451e82df1491011e3b58031004201f402580470229012e178804b0ed6025403a886f07162c0204ac48b02c20bc43b5814501b9011e178876b028a05346318a870de60a04023407d80620c5c413405d8db2183a025cdbb1b42073c1ad4047955e397a020cc9112e500c601887c10ba20d12018c047097a01ac01080410062383c0258215062a01f42cf8bcf0689011e03580410062012c10a831505ea00840b38e0f00fa16ec2cf819106ca17ac51584db032a148404a82710782158c1288abd00ba011c0318344808f2c9c5648ae3149a2c440238a22812b383c10a831500fa16ec2f58a2b0152028203ec2f505e617ac10a85210abe28d4126803901520aba025c041004220540258201014612f403e859f068a367c77385d880fb0104035804b061200c4707821b012a1bac124807d004215841e083c31602238c05340958082012c1058031014601f429080950a1610c40d840a38096082c03e80a319aa2d5418840a788360c42051c04b041601ac18480310082383c12b807d06ca148401083d1084a025423b83fb086206c40d781d7016e14c41b88360809700c40208e0f0042010401883150a4201f42f5804b125e0f042b18b1506f2166a025c315009616ec2dc805501432af40d8404b8bd6012a03ec041004220540358021006201043b580750416086c124852100fa12f446783c1014e158203ec03100ea086c020806b00421dac105807d05e2095c2728d7f014216ec051835b02f211d2051c0c706d502860358021006201043b580750416086c03e825709ca222412480a280fb0e2446740418062008402082151a520c543f48041042a00c418a82f50be20644035807d097a0284071824d05d619147ac8bcf0ab5038e03e8041042a00c418a80a10b3e12f40108acf07e209741698bcf06de241c6af8978814301f425e80410042085401883150bd628ac17a82f305ca17c40c88d290a4201ac77e855f1ad228d41328273049a00e409880a1083603a427b84e302da2f3c1a787d080fb010410a802100d6038c03e824d04a215647c282ae80fb010410a8031062a0bd401080e305e606446948521159e0f0401c807d04ba0b4c170813102960dbc1b0414b829619146bb82ac82970d9414683d10b360a841f4868c82630c542f585f11385038e0358041042a00c418a82f505e617ac69485210042157c51a824d00720154157404180420104265806b004201040988365072a160429e8e2901c6094c124814b0b7637b412d80251339052e72c899c81c700c409880e30b3e062c0e540e38a42052c0714131804200c4020876b022b01d4036c20b1039012e2908597162a157a020c041097a012c2cf8bcf0395010602585bb0b3e01041b280310b02008429e806b00da38a43de811504a609246f68b4b16e22a8c3658b5c822b167c71487bd06ca16041e88115049a094458a8b71149a2c9c5ae80f7002e1a046df41158b3e1ef42dd811500fe09641fa8e2906ca05da08ace290b3e0d9412e8c67180205a43de811480db012c2dd859f00820d94018853d00420f44035813100da095c1298ded0f7a2d2c5648b71149a2d7401f86fb0ce504c6290823b04a2156404a842d07f501b60108031008214841448d29073209c2025c06b0042012c098824900d904c62908597008200c458a80e38e6e0c52025c5210082012c09880e30e6e052e58a859682630084035821b04ae092411084e4822b2a8c5648ae31622293401e819d1445038e018831481bf044c186404b808214846b4859700962c542f58fcc8097396402080310a420a247408d690b2e2c547e683151bda2c04071818f03e1010602584bd006201d410d876b0416010466a80df09fa2a2206fcbcf090d02de1e08d5502622c02025c06b006201d412b82f104361dac44480410492080401084e508fa028c5ec86f304ca02dc79d836117be012a05bc2f10ed6) (ReplayFast.packedGroup 6 0x11e1c780ab0a1a23241d180910826236c1048529008d02ae1c78d711b6a02ac0a188db0dea09dc54b4177957a2f141398e2a814b10d42ca859b014a23520a4c07d0b2904de3cc818a8157052405540ad82462fc2053c41309a500ee010878900761f042c0813702ee029c0e581d91d1e02b20ecc573114a15a42b981db1d2a1c5c38c81d883b73a5441941cb82ee1e242b9856903b61f02053c7890a5a15cc01d80250f8204dc45888fd1e4e029c43f41778f1200ec2b48573004a1f0409b88bf120a25c474a8883014f09e405681eb039605da01dc0a704161e242b987c10b0204dc10781ff0a42085401d821b0ae6246a10dc5690ae625643a4874b03b100ee01d87ce842b25147d189691e6e04420ffc20b0f1215a42b987c1026e254c01d81fe8417082c3c4420f8f12082c2fe85730f8204dc43688490076217c6fa885a841715cc3e140a7826e1e242b988b110721f042b980a682ef0bfc37a40a7916e00ec0538c88815b09e451e82b50396022c0568af50fc61dec0bb41f1840207c20ffc5730ad21f2a0fec41302ea2a4c2f68182826f14b409b41eb84f212ec2dd8a48826f008403a813704020eca09bc1370f8207f42b98a3b03b716040ed8838826f07f40ff8573120a07ac09b41ff83fa15cc45f41fd94e601d6010816500ea07f411981ce83fb01d40b2882303fe059403a81fd1b3e082c107821502ca01d46cf86a104361f04499806d043b378443e421b91f20856173822c841f0d9c491836f1abe172c4ee420b86ce22bc1b78d5f0b96239a0ffc16500ea20dc03a816510860b9c42c8867045a367a0fec16500ea1f620fcc3fd04ca166a0f8cc33147901d603a8233152907ae46381ea80eb01d40108a9502ca04dc0f88573118e1f040f58905108a1a8447d806d1e4e21fa0f8c5730f8214f42c08839117e076e39a873311e607661b8836f03b2076c6218c35056e112c70641378ae6231c0f8813713ae1e446048c57124904de2b98d9f03f2258446c88550ebe0dbc61682e70c06357c09b8371045a0adc2258a3683f3178c7428499108a28e42978cac83e3170446940758042059403a857311fa22842eb88c718121e740f5c2e70901079e119836683ab22043f38b390b7d073e1b38822831f14940c741cb8a4e31020e2c02119f106c601e822e832303f46b3418f85fa09d20c5ce1d1511060e5478a8c82f3039c50f4177820a1ae20b7c17513a6106a0b5c2b71d75059e57c848b137905962b2814482b727ac62441599baa06a20a6c0d103c605e470281ac829703cc52e414789ea105c6cb414580ba1d6a0a0c80f09861fc2098c01f02922a02093c60904820ce208ac4e71e8a138a071cf31124903760be8efa80370604248835d15e6006c15e8772817b04e430640a782de2382050c279057101b67c88055056901766c2845c80a73c1c6d5828301ce3942023c277057100c640b83ff0fe5009e02987da8043009c02e802105de182419a4027814e00846a4821b067e30c47d082350ed600c40508047096a009c2f2806d00562082036ca8714aa10441c4846f08be114c2668e31034e143a023c0a700423524105833f186208d417880470ed626e409189fb014208142de8fa1162e20745554047814e00840508fa1046a352410d820b04020cfc61882f10062011c09a815117ea049c1af8ccd04ca1dbc036829702d60d82053c031014e02840108235067e1c947d08d49028e0504100820b01ba038a053c0a1017a029c100821d01c7081443a814b0db2035e3a28616817b00c4050815b017a04d4238882b105e2ad44d08e72817b00c4010833f046a05140a680dd04163522036c49d13a2272c58d89d480d720242a2406985a2035a020c0cd010100c6036803100ba3d04010403180d201740188c130436087410082f11b5e27bc0508bf506be0994020406980620174609820b0ed602841788daf043a080440e8069149e14dc4da88651136268c4cb404180821dbc5ef882a8063056c018805d00d60bbc07180bd022a029c10e8164817b038c0ad80310bd204c458b80bd02b600c42f480e3026200dc721881c82632aa420e8eef01ca056427140e380ba29ec018815b01c6028409840a38bce17a405180d682cb086c29540e380d6122c57c8c55123102f607180bd0751038e018815b017a129c63640bd80ba3e84035406d814e0874050815b040204d405e4031814201b4053821d0402038c018406d814229ec036815b026304d40538201017b04c443a406d80ba01ac0ad8145017a059403680a682cb056c0a6805d00d6051405e8a87046a059410581611836034c5668a2e82cb35240354161847208f460d415b80ba30c4035414b95762812098c5350bbe144c24f89d0822b28b47248adc81c714d46f18513142101064bb804112dd037605e8a87051200e206bcd6f1872138a063c2330c1d02f606b83691666059419b40a79a920082050c02105de017405080a6816f33844e040a7804208cc3ad40a385a20b242cb40a18c1209043fe85211a1101f622f846e8077322401d8be280eb24ec307405d867e0082025c7e71e2d011e3b585c6807709940b68422806328244da8a03141e14644fa4021804200c43e0803b143a24fc1028d5e807700c43e0882f0062008452c879a80433864010403194f6008601880210f82081402380310042)) (q (ReplayFast.packedGroup 6 0x2bfa0c9c291056601941368dbf03d22c845aa825d03b606f40df8aff02522b7a0c8c08300ca04345a0843d048e03ac0dc8193032219041398a410216096c59b4193835e04345a0843d048e09a4520810b166e0acc59d8b3504b21a9c3528c750d3a18dc1318b3f06ea109c78d8329080212dc57f84cf15be0d540c9426381d6034c2c882710c5a2c840f98d830c420a341aa8263013909c6212837912f909a60dc81af0b3e04345a0843d048e03ac06a82730d4e1aec2338425084e2cfc72884cf199613c20d7c10d168210f412380eb169209c459b810b148206bc59f842708ce09cc35341af969209c459b810b1482043c5858065048e04345a081af04ea09a45a8427584e22cdc0878b0b0372042c520810d168210f412380eb01aa16a413986a70d76119c2788425099e3942139c24704b906be5858083021a2d0412380bb0c5206ba138c08300ca04345a0843d048e03ac15b86070d461b1445481bf0471096e2e78b46818b0414080826080072d14001825b167e0dfc0628a99020a2cdc15b82b316922cd4218897c818b2d140868b41087a091c06286390c7631ec3568259166e042c0d740c5968a000c12d8b3f06fe03340628a410216042459b8b0b056e0acc5a48b3512fa164421289b30c5a1b545908ac31f0607cc2b840c5821a2d0421e8271166e043c0624271848e0964134c6a704bb31ec33a40c584b62cfc062810d168210f412380eb16160974314862f0c661adc33686ad08ce11b421289b7099e13c42d48f4f1692355426f8f1104c7066457f425d848e19d212dc10d168210f4123800b0d4e31ec12d8b37020a042c0d78a9884b7091c12d8a990cea1364520425b848e040433f8a408017091c0868b4101d6119c2138a99020a094459b4003821a2d045a2843d048e002c54c8101020a040c59b825114822c2c0868b41048e03ac02f86a70d4631ec05d800300e50966123810d04a22d02005c10d16822d1421e824701d60354041800b15be01840df86c50c8e1a8c35e8467084a109c59f89b7099e13bc25682539af22d0a005c10d16822d1421e824701d6035406980cd00162c2c0848c1d14822cdc01e80730c661ab4128ccf5168d093e520803d021a2d0421e82471f11002e041810d16822d1421e824701a6093c34d80bb00be00040058a4102162cdc1288b3f084e052c201828d052a0a442c08b211b062cd2128c05f148201fc607424f848e04345a080eb0c521a8c2338427167e303c1f68f631481091e0868b4101aa0f441238b4307a6342c59e424d958609260f18b3e848f03546bc810d047b2d0459e83d5168d08e657f8b1d15bd086e5208b3d040b0f745a341e587ca2d1a0f1c19503322bfc0918a5282271c3c316828d05222c842a58b34821b04340898260835f19d45204135843632b2099c18104f208e2098c02111a1035e6f483b5110a333c099402380462fbc0468db50246086457640238fd6035c01b80350046143453b40d78042143410c8131006602bc21a83a51c42035c22a845708b20e841cb81e501020a2c771817d0a1606bc09084bf0d92266c0938a7517b504c60578435074a388406b840b0742083c6088bf1152e29fc0d740d783ca078c6ba85050f32298c1078c6e812b025410280d7142d025611e8955012a04c450b81fd081227e2098c095026a08f44aa8247142201b413c8249026214740698acd055509261008a0300420ecc47642479426285c3a2877484730bdc5784135847225cc11e8955048e27e40c08a131bc2227c1b881d71ce20c9c09a8a63060a17742758619142d091e2048a16848b0dc41b781d705a636d45eb85e0848331fc100836f1d1a343211ec23918fe3434100823d05a6099414782a7113d08f61b7897284770dbc1698b030bc104c613c81308473008447642379a522f6211ac4dd1e7d08b60cd8043023602140328449056e032c31f86630c6e05cc04c84cf084a106a115c4a717e105260438d36817b052427040b7935202f405b8a9b135102f64d4822b0466243c2fe8611135208cc489845d0726361402d80bd10a21d6425e820d11b508ae4d58367135102f6115822d1352065405e8075040208be5f2860e845b26a40ca80bd00ea08041198cad121d02f64d4822d12fe02f44d4822d046608bc487422d845a0e844ca40bd816e02f2117c9a9016e2faa116c195135200ec0f389aa8143147426a827901420444036422b80422312111c21902c9049e4c689891316049c67389848443147474e8c7e824f049c4c68989130639044c54127824e1594100890d004232b4461421b8402059210ac2e706ce39ec02e404187ae005a00ec01d0081083e11282110071082e08c8a2483ef17cc0fb812f16a907fe0328089088219020c3c2331c75029e0108340814b104c0538a3f030e17b428080a482f3346c0bc8dec83b703c414e41d98ca21a3c25b84470df228a20eac9cf0f3d02ae2f480aa83972cf42238b44831717ec730417781a628ba098c51d171d02b628e8e8081530be405440ab8bda17c468440a984121cba03cc0a90261018e6508078808f2f3c25e87c10076018c023803b00c62f3c3e0852d015611dc4898577098a384c3dd40ab9c2e0084464840d0156078c0bb40ab815e36d405681ac80c7018c2968bcf122615dc1b3814080c70e545e7852d00c62f3c010852d03a9) (ReplayFast.packedGroup 6 0xa7463d8c9a800300145a28003161604345a0843d048e03ac041800908ce1a9435186a90c6e19b4003883f01320004022803d01762c845208255166e0b5404e400780d22b0c0018b0b000e03440ca8199035d01a60868b41000a2d140018b0b087a091c0758043033a0024005cf1501310026003810d1682035421284271ca22cfa001c005168a000c06a80d101a62afc0878a99166e0024561800b0cc2025c146829100d22cd457f81bd03f60a0c0cd811b19f5025e005863901a2034c06a8abf15320424520803d000e04345a080eb0d9a026c59f84251ca1002e06880d301aa2afc54c810904e62902004c007000a2d1418f8aff037a000c00481f501a2034c06a8abf1532020c0848a41007a043c59b810d168200145a2843d048e19d43e3862b056e0acc31b8b3b16922cd434f83510506164414686cd167d002606880d301aa2afc54c80830212290401e810f166e04345a08005168a10f412380eb164219d43e382950c560adc159863716922cd4366809b04e22cfa003c005000617c426784e3000e065400183531675001e0018247000e2a640048b0b02122904005809715be03347b880cb15fd033612e86608197043c59b81091482091c0348b30812f04ac596400b800a2d1400181bd037e2bfc56f8b3b065636ea004c10d168200145a2843d000603ac0dc8b3b0d2e2b7c00484ef0d7a19bc0ee4009800a2d1406a84b7095a094c59e40078006001c34b8b3a800f040c585810101d62b7c1e4866b18f60022002c003020a2c2c092810d168203ac0058a41021604040278b371532020c0038b4315d62cf4032843b019603340028ac30352010c03480970c6a1b1459d82b707962d22066c1051616002c520804f02022a640038b4301960fdc12387848197000c06881950332067457f8ac31aba129c5e14007801629040808a9902162cdc001810516160494123810d168203ac06880cd032a06640658aff167e01a4372843902960d0c1ab8001000e28cc59a40cd801629040808a99000604145858125021a2d047a9866f0d5a0644066837706f22cf459f842714bd06460868b41020a2c2c00181251ea619a431b800b1482040454c810b166e03ac5bc80990322109c1bc8b3e824b06dc59d869715bd03360808a99000617ac2f880cd008a010c5908ac3024a18c2005c1051616034403781b115be06dc004862f0c6619b43568b6f00162cfc06582431531032e0ce80ca801704345a08439001507163448afe8363000c0958c94820b033406a80d315aa2cdc0688abf1532042452080030bd617c4123810d168219d4314867d020a10942138b3f06f208d47778aff0b020644598819b1586049402c80390b0a07ec5908dbf1669064600180d3019a0a3414a829116422cd40fa805b15ea0a0a082c2470cea18ac31b803d000617ac2f880eb01a60334387862d01320a3414880691642065459a8aff03ea016c0e2828303362bd41c982f10e462b0a034c0030bde17ac2f880d3051a0a445378b34801329041238c9a800b0084092822a8007031403480cd01aa000c069810516162b5459b8009148200145a18247021a2d0433a870f0c660a3414a82910d5a2c8459a8cb11b062d242c8819108722cfa034c0cd01aa000c069810516162b5459b8009148213ac123810d168210942138b3f1e8a16040348b49087e0adc2e686750c521b0c2da8ddf0b6501a62128003021a2d042138b3f1e8a16047b58385019a0354069810516162b5459b8009148209c459a82b3052201a4137867d036101a61a18069167504160048a41007a000c123810d16823094315862f0c6618dc33686ad01de2bfc0828425084e093a082c247021a2d0407580d10daa02642338ac308720922065c1e31585002600484d9167900260808a9901060424585810b166e00145a18003021a2d040758009084a109c59f83791ed608d42678aff033206d40658173022e047c64a8ade819710ec03286650cc6197435680cb0cce1a1c16b81de801304345a0843b02122c2c0808a99000a2d0c001824701a2297c35386a518ea1a7431b86d51586041400483b9095e08b66548ade820b040454c8109020a2c2a0d7c32315fd04162be824c800b09440848b0b02162cdc0828a99010604345a081af167a10ec032800301d6035402783f7000a10942138b3f06f23dac11a83ab099e2bfc25381b5158618f411686631692032c1388b9e800b09440828a99035e2cf40018109161604345a0843b048e03ac06888cd099e119c352865f0d3a18dc126867b0daa001459f8ac309ba078c64c8aff132205ca128c10514822a64123825d0006041406680d501a606bc59e825b16162b5459b86a7021a2d040d78b3d0876091c128425b953229040868b410876091c07582730cd61a9c23380ef084a109c12ccaff049f3db459f424d81d6034436a80990cf60932082c2470202040c5208b0b193604345a081af167a10ec12380eb0c661ab42368105166e04340edc25b168103160628a98835f2bac0014193990a2cfa0c8c247021a2d040758b470cea173c6e84003968a000c59e80c51532064458581090326093c59f41938212290401e81af021a2d0421e82471726043c59b81091482020c032810d168210f412380eb01aa03442128271166a0de4159841d0b02064c63086830c7e392c0de8adf1f5a)))) (q (q (q (ReplayFast.packedGroup 6 0x3cc04c863b0d5a3212020cb4101e6000c5618043001229040208b3f1b9e376a020c00914822d0407980031586010c04980d1167a2e44020810f166218a43158425051a194432e8c51027a125c0848b0b09fe2d145148adf165a2c740198cd5025a2bfc0de817109c60d0c06584208213042c5a041018232046c11c40ef87da303a06ac09100062b0c0218675021e10944db8235099e00bc57f40978876000c561804307a6025c2138b3f084a03cc34386a90cda077407781b915fe08d45a240d187d6303a04dc42d0136142458540cb883e014a017c0031586066c08d86290c56197431b817300062b0c0cd8001037a2d1459d845715b62b44017409b889a000404d8a4107f211fa04dc003158603d404d862f0cda032c066c195033a041c54c40cb89f629e45a2409b80061d9456140698cd2197c034406f80062b0c0cb8b4300de013c520408185a22cea027c379009e0fd41f3406f80062b0c0da8f5316823c445a28f1917ee2cf426783db0d1101a601e817280c7046425b8763145101660018ac30236111c25583c5007b133c5fb4029809e06a2008c025000211b467a85c9166e00a45a440058a0a2d12001c0031686004401e8b3d000a2d040838a9900b22cfc0318a4101aa0332031c005029501660028b41007a2cf40018b4317f229041ed8003000a2d045fc8a4106f210b457d80910022041c54c803d167a01645a186750c5218bc328866d0ce2018c24b83b11b0a01a4090812315be2bfc257856a80d3084c0ab406380062d0c0088f67098e2b7c25581211d122d145978aff01de2c2a002c03d000a125c59e800316860f4c21d80d5024e131c1cd86af168e1a3c06583bc807b016400081b1007a01467b28b40807b018c54c803d00de01441bb800316860f8433a86330d5a01a42128427167e024422a89b71cd60204385809b169217245a3409b86ee00045a38cf5166e34ec37a825e8103000421e843f168a2d2427b8bd9079d01a60018b4307c219d431986ad0c5e19b4315863701da0044233843d087e10e45a28b49167e2cbc048811315fe2cdc07780691615018e0018b430022041c5a08081148203e41f080630135020602c8001035101461bb805900062d0c0088001022e04840918adf15fe06ec0288a9905ba041c5a080610202057432d86ad01360204520409b8022041c5a0800105ba000c5a180f907c206ba030c3d107da290407c810c80a3048456f812315fe06ec0428061005a0ddc0018b43000201441e883ed07d229045a38b4101da19d404d862903321944585886b168a071c22d8b6301d22d241588d3480a3048456f812315fe06ec08b8003168604040ae86550cae19ac31780ef161631e452081e50ce9000e0a8800301a2129c1bb8190802b141c5a04003894e000c028815106ee0fac2798ad8800700040088ec3002a290463882a309fa2cdc59a8507168a142c4268b411616042400141518002004400a8a41167a03440a88b41172210ec07c84a70342109423381030d4d068607c8011000235dc7688a9906f219d459f8633084e2dd20a8c0d10022041c54c84a700b213ec5a2850916162f745fa8151085a2bfc7c18b3f033213443c540d1899600160088004802b3b5c26580048023004454c81a71616069457f81b5032a00547b280d102db2fe452040d1967a03d40ee866b0cda31ec0688b211ef60f6c0d040d192161c6c1518501166e2cd40e58684802b004454c81a71616069457f81b5032a2d0407e81dd0cd631ec0b6801514822e4464d4015968205b459e843b00222a640d38b0b032a03f400080071686143c1e9801501a105b60088a9900a200040b681b1835229020b6c0111532069c58581a515fe06d40ca8b4101fa07743358c7b02da326a0d7c4250862064a0b6cb4102130f8c5a34011832a024c0088a4102122c2c0b68b4102160f445c883e106ee2d0c25381918b623b42085c0ed0cea042c3178b450cda29e20b6c16d15fe04245858011148206440d0c50716850646046819500023d9459e83db0cea18ac31786370cda3c445a28b3b08a2153455b802f966a00bc59b416d8212024c0b681ac821300440ca81a115fe04240dd81910a0614245a28b4310d6194c32f8f71099e13445fb8b3e832329045a0809b168d047e0dd86510cba1b1462e8dd305620c641a183631675026e0dd803d01da0f8c0878675084a109c3148633167e19743568f71099e394420f84370cb22d22008c1950002001c5a1819117f22d040d78b0b034231e457f83d107da2d1c59e802508763a2456f84af0376047c0088c1714d20ac47c5853f01362af20d7cbf91682064400080071686024c0ca81d70a1e06b40e681af167a0f4c21d822d002b06dc1e484af002a199a0d7c05903530fb4040419181e6052e5fc8b40821f19d40768d3e802b1a3c32883b9002a0572086c42508622cfc21c8d18821703f401e86750c5618bc31b866d0132376c077842504b104267448ade819300040648b49020b2ae459d410399d22902080c4ad1a2a2d12075c3df168d035625584af168a034664c8ade819b0f6c65f86748197222c40640c5804e097a04ec50d1615026e22c8b3e812f03cc382809881072cb456f4069887e10f45a48ae9168901165a180098002001e1fb804f16ca095451740058042054a000c0010189000e02f81b9087a) (ReplayFast.packedGroup 6 0x2cfc78c8b3d06ea2d1c01283d915722adc5a48e27109e14fc59b8dbd0b963aa200bc00716862d140098b3f00062b0c0008b41007a03f454c808b15722d2400b8a41007e0f84612870b0c5218cc2e680550cfa1ab459b81af016a37e4013828d166a2c840f689da802f001c5a18b4100022d1401e8a9901162ae45a4802f002e2cf40098b3f06ea2d1c2e48dbd18ea1a9c34340178002022c55c8b4903a6116c00b80e905620b0c59b86070b9a1aac35985b306ee0fb4693402f96860f441e98d171679005e00980011562074c5698e26800f2d14000801715d62cf400382051481005e5a284fb00062b0c5a28009148200fc07a80730c661ab43148c7b15d62cf45a0803d153201540178adf036e005c0e98b3a805f2d1401e8a9900aa022c5a0802f024e2bac59e8013167e11041ba800315860024520803f01ea01cc314868f0776181431986ad18f6019425e808903a2005c0da812515fe2cec0948dbb0662337c01c81e90912186a00bc08b00262cfc22083750d1e0eec032808900021b1415880c901d22cdc22f8b490292169c59a801708d100f60018ac3033a002a017c3d100262cfc5758b3d06ea11040018ac300020fcc1fb8b4114822d1c07e803f00e60094314868f0776041429f4017884a37e200ac0031586045c08c8082802700bc0018ac300262a640688b3d002a2d0400580f3033a066c5858aff180a29045c880170c5200f456f81d909fe2d1201ec1291659005604d802e802700bc00983d107e62d0401e80d1167a290407c81030d4e10ec5a38055000210c4702837910ba11b467a85c9166e2d243f58459192d004e0178015000210c4702805501660de41d585530a5a125c0018ac3007a290401f8195005e034459e828d01220f5c07c80730c563144311813d022e004c1078207164100f60008007005f000c0178a9900b2012401e843107da019a01ec02f1532016402480011462013c5a28b43167a12ac0e58003158600f457f811b005e2a640ca8431078a133c5a3841f0a7e15844034059809e2d1401e8aff005e2a645a183fd0126018c5a08097167a041c0ca8058809f013c01784311531013e01e802f1532000c0008d770a0a06aa01ec02f153200f45a2845709ba394a01ec03d168200bc54c8b4307fa000c561806300de01a40d18b0b03720de407e81dd0cd6199c33786550d621ab47968adf039204a421880eb16a2033c048800101d2013c20e4069805e2a641fe803d168201a4031406f805e2a641fe803d1682018c0ca806988622ab2031ca4101f2024a01ec03d09be00bc54c850100c605ec0834063800200bc54c8b59020e00f40178a990a022d14217844d01220ff40d1879916160de420e804f148203d4049404f8092375401c8081130d00f60178a99089a394a017c003158600bc585819d01c2002c5a2803d065e2bfa01ec02f1616000c561819d0016046c0da806900dd00be5a1809100062b0c0278a4101aa2cf41ed867500c62bfc0cd802f007a002a031c04f07fa03145a2850307fa013c0628b4514822d0c06a8b3d07b603b45a0800b032a3c3403140d587fa013c0628b45038e000452080910006035457f84dd0a06002c0ca8bed031a04bc06b40d586fe000c561819b03de0352027c0ef1686000c59e804f16820f4c59e8b431682002c07981951816018e56f8003158600142578119087606fc0ec8a6900c61a8c357846d19ce1322070c3fd018a000c561819d009e002a062ca4101da024a04bc42f181e0fbc52080f7018a2cda049cb43167e000c5618a41007e024c5a083e1087a01cc38586290c5e19c404b80cf8d1e2cfc22a8459167a2d2425585c914ca151c30784c8812f2d0c0498b4114820f8421e8003158600fc03986330d5a119c21286290ca23cb456f862f0ce2024402f80011ca2133c3bb809701d20ac44548aff025200441d48ee9181e2d5459e816509561322008ca4116862d041f08003158600fc03986290ca23cb456f80970c661ab421e83fb00222d1a04bc0031586070c0e481c51615024e5a180031586290401f80710c5219447968adf168629040488003158600fc000854f168e0fa459e84ab16122d2466e8b3a80830f747b28b3c8017000c56181011682000c561804300822d0c049837901d6002c520810f0cea10943158c51027a125c04b825f00b60fec1d5409780062b0c0218b4100822d0c04980eb0016290433a862b18a204ec180813d092e18a432e8b31051a043c21283790122115473589b704be08a429c8261099e000c5618001159a03a40d98c451c9e061457f400b812603bc005406786f203844db400b968201045a1809301d6000c5618043167a002c2128097027a1924327865d0d6a019c5a284ab098d019e1bc8003158608d47b58eef15fe133c31e8b0b00ce2cea04bc00b084a2d0459e843b00822d0c04980eb06f202440008497107614b45a38097095612bc2608b4515be115c77781d10a3a03a45668b3719ea173c35386c10afd025e5a0809306f2002c2128497168e20ec04b85c90b9e2d2459b8459083a09546c2409796822cf421d80411686024c0758379012203cc000846d012e1a9c5858c75077a14fc22c80cf1675002e5a08b3d087601045a1809301d603cc0018ac30086002a075c3d303de2cf2049c04116862d0407580031586010c5a08b3f084e)) (q (ReplayFast.packedGroup 6 0x2a029c209031d014609b89be809f38740ad4045995a080402240499d8a049a022c05d0c1d01060208913132d010e1738d5f185a32b4610844b037239fa020c99703ce266201fc29b03f210a201ec61509d60f342c3403184060dca005c00b014100be0108008805b2df4029400980121ec43d98031005a1eaa004c0090f5600c43d9400980121ed43d9802f0e0500263d980090f6a38dc3d940318f6215cc76287a8805b00b41cd87a4805f0e6c3d48f310f4d00b62bc818b0f5100a6245872c803f1c241834019806220a200bc05b0a75001e18c8b9b14962e845508b5b00060f8400340158a7e204a009c1810b463c24626826507fa2a441af401184320282005c51d02ea08441128f95083200e2004cbeb04661e8a003ccf70ce900060008f2f134d00167c08b8a8007000c00a8b448007001400483e91682004c59f8003084e2a6402a8425000e2c2c2c68aff0002290407c800b09a2004200ac0070a0a2c2a001c001148200241e88003158600fc00283e9168203e403986330d5a004c0c9400b80120fac0024009800a0ddc00483c708b62d147b28b4118522b640008a41000e2c2c0098b3f002a002c58e8cd901562bfc27484d1168e0f8c3f2400b800a116c5a28f65168210dc29e8adf001606fc0008a4101f22d2402f8013167e02240018ac3166a389c0a482bb18f6392c31f89930d661a742db85b309da1194202400b800a116c5a28adf01ca039c0098b3f00062b0c00586290ca219741058b3b0632322c1b1840715fd002e0008a4101f2000c561803f00e100260028051168e000452083e3024d00060028001005100160048bf9167a29041028003158600fc0028013167e01dc59e4009800a2cf40098b3f00062b0c5a0823d1e361a643198009148200fc6dc400980262cfc0028b3d047a3c6c63a86a70d2a19c4348869d0032001c585819500162a640d1808b1682005c0e183750882000431380091686131c2648497168e33d422e8233166e160462d816304aa100c0a280351ced00660038b0b002e000c0008b2d005a04b409580d6800b001c585801703862cf40098169163a02ac57f84e700322d0c25580048033001c5858013167e13fc5a28b4709a208cc40b4017967a001c5858adf002e12dc01740178032005c0018ac315be04640098b3f167a0dd42208065000e2c2c044803d1e360104329869d0c6e19ec20184cf0b0201145a284d115fe007c0ca81a31532010c04c80f1013e187c59b828d03d2099c7678b34803f001c58581c107a2063400f8c18808b2cf40098b3f15be005c01e8f1b000e2c2c28184ff16820f4c5a1404180262cfc59e8adf002e00f41ba8441077e000c5618119000228a42b58b4515fe2cec0468ab9008100f60018ac30232004c59f83750882000434886950d3a195c201815f145215ac18c8b4515fe2cec0468ab91916389a00ccadf167a004c59f80031586290401f803d0436006478d403d95be2cf425b84af168a2d0c00384ff161500be5a284af09fe2d0a00cc6950d32195c31980b913c9005e56f80171682001c04e4017884a000c561811900262cfc59e837500ca001c58580890002109c54c80550b2638142c6819515fe06ec00b80f901fe290459b8c0505420a945a18b35164212bc60b81ed0031005e0dd80031586046459e80071616004c59f80170ca6195432f81ff02e60ac42688b45038e2afc22f8b49056e0aec59b82a11669005e0dd846300062b0c08c8013167e2cf42208065000e2c2c04489e5145212bc5a28b43038e30145208b91007e01cc08f8628800f000400381b9005e2d0401e80fd153201242128d77032a07743358045005e00f454c80010092109402a80b5002e0ddc1d68ee315b10126017803d1532005c024805f009d0126003802f168203f40098b3f088606e404480031586012405d86410c7e316431286670caa31840ca819703c22bfc022802f16820ddc0308adf00b22d242e6836e80c30004017803d15320154058828d011604a465b8d630072296c1a1835503d209ac59a4049802e012456f8063008a22cc5a482b700c22cda022c017005e00f454c8b3d008a39745c8404580262cfc1ba8c7b18ea00bc5a080fd00062b0c378804513262902031c02f007a2a6402a808b000e2d0407e81b909d6004c59f80031586000433586a703ba07846038195032e0b5c0588aff166e0a841528129196e056c73384e0809300bc0038b4101fa06e40248b3700c22d2402c86550cd630ea02cc0031586046400b8059000d0186158802f007a2a6400082bb166a0a84171404980062b0c08c8017000e00bc5a080fd00262cfc22181b9011205ac5a4804908d61a9c32a8059945222cc59e4049805e076a00bc017167a0f44017803d1532001c5a081b900062b0c00083ed148201240308058802f0f44017803d1532001c5a080fd0372004c59f800106ea018c5a184ab0de21a5463a866d002d018e1e8802f007a2a640038b4101fa06e400083f7020619ac00bc6a7002e077202cc1951aed013e72e8a40808b001c2558044808314fc5a3402f805e2fe45208041168d00be017816d000e06e40018ac3009300fc6128c7d16dd00be00180cd1585001e0098b3f168a001c2208439167a3c645a04007800e2cea00bc195035e35da003cb4503a6000400b845115a62cd40038b430026) (ReplayFast.packedGroup 6 0x2c1402080090ac23a8c77e823f002637b2004c51d1f26361400b838d000e147c5e68b050082124c02185510012017c60f823709ee148a02fc0df02a900260108d85040212f400440438a3a3e4c6c28017071a001c28f8bcd160a010409782cb008601ea004c00b17ce0022021c50109fa0fea020c493004208041f680431aaa2bd403080408087124c77e804306422bd458a40439dfa098439b8def002739e40c48ad710c21dca008c0110106002a008c00b0032002c021801313e628ec0218819125a25a4010801111c1010e40c806f001608cc00985731256008446f805f12cd004e010800b008622f4042801300d9010e005807300860064496407987260e8406e8c4480870214005807300f2088c40c85f70026010c307408582ca002a03cc021003222b2039c00b004201cc09a88e080e7002c1118021026a3784439402d80c600b413e8dec80df0d9c00540438016206402e8579040200bc1cb848304ca010c09a829710f501260b2839700920834065406d826a240202fc0031031003e007801080a70c64029805980761f6202acdff005d014e02983190076384c4338055141a15e4010802f11d2278461183951399015618c803b00a601d41008021195a23a2029c5fd0c1e0dbc02183190076207a027c21d1205003602e825707ea0032021c5cb1885003e2ff85131472357c7088603185a0dc41b7811d0b5e16b4259800e80072964001403d907a04e44554031843e0592015ce79009d009e00c80948023357c616844b05ce0dbc1b88cad184203ec0dc80108047258c00c8963004623fc01081351175008e4af896312c215cc70988fe803308cc30983670a920084011823306ce031c2fd88dd0032225430980590bf2279c29087691e4602a41ce88ea804708cc1b381410c2500661198367018e17ec59c89e102ca004e10080808007000c0214011800639fa007c003146d001e00382330015001e28d8e8b1d96146c30483c10ab20bec0038f93188d001e7658559072e0fa41f583ed04be067c013829f000d00360068b6d0b9e2e72006c5c90b962daa005c7dd1056003441480210012003c410800b00221e7c0ea82d900622e643c9802b0081002e0078821001a20a400580190ba23132008c01100420034414800f1042004c368839500be174c41740138042091400440118042002400680231051003e01080090026003c00688290022008e18285dd0eea20ba008c02307421b42007c013001a20a400580191c5a0212006c00b00420024007800d0082004401e8d8504020c0c1728325002500f604a882b19222082008c5210016003c415800d008200444db817500271b843cf40118006148429e8021001220bc0218e8b0f8900360108009001a31fc12081d4801f004402080210012003c11d8054802320ac0088021002600f46f0879f015e38ac54b82d31d362fea01ec27900e5004e01e80130f3e008479380088027004413c8a97040200841d980088023008400487931056004404a806f104200c458d81f10f3d00460088801002600f61d08820802714844158021002220041c7879300121bfc018879f0112014c0f583a311d500463c980211d0a0022005c00b105d003601082210011002e0058821001a20a428a85d100221e4c01080091d0a200440686010079003601080090016208441580110f2600c43cf800d008207f41d9820100d900460058821105600340208021001220343008013105204cc0ea8cad0f8a185c413859f1e71002e0068041001601e40c0882b0dfe0dbc16c879f002218745828a83022a0d74774849280f302942e886431019002e037800d008201e400588291c060216771809480f320ac039cde10f3d01be01080090f260e847428800801b003402ac79f004200241748e01105231fc1008d8503a9003e01080090d421e4a006c02100a9000e37e808b001a000c00780850fd61c7a006c6fd001a17f4307800300ba08040078073010a357c2cf874d195a01e2001c00f00061bf400685fd0c1e15b426b857300e6021438984bb1d2e1dc2007c06f0ec2000a006c00300e60214037800d0e7e00443b08710801b000c37e8e410e85000e3a080850dfa17f4307877f1abe30b42cf800d0a7a15040438f0717c2029c001400d8dfa2fac0428581001e003406180bf018216cc36386550cee08c418d84ad02b9021e37e85fd0c1e28ec2a08a07010d01de747805c80e701cc3a8834d00ed01ce6d486fd00de1cec1b38d5f06de172c039408b83ce031c2fd876681130e3c1d18af4810f0084394406f8dfa01bc119860f0bf61d4a037c06f0e7a1bf404381350ea9021e37e873d0bfa386c3ab40858dfa020e22e80590c250206119822e80f30084386407780421ce2039c085010e0d2c3a5407189963052037c0210e4100e62f6848f0916123401b816f00f200e2034c18700750196047809101b2036c7cf4037806e14a40324067811e018a032c27700c7165c393859a80c331fc004405f8dba00ba02dcc7f11f1016602c805b135e0e6c0a0405b80b611740e7405b88ba2a5202cc9af0a9101063e887cf008208cc2b985790f6e1f34017839b0f922faa024c17902c901063e987d0805f02dc01787ef00b201042b9804880b31fbc02c8201045e08cc65687b880b305943f7405584820022021c36f06e20b6c021400b9f26))) (q (q (ReplayFast.packedGroup 5 0x82410b8017002a006400ec52d00e21d3a00bc019152a15cc494400f802e08cc2b980210f623c843e1800f1d2a220a00bc0190f1100561008068802700640234011919620d401f8870801300843d64005803200063a780110002095c6f587c10a3a0074026820d155e0e4c10c80d30742001457a85f30bea2e8c6228af30246260430840058a3a306c004851d005900063a78393074e0054053874f0f820044017800502f2000460784cf005100163a7801100261f047c9851d000a029c00b8063150a21bc62240179f262bd428e802f03e62abc5e385f30a0e182c0138802800b005c053874f00421f0428e8f73005e129c002802715b100a65fb8802804f0f1c2aa84551b55005e05380150e9e1f047c98013002200841c983a7002e2c9446d814300f2009c7838def1bda2c540bb40278a3a00bc5be8c2900c605fc09b84fb09fe056440140178db61d3a00ac2230e9d004e1d0874e802305943a74007809e24ca002c9ed0ff60f641f28a4480030044003801507360e34009851d002e36147c980050b2e16540f98493073e00a456b8def006a00ac0698e33058e38140138c2f04c20fd41f6800100660144726403389ba14140d68a6b02a600ca01ac4f7030a01ea019c33b158d00ae28e859700563612014cd850a3a00142cb82c9005200ae3f58dec805300541c68d850a3a00142cb8595082e3e4c00b8af503e600ac164886101d213f4280807f00d5001628e80171f26001428f84931a0602f2002c01507360e3428e80170a3e2f3456b8c1b159a0b3c1308c2f07da2e1c0028a6a804f147400b8d851f260b34113892f0582015c5e540158a3e004c01480150a3a005c4f580bc802b004c014851d002a13846c284e303ee182c009803300520054270851d002e00ac6c284e303ee009c09480a30665009e28e86bf179a058200ac51d027e00bc6c280150496140440140158a3a005c00a8bfd0b8a36b200ac013137600d4019851d027e005c7c98a9f09fa1ddc46d8f73002a009c30540138a3a005c6c28f93082602b408881f3092601f46d340078022001c77180099b0a147400b804100120e4c0b3851f1f2631140098311181e010c0c2805f1e3a0db202fc041001200a47c98d8507263114021851d002e059c28f801306222044607802f0a0e31a2021cd850a3a005c02080090726059c28f8f93188a004c1888c0f005201ec021888d09fa12a2021c07b0a02028c634802e80273e4c57a80128083147400b8d851f260e4420983110a3e2b5c24981828013147400b8d8500521c1c1d58d1b09c2139c1888dc3191613f464340078022147400b8d851f260e34003851f179a) (ReplayFast.packedGroup 4 0xbc1cb801b004a007c011c4eb186900764d7801b801a15240b2820117ce0022008c009001a05941008081001a00440048135124100464d7800d1f2614742fb8009002200740178165072e0804011891f10f22454307803f18fe210447b801b0049008e006816504020204004401d8bee031c692891e80230854004400d801e00640254009803a088c006802900ea0804011851d001217dc01086110ade0042014c00900420e5c02a87b0804726bc004400d801a002600c8009004222d2006c0210f620074111800d10e2378401140259f26088c014400d801a007411180210f6226bc7c9802506ce00a61198579005e2c14024817d05fe05346d040258bee007401087b1072e00bc3818c36801b17dc00e80210f6200942758c650f5e00a42cf80c70042007428e8e811b561ec43838f9302ca3c1c111802100362c546f780a70ade0984617800d174100a600e802509d63a0a012c9af003f00c409b820d02c9007600781310042003c62b88d6802f32b463f801e802b0e54000400f8032003a009c48b091a17b400e400f802e0054245848d0bda004c00787c1007600760338038802b0064012800f0026005403a80170a5a1d3c3e0839d003a009e01b8277028e0af45e282a6804b003c57b80158402020c00a8025166614442994015801e)) (q (ReplayFast.packedGroup 3 0x36c2006c009000f006400a4005800a0022001c009000a020c00484cb00060e741ca80131aca01941c58143182a1bd40134003801e00343ec800d001e00843d5800d001e0f4400c836f0006001c16c889c800f0034007881e8007003c0038367195a357c17380030af63082006c39b00130024111800c8013006c1b3800d003600440048233002e01dc0714017801a01741008233003a006c2fb8011001200842bc802f072e007c00b848304ca008c2f18297008a0b6401e402380ba0804119813517a220c200bc017001a147c2bc802f1856006c0118e78802f007c006805d040208cc0048021002d007e006801d0af2) (ReplayFast.packedGroup 2 0xb00060064004839b0001000e00480070032000c03a8201000a003c0298059108624cc43e8909122d001600c80050006003403a821900a60804010800f00b622ba002c083000a000c0068075042e082400484cb00ca0e1c5e3814f0246))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26666 : (runProg 6 (evenMask 217) (s26666,get4 s26666 0) p26666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h54 h58 h61 h64 h76 h84 h96 h98 h107 h112 h116 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u112 Z3293 112) 126) 128)
  have u124 := (R u128 (R u126 (R u112 Z3302 112) 126) 128)
  have u120 := (R u128 (R u126 (R u112 Z3304 112) 126) 128)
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
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26666 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4866 u12 12) u76 76) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,(R Z5854 u120 120),Z864,Z864⟩,Z1893,(R u57 Z3030 57)⟩,⟨⟨(R Z189 u76 76),(R Z5220 u124 124),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1067,Z6898,Z1067,Z1067⟩,Z2083,Z3521⟩,⟨⟨(R u71 Z361 71),(R Z5435 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,(R Z7351 u116 116),Z1288,Z1288⟩,(R u128 (R u112 Z2488 112) 128),(R (R (R Z4046 u12 12) u76 76) u127 127)⟩,⟨⟨Z635,(R Z5671 u127 127),Z635,Z635⟩,⟨(R u65 Z1700 65),(R (R Z7734 u28 28) u31 31),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2719,(R (R Z4732 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z4892 u12 12) u76 76) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z6731,Z907,Z907⟩,Z1922,Z3322⟩,⟨⟨Z285,(R Z5308 u124 124),Z285,Z285⟩,⟨Z1105,(R (R Z6999 u28 28) u116 116),Z1105,Z1105⟩,(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),Z3670⟩,⟨⟨(R u65 Z415 65),(R Z5472 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u155 155),(R Z7491 u28 28),(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R (R Z1366 u28 28) u31 31) u155 155)⟩,(R u121 Z2544 121),(R Z4263 u96 96)⟩,⟨⟨Z679,(R Z5701 u127 127),Z679,Z679⟩,⟨(R u98 Z1755 98),(R (R Z7764 u28 28) u116 116),(R u98 Z1755 98),(R u98 Z1755 98)⟩,Z2826,(R (R (R Z4783 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4956,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),(R Z6808 u28 28),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u7 Z1990 7),Z3385⟩,⟨⟨(R u7 Z309 7),Z5353,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),Z7078,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2245,Z3795⟩,⟨⟨Z472,(R (R Z5507 u120 120) u127 127),Z472,Z472⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z7592 u28 28),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,Z2620,(R Z4359 u120 120)⟩,⟨⟨(R u71 Z733 71),(R (R Z5758 u107 107) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1794,(R (R Z7796 u31 31) u116 116),Z1794,Z1794⟩,(R Z2874 u120 120),(R (R Z4807 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5042,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6878,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2024,Z3445⟩,⟨⟨(R u71 Z329 71),(R Z5394 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1220 84),(R (R Z7248 u28 28) u31 31),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2342 u110 110) u125 125),(R (R Z4002 u12 12) u76 76)⟩,⟨⟨Z519,(R (R Z5614 u96 96) u120 120),Z519,Z519⟩,⟨Z1591,(R Z7659 u31 31),Z1591,Z1591⟩,(R Z2662 u116 116),(R Z4603 u107 107)⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5806 u107 107) u127 127),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,Z1836,(R u57 Z2946 57),(R (R Z4839 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4872 u12 12) u76 76) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),(R Z5858 u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1898,(R u121 Z3059 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5250,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1074,Z6920,Z1074,Z1074⟩,(R u57 Z2099 57),Z3550⟩,⟨⟨(R u71 Z365 71),Z5443,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1316,(R Z7393 u116 116),Z1316,Z1316⟩,(R u112 Z2498 112),Z4104⟩,⟨⟨Z644,(R (R Z5677 u107 107) u120 120),Z644,Z644⟩,⟨(R u98 Z1739 98),(R (R Z7738 u28 28) u31 31),(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z4742 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4899 u12 12) u76 76) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z915,Z6742,Z915,Z915⟩,(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),Z3351⟩,⟨⟨Z290,Z5313,Z290,Z290⟩,⟨(R Z1125 u118 118),Z7018,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R Z2185 u110 110) u122 122),Z3692⟩,⟨⟨(R u65 Z424 65),(R (R Z5480 u107 107) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,(R (R Z7537 u31 31) u116 116),Z1378,Z1378⟩,(R u121 Z2551 121),Z4291⟩,⟨⟨(R Z700 u110 110),(R (R Z5705 u120 120) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u98 Z1759 98),(R Z7777 u31 31),(R u98 Z1759 98),(R u98 Z1759 98)⟩,Z2834,(R (R (R Z4790 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4976 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z998 84),(R Z6844 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u7 Z1996 7),Z3412⟩,⟨⟨(R u7 Z316 7),(R Z5362 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R Z7141 u31 31),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2267 u12 12) u48 48),Z3823⟩,⟨⟨Z484,(R (R Z5557 u107 107) u124 124),Z484,Z484⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R Z7596 u28 28),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,Z2632,(R Z4409 u120 120)⟩,⟨⟨(R u71 Z742 71),(R Z5776 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1814,(R Z7825 u116 116),Z1814,Z1814⟩,Z2884,(R (R Z4816 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5048 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z6885,Z1032,Z1032⟩,Z2053,Z3470⟩,⟨⟨(R u71 Z333 71),(R Z5407 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),Z7274,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2347 u125 125),(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5629 u96 96) u120 120),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z7688 u28 28) u31 31),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2668,(R (R Z4620 u107 107) u127 127)⟩,⟨⟨Z811,(R (R Z5812 u107 107) u124 124),Z811,Z811⟩,(R u98 Z1845 98),(R u121 Z2956 121),(R (R Z4844 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4877 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R Z5864 u124 124),Z897,Z897⟩,Z1903,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5257 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z6934,Z1079,Z1079⟩,(R u121 Z2126 121),Z3644⟩,⟨⟨(R u71 Z369 71),(R Z5452 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z7457 u31 31),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2507,Z4195⟩,⟨⟨Z650,Z5693,Z650,Z650⟩,⟨(R u98 Z1744 98),(R Z7750 u28 28),(R u98 Z1744 98),(R u98 Z1744 98)⟩,Z2761,(R (R (R Z4748 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4922,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R Z6746 u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u98 Z1957 98),Z3357⟩,⟨⟨Z294,(R Z5324 u120 120),Z294,Z294⟩,⟨Z1129,(R Z7051 u116 116),Z1129,Z1129⟩,Z2200,Z3727⟩,⟨⟨(R u65 Z431 65),Z5494,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,(R Z7550 u116 116),Z1386,Z1386⟩,(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),Z4300⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5738,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 Z1763 98),(R Z7783 u31 31),(R u98 Z1763 98),(R u98 Z1763 98)⟩,Z2847,(R (R (R Z4796 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4999 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),(R (R Z6854 u31 31) u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u71 Z2012 71),Z3422⟩,⟨⟨(R u71 Z320 71),Z5376,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z7155,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2310,Z3866⟩,⟨⟨(R Z488 u76 76),(R Z5575 u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1484,Z7614,Z1484,Z1484⟩,Z2652,(R Z4419 u127 127)⟩,⟨⟨(R u71 Z749 71),(R Z5781 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,(R Z7830 u116 116),Z1818,Z1818⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z4824 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5198,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1049,Z6889,Z1049,Z1049⟩,Z2057,Z3489⟩,⟨⟨(R u7 Z337 7),(R (R Z5415 u120 120) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),(R Z7288 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2425 u48 48),(R (R Z4026 u12 12) u76 76)⟩,⟨⟨Z620,(R (R Z5644 u96 96) u120 120),Z620,Z620⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z7701 u31 31),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,Z2674,(R Z4691 u127 127)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5816 u107 107) u124 124) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1853,(R u121 Z2963 121),(R (R (R Z4848 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),(R (R Z5869 u120 120) u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,Z1914,(R (R (R (R Z3234 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨Z269,Z5298,Z269,Z269⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6961 u28 28),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z2140,Z3651⟩,⟨⟨(R u1 Z389 1),(R Z5464 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z7471,Z1341,Z1341⟩,(R u57 Z2518 57),(R Z4243 u120 120)⟩,⟨⟨Z654,(R Z5697 u127 127),Z654,Z654⟩,⟨(R u98 Z1751 98),(R Z7755 u28 28),(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R (R Z2769 u118 118) u125 125),(R (R (R Z4775 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4949 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z945 84),Z6759,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u7 Z1981 7),Z3375⟩,⟨⟨(R u7 Z304 7),(R Z5340 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),Z7064,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2209,Z3752⟩,⟨⟨Z459,(R Z5501 u124 124),Z459,Z459⟩,⟨Z1391,Z7587,Z1391,Z1391⟩,(R u98 Z2596 98),(R Z4311 u127 127)⟩,⟨⟨(R u7 Z714 7),(R Z5745 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1787,(R (R Z7789 u31 31) u116 116),Z1787,Z1787⟩,Z2863,(R (R Z4801 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z5023 u107 107),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u84 Z1013 84),(R Z6867 u116 116),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u71 Z2019 71),Z3428⟩,⟨⟨(R u71 Z325 71),(R (R Z5387 u107 107) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,(R Z7170 u116 116),Z1197,Z1197⟩,Z2332,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R Z492 u76 76),(R (R Z5585 u120 120) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7648 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2658,(R Z4504 u120 120)⟩,⟨⟨Z761,(R (R Z5788 u124 124) u127 127),Z761,Z761⟩,⟨Z1826,(R Z7849 u116 116),Z1826,Z1826⟩,(R u57 Z2939 57),(R (R (R Z4832 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5212,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1058,Z6894,Z1058,Z1058⟩,Z2069,Z3505⟩,⟨⟨(R u7 Z341 7),Z5425,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R Z7298 u31 31),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2453 u107 107) u127 127),(R (R (R Z4040 u12 12) u76 76) u120 120)⟩,⟨⟨Z628,(R (R (R Z5652 u96 96) u124 124) u127 127),Z628,Z628⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z7716 u116 116),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2683,(R Z4712 u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z5830 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1862,(R u57 Z3020 57),(R (R Z4862 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z882,(R Z5855 u124 124),Z882,Z882⟩,Z1894,(R u57 Z3031 57)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5244 u96 96) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R Z6899 u116 116),Z1070,Z1070⟩,(R u57 Z2086 57),Z3524⟩,⟨⟨(R u71 Z362 71),(R Z5437 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z7353 u28 28) u31 31),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u112 Z2489 112),Z4060⟩,⟨⟨Z637,(R Z5674 u107 107),Z637,Z637⟩,⟨(R u65 Z1701 65),(R (R Z7735 u28 28) u31 31),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2735,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,Z6733,Z908,Z908⟩,Z1923,Z3323⟩,⟨⟨Z287,(R (R Z5310 u120 120) u124 124),Z287,Z287⟩,⟨Z1108,(R Z7005 u31 31),Z1108,Z1108⟩,(R u98 Z2164 98),Z3689⟩,⟨⟨(R u65 Z418 65),(R Z5475 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,(R (R Z7522 u28 28) u31 31),Z1372,Z1372⟩,(R u121 Z2547 121),Z4268⟩,⟨⟨Z680,(R Z5702 u120 120),Z680,Z680⟩,⟨(R u98 Z1756 98),(R Z7765 u28 28),(R u98 Z1756 98),(R u98 Z1756 98)⟩,Z2827,(R (R Z4784 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4960,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,(R (R Z6839 u28 28) u31 31),Z958,Z958⟩,(R u7 Z1992 7),Z3386⟩,⟨⟨(R u7 Z310 7),(R Z5354 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1163 71),(R Z7097 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2250,Z3800⟩,⟨⟨Z473,(R (R Z5508 u124 124) u127 127),Z473,Z473⟩,⟨Z1447,(R Z7593 u28 28),Z1447,Z1447⟩,Z2623,(R Z4367 u127 127)⟩,⟨⟨(R u71 Z736 71),(R (R Z5759 u107 107) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1797,(R Z7821 u116 116),Z1797,Z1797⟩,(R (R Z2875 u120 120) u127 127),(R (R (R Z4810 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5044 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6879 u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2030,Z3446⟩,⟨⟨(R u71 Z330 71),(R Z5395 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z7261 u31 31),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R (R Z2344 u110 110) u125 125),(R (R Z4004 u12 12) u76 76)⟩,⟨⟨(R Z540 u76 76),(R (R Z5615 u96 96) u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1600 u96 96),Z7667,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R Z2663 u116 116),(R (R Z4610 u107 107) u120 120)⟩,⟨⟨(R u112 Z788 112),(R (R Z5808 u107 107) u120 120),(R u112 Z788 112),(R u112 Z788 112)⟩,Z1837,(R u57 Z2947 57),(R (R (R Z4840 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R (R Z4873 u12 12) u76 76) u107 107) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z892 84),(R (R Z5860 u120 120) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1899,(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5254,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,(R Z6923 u31 31),Z1075,Z1075⟩,(R u121 Z2115 121),Z3551⟩,⟨⟨(R u71 Z366 71),Z5444,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1317,(R Z7413 u28 28),Z1317,Z1317⟩,(R u128 (R u112 Z2499 112) 128),(R Z4112 u120 120)⟩,⟨⟨Z646,(R (R Z5678 u107 107) u124 124),Z646,Z646⟩,⟨(R u98 Z1740 98),(R (R (R Z7739 u28 28) u31 31) u116 116),(R u98 Z1740 98),(R u98 Z1740 98)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z4901 u12 12) u76 76) u120 120) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,Z6743,Z917,Z917⟩,(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),Z3352⟩,⟨⟨Z291,(R Z5314 u96 96),Z291,Z291⟩,⟨(R (R Z1126 u94 94) u118 118),Z7019,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2194,Z3694⟩,⟨⟨(R u65 Z427 65),Z5482,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,Z7547,Z1379,Z1379⟩,Z2556,Z4292⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5706 u120 120) u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 Z1760 98),(R Z7778 u31 31),(R u98 Z1760 98),(R u98 Z1760 98)⟩,Z2836,(R (R Z4793 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4977 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z999 84),(R (R Z6846 u28 28) u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u7 Z1997 7),Z3413⟩,⟨⟨(R u7 Z317 7),Z5363,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R (R Z7143 u31 31) u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u112 Z2279 112),Z3824⟩,⟨⟨Z485,(R Z5564 u124 124),Z485,Z485⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z7601 u31 31),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,Z2633,(R Z4411 u120 120)⟩,⟨⟨(R u71 Z745 71),(R Z5777 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1815 u107 107),Z7827,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2885,(R (R (R Z4817 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5054 u120 120) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z6886,Z1044,Z1044⟩,(R Z2054 u48 48),Z3471⟩,⟨⟨Z334,(R Z5409 u120 120),Z334,Z334⟩,⟨(R u57 Z1245 57),Z7275,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2401,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩,⟨⟨(R Z545 u107 107),(R (R Z5630 u96 96) u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z7692 u28 28),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2669,Z4631⟩,⟨⟨(R u1 Z814 1),(R (R Z5813 u107 107) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u98 Z1846 98),(R u121 Z2957 121),(R (R Z4845 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4878 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,(R (R Z5866 u120 120) u124 124),Z899,Z899⟩,Z1905,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z247,(R (R Z5283 u107 107) u124 124),Z247,Z247⟩,⟨Z1082,(R Z6937 u31 31),Z1082,Z1082⟩,(R u121 Z2128 121),Z3645⟩,⟨⟨(R u71 Z370 71),(R Z5453 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z7459 u31 31) u116 116),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R u57 Z2509 57),Z4231⟩,⟨⟨Z651,Z5694,Z651,Z651⟩,⟨(R u98 Z1746 98),(R Z7751 u28 28),(R u98 Z1746 98),(R u98 Z1746 98)⟩,Z2764,(R (R (R Z4749 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4934 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),Z6747,(R Z941 u20 20),(R Z941 u20 20)⟩,(R u98 Z1963 98),Z3359⟩,⟨⟨Z295,(R Z5325 u124 124),Z295,Z295⟩,⟨(R u7 Z1132 7),Z7056,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2202,Z3729⟩,⟨⟨Z436,(R Z5496 u120 120),Z436,Z436⟩,⟨Z1388,(R Z7562 u116 116),Z1388,Z1388⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4301 u120 120)⟩,⟨⟨Z705,(R Z5740 u120 120),Z705,Z705⟩,⟨(R u98 Z1764 98),(R (R Z7785 u31 31) u116 116),(R u98 Z1764 98),(R u98 Z1764 98)⟩,Z2848,(R (R (R Z4797 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5000 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),Z6864,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u71 Z2013 71),Z3424⟩,⟨⟨(R u71 Z321 71),(R Z5379 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z7156 u116 116),Z1182,Z1182⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3868⟩,⟨⟨(R Z489 u76 76),(R Z5578 u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1485,(R Z7616 u116 116),Z1485,Z1485⟩,Z2655,(R (R Z4435 u96 96) u107 107)⟩,⟨⟨(R u71 Z751 71),(R Z5784 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,(R Z7844 u116 116),Z1823,Z1823⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z4825 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5200,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1053,Z6890,Z1053,Z1053⟩,(R u112 Z2058 112),Z3498⟩,⟨⟨(R u7 Z338 7),(R (R Z5416 u120 120) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),Z7289,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2426 u48 48),(R (R Z4028 u12 12) u76 76)⟩,⟨⟨Z621,(R (R Z5645 u96 96) u124 124),Z621,Z621⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z7703 u31 31) u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2677,Z4696⟩,⟨⟨(R u65 Z843 65),(R Z5825 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u98 Z1855 98),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4857 u12 12) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4889 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),(R (R Z5871 u124 124) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1919,Z3317⟩,⟨⟨Z270,(R Z5301 u124 124),Z270,Z270⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6990 u116 116),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),Z3661⟩,⟨⟨(R u1 Z392 1),Z5467,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1362 u28 28) u31 31) u155 155),(R Z7472 u116 116),(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R (R Z1362 u28 28) u31 31) u155 155)⟩,(R u121 Z2535 121),(R Z4244 u120 120)⟩,⟨⟨Z657,Z5698,Z657,Z657⟩,⟨(R u98 Z1752 98),(R (R Z7761 u28 28) u116 116),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4778 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,Z4952,Z35,Z35⟩,⟨(R u84 Z947 84),Z6760,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u7 Z1984 7),Z3380⟩,⟨⟨(R u7 Z305 7),(R Z5342 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),Z7070,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2212 u171 171),Z3753⟩,⟨⟨(R Z461 u12 12),(R Z5502 u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1392,(R (R Z7588 u28 28) u31 31),Z1392,Z1392⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4315⟩,⟨⟨(R u7 Z716 7),(R (R Z5750 u120 120) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,(R (R Z7792 u31 31) u116 116),Z1788,Z1788⟩,Z2864,(R (R Z4803 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z5026 u107 107) u120 120),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6874,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u71 Z2021 71),Z3430⟩,⟨⟨(R u71 Z326 71),(R (R Z5388 u107 107) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1202,Z7175,Z1202,Z1202⟩,Z2334,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R Z514 u12 12),(R (R Z5586 u124 124) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z7650 u28 28) u116 116),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2659,(R Z4506 u124 124)⟩,⟨⟨Z772,(R (R Z5794 u107 107) u124 124),Z772,Z772⟩,⟨Z1827,Z7850,Z1827,Z1827⟩,(R u57 Z2940 57),(R (R (R (R Z4835 u12 12) u76 76) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5214,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1060,Z6895,Z1060,Z1060⟩,(R u112 Z2071 112),Z3506⟩,⟨⟨(R u7 Z342 7),(R Z5428 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),Z7301,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u112 Z2485 112),(R (R (R Z4042 u12 12) u76 76) u124 124)⟩,⟨⟨Z629,(R Z5661 u124 124),Z629,Z629⟩,⟨(R u98 (R u65 Z1694 65) 98),Z7723,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R Z2689 u20 20),(R Z4716 u124 124)⟩,⟨⟨(R u65 Z854 65),(R Z5833 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1869 u116 116),(R u57 Z3021 57),(R (R Z4863 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R Z5856 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1895,(R u57 Z3032 57)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5247,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,Z6900,Z1072,Z1072⟩,(R u57 Z2089 57),Z3545⟩,⟨⟨(R u71 Z363 71),(R (R Z5440 u96 96) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z7378,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u128 (R u112 Z2490 112) 128),Z4076⟩,⟨⟨Z638,(R Z5675 u107 107),Z638,Z638⟩,⟨(R u65 Z1703 65),(R (R Z7736 u28 28) u31 31),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2738,(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z909,Z6735,Z909,Z909⟩,Z1924,Z3326⟩,⟨⟨Z288,(R (R Z5311 u120 120) u127 127),Z288,Z288⟩,⟨Z1114,(R (R Z7007 u31 31) u116 116),Z1114,Z1114⟩,(R u98 Z2171 98),Z3690⟩,⟨⟨(R u65 Z421 65),(R (R Z5478 u107 107) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,(R Z7527 u28 28),Z1373,Z1373⟩,(R u121 Z2548 121),Z4272⟩,⟨⟨Z683,(R Z5703 u124 124),Z683,Z683⟩,⟨(R u98 Z1757 98),(R (R Z7768 u28 28) u116 116),(R u98 Z1757 98),(R u98 Z1757 98)⟩,Z2830,(R (R Z4787 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4963 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R Z6841 u28 28),Z969,Z969⟩,(R u7 Z1993 7),Z3388⟩,⟨⟨(R u7 Z314 7),(R Z5360 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R (R Z7128 u28 28) u31 31),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2256,Z3818⟩,⟨⟨Z476,(R (R Z5518 u96 96) u120 120),Z476,Z476⟩,⟨Z1464,(R Z7594 u28 28),Z1464,Z1464⟩,Z2629,Z4403⟩,⟨⟨(R u71 Z739 71),(R Z5766 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1803,Z7823,Z1803,Z1803⟩,(R (R Z2876 u120 120) u127 127),(R (R (R Z4811 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5045 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z6881 u116 116),Z1023,Z1023⟩,Z2042,Z3449⟩,⟨⟨(R u71 Z331 71),Z5403,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R (R Z7263 u31 31) u116 116),Z1235,Z1235⟩,(R (R Z2345 u110 110) u125 125),(R (R Z4008 u12 12) u76 76)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5623 u96 96) u107 107) u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1601 u96 96) u127 127),Z7668,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R Z2664 u116 116),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u112 Z799 112),(R (R Z5809 u107 107) u124 124),(R u112 Z799 112),(R u112 Z799 112)⟩,Z1838,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z4841 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z4874 u12 12) u76 76) u107 107) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z894 84),(R (R Z5861 u120 120) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1900,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5255 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z6926,Z1076,Z1076⟩,(R u121 Z2117 121),Z3613⟩,⟨⟨(R u71 Z367 71),(R Z5445 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1322,(R Z7442 u116 116),Z1322,Z1322⟩,(R u128 (R u112 Z2500 112) 128),Z4191⟩,⟨⟨Z647,(R (R Z5679 u107 107) u127 127),Z647,Z647⟩,⟨(R u98 Z1741 98),(R (R Z7740 u28 28) u31 31),(R u98 Z1741 98),(R u98 Z1741 98)⟩,Z2757,(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z4902 u12 12) u76 76) u120 120) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,Z6744,Z935,Z935⟩,(R u98 Z1951 98),Z3353⟩,⟨⟨Z292,Z5319,Z292,Z292⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z7020 u116 116),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2196,Z3696⟩,⟨⟨(R u65 Z428 65),(R Z5485 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z7548,Z1384,Z1384⟩,Z2560,Z4295⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5707 u124 124) u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1761 98),(R Z7779 u31 31),(R u98 Z1761 98),(R u98 Z1761 98)⟩,Z2842,(R (R Z4794 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4983 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1001 84),(R Z6852 u31 31),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u71 Z2007 71),Z3415⟩,⟨⟨(R u71 Z318 71),(R Z5371 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),Z7153,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2292 u76 76) u107 107) u124 124),Z3825⟩,⟨⟨Z486,Z5572,Z486,Z486⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z7603 u31 31) u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R Z2635 u179 179),(R Z4412 u120 120)⟩,⟨⟨(R u71 Z746 71),(R Z5778 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1816 u107 107),(R Z7828 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2888,(R (R Z4820 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5055 u120 120) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z6887,Z1046,Z1046⟩,(R Z2055 u48 48),Z3472⟩,⟨⟨(R u7 Z335 7),(R Z5410 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R Z7276 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2413,(R (R (R Z4016 u12 12) u76 76) u107 107)⟩,⟨⟨Z599,(R Z5638 u96 96),Z599,Z599⟩,⟨(R Z1605 u127 127),(R Z7696 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2671,Z4632⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5814 u107 107) u120 120) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u98 Z1848 98),(R u121 Z2961 121),(R (R (R Z4846 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),(R (R Z5867 u120 120) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1909,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z267,(R (R Z5284 u107 107) u127 127),Z267,Z267⟩,⟨Z1088,Z6940,Z1088,Z1088⟩,(R Z2131 u107 107),Z3647⟩,⟨⟨Z386,Z5454,Z386,Z386⟩,⟨(R (R Z1339 u94 94) u122 122),Z7469,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u57 Z2512 57),Z4236⟩,⟨⟨Z652,(R Z5695 u120 120),Z652,Z652⟩,⟨(R u98 Z1749 98),(R (R Z7752 u28 28) u116 116),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R (R Z2766 u118 118) u125 125),(R (R (R Z4750 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4942,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),(R Z6754 u28 28),(R Z942 u20 20),(R Z942 u20 20)⟩,(R (R Z1974 u110 110) u118 118),Z3372⟩,⟨⟨Z296,(R Z5326 u127 127),Z296,Z296⟩,⟨(R u7 Z1135 7),(R Z7059 u31 31),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2206,Z3732⟩,⟨⟨Z440,(R Z5497 u124 124),Z440,Z440⟩,⟨Z1389,(R Z7568 u28 28),Z1389,Z1389⟩,(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R Z4303 u120 120)⟩,⟨⟨(R u7 Z707 7),(R Z5741 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,(R Z7787 u31 31),Z1765,Z1765⟩,Z2849,(R (R (R Z4798 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5018 u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z1008 84),Z6865,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u71 Z2016 71),Z3425⟩,⟨⟨(R u71 Z322 71),(R Z5381 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1184,(R Z7165 u116 116),Z1184,Z1184⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z3939 u107 107)⟩,⟨⟨(R Z490 u76 76),(R Z5579 u124 124),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1487,(R Z7628 u116 116),Z1487,Z1487⟩,Z2656,(R Z4447 u96 96)⟩,⟨⟨Z754,(R (R Z5786 u120 120) u124 124),Z754,Z754⟩,⟨Z1824,Z7845,Z1824,Z1824⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z4828 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5206 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1054,(R Z6891 u28 28),Z1054,Z1054⟩,(R u112 Z2061 112),Z3500⟩,⟨⟨(R u7 Z339 7),(R (R Z5417 u124 124) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),Z7294,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u112 Z2429 112),(R (R Z4030 u12 12) u76 76)⟩,⟨⟨Z625,(R (R Z5648 u96 96) u124 124),Z625,Z625⟩,⟨(R u1 Z1672 1),Z7713,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2678,(R Z4703 u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z5826 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u98 Z1857 98),Z3018,(R (R (R Z4859 u12 12) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4890 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z905 84),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,Z1920,Z3318⟩,⟨⟨Z271,(R Z5302 u127 127),Z271,Z271⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z6992 u28 28) u31 31),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3663⟩,⟨⟨(R u1 Z396 1),Z5468,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),Z7480,(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,(R u121 Z2538 121),(R Z4248 u124 124)⟩,⟨⟨Z663,(R Z5699 u120 120),Z663,Z663⟩,⟨(R u98 Z1753 98),(R Z7762 u28 28),(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R Z2771 u125 125),(R (R (R Z4781 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4953 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z948 84),(R Z6762 u116 116),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u7 Z1986 7),Z3382⟩,⟨⟨(R u7 Z306 7),(R Z5344 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R Z7073 u31 31),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2242,Z3756⟩,⟨⟨(R Z462 u12 12),(R Z5504 u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1393,(R Z7590 u28 28),Z1393,Z1393⟩,Z2613,(R Z4319 u96 96)⟩,⟨⟨(R u7 Z720 7),(R (R Z5752 u124 124) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1790,(R Z7793 u31 31),Z1790,Z1790⟩,(R (R Z2872 u120 120) u127 127),(R (R (R Z4804 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨Z88,Z5030,Z88,Z88⟩,⟨(R (R u84 Z1019 84) u116 116),Z6875,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u71 Z2022 71),Z3441⟩,⟨⟨(R u71 Z327 71),(R (R Z5389 u107 107) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1205 u20 20),Z7189,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2336,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R Z515 u12 12),(R (R Z5596 u96 96) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7656 u31 31),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2660 u116 116),Z4571⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z5804 u107 107) u120 120),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1828,(R Z7851 u116 116),Z1828,Z1828⟩,(R u57 Z2941 57),(R (R (R (R Z4836 u12 12) u76 76) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5216,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1062,Z6896,Z1062,Z1062⟩,(R u112 Z2074 112),Z3517⟩,⟨⟨(R u7 Z343 7),(R Z5431 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1279 121),Z7303,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u128 (R u112 Z2486 112) 128),(R (R (R Z4043 u12 12) u76 76) u124 124)⟩,⟨⟨Z631,Z5668,Z631,Z631⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z7728 u116 116),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R Z2691 u20 20),(R (R Z4724 u120 120) u124 124)⟩,⟨⟨(R u65 Z856 65),(R (R Z5835 u120 120) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1871,(R u57 Z3022 57),(R (R Z4864 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R Z5857 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1897,(R u57 Z3034 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5249 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1073,Z6910,Z1073,Z1073⟩,(R u57 Z2095 57),Z3546⟩,⟨⟨(R u71 Z364 71),(R (R Z5441 u96 96) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7381 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u128 (R u112 Z2497 112) 128),Z4103⟩,⟨⟨Z641,(R Z5676 u107 107),Z641,Z641⟩,⟨(R u65 Z1704 65),(R (R Z7737 u28 28) u31 31),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4896 u12 12) u76 76) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z910,Z6741,Z910,Z910⟩,Z1928,Z3328⟩,⟨⟨Z289,(R (R Z5312 u124 124) u127 127),Z289,Z289⟩,⟨(R (R Z1124 u94 94) u118 118),Z7017,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u98 Z2177 98),Z3691⟩,⟨⟨(R u65 Z422 65),(R (R Z5479 u107 107) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,(R Z7535 u31 31),Z1375,Z1375⟩,(R u121 Z2550 121),Z4284⟩,⟨⟨Z689,(R Z5704 u127 127),Z689,Z689⟩,⟨(R u98 Z1758 98),(R Z7776 u31 31),(R u98 Z1758 98),(R u98 Z1758 98)⟩,Z2832,(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4964 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z997 84),(R Z6843 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u7 Z1995 7),Z3390⟩,⟨⟨(R u7 Z315 7),(R Z5361 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z7133 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2264 u12 12) u48 48),Z3821⟩,⟨⟨Z483,(R Z5530 u124 124),Z483,Z483⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R Z7595 u28 28) u116 116),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,Z2630,Z4404⟩,⟨⟨(R u71 Z740 71),Z5774,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1813 u107 107),Z7824,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R Z2877 u127 127),(R (R (R Z4812 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5046 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1030,Z6884,Z1030,Z1030⟩,(R Z2052 u48 48),Z3469⟩,⟨⟨(R u71 Z332 71),(R Z5405 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),Z7273,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2346 u110 110) u125 125),(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5626 u96 96),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z7671 u116 116),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2667,(R (R Z4619 u107 107) u127 127)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5810 u107 107) u127 127),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,(R (R Z1840 u34 34) u164 164),(R u121 Z2955 121),(R (R Z4843 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R (R Z4875 u12 12) u76 76) u107 107) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z895,(R (R Z5862 u124 124) u127 127),Z895,Z895⟩,Z1902,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5256 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,Z6928,Z1077,Z1077⟩,(R u121 Z2119 121),Z3642⟩,⟨⟨(R u71 Z368 71),(R Z5451 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1328,(R (R Z7444 u28 28) u31 31),Z1328,Z1328⟩,(R u112 (R Z2502 u110 110) 112),Z4192⟩,⟨⟨Z649,(R Z5685 u124 124),Z649,Z649⟩,⟨(R u98 Z1743 98),(R Z7749 u28 28),(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z2758,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z4903 u12 12) u76 76) u124 124) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),Z6745,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1954,Z3355⟩,⟨⟨Z293,Z5321,Z293,Z293⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z7032 u116 116),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2198,Z3725⟩,⟨⟨(R u65 Z430 65),(R Z5486 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,Z7549,Z1385,Z1385⟩,Z2564,Z4296⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5723 u107 107) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 Z1762 98),(R (R Z7780 u31 31) u116 116),(R u98 Z1762 98),(R u98 Z1762 98)⟩,Z2843,(R (R Z4795 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4994,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z1002 84),(R Z6853 u31 31),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u71 Z2010 71),Z3420⟩,⟨⟨(R u71 Z319 71),(R Z5373 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z7154,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2295,Z3854⟩,⟨⟨(R Z487 u76 76),(R Z5574 u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),Z7613,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩,Z2651,(R Z4416 u124 124)⟩,⟨⟨(R u71 Z748 71),(R Z5780 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1817 u107 107),Z7829,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2897,(R (R (R Z4823 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨Z141,Z5196,Z141,Z141⟩,⟨Z1047,Z6888,Z1047,Z1047⟩,(R Z2056 u48 48),Z3475⟩,⟨⟨(R u7 Z336 7),(R Z5413 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),(R Z7285 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2423 u48 48),(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z609,(R (R Z5641 u96 96) u124 124),Z609,Z609⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z7698 u31 31),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,Z2672,(R Z4640 u120 120)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5815 u107 107) u120 120) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1851,(R u121 Z2962 121),(R (R (R Z4847 u12 12) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4881 u12 12) u76 76) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),(R (R Z5868 u124 124) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1911,(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨Z268,(R Z5290 u124 124),Z268,Z268⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6942,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,Z2136,Z3649⟩,⟨⟨Z387,Z5458,Z387,Z387⟩,⟨(R (R Z1340 u94 94) u122 122),Z7470,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u57 Z2515 57),(R Z4241 u120 120)⟩,⟨⟨Z653,(R Z5696 u124 124),Z653,Z653⟩,⟨(R u98 Z1750 98),(R Z7753 u28 28),(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4946,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z944 84),Z6757,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1977,Z3373⟩,⟨⟨Z298,(R Z5337 u120 120),Z298,Z298⟩,⟨(R u7 Z1139 7),Z7062,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2207,Z3750⟩,⟨⟨Z446,(R Z5500 u120 120),Z446,Z446⟩,⟨Z1390,(R Z7578 u28 28),Z1390,Z1390⟩,(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R Z4304 u120 120)⟩,⟨⟨(R u7 Z710 7),(R Z5744 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,(R Z7788 u31 31),Z1773,Z1773⟩,Z2851,(R (R Z4799 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5019 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),Z6866,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u71 Z2018 71),Z3427⟩,⟨⟨(R u71 Z324 71),(R Z5384 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1191,(R Z7168 u116 116),Z1191,Z1191⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z491,(R (R Z5584 u120 120) u124 124),Z491,Z491⟩,⟨Z1490,Z7636,Z1490,Z1490⟩,Z2657,(R (R Z4459 u96 96) u120 120)⟩,⟨⟨Z758,(R (R Z5787 u120 120) u127 127),Z758,Z758⟩,⟨Z1825,(R Z7846 u116 116),Z1825,Z1825⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R (R Z4829 u12 12) u76 76) u96 96) u107 107)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5210,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1056,(R Z6892 u31 31),Z1056,Z1056⟩,(R u112 Z2067 112),Z3501⟩,⟨⟨(R u7 Z340 7),Z5421,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),Z7295,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u112 Z2431 112),(R (R (R Z4038 u12 12) u76 76) u120 120)⟩,⟨⟨Z626,(R (R (R Z5650 u96 96) u120 120) u124 124),Z626,Z626⟩,⟨(R u98 (R u65 Z1689 65) 98),Z7714,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2680,(R Z4707 u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z5829 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u98 Z1859 98),(R u57 Z3019 57),(R (R Z4860 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z906 84),Z6713,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1921,Z3319⟩,⟨⟨Z272,(R Z5305 u124 124),Z272,Z272⟩,⟨Z1103,(R Z6996 u28 28),Z1103,Z1103⟩,(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),Z3665⟩,⟨⟨(R u1 Z398 1),(R Z5470 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),(R Z7484 u116 116),(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,(R u121 Z2542 121),(R Z4251 u127 127)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5700 u124 124),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1754 98),(R Z7763 u28 28),(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z2825,(R (R (R Z4782 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4954,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z950 84),Z6788,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u7 Z1987 7),Z3384⟩,⟨⟨(R u7 Z308 7),(R (R Z5349 u96 96) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1158 71),Z7076,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2244,Z3757⟩,⟨⟨(R Z466 u12 12),(R (R Z5506 u120 120) u124 124),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u84 Z1422 84),(R Z7591 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2619,Z4347⟩,⟨⟨(R u7 Z723 7),(R Z5757 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R (R Z7794 u31 31) u116 116),Z1791,Z1791⟩,(R (R Z2873 u120 120) u127 127),(R (R Z4805 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5033 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z6876 u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u71 Z2023 71),Z3443⟩,⟨⟨(R u71 Z328 71),Z5391,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1209 84),(R Z7217 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2339,(R (R (R Z4000 u12 12) u76 76) u96 96)⟩,⟨⟨(R Z517 u12 12),(R Z5611 u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z7658 u31 31) u116 116),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2661 u116 116),(R Z4579 u120 120)⟩,⟨⟨(R Z782 u48 48),(R (R Z5805 u107 107) u124 124),(R Z782 u48 48),(R Z782 u48 48)⟩,Z1835,(R u57 Z2945 57),(R (R (R (R Z4837 u12 12) u76 76) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5219 u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1064,Z6897,Z1064,Z1064⟩,(R Z2079 u120 120),Z3519⟩,⟨⟨(R u7 Z344 7),(R Z5433 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R Z7322 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u112 Z2487 112),(R (R (R Z4044 u12 12) u76 76) u124 124)⟩,⟨⟨Z632,(R Z5669 u120 120),Z632,Z632⟩,⟨(R u65 Z1698 65),Z7729,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2692 u20 20),(R (R Z4727 u120 120) u127 127)⟩,⟨⟨Z859,(R (R Z5837 u124 124) u127 127),Z859,Z859⟩,Z1879,(R u57 Z3029 57),(R (R (R Z4865 u12 12) u76 76) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26666 ok26666)
